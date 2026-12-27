import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s12763 : Store4 := (node (node (node (node (node (lf 90119) (lf 139101174472891) (lf 132507057660081) (lf 139654083887216)) (node (lf 113810124972175) (lf 12249052440094292082700) (lf 1148555360443678942) (lf 134149814779916)) (node (lf 1008911880453079184) (lf 1663131) (lf 3490133) (lf 1008911880453079184)) (node (lf 8707709976289488486564) (lf 136905372803301) (lf 131951999451166) (lf 8707709976289488486564))) (node (node (lf 11074084997) (lf 69823216705567) (lf 139104933028053) (lf 139649520484396)) (node (lf 97316511015053) (lf 794705) (lf 3375385) (lf 8560036937906308562980)) (node (lf 26940786663433) (lf 778271) (lf 3342703) (lf 26940786663433)) (node (lf 132504104607917) (lf 1941613) (lf 131952938975276) (lf 132504104607917))) (node (node (lf 2751602697) (lf 175926223028272) (lf 2039929) (lf 9371810782835944980538)) (node (lf 7674638256168252850312) (lf 1990867) (lf 3326247) (lf 8707655929791062081578)) (node (lf 11879653513) (lf 876647) (lf 3441021) (lf 11879653513)) (node (lf 1548437) (lf 1080994218402152620) (lf 116560447045686) (lf 1548437))) (node (node (lf 13624500363) (lf 647239) (lf 2072701) (lf 6272631652368769122316)) (node (lf 12550627467) (lf 1630359) (lf 3522881) (lf 129755123646526)) (node (lf 59926403964965) (lf 15906676933) (lf 105562780467216) (lf 59926403964965)) (node (lf 1581225) (lf 1144045712696983758) (lf 136352327729216) (lf 1581225)))) (node (node (node (lf 1138823) (lf 16980123837) (lf 1085498367919390896) (lf 100066161770526)) (node (lf 927828394321764490) (lf 100948774286038799349235726) (lf 9408965512754617893054) (lf 11007164452)) (node (lf 1315106069726666756) (lf 6510321749) (lf 3318163) (lf 1315106069726666756)) (node (lf 1450033) (lf 1117024664621465768) (lf 1376296) (lf 1450033))) (node (node (lf 13221601413) (lf 105015911309471) (lf 2023543) (lf 105565599039546)) (node (lf 114909770817679) (lf 7584096337) (lf 3359007) (lf 846773497975144484)) (node (lf 57727649128485) (lf 1826975) (lf 3309941) (lf 57727649128485)) (node (lf 1080961228892078224) (lf 7584194605) (lf 1523770) (lf 1080961228892078224))) (node (node (lf 756683911430455428) (lf 12953575585) (lf 1121531563521933528) (lf 76974940848136)) (node (lf 116558232961156) (lf 8117540287063797563540) (lf 3326251) (lf 12617908272)) (node (lf 1342104577746755594) (lf 1925351) (lf 3359103) (lf 1342104577746755594)) (node (lf 1098981675118133396) (lf 69826572574827) (lf 138550679928886) (lf 1098981675118133396))) (node (node (lf 95117487743109) (lf 7046995977) (lf 1711436585663037532) (lf 6494019602851450667020)) (node (lf 10551960982613777367054) (lf 16711950553) (lf 3424585) (lf 8707908152260916215888)) (node (lf 59926672416781) (lf 7449944167) (lf 138548129792016) (lf 59926672416781)) (node (lf 1531963) (lf 62129856913457) (lf 131955220676686) (lf 1531963)))) (node (node (node (lf 1409359877) (lf 35738356244535) (lf 9224480056519836713138) (lf 9371783745845017919518)) (node (lf 26939175854093) (lf 8781650092566125265038) (lf 3318163) (lf 11946688562)) (node (lf 126456052383911) (lf 8389369941) (lf 3490145) (lf 126456052383911)) (node (lf 62126769446929) (lf 7449960491) (lf 131952670539816) (lf 62126769446929))) (node (node (lf 2617319431) (lf 864796144299327646) (lf 8523800679) (lf 136352327729216)) (node (lf 97317584773261) (lf 132506252353681) (lf 3522847) (lf 12617809956)) (node (lf 128104447402149) (lf 193520556818512) (lf 3449251) (lf 128104447402149)) (node (lf 1378133375436873746) (lf 132507057873069) (lf 1835104) (lf 1378133375436873746))) (node (node (lf 1006739467) (lf 12953460897) (lf 8523833403) (lf 6494001586253917896712)) (node (lf 10671546503) (lf 974871) (lf 3309875) (lf 12617924658)) (node (lf 128654404575370) (lf 7315693605) (lf 3473791) (lf 128654404575370)) (node (lf 11437512784544503480342) (lf 140203907735783) (lf 116560715481146) (lf 11437512784544503480342))) (node (node (lf 94567463469188) (lf 647243) (lf 1139548161054572732) (lf 8707655913298387664908)) (node (lf 8191210140627843104918) (lf 1007691) (lf 3457357) (lf 8191210140627843104918)) (node (lf 130304007577771) (lf 15638257831) (lf 94568603549726) (lf 130304007577771)) (node (lf 105015911211163) (lf 13577312604388730732592) (lf 131955623329876) (lf 105015911211163)))) (node (node (node (lf 4630683653) (lf 69823350956087) (lf 13724936101522781798484) (lf 6863008542915004121128)) (node (lf 44533509398541) (lf 7583965263) (lf 3162383) (lf 12751994942)) (node (lf 1384489) (lf 16980353237) (lf 3309923) (lf 1384489)) (node (lf 106114751766697) (lf 15906726059) (lf 100067101294636) (lf 106114751766697))) (node (node (lf 11208351879) (lf 1581121) (lf 17114783987) (lf 8855274924974350483510)) (node (lf 114909770817673) (lf 1080987069898670224) (lf 3326245) (lf 1044938478783889446)) (node (lf 97318121808009) (lf 8302034753247350751392) (lf 3219847) (lf 97318121808009)) (node (lf 1548467) (lf 139104396091565) (lf 2080894) (lf 1548467))) (node (node (lf 11476770955) (lf 827461) (lf 17114816755) (lf 8707745983091911983112)) (node (lf 2080595987) (lf 2023641) (lf 3408193) (lf 15570796648)) (node (lf 26941055131685) (lf 16443580645) (lf 94567664025616) (lf 26941055131685)) (node (lf 1499305) (lf 140203773452495) (lf 138550948364346) (lf 1499305))) (node (node (lf 9961376916589078724614) (lf 5436383245) (lf 14093884496544902398014) (lf 104463000387596)) (node (lf 123708011454609) (lf 2056413) (lf 3457359) (lf 123708011454609)) (node (lf 97318390243469) (lf 66528037642281) (lf 105563719991326) (lf 97318390243469)) (node (lf 9224227824150620029082) (lf 132507192074449) (lf 131956428636256) (lf 9224227824150620029082))))) (node (node (node (node (lf 1161938600137375748) (lf 12685107373) (lf 132506789224625) (lf 138555109113976)) (node (lf 113810124955787) (lf 12249124504285802479628) (lf 1148555360443547838) (lf 10738581518)) (node (lf 123158188531856) (lf 2056347) (lf 3359063) (lf 123158188531856)) (node (lf 8707655931444491223180) (lf 1117024664621465828) (lf 136350046027806) (lf 8707655931444491223180))) (node (node (lf 13221568645) (lf 69823216672799) (lf 16980582645) (lf 102266795671606)) (node (lf 114908697059469) (lf 925777) (lf 3424537) (lf 6494019616045590200356)) (node (lf 57727649128487) (lf 1843423) (lf 3375473) (lf 57727649128487)) (node (lf 132503030833297) (lf 7584194661) (lf 136350985551916) (lf 132503030833297))) (node (node (lf 335881) (lf 21475369008) (lf 206716307161204) (lf 1728700)) (node (lf 3422724115) (lf 64327135043605) (lf 3162411) (lf 96768432144426)) (node (lf 15637815465) (lf 1594336947366314084) (lf 3473789) (lf 15637815465)) (node (lf 2007229) (lf 1135039063399415980) (lf 123157516910646) (lf 2007229))) (node (node (lf 1155085) (lf 4765294601) (lf 1711436586065756268) (lf 6493992581253686394892)) (node (lf 1302559) (lf 2023575) (lf 3547567) (lf 8560226106682844512324)) (node (lf 59926403964941) (lf 15906676901) (lf 123154966773776) (lf 59926403964941)) (node (lf 2040001) (lf 1974385) (lf 138551351017536) (lf 2040001)))) (node (node (node (lf 1204359) (lf 16980091053) (lf 1085498367650955440) (lf 102265185058846)) (node (lf 927828394321764486) (lf 131405666967695) (lf 3162371) (lf 11409817642)) (node (lf 11611218085) (lf 794717) (lf 3375457) (lf 11611218085)) (node (lf 35737416605737) (lf 1117024664621449384) (lf 100066832859176) (lf 35737416605737))) (node (node (lf 13221666949) (lf 140200551866551) (lf 8523817079) (lf 131953878499386)) (node (lf 88520417976457) (lf 132506252353743) (lf 3408159) (lf 8560081973902582349860)) (node (lf 57727112224777) (lf 1843297) (lf 3375481) (lf 57727112224777)) (node (lf 1080969475564863632) (lf 8389500973) (lf 1572928) (lf 1080969475564863632))) (node (node (lf 92368641532038) (lf 106115691323553) (lf 2056315) (lf 6125057697579801018376)) (node (lf 253975) (lf 9003002018649834406036) (lf 3178801) (lf 104465416306736)) (node (lf 1342130966025822218) (lf 133056612319460) (lf 3383707) (lf 1342130966025822218)) (node (lf 1499191) (lf 69826572574799) (lf 139650191573046) (lf 1499191))) (node (node (lf 774698310208405636) (lf 7047094281) (lf 139105067180221) (lf 846770197829599244)) (node (lf 88521357615247) (lf 1007709) (lf 3457353) (lf 88521357615247)) (node (lf 59926403915789) (lf 7047274535) (lf 139647641436176) (lf 59926403915789)) (node (lf 34638576115755) (lf 13577312605488510992432) (lf 136353267253326) (lf 34638576115755)))) (node (node (node (lf 2483101701) (lf 35738356244511) (lf 2007157) (lf 94569274638376)) (node (lf 26939175854089) (lf 1712209) (lf 3350935) (lf 114361827065936)) (node (lf 126455112851590) (lf 1024093) (lf 3514795) (lf 126455112851590)) (node (lf 11216124835161333661736) (lf 16040960235) (lf 138549740404776) (lf 11216124835161333661736))) (node (node (lf 2617368583) (lf 9371810785588751548574) (lf 8523800631) (lf 138551351017536)) (node (lf 114909770817677) (lf 131956429430990) (lf 3178789) (lf 846770199574429734)) (node (lf 97318121824393) (lf 123709890896033) (lf 3506553) (lf 97318121824393)) (node (lf 1378164162030886930) (lf 139104127639725) (lf 1966192) (lf 1378164162030886930))) (node (node (lf 2885787659) (lf 869299194305052832) (lf 17114833147) (lf 8560036922513145774088)) (node (lf 12282224791) (lf 12618104422855913029654) (lf 3424567) (lf 12752224318)) (node (lf 1053944578930204810) (lf 7852564549) (lf 3506559) (lf 1053944578930204810)) (node (lf 12819292327) (lf 132507192058063) (lf 123157785346106) (lf 12819292327))) (node (node (lf 94567664820356) (lf 13893197963) (lf 1139548160517701820) (lf 96766418878476)) (node (lf 8191210140077751713934) (lf 614427) (lf 3490125) (lf 8191210140077751713934)) (node (lf 95119232770189) (lf 16040911015) (lf 1294366) (lf 95119232770189)) (node (lf 138001528610987) (lf 132507192107241) (lf 136353669906516) (lf 138001528610987)))) (node (node (node (lf 4630814725) (lf 69823350956063) (lf 139104933028083) (lf 100067101294636)) (node (lf 44533509398537) (lf 5436465169) (lf 3293455) (lf 13154648132)) (node (lf 26940786663461) (lf 794719) (lf 3342697) (lf 26940786663461)) (node (lf 97318390276241) (lf 16040943787) (lf 102266124582956) (lf 97318390276241))) (node (node (lf 1122313) (lf 175926223028272) (lf 16577880247) (lf 9150422830154240180278)) (node (lf 114910844559497) (lf 131956429430928) (lf 3162407) (lf 1062952877293404198)) (node (lf 128104984289445) (lf 1013431976714764448) (lf 3375485) (lf 128104984289445)) (node (lf 1466533) (lf 139104127590573) (lf 102266795671606) (lf 1466533))) (node (node (lf 10403045515) (lf 15302557893) (lf 17114816747) (lf 81373255860236)) (node (lf 2080595979) (lf 1777815) (lf 3440961) (lf 15839232108)) (node (lf 26941055131661) (lf 15638241477) (lf 1179664) (lf 26941055131661)) (node (lf 2039991) (lf 1080995317913796814) (lf 139650460008506) (lf 2039991))) (node (node (lf 9961593089371192508422) (lf 7315529741) (lf 14093884496544365527102) (lf 107761535320076)) (node (lf 105563922088080) (lf 1810587) (lf 3375445) (lf 105563922088080)) (node (lf 130304007577765) (lf 8121032745) (lf 113260301500446) (lf 130304007577765)) (node (lf 9224227824150619963546) (lf 132507192074417) (lf 139653010145376) (lf 9224227824150619963546))))) (node (node (node (node (lf 1106053) (lf 16980091067) (lf 1085498367919587536) (lf 139654620758136)) (node (lf 711647915559436422) (lf 1695823) (lf 1148555359906676926) (lf 12617629710)) (node (lf 1315075283132653572) (lf 9224371956932425629850) (lf 3424599) (lf 1315075283132653572)) (node (lf 8707709974640019669132) (lf 9150666052579048063144) (lf 138549069316126) (lf 8707709974640019669132))) (node (node (lf 10000375941) (lf 140200686117047) (lf 16980549861) (lf 105565330604086)) (node (lf 114908697059465) (lf 663569) (lf 3473689) (lf 846770199440212004)) (node (lf 57727112241161) (lf 1827023) (lf 3457393) (lf 57727112241161)) (node (lf 132503030800529) (lf 8389533805) (lf 139649520484396) (lf 132503030800529))) (node (node (lf 756683911430455428) (lf 12953575613) (lf 206716307161192) (lf 1827004)) (node (lf 1220629) (lf 12544308438262509879364) (lf 3244331) (lf 12617859114)) (node (lf 128104984289417) (lf 1892581) (lf 3506557) (lf 128104984289417)) (node (lf 2007205) (lf 1135039063399366828) (lf 131953610063926) (lf 2007205))) (node (node (lf 3020038157) (lf 7047094341) (lf 1711436586065756252) (lf 846766899294666764)) (node (lf 10551960965571011592206) (lf 15101272277) (lf 3375433) (lf 8707800059272789360708)) (node (lf 26941055082509) (lf 16443547845) (lf 131951059927056) (lf 26941055082509)) (node (lf 2039977) (lf 62129856946281) (lf 139650862661696) (lf 2039977)))) (node (node (node (lf 1204363) (lf 1135012671898730668) (lf 1085497268139327664) (lf 6863008537417445982238)) (node (lf 1187857) (lf 8781650092566125297862) (lf 3252619) (lf 1062946279820984368)) (node (lf 1026915284316102788) (lf 8389402717) (lf 3408225) (lf 1026915284316102788)) (node (lf 35737416605713) (lf 7449976939) (lf 102265856147496) (lf 35737416605713))) (node (node (lf 13221798021) (lf 140200551866527) (lf 8121147447) (lf 136351925076026)) (node (lf 97316510998665) (lf 123709085573265) (lf 3440927) (lf 8707655926492527198244)) (node (lf 57727649128457) (lf 1585320401457348688) (lf 3408249) (lf 57727649128457)) (node (lf 1080969475564830864) (lf 110016824881924623630630956) (lf 1687630) (lf 1080969475564830864))) (node (node (lf 92368641532036) (lf 12953559217) (lf 8523849851) (lf 6493992579054663139336)) (node (lf 450583) (lf 974919) (lf 3211569) (lf 8707746005082144538672)) (node (lf 10994736881380184383498) (lf 7315726437) (lf 3408255) (lf 10994736881380184383498)) (node (lf 34638307680295) (lf 13503521126143666995278) (lf 105565599039546) (lf 34638307680295))) (node (node (lf 79174300680324) (lf 1477237857751449668) (lf 1139548161054703836) (lf 8707628891700623392780)) (node (lf 105014166282383) (lf 761883) (lf 3375437) (lf 105014166282383)) (node (lf 97318390292645) (lf 7449927719) (lf 116557896908816) (lf 97318390292645)) (node (lf 105016045559979) (lf 13577312605488510795824) (lf 138552290541646) (lf 105016045559979)))) (node (node (node (lf 2483134469) (lf 69823350956091) (lf 68727597867123) (lf 105564391079976)) (node (lf 44533509398543) (lf 663631) (lf 3178765) (lf 127555966599272)) (node (lf 1035927981128999046) (lf 15101305045) (lf 3539297) (lf 1035927981128999046)) (node (lf 11216124826914660876304) (lf 16846266603) (lf 139649252048936) (lf 11216124826914660876304))) (node (node (lf 9597689991) (lf 1144019871287689374) (lf 17114800375) (lf 7084387493895012302902)) (node (lf 114910844559501) (lf 123159329751184) (lf 3195173) (lf 8560081975002093977638)) (node (lf 128104984289447) (lf 123709622460577) (lf 3539321) (lf 128104984289447)) (node (lf 12550856883) (lf 139104396091621) (lf 2031736) (lf 12550856883))) (node (node (lf 2885804043) (lf 1613893) (lf 16980599027) (lf 8560081958509419560968)) (node (lf 18790662164) (lf 1777875) (lf 3350935) (lf 13154877508)) (node (lf 128655344099466) (lf 6778560549) (lf 86871082516496) (lf 128655344099466)) (node (lf 9076653868811560468630) (lf 140203907735759) (lf 131953878499386) (lf 9076653868811560468630))) (node (node (lf 1171471) (lf 128656686538890) (lf 1139544861982818492) (lf 97865930522636)) (node (lf 123705863954577) (lf 1007643) (lf 3359055) (lf 123705863954577)) (node (lf 130303739125925) (lf 1908841) (lf 100066161770526) (lf 130303739125925)) (node (lf 7010609527555859234970) (lf 132507192107217) (lf 138552693194836) (lf 7010609527555859234970)))) (node (node (node (lf 9463472261) (lf 34638576148511) (lf 16980549875) (lf 105564659515436)) (node (lf 79724190736521) (lf 7583965263) (lf 3178773) (lf 15839002732)) (node (lf 22542605918217) (lf 778319) (lf 3342701) (lf 22542605918217)) (node (lf 132503030833321) (lf 16846250155) (lf 116559775957036) (lf 132503030833321))) (node (node (lf 2751602697) (lf 21475369022) (lf 17114783975) (lf 9371783759039157452854)) (node (lf 114910844690577) (lf 696403) (lf 3211559) (lf 12617826342)) (node (lf 11342749833) (lf 1013431976714698912) (lf 3391869) (lf 11342749833)) (node (lf 2007219) (lf 1135039063399416036) (lf 105565330604086) (lf 2007219))) (node (node (lf 11476787339) (lf 14228693124) (lf 17114816699) (lf 855771899526365196)) (node (lf 3959676955) (lf 2023635) (lf 3473729) (lf 15973449838)) (node (lf 59926672416811) (lf 15638241445) (lf 100065222246416) (lf 59926672416811)) (node (lf 16711688375) (lf 1144046262788374734) (lf 113262583201856) (lf 16711688375))) (node (node (lf 87420906365067) (lf 7315431437) (lf 14093884494345342271550) (lf 114358605185036)) (node (lf 123156108132496) (lf 2056403) (lf 3391829) (lf 123156108132496)) (node (lf 130304007577741) (lf 108807751488355205487820840) (lf 116558836432926) (lf 130304007577741)) (node (lf 9224227823600260169882) (lf 132507191877809) (lf 136355548954736) (lf 9224227823600260169882))))) (node (node (node (node (lf 1138821) (lf 12953559213) (lf 1085498367919587504) (lf 139654889193596)) (node (lf 927820697673220230) (lf 100949364644900102929465414) (lf 1148553160883421374) (lf 855774099891798052)) (node (lf 10773348923201055662084) (lf 1810525) (lf 3490135) (lf 10773348923201055662084)) (node (lf 8707709976289488437388) (lf 1080992019110461608) (lf 139648580960286) (lf 8707709976289488437388))) (node (node (lf 11074117765) (lf 140200686117023) (lf 16980549845) (lf 131953610063926)) (node (lf 97317584773263) (lf 7583965201) (lf 3490073) (lf 8707628904894762926116)) (node (lf 26940786647049) (lf 2089183) (lf 3482023) (lf 26940786647049)) (node (lf 1080969475564863656) (lf 68727060930605) (lf 1490998) (lf 1080969475564863656))) (node (node (lf 79174032212100) (lf 12953575601) (lf 206716307144808) (lf 14161526846)) (node (lf 1243039678052057092) (lf 9003002018649834406084) (lf 3309867) (lf 104465013653546)) (node (lf 8560081976655523119240) (lf 1925349) (lf 3539325) (lf 8560081976655523119240)) (node (lf 16443220133) (lf 1957999) (lf 136351656640566) (lf 16443220133))) (node (node (lf 9887652990688889487364) (lf 5436383241) (lf 1711436586065690716) (lf 8707601870102859120652)) (node (lf 10551960982613777399830) (lf 16711885013) (lf 3408201) (lf 129755526299716)) (node (lf 59926672416805) (lf 15369543845) (lf 136349106503696) (lf 59926672416805)) (node (lf 136352328237224) (lf 62129856946225) (lf 123159127523406) (lf 136352328237224)))) (node (node (node (lf 872488965) (lf 1564735) (lf 7852679219) (lf 9371765731446508404766)) (node (lf 9346855575561) (lf 8191291231262545068174) (lf 3293443) (lf 11812470832)) (node (lf 1324114368224616454) (lf 761941) (lf 3440993) (lf 1324114368224616454)) (node (lf 62126769446957) (lf 7315742763) (lf 123156577386536) (lf 62126769446957))) (node (node (lf 1006706695) (lf 140200551833759) (lf 8523800691) (lf 139650460008506)) (node (lf 114908697043081) (lf 132505178595473) (lf 3490079) (lf 96768029491236)) (node (lf 92919941079177) (lf 193520556818524) (lf 3424633) (lf 92919941079177)) (node (lf 1466419) (lf 139104396091627) (lf 1736788) (lf 1466419))) (node (node (lf 1138699) (lf 12953559201) (lf 8389615675) (lf 8560027915313891016712)) (node (lf 3691241495) (lf 581655) (lf 3195187) (lf 129754184122416)) (node (lf 128655344107691) (lf 7047258149) (lf 3441023) (lf 128655344107691)) (node (lf 11437512784544503578646) (lf 140203907735787) (lf 113262180548666) (lf 11437512784544503578646))) (node (node (lf 94567664820362) (lf 1477224662940811272) (lf 1139548161054703804) (lf 846773496364531724)) (node (lf 8191075032088930599054) (lf 679963) (lf 3391821) (lf 8191075032088930599054)) (node (lf 97318390292621) (lf 16040927463) (lf 8855364976076177129488) (lf 97318390292621)) (node (lf 103916399583387) (lf 13577312605488242360368) (lf 139651802185806) (lf 103916399583387)))) (node (node (node (lf 4630618117) (lf 35738356211743) (lf 68727597867093) (lf 131952670539816)) (node (lf 26939175837705) (lf 6510223439) (lf 3293453) (lf 1540256)) (node (lf 126456052375686) (lf 16980386013) (lf 3162467) (lf 126456052375686)) (node (lf 11216124835161333661712) (lf 15906726091) (lf 1409068) (lf 11216124835161333661712))) (node (node (lf 11208302727) (lf 1144019321196298398) (lf 16712130743) (lf 8264979114614571089974)) (node (lf 97317584773257) (lf 131955422773392) (lf 3309861) (lf 855787294433984550)) (node (lf 15637749927) (lf 1013431976714764496) (lf 3187075) (lf 15637749927)) (node (lf 16308953267) (lf 132507057823917) (lf 2064508) (lf 16308953267))) (node (node (lf 9597722763) (lf 696389) (lf 16980598971) (lf 12617580552)) (node (lf 18790662152) (lf 1777863) (lf 3375425) (lf 13960183888)) (node (lf 1417261) (lf 15906709733) (lf 92368640737296) (lf 1417261)) (node (lf 1581239) (lf 140203773485263) (lf 136351925076026) (lf 1581239))) (node (node (lf 43432789811215) (lf 7315529797) (lf 14093884496544902529118) (lf 12617613324)) (node (lf 123708011454623) (lf 1810635) (lf 3440975) (lf 123708011454623)) (node (lf 130303739125901) (lf 8121098345) (lf 102265185058846) (lf 130303739125901)) (node (lf 9224227824150620029098) (lf 132507192107185) (lf 139652204838996) (lf 9224227824150620029098)))) (node (node (node (lf 10000343173) (lf 69823216705591) (lf 139104933028069) (lf 138550008840236)) (node (lf 88520417992845) (lf 5436465169) (lf 3293461) (lf 6494001601647080685604)) (node (lf 57727112241189) (lf 1040479) (lf 3162479) (lf 57727112241189)) (node (lf 106114751766673) (lf 15772246187) (lf 123156845821996) (lf 106114751766673))) (node (node (lf 139273) (lf 175926223028272) (lf 17114783927) (lf 9371810780636921724982)) (node (lf 6493974569610265067656) (lf 1745107) (lf 3227943) (lf 846773498377797674)) (node (lf 128104447385737) (lf 1013431976446263456) (lf 3416479) (lf 128104447385737)) (node (lf 1548453) (lf 9298240007368016167084) (lf 113261912113206) (lf 1548453))) (node (node (lf 11476885643) (lf 15302434948) (lf 16846250171) (lf 10738565132)) (node (lf 12550660251) (lf 2023623) (lf 3506497) (lf 16376103028)) (node (lf 24741897609229) (lf 16443613413) (lf 102264245534736) (lf 24741897609229)) (node (lf 16711606441) (lf 1144046262788341966) (lf 131954281152576) (lf 16711606441))) (node (node (lf 113809185431691) (lf 12249124504285802479684) (lf 140204310388927) (lf 129751768203276)) (node (lf 123158188531870) (lf 2056395) (lf 3473749) (lf 123158188531870)) (node (lf 130303739076749) (lf 136905372803303) (lf 123155906297886) (lf 130303739076749)) (node (lf 12953559227) (lf 132507057856721) (lf 138554572243056) (lf 12953559227))))))
set_option maxRecDepth 524288 in
private def p12763 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12761ad825e88eb11d424e4539882e1e1a29bc721066114c622984808a5f09c4143452787960a1a290c35b04b5007e00f8023057d147e18a82c889db09fc14384f509d9039618e80e485230a443c6431b86361d5228dc0dd0ecd006e1aa801a875b0d341d645198242193a289c1250df90cc618d833085130c7414442c5857a0b1223cc31f08f103a619080e888f70c7c23d4477863e11da143c31d050d12262898488896b14e425a44f18a4e13c2169c53105a5145e298852e89df14fc27744d589aa1482284c4d50a35126e284849a868714dc1a144758a6e11d2283c5370a3d126629b84988687145c1a145058a320d0a169c50505a5122628382d288fb10ac208c45101ba1dd21efc0cf01cf0c84073432d86360cb219ec31f08f90c9e19386f286770c9c1ef42c18582104219cc32306790cde191833a864b0c8c19c42c986460cda15fc2bf05910a3e192828e867f0c8c19f428d864a0a32242c32709111206193848086530c9c24240ef865203ba078c32901e1120e1938482890f0c9c243476f84521dba3bdc4530ef51e76112876a8e7710e439d40f3865203ca072c0e505e60a223cdc3a50d391e6600e80448de710f4379479788a61c521d7c3af09c51e562a284f38a2613ca3c9c5010a89139e130828104de0cbe27384ee85cf0c6c173832e8f230c6c1974787885a110a3b6c53d08c91d9e065876c8eb30c843c347478ea2035a062c0c50e8d13a629884e88e530ed43b346f1819a035a288c0cb01ae1bc439444a3862e1d62173c5110a1e144c298804306f614cc25182e701ad1d9e1d7834a8a970c7c22887668a9310ac2288215088a14ac2a5831f0a9211e2391c3230e451d0e18d82150e851e3e228831f043e10cc23c4759864603d43ac478d864e0f542408485087e08c23c5c42d08891c56194822f0e290a4619483d50102120416f829089cb13d4272478586460cec19b8779856203ea257c3170f0912a619084ae85cf0b4422242cb85ce0b2a247c21b08560c8406587790951000e0018509091d1d4e1908752878b07d407083c48f13032c06a47878196039a38bc3270e2d1406289850089eb152c27a478588ae081421184708f0703543c0c75109b50b2e15f82ca8eff1384121477d843208f2292c5270a491dee193843509050b2e21082ca8ef3152c26b852b09420904222812d01ad1db6227842b0ee91c7e190871e8a7b1db429e471d8426032c11e871d0e511dde39584d88eeb08840fbc31f03ed1dce3b184428e630c7c3984771882611c23b7c32901a6037c07944a98952152407382f508f11db629f852c83ef07dc073476b887e1d7e193875e8ed30be417d81f88e670ca4399471784561c5a3b3c42b042a1cc2257c4af01cd1c6e38d823e8ecb0c8c3ac47638dea14b2281c54b0a060b4a271c439087a0d2a270c4e309c11d862a884f98a4e13e23afc45309051d7601f80d68e13109c384475b863610b4228821f08f21ce4197475985620cf23abc21104791bb6194822d0dd90c661bb8444855f0dc41c34291855e0a42165c31905951d5626f85130a220cba386c2bf0e191d4e19780cb0a2a039c258c4e30961134e29884d28ea314c4251471f8e3e039a3a7c53f0a7a119a3a6c44d0e5f086439787348e371c6c2a4474b864e089c078830309051d2622d845906951cee1608459082112be257873b047d1d1e15f82ca858f0afc16347458a26144230ac39307e618523a1c73d065d013606587288097012c002804c87030c5c238437f87020dfa28ec36f06ae14723a0c44f08c91cfe1e783d106951cf611e85110e77144c26f47398a161cde2a585488e6b0c7c219821908f11cce11480d30dd91cc623c872f8a92152c396c4d704791c9e19187268e5714fc29e47298642084c06e80e689fb13f4273c53f09cd153629e853f0a991c9e17487228de70dbc240441f8de614f21bfc435064e0dfc1a5845b079e120220dc41b083e0d2a392c513095d1c8e18b833a8e43144428985328e3f08f438ec4a90e37152c26b401b8036041a38cc05907891c5e22e8715887e120a389c533094f144c253406b80b201aa1c2c357070918561ab83c080e7184c103861480bf017c182406f80de001c039471187221c3a17fc2d705b20bfa387c05502951c3618a82ca8e1701740a84709863211c2123c24703590eb61f2838d075914a6028809100cd14761f9838689171314246870288eb122c00144198832031c248852888df11bc17c8474897f00e408944938926147225dc5370975123624684be893f014c0ad814886cf0e640a841b1818606c2016c02d06ce097a248c491093d130e29b84c2899f0e641e044bd897a14e426744978a12125a383c39f00c2054a382c05d078b0e6c0a843c387860d1c1e247038066043a380c54b09511bfe1ad838281170b4c25685310a0902260448009011515be15282a3052a15ba374c2a306ee1ba237ec0310df70dac08744eb8a5e14c426d42ff86460cd424082ff05190e2e29384ea87130e2c1a283888c9f048c08d864e8df30c8c174833a8def143437ac53f09f91bce29f850c850309c414043df88ba12121eec3df06920f72378c4a90a9612820fbc479095e144c2a941ef83de017c0a941f583ee0c0c0fa46ef86d20e441e6435986b20e0a1d9c3b307760d2a376c0df01e11bae18d8309065d) (ReplayFast.packedGroup 6 0x9b6256826c84b30a8c1d1825904fd146618783770a0b095c327844689db10ac22883cb0ec108ee0c7823a864b0c4c12b866e8603085410885ca85b70ab419282d705b60a3c18080ee89c7084410a860e894f1f042cd449986261aa2139c39904e504b6093812c88df08ac2534469889a1cd2038c05900e103c606980f0844f03dc1134463862e1bda21ec451042a1d9a21cc52507e1106613884ec87770b9418a82c6801b00341dd85190d42049c32943f7844211e4073c2d101cd07c60f8830487af115c23943bb801a1954355811d0d6909ce0b883c080ff01fc139828e872b04541de839509010ece23182eb08d10e6e17582f50ea50e16207841886cb00dc022435d81ba1d621a3c35d027e00840864253893201ea128c08f0ab507e6110863483eb06e40ea41eb8966130c38841cd879616b20ddc1bb03f1072610d82230c49044e01b8112837b10cc282419f8436086410a860c806300c40cf41af843a19020d4c391029500ce019819f86da043a0aac0330df505461b984be825b0564083c013020d049600a8106823f007404e87bc822b0e4c1de4111814a0aea07ec35706be1122075c039022d03261e585270866154204fc023093902161cc836302ea0f02038c173004e01c2041c36106ca11ba006c00d0252048c096864a801b0324095811f0ca1002e229820900160d1c194875f087210f404281e1013e094c16f82e3084a11c423782f705f60c5c1d983af07b6165c041800d0e32028605086c88193049432640a18d62059433b408381fa0324079808302a1027e0e2846f07260942042c2090ebe10f421c800b010a0ecc3d740858142027c04240a1801603ac229820906520fdc3d7409f80160d1c104875f087a0b7c229832902ae02841d7835f08e20bdc088809f00dd044610480a106be0d1c1b181110f8a1ac2088c453041211c417b81570ebe10f416f83290e160f6c14780e101d707840d440e1817a1a5a050c2090f5d027e04f83da8017002c104875f08a60ca4271839308de06f43684085833e165a005c75f0f3a0784088800b0412114c19481af02aa07ac1c980e0801706bc10481f50ef6114c194875f087a07ac0f08085001603ac1d7858d014218b2064c06f03521992050c62b06f21ae204fc0a1016a0a3a006c2530cca02cc04f400b88a60ca40f583930ebe138c0f48453065207ac1c980eb04121c240aa81af0ebe10f43ce842506c607240f0800b022a07340a98007001a0322005c005001603220f5c1550412114c239879d0ebe0ca4075846f035e1da421283d70872078408881cd0b2e1aec39f83a90ba907360f586b2822310f408840eb88a608240d7875f06521e743e480eb08e611bc3b4842507ae07343e3862281d71d7c21e845306521dec07581e1010903ae0f0875f02aa114c19483930f9206bc104877b0f3a03840fa86d9039a1f1c30c863b075e0de431c408587e60e1202dc0eb00b60212070c0e10d3d09461b184e282ab08243af8439087a114c0aa83b308e507ae0f586b682ab08243af843d087205541d981c508dd055622983290ebe05541c983bb09c5055610481af0ed2114c19482510302061c1cd805902a909460d0819f04a10f5e1cd84e284a31d7c104846f084a0c5c21c845306520f5c15c856f04a21a4a3e4c2090da51f1e0f586c48f8b19dc0af86c48f870ddc36c47c180ca157a0f7c707073607bc182469f8736053a092c1250d3d1efe01487bd80ae01b23ddc40d0516101a29bc34707b5045e08b843d06e6121223ac0110eb203a406d80d9005e11d406340c58a2e1d4406242a9855214dc18c40e183ea07e40708150866f0b9418a8336818b03143c3428785e20a1a062c0c501a91ee612783368f6f0be417d81fa857f05441cd8399081100960128029057d1ed602b80868f3f110c29e84688a4f0a8c13882610a4d1dce15683388e9703340658574844f089c19b82d905b61d2a244c4890889089e17d82f9044e1e7c11384828cdf105c33746bf855a0f6a354c3a5089e119a352c2570d3519be3b982c48cd70eac23346658cca19ac33786be8cd705640b2866a8cdf057c33746658d521a940ad86648c17182c30482210c45182e10f82230c151ece0ac801a8503095c14047b185560ce23d7c42508dd1eb620b844289571cac25547218e56119229cc5390e421baa37ac39f00c20542253c1b508ba07e21ecc4a701ad0f5e1ec83d70695097e1b0825e8a0b033c2824281861e0a0437a82c48913122429944b1896214d21dac45d09090ebe1da83ae8f5700a412e47a984c214ba04fc09f051d1e9e22987a5886a12021efc21d01ba0f7a3d1c393078103c611780f08aa313e42a8833c8f4300a412f4761850e1d8423b40e58ea203923cfc2e301e10b3e167826e8f1b008c023450581ba14122a7c22d0877117424142d38a9e033416942c185a2110a0dbc43b036e0b0228fc2e50a3d1c4e215847689fb1bc4389878a89ef037c07944ad89fa0b12072c4ad09ee0392167c2cf01ad1dd62288767885611e2062c41301891d8e13082888eab008c12e473985d20cfa37bc2e905910c2618484170dd61bdc16246fd8e721e4237ac4f109fd0cbe136832f04fd1bce1b2825e8c9f1d8c162450588a208740fb4263885a0af420b83110f0e14ac29685030dea098c16240038006141229fc43f0905)) (q (ReplayFast.packedGroup 6 0x39603b829f04c2032c072875c883f105c162434587260d143d1426d84ae0a54130826c882703341c0c3810eb907e612b81f887ef03e43b943f388e6070c23643db866e1de428f41218e12070409043bf86ae0fcc1df43c586b61e821dec50707990ebe34b81bf075e1a2209ac135055d0ebe0b0868a870b008c12f40c38186197c347815b0d150b0e032856c8187055c037401985860064061838481ab10b406a43a381ea1cca062c0cd0189039e10d80e6850709c414141b788aa06da1cec4350875002600e8047001201b21c4c4350a9d0a0620b828087031d442094371886a0f1437c400186da0e4400043418976130c38183410e1d054e1ab83bc80bf1c1c1cc805f02a50d760c5861686b3058c351414f8e2e053c34f8480867b0d440b58124859b13d439b852f059a11da19dc1d10a8905460ec815086330c3418d875684831bf421e41d588561cc20a8c241087e05440ea42fb89161c3a0a5c371097d043e1c7870e808b0e3c0a640078012001c0224001821e00040a540f3860603ca077c2ad01dd0bde32b82690da9045e11680df08760cec171870501e503ae01a8047000e021a068c11701d6034407942ef82520492170c4530701053e1ce814e851f08e40214241887e1212077c081048203d417b82fb051e0b8407742db88ba1202154c2190e3611a2148c2b10e71098e3ad861a833f11d40cf424181ea0b6a04ec09d074508ae066826283f30a5427340dd81ba1cdc380845107ed07de09a81ac81cf1c0439b847b067a0bd407341e7889a119a0e8c7450c9503a606580e88397032c30741af8c96107c233419b83f206bc31f4043808616aa060c32703a20d642364043808618b42dc404383ee010c0e580c10312066c148820504560bfc102824109b6145c154842707b6079a115c43f04550a460c480cb0c1e16a2060c1cb03ee010c1c480c1040a0764213842d042e079c327831883cf17e419b80830d4a17c2060c38903b2079c19080cb05220ebc1bb842709fa1e2c01d852b0a6a1c04270835d0eb203042e982ef055a111c13085ce884f170c19b80830d36095c2e043af88a617e42ea85c5062e1dc4258429185221a3a1c4c1d9055316cc154837b885a169a148c20b0e3a166c0c785d483ef0a440e581f708de16c20fbc1f70b710cc626a84c08523072c21381cb08a60dec02181a508de038c148863707120dd419884bd0d3211fc1d7840686630cc40f3873c8713038c31b8429088a14cc3a286510663138c198437b83b2010a109c2130436176a0f3c213042e16ea021c043039611e423781e70b2a10ac2f3852b06321642021c441039611e4237838903ce0dec24780430a2218bc102869488f3079c23c858f03ee165223cc48f0bf6032c02180d70ea2143c29e41e78882079c38b83d488eb086c256446f862e1d92213c2050d2d048621385128063048401843c585f2120a1dac44f06221c82137c261052a09ba1b0c377065f09c419742c786c20d7c163422b845611bc0da83c50769111e21684888397072c2d5430984ae17d20e5c0c70b6d06c618884170e81031e23c85b1018e192c287850b0e02169c065875101ae1e2410b853908e9031e1ea871d0196072c0da86530c96143c28b87510f12035c0088691018606c42688491018e105c1848269088d194e23c85b08ca312f411886988a0b1c742ea43f189ba0fc223cc4790a0919360448682818303a4120807503120302282c5b90e3a0cdc28283370b4e10b419285ae8a0b1c5c0ec85d10a0a16321eac71d0b510bfe10b85a6858b095c162864c804b009403642df84061682146c2ff07aa0aac17b82f9051a0b7c240464d852a1ea21cdc203078507de10d842b0196179c1cd850b0c9a07da327c4eb0479193617687908c970c343c844f989aa12e219fc77f0a690bc6189846705e209fa111c2b1067d07e611181f8858b13e4162464184ae0b1618782c482e705cc035463d8dc6096e1b0825a8a0b105c282463788a608c42414635885a1e7a212c3130cd50d2e212841d06950e7e3bb823c84eb0e7c13a45538322090a197c261065d0f6e1bb878a868b0d141ed451385ca1c32269c0650cfd104e26d824085ff0f5415587b105fe0b22207c43f0901095612a841307750e0e0ac86b083a30d5c1c141cf819e1c7a0d9c3130c69035628b875109a61e2c3c380d501ae073c0e8840f018606ca25ec2130c6d06ce0d984bd0a2515460c5824288cb105c23244a1847a1c7c26c82f50e9d11e6065842b0436113423c85510aa614ac25087250886035c06a841708e9154638087370aa113e627c84fe8c6f085c31b4349868a0d222a1c3f50901020e041825a8a7f0ea434e44b18f0e12c41ef4379807a0de427e44398872150a1cbc39706c20c1422f83bc872f0d841cb83bc86930d241de4225844a14fa31dc43f090d18e61248696882310ac208450586f60c3c2824635889e19aa1d8c3b106951846110877485070eac032828287670eac1d9453d86161e42292c53d088d137629284dc8a33105c28c441181961042256c217042618f20cfc19f095a1842316c21b0c571cb42f3c7010e6e179a311c18d0485186610d871f05ea1cc2307c0dd042612a2306c3a50765179e10d85518ece0bd43ac4527842a1c6c21e44ed84e2098427644e3852a0a842f344ad8426138a1d1c0350f31) (q (ReplayFast.packedGroup 6 0x156c04980910131062636b80890ab5054e34b80f702a603b43698165033e0a3421383fd07f61b5c36c80eb04d6195a0a9c1890d2e03dc2d4855b0b56054c079803f02ca16e432b845103aa012c0ef85b481bb002c2d880dd034303d434b419b83360c042ed82190b75066e2e685e5043e16f206ec5b30d2e03dc0cd80dc833f16ac2d482110b4d066e34b80f7035a07640c4815282cb16ac0aec5a9042a16e20a9c5ab0b52156c1c085a681bb1b2404dc5ab0322156a04cc6570013002433b409587ba1b740e685b88003055c0d6817902fa046435886db020e0f9425986d90976130c0fb80008017002c24e40838b9a178420885e48017020c005857303ba084a005c08300161a5c2d880f90ae6026436480950ace15ac208855e813306240d0823b00de19dc25382210b71025604486d7055601da044c099012a026c0b2407780ee15ca041c00b0b6215cc14681bd00ef0224342802b8ab601dc2d6400b81ba002c0ae819b044a067c0a9802b01061b540f0821d84ae15f20a9c21d02a61c7411bc5db0c56175a10ec5770b0e160c10e8548844b066c18b845305c211cc112872708c61e9c21080fb01720e4c041841b064e08d617b86d8844b0c5c06086d9043a141438e83770bad08762c083770b05066e2bc85cd043a17940cd841103b6178210ec3170912177c1e585e0833708cc0cd86d28017078c00585730b72032c2d4847d0b69084e11b86d30c16176c10e85ca8017037431c800a83c308d43698153842616aa08ac59f0ac601bc03286768003000435e40fd8bc2105c2d740dd8d2e054c24e80dd0afe03e42c085850aaa0e9415386db0dae0d2407e83350666160c0f081150e92092419441e186be0b1c36f84170af9054e24e80dd0d2e16c42db85b301f20e9436d80fd02a6157c2eb81d70b760de40f0858c82a70e9436d80fd093214ec38083df0b6a089422d81530f85089611285a689570f0c24586da894b105c292449d8ae60f561ea85aa856f105c2e8404d8bae1264255804c853b15bc15b86d681fb10d417480fc81bb037414e443f8db6096c36a429d887e0a741098587042a15da21fc5790bc6177c2e6843f0bc9124618981e6837b03e434b40dd837a12442ea85810bfe037430044918b6e15cc2d4843f0b71059634281650ced06f624885d50b0217fc30081bd0a36189c0ee85fc89230e942db448b87c216841d585fe87c30ea42cb40dd862603741f0443f8932037429d41f582ae1abc33981f506b110de18a82e50f710d9e3c98352845f0eac33f402b886e108401541f586ce05ac36740d381a608bc21f81f4820308e4080444385b218da08bc1b9022e122a1f7c27d0db50f2e06087c2853b08d43694287853a0ddc143434b86961ca423642cf86ee0b3a143c3cb07de0a1c29140d584321df406680d4879b08f4275844286db0db41e6448b88ba122a177c34f05dd10a6188842885030a5414040c5818a136c3ab44498382070c28943bb84e2124212ac2550c1900ae28983bb00560ba424e844889230a543b1419f8466067c369439b87361a721c0c0cd04220e0221dc43b0ead032610c80c8891f1cc411e82d10f050ec624c87770ead0a2614a828883070ec40c141c9847208640e4860882a308bc06981510edd0b8e2358103014e153c11682e309ed122e11680df03f9001e00e800700d90e1e0f283270a6e0e1a244c3170f4e114c211831d08da079428e448583b608c2160c2c10eb911fe26d82d10e8d0f8629d81e6877f038c07d80c6872b15343084303877e0f82125c43501fb03f41ca423b8d92092c36940f181e20c0c38a41bb843608ea080c1010d2d05460da845d02a1051e0a381bf03750c6e10c823d0e5e0bac18d446b88fe1bb21f5c4dd07d5115639e864a83e30a0c3ca842480c301840f843d78c2604ae32b86b102561b620b0c6c902c21b121c1c6c507061b22100c20107ad0efe204836f081905860ad867682b305640b0435988aa1aba0b0c3bf02c205ac1ac41618cc6058433444558d86057c339444588d6017a21cc4850e4509361268696885703d4393435d831e0d721dfc1590d5a1b040af8670867f0c44226842b082e1db43d64331847e07460e884de859f0cfc222408789d21d44167405d80ba021a0b2c11f0cad057607f869682ab0e9421c8498825f048c0aa4113825e044a0a4c4b309860522019c36d00660cc41e6415982b205940b4815b0d4d05660ae866702b219b20aec15d02ce19820f9c0ed0496029c07d41f183e607c21a9c4170c810a0e189828280330d4c00c426d861e09b20a7c43f029d0bbe0b282ee86a30574087431d886a115213ac393077d0186030827485330a64276429b8052097a083c351020d0a0e14d8282853f0af418e8261053d0a1e27a8737050d121616c853088ff0b8c2a742cd86260b3223dc0f9066d11e601f865688ef1b14364815d0db503ce117871501a603ca1dbc0cd0eba00fc12b84a5071609ba1dac7ad082e0ed429643b1876e0ec223ac317059111be26a84c888ab0ba4224444784ae16ba144c26104ae09c413784e5051110f610485b687db13741f640d581aa136a21dc7810eb910760d586728183114c060428784c20a741e582870e2506de20e81b6859b0a641d2844d03ce0f2c166853a8853105c31a429181ea0a42213c22f0c750a7e28184fb0c81) (ReplayFast.packedGroup 6 0x9c32b80070cee1b6c364816900020cac2ac809104fa1a1436a82bb056a027c3dd4027800e19dc36d86c902d2025c02d8558803b00e402e4007803a001c05a80ad016e1b5a003c01d0db60004037816f004e047c003402780de05e4358816f0d8a055c1958657016e1b5c05f81070966130c013810f0d09009e3df86d501720aea00ec02700c2009c00e86c90db60004195806f00da01640c08033006e0622013c6db0d92195c01480710d8a11dc013803100020cac036804f00ae1a14049802f06a2131c261849b099601ec03c8285052e038c36b82b907c604040cb40298cae00a4018c047001500a632b86db0d921ac4000832b00de060402c806d00521b5413386d700621b7411a83f9057500c632b8167024e041c25a84cd096612ec1f3803101da1af43428235026e052a089c285056901ae35886c9003a0cac057811500d6044a08ac32b015e05dc089c6c502261b741fa82ba8227027436c83e902520ad41c282850daa1bbc27c87b282231ac4364835707fe0f141e087a30daa0e6436e83550d8a0e0c0f5812c82130a6c17b40f7865602761ff82ba8093100c03440378232007405781730d8a00dc36c812306ca1af201bc38f015e012415d82b5013a00dc1f183f9050a1a1435e86dd06a211bc1b64033865600cc01ac2a10dad00ce00e80af02e61b1436486db05760ad414280350d0a00cc1a886d9080e13141e9848d022604ba019c3e3027e01241fc803700661b72024c01d015e0122076c0930329002e00586d6817f04ac20182ba8173100c13486d8816f02dc36a86570f420d6c13586d8816f099c32b40998d620d5400b8108812b01dc15d40898cee005c364800106561ac40508089096e125c29486850012044436b408980360bbc08c811b0db21af41ab82ae806b008401a87bb027e012203bc0b90d2d01a605d82ba80c70f8c32b8001065609ec36b840307fa1b6436e8063050a0ad40d181a504d21b5401680ec80c70e3436c83690cae09a436a802d0d6204ac0b58107077a12ca022c32b0576009613d86d6801709ac13386d9078a1b52004c27b04f21b6c1c286d4800316c4000800b0cae0184000800905620262005c00100120ac436b851f004a002c33b40258002002415880448013002400080250cee01860558696804b0024000804501720cdc3aa811c8013195c004867700020094023c0b30d2d009628f86d700171eac00f40098012002c031802509560c5c22b847108e6165c1af84cf02c1009632b800f00121b24000808d001607a40ab80250d8a014c033815309290096000804500c6002401280a9066e016c12d811c804b000415680090016190c32280bf01ea03e419980610da616cc2b985ab012a085c38b85a68013000400480b7017602b419b80f680130004005800909560c5c22b84710b2e11cc1af82730d8a0714358815f0cee02c405a83388013195c00080090cee02c405a8069066e1b5c12e801f84ce1b52004c00101c20112000c5b10ab6009400480010d9200940488685006a022436b869706660cd4023878d003e0472012c65700ee19dc2ad80010d92045404986970d0a0cd419980570f7e009408ec4470da9045628f86d70f56022436a82570ad901de00086c90cae025c2ad405b80c6001636d805b030d000603b8001000a01bc33b8115023a100436d804b02721ac40b58596823b147c36b87550daa099436c8145009501de002806f0cee045400080770db6100402240778cae00140378677022a0004005827b0dae0aac03b40ed8d6205ac1eb407780ee037c2ad80ed0d8a058c2cb40ed8dea190c322808f0d2e1a14199870b08be0c12002c5b1000a00040ce804a800b0004002840102fa026628f80f6800b000436d80050cee05e404c812b08060f140de4099833a1622002c6db00020674076827b02da1b5c201812b0b11000600085f90ac60a9c04c400180160004255806f062e115c23886770b2e11cc1af82730d8a057c0e286b0800300140bd80010096195c02086570d6204ac08e8357026a1af2020c03f0aad00160208001001603b433b80070cae1b6c0d68005048e1eda076c6db00c6061402dc02d04fa1b52020c16f0cee000400581ad0db6012c32b827b0dae0014199824c800b08040e683a50ad201042c9400182ae00040b8817d02f619dc35886c50232002c0f486430c8a0a740768657024a1b5412f825b000a0cdc12883150d0a07cc02d81fb08ae0e5a092c01500a6006c25984b70986125c0a6805107221a1413c86dd05161b5a076c6c500a604640a286d9069e052409240458a3e03b436b40018db6011414e800b03d2050400085b2808b00b409d4001823e195c36286db033204640ab86b1030a041c00084b30dba130c022804f00aa01b4342802905161b5413386d6823f1b6c362838f0232055c0a2813902661b640c286bd023e0dac17d86848283055c0b6816f0d6219dc08c833d096e125c00a829d0282195c02886850286073601f856482870a8c36b814305161b641f286dc80a301440478066837b1b5c13b86d483431a141a086bc80671af41c68032827704e409d823482cb11340f841538986127a097c12f0d7903de36b867701db09ec13c843e81bb0eac214409985761b5a005c00b01ba16c40d0869701ee026407686d302ca0a3407584790ab502660a986c90d0a)))) (q (q (ReplayFast.packedGroup 6 0x2a013c00b002a03d4148833703b603bc01385ed0bfe03242e4402781de011401485f0804701940c6841c802b156c00580150416079403785970096008c0328648804b019411740158b7200542d54023807a010200ac00b002a006c397802303b61572011c00b03b6066c031401b889a11442ec4015840601bc0ed8015003211240c6801b0bea0aa42e040198c3e1d342cc40158ad21d342ae401384c21062005c5b50032002c009820903fe081c00a802508f616bc01385db00461692012c5550ad615642af8395036500562c2860708221762009c0150016004c2d54015801600541028025010615e2012c0350a9615dc10d8236802b00542f1400b8892009400580270bb601ac2fb400b80320094230800b04060e8c01385a50bee03742e54025887a006403080250416165c18b803101ea03bc2518339052600cc2fb86010bde0c3c12b83a906c100ce07780330b9a177414c85de806700cc2d9403180621582012c06100ee178a00cc019086e0092029c2090c0500962d78019040e023403785970037019400d401f8786122c33f401b807e095c32487550cf500662d585b500361184105859700ca0634046806f0486136c0e181c103721a0432d8675003200fc15280868037006c2248077003e17dc2ed8021807e01a200dc01b0bc2006c2f2808d040601bc00d861d004211841d58065092219fc2a283c309e6140414185dd0556147c1a985ae8043016c00dc01b07c602341028203091601bc2cb83c309a5006e012801b0bfa17ac155851f040a080c1528090803700940308203004217bc30085a500360aac28f85f6804311342cb80210c450096102802503220f8c046820307c20f0c0294025840a080c01286050c0605942d140258406022c0f480250892017403685f700361692036c33f00d9017630380d50b910096101808d01ca00fc02e876f0b0e16141ed802480bb01bc142807501d61924224828900b90246046806f0cfa017403285a30b4a0cfc30f408b8c0217fc22681f105bd022619080cf085a022c1ef408586f60f32009c0130b7101ee2f1871d0bb101e60e1831c80c700fc0314029857a177c2f486010052189a012c3bf004901de30185d90a96181a036c5f301aa1702035c3670361008601084d880d306c41da854505a20f62007c44f06ee003a033c2e5018901461f1805080c708f423f873080c308142db404781c6011a02ec2c30b39016e1028632801f12940074059831e165a02bc78b0b81015617a8217039d014e0d586ce80a308e40048242805f136439580510bae157c153860d005e0ada028c4d90e561262027c72f0b4d011e2cb80470ae6063c1d3821b0196079c17684a88093063c0c88558808f151c27085730376165a022c0ef059a16b2017c3a50e560954277872b05e100460d5868c8007086c06586190e3e08f4217843105da0bcc17a80d901b6135c26c84db091e1c0407384ef0ea203a41e480d7005e004412c8002806f06ac0614033831e00cc14385ce806b161c38e85da8067063c29340318ad6152c2af402d83661e54141402984c20c7c21982d308d1009e19f85ae804b0cfc2be402386ce06ca010c72b0849007e2a585a88037188c26d87510a2e105c16040178aba06342cc4013889a004c0ea40158c0e18b42c24013843615ca007c31108c9002e2b58569067e15b2004c09b0b65001e16e82fd09010016187803f03f100060058005000e0024000832b080201a2004c00f0012004a007c007001e00840028363002a04f40864015800e00041958095000a001c00780150cee05d4362805302ae00b436a801700121b64000832b07c60fd436e81a9098e132424b84d500461bbc0468112802b05fc057806e8013003c0038005068e05fc33b801500121b5a00ac005001e001c1a3817f0cee027c36a801700020cac04e808d0035004e36b86d9000e00141c282650da9003e00586b10002001c002806b0cee005405086c906560e1436a8099011212dc25a83e307fe125c26686d90a5204a434280a50d2e064c11c8102800f000401a8007000a1004000832b01c20aea003c657000e003c36b802d003d003e32b86c9002619dc04b800f000e00b400d82348047055c0ba806700a61b1200dc677000a000419583ff010a0acc362816100a6019c24a84c303521b7428e828b023204c40d04013800e00140bf806f0062195a003c00700171b5c1508000800f00041958005000e002c05086770cae1b2435881270026009c082400b811a195c14d80a30d0a08d4017829b0daa1b24358812707fe0444159815702ee0a1400d86c50966015412940078cae1b2400386770142025c2ac8001061600141d0832b05421b5c19682bb0a1a0ffc1dc84ef0e561b642b4826905e1001e32b80050002002c07b81090db1001600386db0cee009400280290176008c35881390095008e00080050052001c33b86db0656012436c80bb00d20f8c1fe86dd00460464025402386d20e340b5834d067a09f425984b90daa124c28480230de60eb41be86df082a0d0a014c0070cee001436d800100c603840224005800e19dc36d8025000a00a403b8656805300140038033000e00a433b40338cee003c36d86c902d21ac4093833d004f12dc24b80510d0a02a434b4005800e19dc36d8025000e19dc0028026805300b41f786d4804f) (q (ReplayFast.packedGroup 6 0xe6c011400f8bc60a3c301400b800e002400182b104460ce416c82f909060914003800f003a00260058009040e001c00c40098012002c003800501c6000c00885df0bc600542f0848506e1005619b8020802300240038005000600441b880e309090046004800b000e001403d80c700450026005820309160f0c0ff800700120042007c0030df201e439c82f907f21e92005c003051a001c00280e300561932003c00501c6000c005831708a60824102820b0b2e006c2448121003e030400385df0bc216bc1d4830f05460ddc12b800d055a0cbc2ee400d86ee0a8c31e86e8800f000c00583170036122400280e30412081400f84530242082c2cb8323001a003c14980b3017a0ab400a83a9031e00b41e380070d9e017c0c781bf06b100562fe85d50be217a431382bd04c20222007c0e3088611d2006c003000a038c0058209040a006c00f820b0b2e114c18b814f081e003405980bd055a0d1400a400d8016082410585970006001407182050036007c0138453081e1dac18b848901820fcc3d1800f06c602ac05881d903a600340e5858c801f006c005847505ae003c03f82090416165c001800501c6081400f8453081e1e8c1b1802503b2069a013c18f0b6500960ec835d03e9003e005800308a6103c1058317000a038c1048205003e0d141f9400b800a038c001800b003603e400782e9086a01e401281db0462120c24382f908b60dbc35f82c8804b000c0078079001610d400d80f904060e7416d848b041e0f1c2d583750b6601641f5823e801f006c07c800f07aa0012011c04d0bf9003e224800b0406122c00d80f90406000c38b80050b6e003c2f085bd085216ba007c00f0b69008628c85ae8017000c00d80f90016007600280e307b60ac4001828d003a08342db81a30b5616d401183c7081610241ba83a100420c4c207863b0896083c1cf846680471c742e8841f0b9d008619080210b5e16f411584fc80430c4c011802100aa119a011c5450a82140428b835300ad007600280030e2e080c2db85b50b56003e17f800f0b3a105c042400f85fe0e7c007401b849e001407180fa801f10941d982f5082e073c2e040058006001400783170672006c15882ad041610e42cb83450a7e16ca00dc005001e1c8c16a82050006114c1058323062e10e40f782d906720824037801b006e165a00dc20b0b2e000c22983170a860ff400ac01b08d9003e002800f002a1ce4156800300f210d437c82f909020fe41c34015801e0ba400180050e7201e421a86f905f212041fc824b066e148400a85850b020e9410e86e6802b0ba4001873900f210d437c82f909020fe41258337044e11ac0788009002a00743cd8565005e189a00ec5df074a009200ac003044e009c2f1400f800a0cdc0018015001e15f42c285830a321602007c33708d603c42da85b70b5e0c9421685bb001e189a00ac005066e000c14680150afa16142c1857b043a0c3c20b8271052a0d4c140826d058a13ec27f8375078e13d41c584f1077609bc13f808f074215541588404802b000c19b822708d6083400e82b103460054223869a803b000c11380f1051a0cdc00e85e10bc616f42d780fd0bba0334216829e803b000c113846b041a03c414683370b6e00742b385c70be60edc2f5401f88a60c5c3c282d90a6218dc1e883cf036e0d2a002c00501ea15ca002c003003e0c5c229820b000a01e43d384230c2a11b2002c01f041203ec001802900061e5c105859700de081410480050046159c2ae8565085a0124167402380060824102820b0b2e0014011402f87021752016c3ed048500163cb8453051a067c090855b031a019420985c1000a16fa00fc01f005e093c2bc40258ac216bc290803f04ae1964004804b028a1b3200fc01f004a000c03c802703b600b4018855f0aba0ec42b2403184720dd421a803305f2120c10780090826189c153803080670dd417482c9052600c417482c9052603341ba80330baa1d5c26d8751039a035a019c191074a0fc42a940318b76189c0c88154805b000c005c00b00f1009e00180790ad2176400585ff0322076c1c085c8803f009400185b7004e00bc2bc85770aaa081c037857100ca007c146802d0af500be0018029844e16aa013c5b7004a08e410685730b6a007600e82f9062a000c38a8239033e08f426c84db0e56145c010842d0f5a16ba010c5bb0362170200ec021003a15940178050803b157c00e855d085a0c94033856c8043009c2d984490041009e017855280430074010842d019a0c9421d85d0804316ec01085c0803b000c14680d30e2a109c07983730072007425f84590f6a042c0ce8182804b000c22e820300de009c03c83890f4a09d42c28571004a1552013c203004e000c38b80290ae215d42c183ab085211242be40298406045c00140278406000c08b85848037071c0ac400b86fe070c0dc873a8007002c0f18002802b148412d840c8007002c0018727002a118c05e80b3085612bc0ed820b0466066c2cb83170646191c33c86cb02d2056c37084450d8d000e2dc80030b5500661e1848b0d39000e01380030016076c00d872f0aea1c742dd4003840600642458029004e000c18981e70a761cdc2348575008e189a001c5ff0006161200cc00b05d2009c3c28307040600a40e4874b0b6e113400c872f075612842ba402983b6) (ReplayFast.packedGroup 4 0x64325850b0e6e1e3c0ed85bc8033005400c8207000e188200cc01503c6081c18681d704c6168a00ac00902ae07a410681d70c96142c39b878f0b4d004e00285b70b660024226830d074a06ba005c2410b6900262dc8007800a001c0048239001608341ce820f08aa16da005c2030b5216dc00381db00120c642d340078b6a000c2d885b70c9614542708009000e002c0f4801103b20c3417385888023067c11e400b8882002c007c597040616a2005c5b7001616d2006c1d10485002e0048157000e000c106845d001608b406f815101a2001418682e30f22143c28a85170ea213842d382430de21e2c0c5803b06ea051c2c4400b800e002400180ff018e15ca004c5ab000f001c1038596800f16dc00281ff0b52192c286872b036500162d8800380060c8c00280e3000e0cdc00483170e4e114c1048723040a082c21c833905aa165c00f83c703de0a4c01b82ad00160ea4007800d0b5d003e2ee828f0bd5003612b830f0025002e02185fc8013001c004800b0006003403c8739055a1be417c83870f4900360058007066e16bc00685b50a3216ca006c007066e003c2d7830f0016081c24583c30012000c02985ff06120a8c1bb800d065e17b2006c2a307ee0ab417c800d0dca0c9c37f400f800a001c004800b001e010c2f085fd074a))) (q (ReplayFast.packedGroup 3 0x7041654007800a08242d540058b6e001400480070016003400c800f000608e407f830d0ae6086c198833b03ce059c0b483af03da19740388686801b00640ff85aa800f001c2dc80130032080c00a8239089a000c08187330e5e005c00640138032080c00a8013000e1134186864b0a1a1cac0f383a1009e037c399876f045206d4040807d0152029c15f81fd08be0c0c00d4019801616a200ac01903fe080c30e844d061a005200dc7330ede02a405384088033002c3148207089a002c186859b002b0eac0d7400b8012006c186800b0032192c28587370f1e189400c801b002a0764186863105ce01ca00dc30d0e86) (q (ReplayFast.packedGroup 2 0x1e5c38e85728013001c00780090e7a001c3c882eb03aa16e2004c5b5000e001410281db0012176c18d85ba8013001400381db03ca082c004800b0316169418d85988017165418d858a8013002c004800c801f0014003820502b9003626b84df0e6e1d1437585f70f1e1702005c23f042a16942a885948013) (ReplayFast.packedGroup 1 0x80030b62001410285a9000a082410280070012004426f87450a7900260028009000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12763 : (runProg 5 (evenMask 217) (s12763,get4 s12763 0) p12763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u38 := (R (R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87) u102 102)
  have good : Claims4 f s12763 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1549,Z2882,(R (R Z5189 u14 14) u78 78)⟩,⟨Z335,(R u38 Z1965 38),(R Z3258 u128 128),(R (R Z7036 u64 64) u128 128)⟩,⟨(R Z827 u78 78),(R u109 Z2326 109),Z3713,(R Z827 u78 78)⟩,⟨Z1143,Z2665,(R (R Z5069 u14 14) u78 78),Z1143⟩⟩,⟨⟨(R u65 Z64 65),Z1588,Z2984,(R (R Z5430 u23 23) u87 87)⟩,⟨Z382,(R u38 (R u36 Z2060 36) 38),Z3432,Z7406⟩,⟨Z995,(R u45 (R u43 Z2395 43) 45),Z3825,Z995⟩,⟨Z1242,Z2734,(R (R Z5098 u14 14) u78 78),Z1242⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1650 u16 16) u28 28) u64 64),Z3052,Z5716⟩,⟨Z404,(R u109 (R u107 Z2140 107) 109),Z3506,Z7574⟩,⟨(R u92 Z1032 92),(R u49 Z2495 49),Z3876,(R u92 Z1032 92)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z2783 u102 102),(R (R Z5132 u14 14) u78 78),(R u92 (R u90 Z1345 90) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 (R u36 Z1789 36) 43),Z3158,Z6933⟩,⟨(R u109 Z664 109),(R u107 Z2239 107),Z3619,(R (R Z7814 u64 64) u128 128)⟩,⟨Z1102,(R u113 Z2554 113),(R (R Z4758 u14 14) u78 78),Z1102⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z2839 u87 87),(R (R Z5154 u14 14) u78 78),(R u92 (R u90 Z1450 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z1558 90),(R Z2890 u128 128),(R (R Z5223 u23 23) u87 87)⟩,⟨(R Z350 u87 87),Z2018,Z3263,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R (R Z908 u17 17) u26 26),(R u45 Z2330 45),Z3756,(R (R Z908 u17 17) u26 26)⟩,⟨Z1201,(R Z2679 u100 100),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),Z1201⟩⟩,⟨⟨(R u65 Z68 65),Z1610,Z2999,(R (R Z5532 u23 23) u87 87)⟩,⟨Z388,(R u36 Z2066 36),Z3460,(R Z7425 u30 30)⟩,⟨Z1002,(R u109 (R u107 Z2421 107) 109),Z3848,Z1002⟩,⟨(R Z1250 u87 87),(R u38 Z2750 38),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),(R Z1250 u87 87)⟩⟩,⟨⟨(R Z190 u100 100),(R u92 Z1657 92),(R Z3099 u128 128),(R (R Z6730 u64 64) u128 128)⟩,⟨(R (R Z507 u76 76) u78 78),Z2203,Z3525,(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1063 u17 17) u23 23),(R u113 Z2511 113),Z3880,(R (R Z1063 u17 17) u23 23)⟩,⟨(R u90 Z1358 90),Z2789,(R (R Z5136 u14 14) u78 78),(R u90 Z1358 90)⟩⟩,⟨⟨Z285,(R u36 Z1853 36),(R (R Z3184 u30 30) u64 64),Z6959⟩,⟨(R Z749 u16 16),(R u107 Z2274 107),Z3654,Z7833⟩,⟨Z1111,(R u49 Z2576 49),(R (R Z4766 u14 14) u78 78),Z1111⟩,⟨Z1466,Z2847,(R (R Z5174 u14 14) u78 78),Z1466⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1573,Z2942,Z5267⟩,⟨Z356,Z2047,Z3326,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨(R (R Z984 u81 81) u87 87),(R u45 Z2335 45),Z3762,(R (R Z984 u81 81) u87 87)⟩,⟨Z1221,(R u49 Z2694 49),(R (R Z5084 u14 14) u78 78),Z1221⟩⟩,⟨⟨(R u1 Z91 1),(R Z1619 u87 87),(R u43 Z3016 43),(R (R Z5548 u23 23) u87 87)⟩,⟨Z393,Z2095,Z3467,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨Z1019,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3861,Z1019⟩,⟨(R (R Z1275 u17 17) u26 26),Z2764,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R (R Z1275 u17 17) u26 26)⟩⟩,⟨⟨(R u1 Z195 1),(R u92 Z1668 92),(R u45 Z3121 45),Z6794⟩,⟨(R u107 Z556 107),(R u43 Z2224 43),Z3560,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1091 u81 81) u87 87),(R u49 Z2529 49),Z3884,(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1385 u28 28),Z2818,(R (R Z5142 u14 14) u78 78),(R Z1385 u28 28)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R u45 (R u38 Z1892 38) 45),(R Z3207 u128 128),Z6978⟩,⟨Z773,(R u45 Z2309 45),Z3675,Z773⟩,⟨Z1125,(R u113 Z2605 113),(R (R Z5058 u14 14) u78 78),Z1125⟩,⟨Z1506,(R Z2866 u64 64),(R (R Z5179 u14 14) u78 78),Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1579,(R Z2971 u26 26),Z5352⟩,⟨Z369,(R u38 Z2052 38),Z3382,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨Z989,(R u109 Z2361 109),Z3773,Z989⟩,⟨Z1238,(R u113 Z2714 113),(R (R Z5090 u14 14) u78 78),Z1238⟩⟩,⟨⟨(R u65 Z126 65),Z1625,(R u107 Z3037 107),Z5659⟩,⟨Z397,(R Z2099 u102 102),Z3496,(R Z7534 u30 30)⟩,⟨Z1027,Z2483,Z3868,Z1027⟩,⟨(R u92 (R u90 Z1334 90) 92),Z2775,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R u92 (R u90 Z1334 90) 92)⟩⟩,⟨⟨(R u65 Z226 65),(R u38 (R u36 Z1743 36) 38),(R u109 Z3143 109),Z6865⟩,⟨(R u45 Z631 45),(R u107 Z2229 107),Z3615,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩,⟨Z1096,(R u113 Z2550 113),(R (R Z4753 u14 14) u78 78),Z1096⟩,⟨(R u92 (R u90 Z1441 90) 92),Z2830,(R (R Z5146 u14 14) u78 78),(R u92 (R u90 Z1441 90) 92)⟩⟩,⟨⟨(R Z321 u23 23),(R u38 Z1956 38),(R Z3234 u64 64),(R (R Z7015 u64 64) u128 128)⟩,⟨Z823,(R u109 Z2316 109),Z3684,Z823⟩,⟨Z1133,Z2646,(R (R Z5063 u14 14) u78 78),Z1133⟩,⟨Z1515,Z2872,(R (R Z5183 u14 14) u78 78),Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u90 Z1550 90),Z2885,(R (R Z5190 u14 14) u78 78)⟩,⟨Z341,(R u38 Z1967 38),(R Z3260 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R (R Z829 u76 76) u78 78),(R u109 Z2327 109),Z3716,(R (R Z829 u76 76) u78 78)⟩,⟨Z1144,(R Z2675 u100 100),(R (R Z5070 u14 14) u78 78),Z1144⟩⟩,⟨⟨(R u65 Z65 65),Z1591,(R u90 Z2985 90),(R (R Z5521 u23 23) u87 87)⟩,⟨Z383,(R u38 (R u36 Z2061 36) 38),Z3434,Z7411⟩,⟨Z996,(R u109 (R u107 Z2409 107) 109),Z3826,Z996⟩,⟨Z1243,(R u38 Z2746 38),(R (R Z5099 u14 14) u78 78),Z1243⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R u1 Z414 1),Z2175,Z3517,(R (R Z7577 u64 64) u128 128)⟩,⟨(R u92 Z1033 92),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3877,(R u92 Z1033 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z2784 u102 102),(R (R Z5133 u14 14) u78 78),(R u92 (R u90 Z1346 90) 92)⟩⟩,⟨⟨Z247,(R u36 Z1841 36),(R (R Z3180 u30 30) u64 64),Z6934⟩,⟨Z724,(R u107 Z2240 107),Z3620,Z7818⟩,⟨Z1105,(R u113 Z2555 113),(R (R Z4763 u14 14) u78 78),Z1105⟩,⟨(R u92 (R u90 Z1452 90) 92),Z2840,(R (R Z5155 u14 14) u78 78),(R u92 (R u90 Z1452 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1563 90),(R Z2891 u128 128),(R (R Z5224 u23 23) u87 87)⟩,⟨(R Z351 u87 87),Z2032,Z3317,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R u90 Z920 90),(R u45 (R u38 Z2331 38) 45),Z3758,(R u90 Z920 90)⟩,⟨Z1212,(R Z2680 u100 100),(R (R Z5076 u14 14) u78 78),Z1212⟩⟩,⟨⟨(R u65 Z70 65),Z1611,(R u43 Z3005 43),(R (R Z5538 u23 23) u87 87)⟩,⟨Z390,Z2083,Z3462,Z7429⟩,⟨Z1005,Z2435,Z3858,Z1005⟩,⟨(R Z1251 u87 87),(R u38 Z2754 38),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),(R Z1251 u87 87)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1659,Z3105,Z6779⟩,⟨(R u43 (R u12 Z519 12) 43),Z2204,Z3545,(R (R Z7666 u64 64) u128 128)⟩,⟨(R (R Z1065 u17 17) u23 23),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3881,(R (R Z1065 u17 17) u23 23)⟩,⟨Z1360,Z2795,(R (R Z5137 u14 14) u78 78),Z1360⟩⟩,⟨⟨(R Z294 u78 78),(R u36 Z1856 36),Z3193,(R Z6962 u30 30)⟩,⟨Z752,(R u45 Z2300 45),Z3656,Z752⟩,⟨Z1114,(R u49 Z2579 49),(R (R Z4767 u14 14) u78 78),Z1114⟩,⟨Z1477,(R Z2862 u64 64),(R (R Z5175 u14 14) u78 78),Z1477⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1575,Z2946,(R (R Z5313 u23 23) u87 87)⟩,⟨Z359,Z2049,Z3328,(R (R Z7364 u16 16) u30 30)⟩,⟨(R (R Z985 u81 81) u87 87),(R u45 (R u38 Z2337 38) 45),Z3763,(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1223 u23 23),(R u113 Z2708 113),(R (R Z5086 u14 14) u78 78),(R Z1223 u23 23)⟩⟩,⟨⟨(R u1 Z100 1),Z1621,(R u43 Z3018 43),(R (R Z5549 u23 23) u87 87)⟩,⟨Z394,(R (R Z2096 u100 100) u102 102),Z3488,(R Z7492 u30 30)⟩,⟨Z1021,Z2476,Z3863,Z1021⟩,⟨(R (R Z1279 u17 17) u26 26),Z2769,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R (R Z1279 u17 17) u26 26)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1675 u128 128),(R u109 Z3134 109),Z6801⟩,⟨(R u107 Z557 107),(R (R u43 Z2225 43) u44 44),Z3575,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨(R Z1093 u81 81),(R u49 Z2530 49),Z3885,(R Z1093 u81 81)⟩,⟨(R u92 Z1391 92),Z2819,(R (R Z5143 u14 14) u78 78),(R u92 Z1391 92)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R u109 Z1931 109),(R Z3208 u128 128),(R (R Z6981 u64 64) u128 128)⟩,⟨Z776,(R u45 Z2310 45),Z3677,Z776⟩,⟨Z1127,(R u113 Z2614 113),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),Z1127⟩,⟨Z1507,Z2867,(R (R Z5180 u14 14) u78 78),Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1582,Z2973,(R (R Z5419 u23 23) u87 87)⟩,⟨Z372,(R u38 Z2053 38),Z3388,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨Z990,(R u45 (R u43 Z2383 43) 45),Z3800,Z990⟩,⟨Z1239,(R u113 Z2720 113),(R (R Z5091 u14 14) u78 78),Z1239⟩⟩,⟨⟨Z141,(R (R (R Z1647 u28 28) u30 30) u64 64),(R u107 Z3041 107),Z5660⟩,⟨Z398,(R (R Z2101 u100 100) u102 102),Z3498,(R Z7535 u30 30)⟩,⟨Z1028,(R Z2484 u128 128),Z3873,Z1028⟩,⟨(R u92 (R u90 Z1335 90) 92),Z2778,(R (R Z5127 u14 14) u78 78),(R u92 (R u90 Z1335 90) 92)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1778 u97 97) u100 100) u102 102),(R u109 Z3145 109),(R (R Z6916 u64 64) u128 128)⟩,⟨(R u45 Z633 45),(R u107 Z2230 107),Z3616,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩,⟨Z1098,(R u113 Z2551 113),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),Z1098⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z2836 u87 87),(R (R Z5147 u14 14) u78 78),(R u92 (R u90 Z1443 90) 92)⟩⟩,⟨⟨(R Z323 u23 23),(R u38 Z1959 38),(R Z3235 u64 64),(R (R Z7021 u64 64) u128 128)⟩,⟨(R (R Z824 u76 76) u78 78),(R u109 Z2317 109),Z3707,(R (R Z824 u76 76) u78 78)⟩,⟨Z1134,(R u36 Z2648 36),(R (R Z5066 u14 14) u78 78),Z1134⟩,⟨Z1516,Z2873,(R (R Z5186 u14 14) u78 78),Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u90 Z1552 90),(R Z2887 u128 128),(R (R Z5191 u14 14) u78 78)⟩,⟨(R Z347 u87 87),Z1996,(R Z3261 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R (R Z904 u17 17) u26 26),(R u109 Z2328 109),Z3719,(R (R Z904 u17 17) u26 26)⟩,⟨Z1146,Z2676,(R (R Z5071 u14 14) u78 78),Z1146⟩⟩,⟨⟨(R u65 Z66 65),Z1605,(R u90 Z2990 90),(R (R Z5522 u23 23) u87 87)⟩,⟨Z386,(R u38 (R u36 Z2062 36) 38),Z3436,(R Z7414 u30 30)⟩,⟨Z999,(R u109 (R u107 Z2419 107) 109),Z3829,Z999⟩,⟨Z1246,(R u38 Z2748 38),(R (R Z5101 u14 14) u78 78),Z1246⟩⟩,⟨⟨(R Z188 u76 76),(R u92 Z1652 92),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z459,(R Z2176 u44 44),Z3521,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨Z1034,(R u113 Z2506 113),Z3878,Z1034⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z2786 u102 102),(R (R Z5134 u14 14) u78 78),(R u92 (R u90 Z1348 90) 92)⟩⟩,⟨⟨(R u38 Z263 38),(R u36 Z1849 36),(R (R Z3181 u30 30) u64 64),(R Z6937 u30 30)⟩,⟨(R Z746 u16 16),(R u107 Z2269 107),Z3652,Z7819⟩,⟨Z1107,(R u113 Z2556 113),(R (R Z4764 u14 14) u78 78),Z1107⟩,⟨(R u92 (R u90 Z1454 90) 92),Z2841,(R (R Z5156 u14 14) u78 78),(R u92 (R u90 Z1454 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1569 u78 78),(R Z2892 u128 128),Z5247⟩,⟨Z353,Z2043,Z3322,(R Z7339 u16 16)⟩,⟨(R Z932 u81 81),(R u45 Z2332 45),Z3759,(R Z932 u81 81)⟩,⟨Z1215,(R u49 Z2682 49),(R (R Z5077 u14 14) u78 78),Z1215⟩⟩,⟨⟨(R u65 Z71 65),Z1614,(R u43 Z3009 43),(R (R Z5539 u23 23) u87 87)⟩,⟨Z391,Z2084,Z3463,Z7430⟩,⟨Z1008,(R (R Z2457 u16 16) u44 44),Z3859,Z1008⟩,⟨(R Z1252 u87 87),Z2756,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),(R Z1252 u87 87)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u92 Z1662 92),(R u45 Z3108 45),Z6781⟩,⟨(R u43 (R u12 Z522 12) 43),(R u43 Z2222 43),Z3546,Z7669⟩,⟨(R Z1067 u17 17),(R u49 Z2523 49),Z3882,(R Z1067 u17 17)⟩,⟨Z1371,(R Z2810 u23 23),(R (R Z5138 u14 14) u78 78),Z1371⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R u36 Z1858 36) u44 44),(R Z3205 u128 128),Z6967⟩,⟨Z758,(R u45 Z2301 45),Z3671,Z758⟩,⟨Z1122,(R u49 Z2588 49),(R (R Z4820 u23 23) u87 87),Z1122⟩,⟨Z1494,(R Z2864 u64 64),(R (R Z5176 u14 14) u78 78),Z1494⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1576,Z2947,(R (R Z5330 u23 23) u87 87)⟩,⟨Z363,(R u38 (R u36 Z2050 36) 38),Z3372,(R (R Z7365 u16 16) u30 30)⟩,⟨(R Z986 u81 81),(R u109 Z2356 109),Z3764,(R Z986 u81 81)⟩,⟨(R Z1224 u23 23),(R u113 Z2712 113),(R (R Z5087 u14 14) u78 78),(R Z1224 u23 23)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1622 u87 87),(R u107 Z3031 107),Z5653⟩,⟨Z395,(R (R Z2097 u100 100) u102 102),Z3489,Z7507⟩,⟨Z1022,Z2479,Z3864,Z1022⟩,⟨(R u90 Z1281 90),Z2771,(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R u90 Z1281 90)⟩⟩,⟨⟨(R u1 Z206 1),Z1731,(R u109 Z3137 109),Z6824⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u107 Z2226 107),Z3613,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1094 u81 81) u87 87),(R u49 Z2532 49),(R (R Z4751 u14 14) u78 78),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1412,Z2821,(R (R Z5144 u14 14) u78 78),Z1412⟩⟩,⟨⟨Z300,(R (R Z1939 u97 97) u102 102),(R Z3210 u128 128),(R (R Z6991 u64 64) u128 128)⟩,⟨Z812,(R u45 Z2311 45),Z3680,Z812⟩,⟨Z1128,Z2628,(R (R Z5061 u14 14) u78 78),Z1128⟩,⟨Z1513,Z2869,(R (R Z5181 u14 14) u78 78),Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1584,(R u90 Z2979 90),(R (R Z5421 u23 23) u87 87)⟩,⟨Z380,(R u36 Z2055 36),Z3412,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨Z992,(R u45 (R u43 Z2393 43) 45),Z3817,Z992⟩,⟨Z1240,(R u113 Z2725 113),(R (R Z5096 u14 14) u78 78),Z1240⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R u107 Z3042 107),Z5662⟩,⟨Z399,(R u45 (R u43 Z2103 43) 45),Z3500,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1029 92),(R Z2485 u128 128),Z3874,(R u92 Z1029 92)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z2781 u102 102),(R (R Z5128 u14 14) u78 78),(R u92 (R u90 Z1337 90) 92)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1779 u97 97) u100 100) u102 102),(R u109 Z3147 109),(R Z6924 u16 16)⟩,⟨(R u45 Z634 45),(R u107 Z2233 107),Z3617,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩,⟨Z1099,(R u113 Z2552 113),(R (R Z4756 u14 14) u78 78),Z1099⟩,⟨(R u92 Z1446 92),(R Z2837 u87 87),(R (R Z5150 u14 14) u78 78),(R u92 Z1446 92)⟩⟩,⟨⟨Z328,(R u38 Z1962 38),(R Z3236 u64 64),(R (R Z7026 u64 64) u128 128)⟩,⟨(R (R Z825 u76 76) u78 78),(R u109 Z2323 109),Z3708,(R (R Z825 u76 76) u78 78)⟩,⟨Z1137,Z2650,(R (R Z5067 u14 14) u78 78),Z1137⟩,⟨Z1518,Z2876,(R (R Z5187 u14 14) u78 78),Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z1556 90),(R Z2888 u128 128),(R (R Z5192 u14 14) u78 78)⟩,⟨(R Z349 u87 87),Z2017,(R Z3262 u128 128),(R Z7299 u16 16)⟩,⟨(R Z906 u17 17),Z2329,Z3722,(R Z906 u17 17)⟩,⟨Z1147,(R Z2677 u100 100),(R (R Z5072 u14 14) u78 78),Z1147⟩⟩,⟨⟨(R u65 Z67 65),Z1608,(R u90 Z2991 90),(R (R Z5528 u23 23) u87 87)⟩,⟨Z387,(R u38 Z2065 38),Z3437,Z7419⟩,⟨Z1001,(R u109 (R u107 Z2420 107) 109),Z3830,Z1001⟩,⟨(R Z1249 u87 87),Z2749,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R Z1249 u87 87)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u92 Z1656 92),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z6626 u64 64) u128 128)⟩,⟨(R (R Z484 u14 14) u26 26),Z2202,Z3524,(R (R Z7611 u64 64) u128 128)⟩,⟨Z1038,(R u113 Z2507 113),Z3879,Z1038⟩,⟨(R u90 Z1351 90),Z2787,(R (R Z5135 u14 14) u78 78),(R u90 Z1351 90)⟩⟩,⟨⟨(R Z268 u14 14),(R u36 Z1850 36),(R (R Z3182 u30 30) u64 64),Z6942⟩,⟨(R Z747 u16 16),(R u107 Z2271 107),Z3653,(R (R Z7829 u64 64) u128 128)⟩,⟨Z1108,(R u113 Z2558 113),(R (R Z4765 u14 14) u78 78),Z1108⟩,⟨(R u92 (R Z1464 u76 76) 92),Z2844,(R (R Z5173 u14 14) u78 78),(R u92 (R Z1464 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1572,(R u49 Z2902 49),Z5257⟩,⟨Z354,Z2044,Z3325,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R (R Z959 u17 17) u23 23),(R u45 (R u38 Z2334 38) 45),Z3760,(R (R Z959 u17 17) u23 23)⟩,⟨Z1216,(R u49 Z2688 49),(R (R Z5083 u14 14) u78 78),Z1216⟩⟩,⟨⟨(R u1 Z89 1),Z1617,(R u43 Z3011 43),(R (R Z5541 u23 23) u87 87)⟩,⟨Z392,Z2085,Z3465,(R (R Z7433 u64 64) u128 128)⟩,⟨Z1018,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3860,Z1018⟩,⟨Z1254,Z2762,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),Z1254⟩⟩,⟨⟨Z194,(R u92 Z1663 92),(R u45 Z3115 45),Z6788⟩,⟨(R u43 Z531 43),(R u43 Z2223 43),Z3555,(R (R Z7684 u64 64) u128 128)⟩,⟨(R (R Z1090 u81 81) u87 87),(R u49 Z2526 49),Z3883,(R (R Z1090 u81 81) u87 87)⟩,⟨(R Z1383 u28 28),Z2815,(R (R Z5141 u14 14) u78 78),(R Z1383 u28 28)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R u36 Z1859 36) u44 44),(R Z3206 u128 128),(R Z6973 u30 30)⟩,⟨Z772,(R u45 Z2308 45),Z3672,Z772⟩,⟨Z1124,(R u113 Z2602 113),Z4885,Z1124⟩,⟨Z1500,(R Z2865 u64 64),(R (R Z5177 u14 14) u78 78),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1578,Z2958,(R (R Z5336 u23 23) u87 87)⟩,⟨Z365,(R u38 Z2051 38),Z3378,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2358 109),Z3765,(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1225 u23 23),(R u113 Z2713 113),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),(R Z1225 u23 23)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1624 u87 87),(R u107 Z3035 107),Z5658⟩,⟨Z396,(R (R Z2098 u100 100) u102 102),Z3495,(R Z7531 u30 30)⟩,⟨(R u92 Z1024 92),(R Z2482 u128 128),Z3866,(R u92 Z1024 92)⟩,⟨(R u90 Z1284 90),Z2773,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),(R u90 Z1284 90)⟩⟩,⟨⟨(R u65 Z221 65),(R u38 (R u36 Z1742 36) 38),(R u109 Z3141 109),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u107 Z2228 107),Z3614,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩,⟨Z1095,(R u113 Z2549 113),(R (R Z4752 u14 14) u78 78),Z1095⟩,⟨(R u92 (R u90 Z1440 90) 92),Z2827,(R (R Z5145 u14 14) u78 78),(R u92 (R u90 Z1440 90) 92)⟩⟩,⟨⟨Z309,(R u38 Z1955 38),(R Z3232 u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨Z813,(R u109 Z2315 109),Z3683,Z813⟩,⟨Z1131,(R u36 Z2645 36),(R (R Z5062 u14 14) u78 78),Z1131⟩,⟨Z1514,Z2870,(R (R Z5182 u14 14) u78 78),Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1585,Z2983,(R (R Z5429 u23 23) u87 87)⟩,⟨Z381,(R u36 Z2056 36),Z3418,Z7399⟩,⟨Z993,(R u45 (R u43 Z2394 43) 45),Z3818,Z993⟩,⟨Z1241,(R u113 Z2726 113),(R (R Z5097 u14 14) u78 78),Z1241⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1649 u16 16) u30 30) u64 64),(R u107 Z3044 107),Z5671⟩,⟨Z400,(R u109 (R u107 Z2129 107) 109),Z3501,(R Z7569 u30 30)⟩,⟨Z1031,(R Z2486 u128 128),Z3875,Z1031⟩,⟨(R u92 (R u90 Z1344 90) 92),Z2782,(R (R Z5131 u14 14) u78 78),(R u92 (R u90 Z1344 90) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1780 u97 97) u100 100) u102 102),(R u109 Z3151 109),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R u109 Z660 109),(R u107 Z2238 107),Z3618,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨Z1101,(R u113 Z2553 113),(R (R Z4757 u14 14) u78 78),Z1101⟩,⟨(R u92 Z1448 92),(R Z2838 u87 87),(R (R Z5153 u14 14) u78 78),(R u92 Z1448 92)⟩⟩,⟨⟨Z330,(R u38 Z1964 38),Z3255,(R (R Z7033 u64 64) u128 128)⟩,⟨(R (R Z826 u76 76) u78 78),(R u109 Z2325 109),Z3712,(R (R Z826 u76 76) u78 78)⟩,⟨Z1140,Z2659,(R (R Z5068 u14 14) u78 78),Z1140⟩,⟨(R u90 Z1546 90),Z2878,(R (R Z5188 u14 14) u78 78),(R u90 Z1546 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12763 ok12763)
