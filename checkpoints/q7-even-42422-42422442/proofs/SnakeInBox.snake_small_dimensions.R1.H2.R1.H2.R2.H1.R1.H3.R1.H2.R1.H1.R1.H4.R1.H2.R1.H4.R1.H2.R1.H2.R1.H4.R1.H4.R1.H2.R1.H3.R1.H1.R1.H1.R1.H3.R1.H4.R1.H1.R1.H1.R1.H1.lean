import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s26307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 139654083887216) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 855775192826642470) (lf 53331750412361) (lf 53331750412361)) (lf 9372026984762366017742)) (node (node (lf 7379454313395251101828) (lf 7822131139562495524888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846771849111306380) (lf 12617244732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777753) (lf 127555966140476) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 114909770817677) (lf 8264916051025648255006) (lf 114909770817677) (lf 114909770817677)) (node (lf 136352328261800) (lf 6936741460621285212172) (lf 136352328261800) (lf 136352328261800)) (lf 1843297) (lf 3227907)) (node (node (lf 1302683) (lf 109962706092076) (lf 1302683) (lf 1302683)) (node (lf 106115490054304) (lf 11007164452) (lf 106115490054304) (lf 106115490054304)) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 10000343173) (lf 8855148803294062952464) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 136353267253326) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353737) (lf 1044928579018031146) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 1155085) (lf 9297933715856727310360) (lf 1155085) (lf 1155085)) (node (lf 7449436199) (lf 1044923083607834632) (lf 7449436199) (lf 7449436199)) (lf 15101272217) (lf 1121531562716496056)) (node (node (lf 1677893651) (lf 9298059819944828796958) (lf 1677893651) (lf 1677893651)) (node (lf 1126004373065187482) (lf 103363488743436) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1990885) (lf 3358995)) (node (node (lf 88521357582479) (lf 138550008840236) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 130852622024752) (lf 13490512007) (lf 13490512007)) (lf 9150666052578913616040) (lf 3490135))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 9371954912317672259668) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 1062950674377408560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 123155503644696) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 6936804508817045258248) (lf 35737416572945) (lf 35737416572945)) (lf 1810643) (lf 68727732084845)) (node (node (lf 10671546515) (lf 9372062969021915398174) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 6936804512115580141582) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 3195173)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595147973) (lf 747687701318516772) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930605) (lf 3211625))) (node (node (node (lf 79791760605869319544422404) (lf 8855446040869469945872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 14161182740) (lf 33538393350157) (lf 33538393350157)) (node (lf 581655) (lf 15838576688) (lf 581655) (lf 581655)) (lf 1135043461982863572)) (node (node (lf 44533509398543) (lf 9372026936926361485336) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512784544570589206) (lf 1062937482385784844) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 794717) (lf 1139548160517701820)) (node (node (lf 101715094446217) (lf 131952670539816) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222010417) (lf 846758097833033748) (lf 35738222010417) (lf 35738222010417)) (lf 15638257831) (lf 3522871)) (node (node (lf 1368103) (lf 2064508) (lf 1368103) (lf 1368103)) (node (lf 128656686538890) (lf 11006246948) (lf 128656686538890) (lf 128656686538890)) (lf 69826572574823) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 6198790635077291409424) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 7010591501604692099110) (lf 53331750412305) (lf 53331750412305)) (lf 1144046262788341966)) (node (node (lf 1006739467) (lf 9297870665461944008728) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 16376291444) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510288969) (lf 134153170223166) (lf 6510288969) (lf 6510288969)) (lf 13872496543862660726840)) (node (node (lf 936836693155233932) (lf 105563719991326) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1116998273120665752) (lf 828739301008605196) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1585320401457348688) (lf 3350935)) (node (node (lf 4093812749) (lf 123156845821996) (lf 4093812749) (lf 4093812749)) (node (lf 117111478853765) (lf 855775199403425830) (lf 117111478853765) (lf 117111478853765)) (lf 132506789388457) (lf 3457353))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1008921229322158224) (lf 8707691958588081111082) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 132507124990184)) (node (node (lf 95117487743109) (lf 1245208) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567661961230) (lf 6789140484234552836104) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 9150593986187708924056) (lf 8523833459)) (node (node (lf 83572884127876) (lf 136350046027806) (lf 83572884127876) (lf 83572884127876)) (node (lf 1548349) (lf 130851279847436) (lf 1548349) (lf 1548349)) (lf 133056612319460) (lf 3473689)) (node (node (lf 8191210140627843104918) (lf 9371900847131911159852) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1062952876890751036) (lf 1646665) (lf 1646665)) (lf 7449960523) (lf 3318163))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350187) (lf 9298276029010826690656) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704470204565) (lf 1062952873400696880) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867093)) (node (node (lf 113810124972175) (lf 7822347312344609701912) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 107761266884616) (lf 1466419) (lf 1466419)) (lf 2056415) (lf 14020088513050675347516)) (node (node (lf 31337759285257) (lf 109962437656616) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 104463134605326) (lf 69823350956063) (lf 69823350956063)) (lf 15906676901) (lf 3162411)) (node (node (lf 1008911880453079192) (lf 113263120072776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107668906181) (lf 91270471270436) (lf 128107668906181) (lf 128107668906181)) (lf 139104127639725) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 9150666003643397701648) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 1004406082002976804) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827033) (lf 7231970454783723536440) (lf 1827033) (lf 1827033)) (lf 2023543)) (node (node (lf 44533509398537) (lf 92369580261406) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120705081) (lf 738667307924226060) (lf 8120705081) (lf 8120705081)) (lf 15101305045) (lf 14093884496544902529118)) (node (node (lf 119309428007049) (lf 8855364989270316662824) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702576) (lf 101165002326036) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577781927) (lf 3350935)) (node (node (lf 11275657350) (lf 138552290541646) (lf 11275657350) (lf 11275657350)) (node (lf 100949364644899552838074382) (lf 8560136017098110894116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826438324303) (lf 3506553)))) (node (node (node (node (lf 80273610948740) (lf 8264825971336519286800) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 113263120072776) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843385361) (lf 103365233573926) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946225)) (node (node (lf 10403029131) (lf 8264898033328603856920) (lf 10403029131) (lf 10403029131)) (node (lf 4228259879) (lf 630578717843881992) (lf 4228259879) (lf 4228259879)) (node (lf 5973286937) (lf 130857722298476) (lf 5973286937) (lf 5973286937)) (lf 136905775456441)) (node (node (lf 3422740499) (lf 116558836432926) (lf 3422740499) (lf 3422740499)) (node (lf 12684976283) (lf 1044912086343614476) (lf 12684976283) (lf 12684976283)) (lf 1013431976714764496) (lf 3293449)) (node (node (lf 1279072875734843404) (lf 105564659515436) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 125357748953220) (lf 855777398426681386) (lf 125357748953220) (lf 125357748953220)) (lf 136905372803241) (lf 3539279))) (node (node (node (lf 13221798021) (lf 9297915697060171284496) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 139653010145376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 696403) (lf 103365502009386) (lf 696403) (lf 696403)) (lf 132506990739664)) (node (node (lf 94567664820362) (lf 131951596797976) (lf 94567664820362) (lf 94567664820362)) (node (lf 4362477609) (lf 6789149491433807593480) (lf 4362477609) (lf 4362477609)) (lf 680011) (lf 16980599019)) (node (node (lf 1237015) (lf 8855446048566051340318) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465900) (lf 855771899660582926) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 7047258149) (lf 3440925)) (node (node (lf 88521357598865) (lf 9372026947921477763116) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535120453641) (lf 12751994942) (lf 44535120453641) (lf 44535120453641)) (lf 15906726059) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 109960827043856) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 9372081032898448162936) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1062953972912341040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104933028083)) (node (node (lf 927828394321764486) (lf 9150539907251877609496) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228325427) (lf 720654015100207116) (lf 4228325427) (lf 4228325427)) (lf 1728667) (lf 139105067245805)) (node (node (lf 10330573028832560988168) (lf 123156577386536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 1044923084413141012) (lf 8523341855) (lf 8523341855)) (lf 7449944167) (lf 3244337)) (node (node (lf 10773348923201055662084) (lf 136352864600136) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7969930299079227113608) (lf 8560054952304818077732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 92918464454789) (lf 9372062961325334003728) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125925) (lf 122608163455024) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023635) (lf 104465953177656) (lf 2023635) (lf 2023635)) (lf 16712130803)) (node (node (lf 79724190736521) (lf 8264898036627138740254) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 8707601870102859120652) (lf 66524816023593) (lf 66524816023593)) (lf 794719) (lf 115457101795695841518534718)) (node (node (lf 7969822186296669536392) (lf 9150593959243499175976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691421857) (lf 114359142055956) (lf 106115691421857) (lf 106115691421857)) (lf 66528037642313) (lf 3473729)) (node (node (lf 15436406918) (lf 136353669906516) (lf 15436406918) (lf 15436406918)) (node (lf 131405532717199) (lf 8560226089090658467876) (lf 131405532717199) (lf 131405532717199)) (lf 8523735119) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 6198817656675055681552) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 139651399532616) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858284177) (lf 127554489745446) (lf 114912858284177) (lf 114912858284177)) (lf 62129454063665)) (node (node (lf 11476787339) (lf 94568200896536) (lf 11476787339) (lf 11476787339)) (node (lf 7449600049) (lf 81372987424776) (lf 7449600049) (lf 7449600049)) (lf 16711885013) (lf 1121531563521933528)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 9395634188) (lf 12819194011) (lf 12819194011)) (lf 1013431976446263456) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 107762877497392) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063144) (lf 3490133))) (node (node (node (lf 2617319431) (lf 9150359758868735950864) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 139654889193596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1728659) (lf 846777889042399280) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 2080514063) (lf 105563317338136) (lf 2080514063) (lf 2080514063)) (node (lf 7583834161) (lf 846751500763267080) (lf 7583834161) (lf 7583834161)) (lf 614427) (lf 2089211)) (node (node (lf 188423) (lf 9150666011339979096094) (lf 188423) (lf 188423)) (node (lf 139101174472877) (lf 6936741461720796839950) (lf 139101174472877) (lf 139101174472877)) (lf 7852564517) (lf 3440927)) (node (node (lf 123705863954577) (lf 1572928) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874249) (lf 15570567272) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155) (lf 3162467))) (node (node (node (lf 40134926016521) (lf 131951059927056) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 1044957718224109576) (lf 59926403964941) (lf 59926403964941)) (node (lf 729111) (lf 1044949469739221040) (lf 729111) (lf 729111)) (lf 139104933028053)) (node (node (lf 26939175854093) (lf 9298167903037351002136) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579666500304918) (lf 747685508469276684) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 9224371956932425629850) (lf 139104664395965)) (node (node (lf 101715631349911) (lf 139649252048936) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 747678905225494548) (lf 17114325151) (lf 17114325151)) (lf 6912794663) (lf 3326259)) (node (node (lf 125355869667493) (lf 1736788) (lf 125355869667493) (lf 125355869667493)) (node (lf 8560262142083443753096) (lf 846766893926055972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413930598572) (lf 3178869))) (node (node (node (lf 110512261177481) (lf 86871619387416) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 1826864) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023623) (lf 104466221613116) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 114908697059465) (lf 9371702681051725103134) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184553) (lf 8560036924712169029644) (lf 136902151184553) (lf 136902151184553)) (lf 1843423) (lf 1148555359906676926)) (node (node (lf 221203) (lf 9298239969427482083368) (lf 221203) (lf 221203)) (node (lf 106115624304824) (lf 90170691289124) (lf 106115624304824) (lf 106115624304824)) (lf 108807751488355205487820840) (lf 3178821)) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 134151425392676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063) (lf 3359103))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506559) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833174537) (lf 138555109113976) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 936839987327270950) (lf 62127843434569) (lf 62127843434569)) (lf 1144046262788374758)) (node (node (lf 7379454317793297612932) (lf 8264852997332330070040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763674276) (lf 14161576004) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510288981) (lf 129754989428796) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164280)) (node (node (lf 114909770817673) (lf 9150359766565317345310) (lf 114909770817673) (lf 114909770817673)) (node (lf 136352328261784) (lf 8707628891700623392780) (lf 136352328261784) (lf 136352328261784)) (lf 12986944728738600517712) (lf 3252619)) (node (node (lf 1269907) (lf 1409068) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 91270202916902) (lf 1613893) (lf 1613893)) (lf 128108608430249) (lf 3293511))) (node (node (node (lf 11074084997) (lf 9150296708473952649232) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 138552290541646) (lf 128105521160359) (lf 128105521160359)) (node (lf 123709085524113) (lf 1062942977795948586) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107217)) (node (node (lf 3020038157) (lf 9371720692151699734552) (lf 3020038157) (lf 3020038157)) (node (lf 4228177935) (lf 10738532360) (lf 4228177935) (lf 4228177935)) (lf 16711885001) (lf 1121530463204868280)) (node (node (lf 5704458261) (lf 116558836432926) (lf 5704458261) (lf 5704458261)) (node (lf 1126004373065121946) (lf 104463000387596) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1925351) (lf 3375385)) (node (node (lf 105014166282391) (lf 139649520484396) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503843527) (lf 1310768) (lf 15503843527) (lf 15503843527)) (lf 7449976939) (lf 3539287))) (node (node (node (lf 10134610055) (lf 1179664) (lf 10134610055) (lf 10134610055)) (node (lf 128654404575370) (lf 9150666047623862812768) (lf 128654404575370) (lf 128654404575370)) (node (lf 102762974726248130400632852) (lf 12348489776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9224480056519836713138)) (node (node (lf 113809185431691) (lf 131951596797976) (lf 113809185431691) (lf 113809185431691)) (node (lf 62126769446953) (lf 8560117987306438590472) (lf 62126769446953) (lf 62126769446953)) (lf 1810635) (lf 68727732084797)) (node (node (lf 10671546503) (lf 9372080983420424912926) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 7674674275065304383502) (lf 8523358271) (lf 8523358271)) (lf 15638241445) (lf 3227941)) (node (node (lf 123708011454609) (lf 138551351017536) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035271) (lf 6789149506826970382372) (lf 128107132035271) (lf 128107132035271)) (lf 13429734148749317144620) (lf 3228009))) (node (node (node (lf 79791760605869320014209030) (lf 9150593946049359642640) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59927477755949) (lf 1310803) (lf 59927477755949) (lf 59927477755949)) (node (lf 974871) (lf 15972810800) (lf 974871) (lf 974871)) (lf 1117027414004498644)) (node (node (lf 26939175837705) (lf 9298275989428408090648) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 1098966279404814348) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 9335178535360133824700)) (node (node (lf 101715631349897) (lf 136350717116456) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806208975238779568176) (lf 855765297221992468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577847527) (lf 3195197)) (node (node (lf 335911) (lf 2080894) (lf 335911) (lf 335911)) (node (lf 100948774286038799349235726) (lf 8560118002699601379364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 6346364587667236257808) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 7674674288259443916838) (lf 62127843434513) (lf 62127843434513)) (lf 1144045712696983758)) (node (node (lf 2885787659) (lf 9371657641756916432920) (lf 2885787659) (lf 2885787659)) (node (lf 3288686631) (lf 16376389748) (lf 3288686631) (lf 3288686631)) (node (lf 8120967257) (lf 127557308317776) (lf 8120967257) (lf 8120967257)) (lf 13872496542763149099064)) (node (node (lf 936836693155233928) (lf 109961766567966) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819341491) (lf 846753699786522636) (lf 12819341491) (lf 12819341491)) (lf 1585320401457315920) (lf 3178761)) (node (node (lf 1279055281267048460) (lf 131952938975276) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 125908377182341) (lf 1071947981517602854) (lf 125908377182341) (lf 125908377182341)) (lf 136904835899561) (lf 3359055))) (node (node (node (lf 13221601413) (lf 8264898028930557345808) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 131956428636256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080978823360086160) (lf 8560136020396645777450) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1085498367919587536)) (node (node (lf 774698310208405636) (lf 113259898847256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328850567661928462) (lf 8560027915313891016712) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 761931) (lf 8523833451)) (node (node (lf 116558434312338) (lf 138549069316126) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362575917) (lf 747685508603494414) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 9150593961442522431532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453701) (lf 1098981673909780540) (lf 44535120453701) (lf 44535120453701)) (lf 16040960235) (lf 3375457))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 9372063005305799114848) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 12616958000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329300565)) (node (node (lf 711647915559436422) (lf 8855364980474223640600) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 168232929878034) (lf 114358336749576) (lf 168232929878034) (lf 168232929878034)) (lf 1826971) (lf 14020088513050675216444)) (node (node (lf 10330428896601853558792) (lf 1376296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516127) (lf 738678309751390228) (lf 516127) (lf 516127)) (lf 16443547845) (lf 3359023)) (node (node (lf 1008911880453079184) (lf 116561655005256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 765702099828031524) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091621) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 9298239956233342550032) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 1044957720103157796) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777863) (lf 7674692312553558081592) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 10035389090457605750796) (lf 7379454321087469649950) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825541145) (lf 6789140486433576091660) (lf 3825541145) (lf 3825541145)) (lf 16980386013) (lf 14093884496544902398014)) (node (node (lf 6789122479188201341064) (lf 8265096200508301541416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669808) (lf 103364025614356) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959) (lf 3375425)) (node (node (lf 15436415143) (lf 139651802185806) (lf 15436415143) (lf 15436415143)) (node (lf 131405666967755) (lf 8707709969688055742500) (lf 131405666967755) (lf 131405666967755)) (lf 8523735147) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 8855121781696298680336) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 8781505954281794551846) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913457)) (node (node (lf 11476770955) (lf 8855193843688383250456) (lf 11476770955) (lf 11476770955)) (node (lf 3288653839) (lf 8559919828922833928200) (lf 3288653839) (lf 3288653839)) (node (lf 8120901657) (lf 134156257230956) (lf 8120901657) (lf 8120901657)) (lf 136905641238713)) (node (node (lf 82814444134824463330082835) (lf 123155906297886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16845873323) (lf 1062926485121531916) (lf 16845873323) (lf 16845873323)) (lf 8302034753247350751392) (lf 3326217)) (node (node (lf 1279072875734794252) (lf 9150485875051465343020) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1026937276696404100) (lf 11409817642) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132506789159081) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 9371702673355143708688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 136355548954736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 942163) (lf 107763548586026) (lf 942163) (lf 942163)) (lf 8255348851)) (node (node (lf 94567463469188) (lf 136349643374616) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288670225) (lf 8560036922513145774088) (lf 3288670225) (lf 3288670225)) (lf 1007699) (lf 2072827)) (node (node (lf 2080579607) (lf 9150593953745941037086) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 936836692953399310) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 3522845)) (node (node (lf 106113677910169) (lf 9298276000423524368428) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 1044942876427747396) (lf 57729259986953) (lf 57729259986953)) (lf 16846282987) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 113259361976336) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964965) (lf 1004392885984198664) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 1071961172301299760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320661)) (node (node (lf 927828394254614662) (lf 9371900836136794882072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825623079) (lf 666609713886167052) (lf 3825623079) (lf 3825623079)) (lf 2056395) (lf 139105067180221)) (node (node (lf 10330573028832560971784) (lf 131952670539816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 1098966279941685268) (lf 12953575583) (lf 12953575583)) (lf 7047274567) (lf 3309873)) (node (node (lf 95119098552453) (lf 138551887888456) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560226109437932765320) (lf 8707628904894762926116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135039063399416036) (lf 3457393))) (node (node (node (lf 110511187370117) (lf 9372080975723843518480) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059277) (lf 116011227922480) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728663) (lf 107764488110136) (lf 1728663) (lf 1728663)) (lf 17114800375)) (node (node (lf 88520417992845) (lf 8855193846986918133790) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023577) (lf 90169349013516) (lf 66524816023577) (lf 66524816023577)) (lf 778319) (lf 140204310388927)) (node (node (lf 7969822190145161576584) (lf 9298167911833444024360) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691389089) (lf 127553281785876) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642281) (lf 3506497)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 8707908128071660404772) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735787) (lf 3391869)))) (node (node (node (node (lf 4630618117) (lf 86871082516496) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 9371873840927309676616) (lf 57728185999369) (lf 57728185999369)) (node (lf 132506252353743) (lf 134151559610406) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488510795824)) (node (node (lf 13624270987) (lf 7822194189957278826520) (lf 13624270987) (lf 13624270987)) (node (lf 7449485327) (lf 738678308946083848) (lf 7449485327) (lf 7449485327)) (lf 14564368537) (lf 1121531563521933496)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 16845889707) (lf 101164465455116) (lf 16845889707) (lf 16845889707)) (lf 1594336947366314084) (lf 3375377)) (node (node (lf 10551960982613777399822) (lf 123156845821996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736546106405347334) (lf 114359947362352) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8855486620552901755048) (lf 3539285))) (node (node (node (lf 4764803079) (lf 9297933711458680799248) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 9298167932724164952142) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 855785088431358000) (lf 1744981) (lf 1744981)) (lf 16846332147)) (node (node (lf 43432789811215) (lf 109961363914776) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 855758700152225800) (lf 7583703057) (lf 7583703057)) (lf 1007643) (lf 2056435)) (node (node (lf 10268893331) (lf 9298239963929923944478) (lf 10268893331) (lf 10268893331)) (node (lf 138551351550124) (lf 828740400520232974) (lf 138551351550124) (lf 138551351550124)) (lf 6778560549) (lf 3473695)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 15839002732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 138548129792016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538393350181) (lf 1004392886252634124) (lf 33538393350181) (lf 33538393350181)) (node (lf 974931) (lf 13959299120) (lf 974931) (lf 974931)) (lf 136905641205973)) (node (node (lf 44531361898509) (lf 9371954879332323426328) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544570687526) (lf 765699906978791436) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 1810525) (lf 1139548161054703836)) (node (node (lf 101715094462601) (lf 8855301938875533361192) (lf 101715094462601) (lf 101715094462601)) (node (lf 139650863194270) (lf 91269397528596) (lf 139650863194270) (lf 139650863194270)) (lf 16040927463) (lf 3359031)) (node (node (lf 1026915284316102788) (lf 1835104) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302214667) (lf 936838887815643172) (lf 5302214667) (lf 5302214667)) (lf 1135039063399366828) (lf 3195253))) (node (node (node (lf 110512261243017) (lf 7084261376612771282968) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 14161477688) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630359) (lf 107764756545596) (lf 1630359) (lf 1630359)) (lf 1144050661371822310)) (node (node (lf 114909770817679) (lf 94568603549726) (lf 114909770817679) (lf 114909770817679)) (node (lf 136902151184537) (lf 91268860657676) (lf 136902151184537) (lf 136902151184537)) (lf 1827023) (lf 1148553160883421374)) (node (node (lf 221195) (lf 9372026945722454507560) (lf 221195) (lf 221195)) (node (lf 869299194305118368) (lf 846766900637040676) (lf 869299194305118368) (lf 869299194305118368)) (lf 108807456308923179341512744) (lf 3227973)) (node (node (lf 57727112241189) (lf 139653010145376) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 6936741474914936373286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735759) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 139654620758136) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523123217) (lf 1044926379994775590) (lf 44535523123217) (lf 44535523123217)) (lf 1080995317913796814)) (node (node (lf 7379454317793767399558) (lf 8855148807692109463576) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062944631225090188) (lf 15839518828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901717) (lf 130854501072956) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466033208)) (node (node (lf 720655664502898824) (lf 9297933719155262193694) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858360472) (lf 8781415867995595816972) (lf 136351858360472) (lf 136351858360472)) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 1269899) (lf 113261241024556) (lf 1269899) (lf 1269899)) (node (lf 1459221259681832964) (lf 828753601639153702) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 136905372803301) (lf 3342663))) (node (node (node (lf 13221568645) (lf 9297870661063897497616) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 139651802185806) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178546321) (lf 11408900138) (lf 132505178546321) (lf 132505178546321)) (lf 132507192074449)) (node (node (lf 9887652990688889487364) (lf 105563317338136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600039) (lf 6125057697579801018376) (lf 7449600039) (lf 7449600039)) (lf 14564270233) (lf 2056315)) (node (node (lf 117108257235091) (lf 123155906297886) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126003272882405530) (lf 107761535320076) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1990887) (lf 3408153)) (node (node (lf 105014166282383) (lf 8265096202707324796972) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 12349341752) (lf 13893165191) (lf 13893165191)) (lf 7315742763) (lf 3359067))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9298240000213807661152) (lf 1417261) (lf 1417261)) (node (lf 134704738771093) (lf 855787287454646320) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446929) (lf 101164197019656) (lf 62126769446929) (lf 62126769446929)) (lf 2056413) (lf 68727329366077)) (node (node (lf 711652314142883974) (lf 94569274638376) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592287) (lf 101164599672846) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 3309861)) (node (node (lf 864779649745617040) (lf 139650862661696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455614601) (lf 7674593222366639472676) (lf 114912455614601) (lf 114912455614601)) (lf 139104396091627) (lf 3309929))) (node (node (node (lf 79791760605869320014209028) (lf 9298167898639304491024) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416781) (lf 1004393987374891044) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038938879508502) (lf 16375513136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135041812513980628)) (node (node (lf 44531361882121) (lf 9372062965723380514840) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 10738565132) (lf 4362543145) (lf 4362543145)) (lf 761941) (lf 1139544861982818492)) (node (node (lf 119307817394313) (lf 138549740404776) (lf 119307817394313) (lf 119307817394313)) (node (lf 11806208975238779568176) (lf 936830091722620948) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911047) (lf 3244349)) (node (node (lf 319495) (lf 123159127523406) (lf 319495) (lf 319495)) (node (lf 100949364644900102929465358) (lf 8707691955289546227748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523751535) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 138551351017536) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192777) (lf 8560118003799113007142) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 5033271307) (lf 92369177608216) (lf 5033271307) (lf 5033271307)) (node (lf 3288686607) (lf 720652915320127496) (lf 3288686607) (lf 3288686607)) (node (lf 6510288921) (lf 130857453863016) (lf 6510288921) (lf 6510288921)) (lf 136905775554793)) (node (node (lf 936836693155217544) (lf 1294366) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819341483) (lf 855760899175481356) (lf 12819341483) (lf 12819341483)) (lf 123709890896033) (lf 3211529)) (node (node (lf 1279072873453092876) (lf 136350985551916) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125358554284229) (lf 11141382182) (lf 125358554284229) (lf 125358554284229)) (lf 128108474212521) (lf 3440975))) (node (node (node (lf 11074183301) (lf 8855193839290336739344) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 136354475212896) (lf 128105521160329) (lf 128105521160329)) (node (lf 1080987069898670224) (lf 8707709972986590625834) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507124990160)) (node (node (lf 79174300680324) (lf 116558433779736) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362477613) (lf 90169080578056) (lf 4362477613) (lf 4362477613)) (lf 1007709) (lf 17114833147)) (node (node (lf 116558232961156) (lf 139648580960286) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389140541) (lf 87970460073998) (lf 8389140541) (lf 8389140541)) (lf 7852597349) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 9298167914032467279916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 12617777212) (lf 57729259987013) (lf 57729259987013)) (lf 16846266603) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 139647641436176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 9372081019704308629600) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117540287063797563540) (lf 882809985133166640) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936103172250681444)) (node (node (lf 927820697673220230) (lf 9371873814539030609944) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308920467) (lf 127552476479496) (lf 16308920467) (lf 16308920467)) (lf 1728715) (lf 14020088513050138345532)) (node (node (lf 10330573011789929414664) (lf 113260972589096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1040447) (lf 747685509006147604) (lf 1040447) (lf 1040447)) (lf 16443547813) (lf 3457327)) (node (node (lf 1008911880453030032) (lf 123158724870216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107132035209) (lf 6789167521225479897124) (lf 128107132035209) (lf 128107132035209)) (lf 132507057823917) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 9372026932528314974224) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723149) (lf 122606686961702) (lf 59927477723149) (lf 59927477723149)) (node (lf 2023641) (lf 8707709980683172020280) (lf 2023641) (lf 2023641)) (lf 991351)) (node (node (lf 10035389090457605750792) (lf 92369580261406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8120639529) (lf 6936714439023520940044) (lf 8120639529) (lf 8120639529)) (lf 16980353237) (lf 14093884496544365527102)) (node (node (lf 7969714099905612644488) (lf 8855392010868080934952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187618913452080) (lf 104463537258516) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 126455112851590) (lf 123159530176596) (lf 126455112851590) (lf 126455112851590)) (node (lf 131405666967751) (lf 103365099356196) (lf 131405666967751) (lf 131405666967751)) (lf 69826438291535) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 9297843639466133225488) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 131954818023496) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709085573321) (lf 104464745218086) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695729)) (node (node (lf 13624254603) (lf 9297915701458217795608) (lf 13624254603) (lf 13624254603)) (node (lf 7449485351) (lf 720654014831771656) (lf 7449485351) (lf 7449485351)) (node (lf 15101272277) (lf 134156391448686) (lf 15101272277) (lf 15101272277)) (lf 136905641107641)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 1071933684510490636) (lf 12819259563) (lf 12819259563)) (lf 1013431976714764448) (lf 3195149)) (node (node (lf 1302559) (lf 9298059827641410191404) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 103364830920752) (lf 125358554259588) (lf 125358554259588)) (lf 136904835670185) (lf 3391829))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1745107) (lf 129753781469226) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 94567664820356) (lf 138548666662936) (lf 94567664820356) (lf 94567664820356)) (node (lf 7583703081) (lf 91268592222216) (lf 7583703081) (lf 7583703081)) (lf 679963) (lf 17114816755)) (node (node (lf 204823) (lf 9298167906335885885470) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 1071944681774759950) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 3359007)) (node (node (lf 123705863954585) (lf 9372062976718496792620) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 13154648132) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 1004393985495842824) (lf 33538124898317) (lf 33538124898317)) (node (lf 729159) (lf 12751192112) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 1187857) (lf 8855446045267516456984) (lf 1187857) (lf 1187857)) (node (lf 4228325415) (lf 81373255860236) (lf 4228325415) (lf 4228325415)) (lf 1663131) (lf 139104664527069)) (node (node (lf 101715094462613) (lf 136350717116456) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 10738630676) (lf 17114341567) (lf 17114341567)) (lf 7047274535) (lf 3326257)) (node (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 93469494558756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080994218402152620) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 6198817661073102192664) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884139) (lf 127558314950704) (lf 130304812884139) (lf 130304812884139)) (node (lf 1827015) (lf 114361557975096) (lf 1827015) (lf 1827015)) (lf 16712130791)) (node (node (lf 114908697059469) (lf 9150341752166807830558) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279021593) (lf 6272640659568023879692) (lf 66524279021593) (lf 66524279021593)) (lf 1040479) (lf 1148555360443678942)) (node (node (lf 7969822190145161560200) (lf 9371954888128416448552) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557171361) (lf 130851816718356) (lf 106115557171361) (lf 106115557171361)) (lf 62129453998121) (lf 3522881)) (node (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 127554355527716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831) (lf 3416479)))) (node (node (node (node (lf 4630814725) (lf 86871082516496) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 123159127523406) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085573265) (lf 828755793683021866) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488242360368)) (node (node (lf 11476885643) (lf 8264916047727113371672) (lf 11476885643) (lf 11476885643)) (node (lf 4228210727) (lf 87970057420808) (lf 4228210727) (lf 4228210727)) (lf 15101272265) (lf 1121531563521802424)) (node (node (lf 7748434236364146507923) (lf 8855337962174994251806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295240175770) (lf 8560136003903971360780) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892581) (lf 3457297)) (node (node (lf 10551960982613777367054) (lf 131952938975276) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 127554087092272) (lf 13893181639) (lf 13893181639)) (lf 9150634525732254580904) (lf 3359063))) (node (node (node (lf 9597689991) (lf 9371720687753653223440) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966025822218) (lf 9298239990318203011150) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 64327135043605) (lf 882806686598234160) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 5301739535) (lf 7822320290746845429784) (lf 5301739535) (lf 5301739535)) (node (lf 35737416605713) (lf 1044909887320358920) (lf 35737416605713) (lf 35737416605713)) (lf 104576584825608356753915930) (lf 2056427)) (node (node (lf 10671562903) (lf 9372026940224896368670) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 855761998687109134) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3490079)) (node (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877768) (lf 15973220462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9224444023324234301610) (lf 3260771))) (node (node (node (lf 79791760533807327459983364) (lf 139647641436176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 122604942131212) (lf 26941055082509) (lf 26941055082509)) (node (lf 778263) (lf 1062977062656868400) (lf 778263) (lf 778263)) (lf 139104664461525)) (node (node (lf 26939175854089) (lf 9150666008041444212760) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544570687510) (lf 87970325856268) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 6510321749) (lf 1139548161054703804)) (node (node (lf 88520954912905) (lf 9298059825442386935848) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 765693303735009300) (lf 1581121) (lf 1581121)) (lf 16577798375) (lf 3424567)) (node (node (lf 125355601207428) (lf 1966192) (lf 125355601207428) (lf 125355601207428)) (node (lf 15772278987) (lf 1044925280483147812) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 3228021))) (node (node (node (lf 6198790635083801870468) (lf 7379409281792660979736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 14966784056) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023575) (lf 114361826410556) (lf 2023575) (lf 2023575)) (lf 2039929)) (node (node (lf 88520417976457) (lf 7379472335485979164702) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614182553) (lf 765688905688498188) (lf 136901614182553) (lf 136901614182553)) (lf 2089183) (lf 9408965512754617893054)) (node (node (lf 10671579283) (lf 9298275998224501112872) (lf 10671579283) (lf 10671579283)) (node (lf 106115624304800) (lf 1044925284241702948) (lf 106115624304800) (lf 106115624304800)) (lf 136905372803303) (lf 3293509)) (node (node (lf 31339370061863) (lf 136355548954736) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 828753594659766310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203773485263) (lf 3408255))))) (node (node (node (node (node (lf 1138821) (lf 5829855753602429288464) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 139654889193596) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 11140464678) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374734)) (node (node (lf 7379454317793767399556) (lf 9150296712871999160344) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877763674252) (lf 15973736558) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5973385241) (lf 130854635290686) (lf 5973385241) (lf 5973385241)) (lf 113643491687329514818043960)) (node (node (lf 936828446616682632) (lf 9371720695450234617886) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1116998273120665752) (lf 93467883945996) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1585320401457348696) (lf 3326211)) (node (node (lf 4093861901) (lf 116559775957036) (lf 4093861901) (lf 4093861901)) (node (lf 125908377215173) (lf 846768000148668454) (lf 125908377215173) (lf 125908377215173)) (lf 132506789388489) (lf 3424585))) (node (node (node (lf 10000375941) (lf 9371657637358869921808) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 123159530176596) (lf 101716168319113) (lf 101716168319113)) (node (lf 132506252353681) (lf 7674674290458467172394) (lf 132506252353681) (lf 132506252353681)) (lf 132507057856721)) (node (node (lf 95117487743115) (lf 109961363914776) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449403407) (lf 738665108900970504) (lf 7449403407) (lf 7449403407)) (lf 16711884953) (lf 8523849851)) (node (node (lf 117108257235077) (lf 131951999451166) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372394033306) (lf 129751768203276) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990891) (lf 3424537)) (node (node (lf 8191075032088930599054) (lf 9298113870836938735660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035941177416278150) (lf 1044938478381236284) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8255299691) (lf 3391835))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 9372026976508780085344) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206549) (lf 1044938474622779440) (lf 134705007206549) (lf 134705007206549)) (lf 68727329415253)) (node (node (lf 113809185431687) (lf 139648178307096) (lf 113809185431687) (lf 113809185431687)) (node (lf 91882494649641645356941328) (lf 103363220307976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1810587) (lf 14020088513050675347548)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 103363622961166) (lf 8523358271) (lf 8523358271)) (lf 15906676933) (lf 3326245)) (node (node (lf 1008894837821472912) (lf 1638472) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035269) (lf 8560036937906308562980) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873069) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 9371954874934276915216) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124849165) (lf 122606552743972) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777875) (lf 103366038880306) (lf 1777875) (lf 1777875)) (lf 1135043461982748884)) (node (node (lf 44533509398541) (lf 9372080980121890029592) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543129) (lf 6272631652368769122316) (lf 4362543129) (lf 4362543129)) (lf 1024093) (lf 2089087)) (node (node (lf 119309428072601) (lf 139649252048936) (lf 119309428072601) (lf 119309428072601)) (node (lf 1441187619047702584) (lf 9932505108) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 3309885)) (node (node (lf 843815) (lf 131955220676686) (lf 843815) (lf 843815)) (node (lf 100949364644900102929432590) (lf 101166076067876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584211023) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750363153) (lf 101166210285606) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946281)) (node (node (lf 9597722763) (lf 92369177608216) (lf 9597722763) (lf 9597722763)) (node (lf 7449485355) (lf 6124949611188743929864) (lf 7449485355) (lf 7449485355)) (node (lf 8120901705) (lf 134155988795496) (lf 8120901705) (lf 8120901705)) (lf 136905775554745)) (node (node (lf 3422724115) (lf 113260301500446) (lf 3422724115) (lf 3422724115)) (node (lf 12819341467) (lf 882782497342357516) (lf 12819341467) (lf 12819341467)) (lf 123709622460577) (lf 3227913)) (node (node (lf 1279072875734843412) (lf 139649520484396) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 116561655931012) (lf 93469226172458) (lf 116561655931012) (lf 116561655931012)) (lf 136905372803273) (lf 3457359))) (node (node (node (lf 13221666949) (lf 9150341744470226436112) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 138553498501216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1080987069898621072) (lf 8781496949281563050026) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507124957392)) (node (node (lf 774698310208405636) (lf 123155503644696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703085) (lf 747672308155727880) (lf 7583703085) (lf 7583703085)) (lf 761883) (lf 16980599027)) (node (node (lf 116558434312324) (lf 9298086841542593069086) (lf 116558434312324) (lf 116558434312324)) (node (lf 8389107757) (lf 846764700405825550) (lf 8389107757) (lf 8389107757)) (lf 7047258181) (lf 3391773)) (node (node (lf 8191210140077751713934) (lf 9371954890327439704108) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1071961175657136190) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091) (lf 3440993))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 9372081028500401651824) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406036) (lf 1044939574134423600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724936101522781798484)) (node (node (lf 927828394321764490) (lf 8265096191712208519192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16241811602) (lf 134149546344456) (lf 16241811602) (lf 16241811602)) (lf 2056403) (lf 14020088509751603462204)) (node (node (lf 10330573028832560988180) (lf 116559507521576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341855) (lf 87970862727188) (lf 8523341855) (lf 8523341855)) (lf 15369543845) (lf 3211569)) (node (node (lf 1315106069726691365) (lf 131954818023496) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 8560262142083443769540) (lf 6936741473815424745508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 84122371432581) (lf 9298275985030361579536) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 1044957720237375526) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777815) (lf 103366441533496) (lf 1777815) (lf 1777815)) (lf 1040503)) (node (node (lf 10035389090457605734408) (lf 7600815249972386922526) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8120639513) (lf 8560027917512914272268) (lf 8120639513) (lf 8120639513)) (lf 138553499295956) (lf 14093884494345342271550)) (node (node (lf 7969822190145161576596) (lf 8855446054063609479208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691421881) (lf 107762072190996) (lf 106115691421881) (lf 106115691421881)) (lf 1908841) (lf 3440961)) (node (node (lf 126455112851590) (lf 131955623329876) (lf 126455112851590) (lf 126455112851590)) (node (lf 131405666967695) (lf 107763145932836) (lf 131405666967695) (lf 131405666967695)) (lf 8523735143) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 9371630615761105649680) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 138551887888456) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178595529) (lf 8560226090190170095654) (lf 132505178595529) (lf 132505178595529)) (lf 62129722499121)) (node (node (lf 10403045515) (lf 94568200896536) (lf 10403045515) (lf 10403045515)) (node (lf 4228259855) (lf 720657313366704136) (lf 4228259855) (lf 4228259855)) (lf 14564368585) (lf 136904835801273)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (node (lf 12819259547) (lf 1098955282677366796) (lf 12819259547) (lf 12819259547)) (lf 1013431976714698912) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 9371846803936382615596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 104464342564912) (lf 1630279) (lf 1630279)) (lf 9150666052579048063176) (lf 3424597))) (node (node (node (lf 1006706695) (lf 7379472327789397770256) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 139654083887216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1990867) (lf 134151828045866) (lf 1990867) (lf 1990867)) (lf 111830139851395719213236274)) (node (node (lf 1171471) (lf 139648178307096) (lf 1171471) (lf 1171471)) (node (lf 4362477585) (lf 828737101985349640) (lf 4362477585) (lf 4362477585)) (lf 1007691) (lf 17114816747)) (node (node (lf 253975) (lf 9371954882630858309662) (lf 253975) (lf 253975)) (node (lf 16980091053) (lf 10738581518) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3408159)) (node (node (lf 106113677910161) (lf 109964048269376) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259970569) (lf 1099005863165591656) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723179) (lf 122604673695752) (lf 59927477723179) (lf 59927477723179)) (node (lf 974937) (lf 13153894448) (lf 974937) (lf 974937)) (lf 139104933028069)) (node (node (lf 9346855575561) (lf 9150593950447406153752) (lf 9346855575561) (lf 9346855575561)) (node (lf 7986470969) (lf 738678309214519308) (lf 7986470969) (lf 7986470969)) (lf 2056347) (lf 139104664527037)) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117023) (lf 90169885884436) (lf 140200686117023) (lf 140200686117023)) (lf 7449927751) (lf 3277107)) (node (node (lf 94569275629700) (lf 1687630) (lf 94569275629700) (lf 94569275629700)) (node (lf 8560262142083443769480) (lf 828752495148138532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135039063399415980) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 6346391613663047041048) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 1728560) (lf 130303739125901) (lf 130303739125901)) (node (lf 2023647) (lf 127555697705016) (lf 2023647) (lf 2023647)) (lf 17114783987)) (node (node (lf 88520417992841) (lf 9297915704756752678942) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115288604825) (lf 747674507178983436) (lf 106115288604825) (lf 106115288604825)) (lf 778271) (lf 1148555360443547838)) (node (node (lf 253979) (lf 9150666016837537234984) (lf 253979) (lf 253979)) (node (lf 869299194305118368) (lf 765702107344224292) (lf 869299194305118368) (lf 869299194305118368)) (lf 66527500509225) (lf 3547567)) (node (node (lf 31338833174565) (lf 136354475212896) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 129753378816036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735783) (lf 3506557)))) (node (node (node (node (lf 9463472261) (lf 8264852992934283558928) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 131955220676686) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595473) (lf 846770192460939306) (lf 132505178595473) (lf 132505178595473)) (lf 13577312604388730732592)) (node (node (lf 13624500363) (lf 9150359763266782461976) (lf 13624500363) (lf 13624500363)) (node (lf 2886000655) (lf 846764700003172360) (lf 2886000655) (lf 2886000655)) (lf 16711950553) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 9150485867354883948574) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 8707709956493916209164) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1925349) (lf 3522833)) (node (node (lf 86441664369572064459407374) (lf 136350985551916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 129753110380592) (lf 15503794375) (lf 15503794375)) (lf 9150666052579047833768) (lf 3424599))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 9372081009808703979598) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 1044936275599491120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880243)) (node (node (lf 5301854223) (lf 8855337958876459368472) (lf 5301854223) (lf 5301854223)) (node (lf 62126769446957) (lf 9127198728) (lf 62126769446957) (lf 62126769446957)) (lf 1827037) (lf 2072701)) (node (node (lf 10268893319) (lf 9298275992726942973982) (lf 10268893319) (lf 10268893319)) (node (lf 532543) (lf 9529851918) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3522847)) (node (node (lf 123705863905425) (lf 131954281152576) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485861384) (lf 16375873652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 9298086833846011674640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1004406080392364044) (lf 59926672416805) (lf 59926672416805)) (node (lf 974919) (lf 15570108464) (lf 974919) (lf 974919)) (lf 1135043461982863588)) (node (node (lf 44531361898505) (lf 9298239960631389061144) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512781245633052694) (lf 1044923083876270092) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 8389402717) (lf 1139548161054572732)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356260913) (lf 93468420816916) (lf 35738356260913) (lf 35738356260913)) (lf 15638257863) (lf 3506487)) (node (node (lf 125355869642884) (lf 2031736) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893197963) (lf 1062939679261065252) (lf 13893197963) (lf 13893197963)) (lf 69826572574827) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 86871619387416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812884109) (lf 12617146428) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076798002143725928598) (lf 8707908141265799938108) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528440295481)) (node (node (lf 114908697043081) (lf 94568603549726) (lf 114908697043081) (lf 114908697043081)) (node (lf 105565532782744) (lf 6789167508031340363788) (lf 105565532782744) (lf 105565532782744)) (lf 1826975) (lf 3162371)) (node (node (lf 10671579275) (lf 9372062974519473537064) (lf 10671579275) (lf 10671579275)) (node (lf 106115624272032) (lf 1062939682751217700) (lf 106115624272032) (lf 106115624272032)) (lf 132506789404841) (lf 3342661)) (node (node (lf 26940786663433) (lf 138554572243056) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 846767993437683750) (lf 1712209) (lf 1712209)) (lf 140203773452495) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p26307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375c2944dbb866a36ea6ecc46f1ba1375e2e286b10db535362a181d89a43063c6908d4c9bab063c69087f89ba313fc6e84dbf8d4e36fc64f4dd38912103c2824dd186a632aa6e7c4ed089d365e3fd87f91add35ae2708d6a8f671dac3b987fb0f6a1cd43d98d970331340621a8d009b9b35ac09987b703321cfe3bb873e9b97135c36f4dc98e720b746e3c7e70eb93716270848d1ad6053c3d78dc38fce1c9a6e0c6750ce214a26dfc1751ad934c669881989b7b1a9c1968d649b771acc36f4db9868e36926dbc76b0ee61fec3da87350f66066425785069acb0d0c6b28d6e9a5b34b43fc47dd8fbe1f726d2c4f509c236926dac4fd06ae06a426b86f69b17362c39a46b78d6e1ad42944db3804e04a400780b29aff10dc35a86428e7b1cf46bf83689b6313f435c83590df936be21a844e9b5b1dcc69e819a9b5702840824da9886a112a6d3c7b50f6536962468d830a0d368e09a814e9b43063c6cfc72f0e4934960bb81331a4a066265accb5029d021e1d0847e810b021400280869b3b13ac36f4d9b856e0da26a0c5851a81366627b80b90339365e22c85069b2b04d46a94d9385720daa6c8c67309fa194432b86ad1b211e5e09184310f2d364637a8d8f8be617dc2944d8d89e2328c3d587fb0e6a327a6c4c4f51b11362e3fd87aa9a9b13d46a64d898a0e1eac3fd8d4d8e6a1fe46a64d6189ea35826a7c4e71a9d35a627c8d689b0f05fc06081a69aa7121c2188d528ec31ddc3b04d859946360e1b38d818f6635fe3da87729afb128c2c786a09af71eac6bcc7fb0ff135de2c786309aeb1a9c65187ab0ff61fe46b64d7381ae06326b8c6a71adf13d433783430dd535b627a866f069e1baa6a7c3491a9d35ae24685069ad3126427485149acf1bac6b2c7f90ff61dac1b34d638bca1bb26b0c4df1a5235543f984570fea1eb42834d5f8cde0d0c6aa4d4589f235126aec2b906d1356e1ce83d69ab31fd43f94d5789ca10c42418443198a328a6aac4f50d4e34a437587f30fea1ff26a9c443029e35463ca87f50e49353e27a86a71a521fcc3fa87370ffa35360cc84630dd5352e35c86731a9313f41aa86f69a8f1e543fa87369a8b127c69d479788861e5c3f38731031d350e2ad86f49a8319cc27e857d0a521adc2f986f49a7f194432b85289a7b1ed439e472f8fea1cba69dc4eb0a2934e623e869c9a6f013c0764d358f661ed43f44d33868232bc698c3671a5f1cd4696c7fb0ed534ae27e86730ded34a635386ca9a4f05dc6578d25831e348e39a8d218ff61cb268fc13d1955176e27c85da9a3b126434e4d1b803a074268cc0930f91345e2b5856908fd34562db86029a2718f4294404b8ad6012a688c7e90e571ed43954d0f812602aa686c53d0b31342e29f8598847b08f43a04d098ac233d205ac6d70a8a1762058c0b1000e02d23ddc5670b6e1eec0f84d078a96197a682c0cb008611fa287c46b08da143a681c55b0c053406274844e99ff128c2ca869e99fb02641214cfb812a02ca67cc0050195332e31e82ce8efb1ea43be4539874200420e7c539039d112624b847e878300bc224812c83df0f042cd404b809607ba351c02f19951a6e34d846d0d451f0e3ef87c299ef06140c1801099eb01140f847158fde1c52679c5270c051bfe37f80028dcb0114121852303e11b7636e84c50dc933c6025847e99df156c2cd4ced8ab61662675c02904f2075a3a4c04503d908f63f7874e8117022c3a4823c99d300c42a781dc8e13146c38487be99cf011c1f98565074d33962e98ce38b5a16bc26c4ce18a9a18f40ef8009059d1d5e2d882428e0b1c143ab4cdf8062153c1c843938062153c1c94cdd8b6217523ddc00b04851c663d487188ef71f7c3bd47438fbe1d0a381c7030f76146a3e4c5b704851d262e187490fda1f222edc4e9092a144a2ebc5d70a3e176a66dc7fb0e69324e2a386da81a3119439c87e70f3d033e067800b01a1214631e86628817102c64988508817214450a840b1421324e2088405143d25e66498c8e92ef2124459805713a121464298859080621424b6c97912ee19244b64c939926183c64a491f846e08bc2a18596923b0dac3f287e70edd143e27c850f0dea134c1fa45a18b4223ac48f8573123933663ea878899af13e424e84230a25335643e88850ae2221a479c90b122e15c448a45a18b4223d42b888f28b4315d42bb89388b3f168428e859e99a713e421a849508fd2aae10081f5155532f627c849f0a290f2627d8cbc87830f241e0847e99a316dc30245b98b72090a667c3250d771af435d8528999b32cc0d783d982fe00421e9c3d908d60f4a665c4490a960e522d9c5b50b661362664c4a502e1331e2528172998b1eb4661c7f50f293306270818d0a0a32fe39787f50f5932ee24e84f9082a32ec261851088bb118c22e86ea997b0e741fd4cbb873a13e420a83f699731ae437c4cb78d661b8a304caaf156e081455e46078c12148c3034cb58e6a1fec391431f8dd605d639e87b5100505ae0ba846f02d50c7618f84d7063932ce0a0817d035d32c629f8596995f13dc0bb8ca4995b17242e88528995706040d44ca988f211b403d83d4994f124c1778684994b0d0464f4ca389e2120c26e8506994322cc17389c0993f04dc0cc4c9d89e2104c246850a812b024404a84d8993700b40ef4c9982320b3a64bc0270159) (q (ReplayFast.packedGroup 6 0x13c46f647a783fe2aaa0cdc4f70335142e278850a87c713cc1f144438862110a21fc431087d142627885088dd713d4375419f89ee067a0cbc4f7032d067627b819c8ddb13d437646e989ea1ba2378c4f50de10fa627983e887cf13cc1f343e589e60f923c0c7b50f011c063ef87008e1f1f7c38747a58fde1f6a3b1c7ef0ec51d063f787408f471fbc3e5471d8faa1c7231bc7e70c6d1e0e3f387828f0b1f9c3f247698fea1e1225ec7fb0979044e3fd81128e971fec3a547078ed21c1a3d0c7690f8d1dfe3b4877e8e431ea439047118f521c423cfc7ed0f3d0e6e3f6839a8dff1fb437f46378fae18da28dc7bd0a351e7e3dc851a897b1e9425e47858f4e12f2232c7a308c91e0e3cf84648f031e84232439b8f020e6a390c78307351c1e3c2839a82271c8408940038e0e000a380c7010005140e27885029d9f04dc0ccc4f70331141627885049d9b18f408d82ce8ddf13d43774ca78cda329a652c4f7194937d62768df49a8713f46a14e89894a3a22765c1c31c2d347e27f8d1e9a7713f469d48518a9a214265cc4fd1971190e21b8642823b10e408e451789f2145a28ac4f90a29144e27c85128a2313e42884453886a114a226c4350899114621a845087ef13ec1fb451989f214621fcc4fb07f10fd627d83f487f713ec1fd43fd89f60ff237ec4fd0df91bd627e86f48df313f437c41ad89fe06b20d3c4ff034d06a627f81a8835713fc0d546f789fa1bda37dc4fd0df534ae3568d2a9aff19dc6bf4cb389fe32ca764c13b02d93b1e2b7869a9bb71a7434d8e3f0ce2376a0d7c4ff035d3b1619e8e949d870e7c23f4ec1832e12e41f14ebf873a10641eb4ebd8946163c34c4e0f9c1e1a1275dc01f00f93ae608180849d6f14942cc4eb5826a0b826fac4350cba37d26a1c6791a853ace2e28e0c9d6315742ce4eaf89f60e7423f4ead82de05cc0928e129b0f13fc6c34d9585d6365271ec4f105d638f2755c6450d3535ae2788d6a8f131f5422f878907793aa62b98e5e9d4f030406280109c4f124c2738e269d4b396c3f04ea3827a32aa283c4f10a0d3a860bb8df09d3f0bb433686849d3b0d4418f4e9b82a234443444e9982ee36fa74bc34d1bd53a5627b813303313a4e1e280849d23047c6d74e8f8d621abc29447878fce1e1a730ce610d353a2e2948d3f0ce21a623bbc5cb1d151c9e39387e70ede0d9a399c7770e653a3619486de9bd313ac6f44e8b8b8a14a2744c13d036201dc0b64e8789d6381a742c6890fc21fe63fd84f50ff21baa741c4f91a7538de1728e369b13362422c8457063d37a627c81b91bd13a0633686889cff0acc0f18b829cfb13fc2fd80c90dea11e46ee444188621102225c44b070e175273dc427038939e62728e778246354a697c4f71a5d39d6397876c8ebb1ce43f3875d1c7139ce2d58e0c9ce306fc66b4dcf8932373a737c3411b9939b617282c306d526062c789809cd719cc34e4e6985ca0daa733c7ab0e6b1fec39a8cae9b9b13840bb84f71b993996099814e889f10d4276844e9cc701dc212810a9cc3188436e4c9f89ee0d3c64f4e5f8cda0bb43444e5982ee13dc72c8e5d8f56396e3fd87351be313dc6f84e598916141a72bc4a500ee0434085808f016600ac01383d108f605b266cccd90e511e663da87989ca3167c5dc471f8eee1c7a3c5c7fb0f15054e27a866b1ca1052e0a98459029539561a68e389ca713ac70fc4f9036a387a728c5e50c3a1bbc6bc87ce9c9f1a646bf8d409c9b1d6c3b54e4b897612b40c74e499b861dba6e7c4351b9d391e22c845705c139163db8e438eea0db2720c34306cd1f4e3ea87d29a7311bc69c4e3f8cea15f434c4e3d826a37126c0c4f11b0137d61c3844a9b9f19646e74609890e37d210dcc050436182271dc04503d138de158836c8f7f0bc471b41118a3604443df87690eb138e60f182e08793105c1e44d819b0237b271bc2b106d51d363ea874c9c6b048c0c74d3189ee34c23f9c66b0d4e0d1c6b347e38fc61fca6d6c4f7056e02e46d68368863f13d418f4e338926139c21881230c92110c718ce150d09359e27a8d669c4f10c40918e269c5f191436e4e2d8caa14a26f5c4f109be1a9c6f5479589c61e523f1c7f50fc51e56353866b0862121432487949c57139409181331aa50c7e18f81989bfb13f46fe4e29898a131c1904e278c92110a712c4e7092619243cb4d2f833234bc1b54e2389f2387a710c3ef019d387e25085149c3b34b41b44e1b856e0db26d5c0b71b55386603b8cc69c2f13e46f4479588861e543cc87f50f6a1f8c3fe87f70d021ba430786c69c2b330c3f14e1380de019c0084d558cd635523adc7fb0eb538463f186849c1f35e43f0479d8ff61e742324e0d8cee19e42944d819b020daa705c4bb1ad9113e24d844e9c1319143424e0789f2108424e85108eeb1ddc3ba4e05856e0daa701c8010f1f1f543c74e01824619246a94dff8c8a36ea6fec6ad0ded37ee02b81509bf30cfc1b34df789d636ea6f9c17709ee37ca6fac123029d36fe27b834f1b7d37ce27085070f561fec39a8df18696327a6f7c355066a0df26f6c48b09c2141a6f5c6eb1af6141a6f4c4270a2d379e1838ba482230b6c1708111059532ae27f8359195537962478de38ae21a226b1c4f506a2358a281c489081a140a6f0c43709b1377e04a80109bbb107c1fd4ddb8b0a) (ReplayFast.packedGroup 6 0x177e4c88d4b09ca048c6b587ad1986110c323872f0e0e06340c786c5024613946b587ad1986110400d84430a6e19143d887d30f5e370c3d584f1086204d471e87e7029a25141718dd305ae104c07180570c36265c1c285e10bbe1e7c3bc470782f605e425d812309ca35ac3d68cc30882110c32287af1b861eac6bc84f1086204d471e87e7029a251417180191ba60b5c02b8051132e000c33786e90f3a17842f1870685af20f416b8836913713940918d6b0f5a330c221864508821ebc6e187ab09e210c40db81350fce053471e82e3128a352c6e9890711fa0b5e33783af0f39044e7cc8195038e0b5c089889b02ee3f944d2411381aa22640918113135a3c344d541138266048c27281771b9a35ac3f387ab0f5a1ebc66d872f1986370c0cb818d088205340448019006e044a380cec11365044e091843105a2044c38042d793220b5c44d89a51b9a352c1a889a885af3e644c882d7113a35d44504fc386520de216bc9911a963f0c0998123135e1f9c17182d69fcf05dc7f2cdf119b61eac6b54fc382ee36fc1a78dcd13590b5e099812309ca10c427b8195135e37346b587e71c7a0b5c3d587ad0f5e25143ce8cc31b86110c220814d0c8a0ebc6e98fc29fc71c8c66d8fbc9fc33c8c1f34fdf89861442666c6ad1b2219cc69586f506e60dc473047878f5a1ebc66187871b8633327eec1e1046d3f6e04982429fb33c643d54fd78eb61c8a7eac02507293f4e05f81969fa30cf41bc4fcf9a6a328a7e6c7b70e3e03b26ccc3511b313f2e26e85049f9305d43774fc78d5a19cc69586f506e60dc473586a10dc2195c328855b1f493f163378e969aeb35d46a588a29f8723f44ca8d75132d3f0623e81ae9f7f156c29f85289f7b0d2c6cc4fbb9c16228c1aa8dfc9f7316ec04f82429f6f1d7c6e38d3d1f6b1ffc7054fb3869a0b727d8c02903bd3ebe33586849f5b147c12145838b0616342944fab8dc215146fe8e730df13ea62a286629f4f15147d2c5ab0a513e8e69a8ca69f431ae41904f9f8b2a1a827cec195038d3d2605d81969ba7013c0a48f491ba53e6e1058c429f333e6444d848d13493e6624384831139315e3bf87468bff315c21e8b668bfb17fc2fe85289f2f36bc6d486db024e2aaa3c8c6f50dee177419e879107cd3e560bb8c9e9f2705dc0cc4f91874e11fa70ace150d011e463c8873f03353e3e05c819a9f1b14fc6588f8b8a4a197a7c4c54b07193e1e09b81969f0b1cfc3f54f83997e141a7c0c7e91eff369c283463b8c76197a7bec13f01013dee3c286849ef311e41eb4f77873a0fd27bace8f0db53dce0bb818e9ee3369c2844eb38b963aca7b7c46d08fa05b21c7c02b071d3db625382fd1ed23dae23e816e9ed3129c2c882fd0d413ba677484429ecf19cc3504f658b7e187a7b1cd8b0a093d8603a816a9ebf1ab47aec6730de93d6e03a81729eb311ac23d81709eaf19bc76f4f558b1614a27a9c4a705fa05c27a8c54f07293d3e23e81729e9b1e3c3d84f4b827a05ca216c39d08593d261c184409e8f16ac2ea4cc1892a33027a2c03f04613d0e24e84210a313d06397818c9e7f015c7804ec1826a3b0279ec5910d353cee2ad86049c6338c42214f398c8a110a79bc02b07213cd66e1878c9e67023c0574f3188fa06a21dec39901760ef43c64e559caa110a1dec78707793cbe012807e9e5b00f403f4f1f8d4e19ac78f4f2b86b23c92794c07f1e4f00340944f258d721bda791c78f0e75021e0218086999b110c0a6864508c23332790c4630d093c7e2f186e89e3b3a340c744b7896e1ba278dc4bb0dd53c6666d8d791c17382c64f47a38b4614ac2bd85c30f461f0278bc56f0c553c56353866b0dd13c4e010807e9e230d343754f0f82463c361778e108fdf003c09447c981321f223c6c7390f1a1fba688cf011a22329a785c5bf0c353c2633586ea9e0f17c43774e918c8a3a42782c5b307e20f82740c2ef1d013c0e71f8e8f0dbd3c0609a82ef02a13bfe3358dea9dfb01e42c9810d02160f4c0158efb811e02ca77ccd3d03393bde24f85109deb0d446e64ef3826605dc0cb4ef1830206ba662c4dd0c92328c662843e9ddf138428381771ddb1eac66d81969dd7348c0cb4ebf80f2128c2ca8ebe9dd3330c3d685069dcf07841194ee585de053a771c14100213b863358edf8d4e1baa76ec181034d374e25185951ba60f52333c54b0721198633385210cc13846243864909c6110c6a98cc308c6384276dc49f0a3108f60e8823d058d3b6625c83e29daf141466284429dab159c0f84ed38d5a1be2768ce951a7a200c763c5e50ddd3b0617786089d5b12742884e9d8a820e4272acd510299390627484950a21377633586a71d390eee3c283bb1bba0e0c32284529bdb00c42a781de9bbb15c434543bb8f0e1e142b883bb08be1a226e9c4790d3d371624c869b1b5236bc2c58d249b6f0b8c6d14d4f896e1b32692c02f07211c0638080a49a3717941a686ee999b3b1c1de47178a820e32380c7010e2d330627485149557151c1c847fb804200942264041808211fa3fac02d08a11fbe2798ec08fdb126c756444b886a112a045c53301151f9e2788dc48fcb13c46db47df89ee34923cbc4e50f2d1ece27887b28fb713fc66647d789e233023eac66f1ca91f2e1968d4e8f8f0ba472047bd89f637723dcc4f11ba51ed629d8d1a8f53))) (q (q (ReplayFast.packedGroup 6 0x374e1f084d89b6f3f840cf4d7585ee04aa6b9c661177d351e2c9842507a5333632489ec979f173c14449b5936a33345e78c1f04ce2bf2666c24704ba096c5804bcf849e094458549b5936a2f645748255179526d64da8ae704c22f3a65ac24704be096c6164ad1849e094c62449b58496092457649b3805a26c62a681de935f179464348cf8916233a4d6c5cf050526ae0998cb51d2926a60178394934f12b428349a58dde35ec28248cf890a124c46749a38abe157423f499f89ba110a2efc53f0bbd2676127825b184904be09785049337152413e81de93330d3c4f949978d4e383c375498b9a6a14124c0c4930f0a370c3448463029d228605d85e08b730c842dc831c9137001c12148398836145a41bc2770ead1fe60498fac8ef312bc256831e8ec3090429447078ec22012380c49d0a29192e3368e328bc32b4454a80e3165912f61ce841707ad05e620985088007000c4cc41139faa0f3a001c0031131014609b8fbc8007264402881bb0386000c4c58113037623fc32584eb0376070c0bc88ff02ee04cc41b870082f313ac0dd867d093e3bdc44d87070ef2191471f81790d3616143138f7482f30dd436e86df0b963a3a089c991097a178408981788bc3048c2f04179936a240c41c8355197217ec067834b01722d22028c051113104be3fc87aa80a7362c7e5405180a23e640298179114104ae0978009025505e64cd899102f204d42d482ef13191e1e1a983788c3f04d42d4c1230fcd05e630f8179036e04d409184e5106a1e1c2d4864508863954661804f00aa1eb44a285050b220ffc3178631046e159c2d58d3e8b53260434d41798c3e04d42d4864502f223ea2d4c69b0b22251417585a90c112286001898a8c3f04d417182f90c1225142d4c7230eb61f52029c051000626444ce85a91312014c450899706ae187c6e187af1945265e19a837891430b8c1b98375026a2282483cf4d07cd228609184e51aa6191445086dc80a7014c47f48a193463acc6fe45a99322000c028899d0b5233344d745a99322014445085a9131d22864c8805100062674029889b999a241a028cf990006014444d889d1f8a22824c9c6490d09226e44d898a8f0f015c3dc840f0f0d226e7cc889b1f32264c4c44995826a1f9a028c051112d2416171837880a33e640018051132120f62b081f082f305dc09184e508861e5c3c9832919b63b141bc405182f20144482883d1365241665187ad1986389c4c64179920a05e44c9c12309ca328c3d68cc30886191409a8e3d0fce25141718f3c920b352c4d848fd826605dc6ee489b913620f609a82ef1079226e4d58fc5136520f60918e110fce26b2001c003130d20ee1a88ed0846b1ab419a83551f5636ea001c991046a000a41bcdff0ef304cc0bb84870246139472a84430f261e6c66d87331ae6065a16bcf951a7a200c1a7866f1d8d08d611a82d711311c0609184e50e0220dc41e8d530e4a1ab43bc42d78376183416b88fb0c97121c09184eb09ca05dc64f873719863ce46dd42d7890e048c27584e503760b5c483864b12060bbc3368dff1c61192e275864a85af0b5c359817709d6121c09184e505de3b043368e310e4a1de6322872f1e390b5e4cf813302ee121c09184e5134634ac16b833d0c8a06646a384428e0f13ac0e18839107a192e24f8fc6846b226409181bb038608d42f0c5e10c963c34482464b82663f8c76045e18cfa20ec3808e10846b06ec11a84bd91fe05dc6df89a0846b267c089cd4b1345000e4c3811300063e6432588991322262409181b709ca10c43068ca30f561eb43d78cc31b86110c220864507060cd4383861f0ef220dc47e86dd09e204d41778e3d0cde05343ce8945009e015c1cb83530bc212f44c983d50a9211bc44d823491fb328c3d78dc302460cd427287ad1986110c322814f02621acc0c08353064606bc67e85b10db9226e3598181064606bc372c0990dc920de76088388ef3328c3d78dc31b6d1c1e651833502461ebc6e183571b6e0de2380c2ef1071192e4c4889719461ebc6e18991024604d43f382e30c96187c19a86c586aa0de2325cca302461f9c3d58d7919b60bbc70589028c3f3b044da45e1866a12f42efc53d0db90b5e695837306e21a6c36e853d0dba1ab43398f470de9044e4c880031f32044c0db899b09ca328c3d68cc305ae110c091889685af191444c85a919461eb466184e5024611043d887d30f5e370c39787ab09e210c409a8e3d0e0e18240a68945031a063c1718dd306521a6c16b86dd0ade104c0718f648b530d5c69544bd8d660cd40c083530646337436e41138226266a0bccd4b135d044e47f8ca30f56014c6bc8cdb1c163eec33988a280a7328c3d6872f09ca048c0998dcd0fce3dcc19e82e31f85000e7cc81130bbe261c4c88003113a01464d68f0f1355000e65187af1b86000c38088a08007225c65187b10fa61ebc6e187ad19861cbc3d584f109ca10c40918e270886110448186470c9606dc09a8839029a104c029805700a2000c3eb818f01c61b1436183850c36187c25e87790b5215443cf400382f205ec001877f0709177e4c885df134a269c7cc8d4b1f8a26a22efcf991322177c44e88a11a963f1445145df82263e644c4812309ca26446b587ad0f5e330c6e184430c8a226c2ef883b026a38f43f3814d128a0b8c02b8dd31329) (ReplayFast.packedGroup 6 0x27bc6b587e707b219143d7811f038e06043c28dc31d0205442b7804f029e05ec42686b91972403479283230b6e003423686791c1a07c4228854f04650b7e3e2857a829f02444ed82e31ad61ebc6e18ddd06e60dd432589c70f5e1e142468e810ade329c322866d026a370c0a8804f029e047c3d5875b092e336422884c51c5240141c4838705920b7416f81e10466077c120834d1eca278a1ecc09113b6123411a864b05f20b8c1ed83d906ea0dcc0db8917026a18ec4f78d6b0fce19143d587af023e1d6c3c28dc30d123c0402786ff0ade0be411a863b0c960b8c35c832119720c8c76886f7059216dc2288e0d05be153c77346ff922e131c26b8ed119b118ee336891687b308d41ec890c8a2b0ecc28a43d987b6192c17c83571ba211bc23e81431bfa1bfc3d283d900e2272c11981f10c9e147431d8daf005e36a24e5c02d006211323d2cf0f07b51bfe1ed8f0f07b60d5c32583d90dfe14fc1c58da88dff192c1ab8dfd05f21bfc0178da90c763c3237fc3571395193e0f886790ace1bf21edc2350122276c17c82e3026a0f6c48b8a05036e35ac33787ab0eb635e41a9834d05c21bbc14a8b9687b702444ed848d0c960b8c0f989e3132a0f6c7808dc30f5e35aa1edc0d5087605ee00a866d026a123427882e309c227bc6b581210f561eb43d78d790f0a1a242968a630f06154c01d83b300be1c2c386871307361bfc3d287a102f60f6c2bd87691e3e1aa43274a6389663c4228aca630f0508d604889db046a137c72c85149c133acc3d543bf870e0f5211ac2350122276c17b8fe7116908d611a8e091d4a0efc7044779826e19b4245834f0ef24052704c64b09da04dc28a866d0122276c24582f705c622dc1a78e090ef2141a704c66d1c1140567ec85069d4b1eac66d834b1c1d08d632584ed046938263d78dbb0f0a3822748c33d1b9933663c28dc31d21327e4f085c1130527ae19781908a2b0be417b88b302ee0d2c74a8cdb0f560be417b88b3077f02446b589da81230be44ef9015037624340bb864b202e405417c82f719b222a42748495023e36bc3228091193e3e14653409189d2125408f8daf0c8a329c1718e4107fe13a424a844d0706070c6d78ea5026e0efc24987e10fd2336c395819702a202ec06e80d7012227ac20a89d4812313a424a81c306e6145458c84e9092a113401580ad0122406a752c645101a3a946534cd985c60bdc3259015038613a47208df110861ce46e181370cda0ffc66c89c7091e40646fd88b1083622aa80cc73b0f1e1ce427b901899b3381c4ee43bf892615c402b815119b20efa80bd01503760bdc1719016a03713a411a86b920160c8280cc0bb07321e0c25883e2a02f243480b88a89e833d0439b5017826e124c0a78eb30e454056660864a9d23124c6538e91029d402e24a84e9201218f464c900aa0273a6443c50118a8a197a807c49509d2401e6d490071b5d14561ba8514a01b1ae437b8677059e0c840c081c6a017197c2a5844ca01336bc6d48119200f00bc0945005898a131c1914fc9869e3f247ca50039d1e18ea800cd1703e11f6e6598fff035e1f6c26a83a507ed3ffe23d814307ee0f7c0084ffd87f60fe423d84d5035d3fee24b83d69ff32c340c48c449fef090c2db85b10c592e2e1498b8a9feb009c015844c87b33f841ec4fcf9d1e1b82753c41f13c935d629e823287b33a9c1ec49cb9e1e3c346fe844d1b5e1ad41c5865e87b33f840d681ab02860f624cdc5f1190d01a60388069002122b6014899a8c9735d47e782e3115a0be44fb89ed1396192c4fc4ff3811e03327f8c48d0a0d3fb601583950a8e18c27e7c9d91fda22b26a4c6b91a91233e03c810a915b0be44e58d7505ee0b8c45988af115a22d4467866d0c923f3c3424fef82ee397465149cb85ee272c4544fbb836e3fa277ecfbb1df93fae2c9862e9f5706040d549cb939635d44ed4eb399b63a826f1c46f08f60f524e5c2f9139604d47f589f09397272c32289ef994e34d46b549cb9fda04d4336848d05c63fc46b587ab0f5e1d6c3c28dc302a2013c4e589f3066a0d4c6dd8fab1c51272e17186890ade1ab41ab8f0d1fde1be423684791d6616ac4f78e0d1bc6151c1ea89ca9fe33fb47f389109fdf1ab436e86db06ea3c3a7f6c1351fd70b8c2d440c7874a031c1fb4fe986a60df27f2c5270cc5351e03c8d469fc719bc6f54fe182fa05040d44ee989ba3ba262bcc5707093f1e212810c9f870d4c0d54fbd828237423f1c6850fc61b3a7ddc5cf0c613ece2638e2906460b3c00782429f5b0d2c79c4fab85923eca7d4c57b00be1c443e24f99803e02b27bdc5cf0dc13dd67bd87389ecb383437b4ec5900a1bba6bac2f7115204d46ba89d89bef13ac7a6418383060b3a6bac12309ca0b8c17c8ec513be124c0dd814f1aa61c8c39286450c92336c3978d751bee24626bac2f91aea3b141ba8373038605dc0cb818d1eca212c7ca84eb1e9a21327b2c0d916cd3d366fe86ad0cee1b7c7d486e09e7f19041674ee382863b8a79cc123090e3cc60bb89aa917b121424788bc9e3b3c3c28a8db588da11bc6da4f0f898e13141ab8f311e1b0d5c37b4ec593b235d47138ec49da311b437b4ec585ee22a273bc49d08461462719ca010ae22752713c12316a9384627281351ced383e0bb8e949c171e143444dff8b9e1b726eec4931e7d)) (q (ReplayFast.packedGroup 6 0x13b43568094a127029c05480109d93126c0928ec8a123343429e85d4a11f119c239816c962f2c5c21e8ad2a11b147c291859c823b04ec08e4f6b88da3daa4e4c13f0099178e4e785e313911c161d0804c8d170f5c1e885410729146e01e8065803e0202031c7050a350006031800100c91a0e34184570d15422e09f806b02d9422633b82ce919f1094467508789ea35e43ce908589663c22841c41d0a2611ac23783f720d713540d34d118926344204dc4c3013536b61a28dac9ee70be4835440194221002201c4070805346e3378d1a9daf137476b4ad1848e2b42662c48319893a062498e809e03124c780463789c23dca219c4330c6d1f2e0bb87caa03704f480d4a138092284a739c0931ce522f624988bca103127c735507f8f26336c74a46418c7e149c29286050c821bf23cac4f50f2941d609e9074a0c3125483050178942405a78ec1bb1e3941f62758ef69beb125c6fa4e0189ce380283dc2e91a6541e635383491b1141de0e08cc0a0eb06cc6e846b78cf219dc35b8d8f0df1112621a84489e0b136404dc09b1e0941ce03a859aa0e312542748da8a0df135c3704fcb83ba1e9e5528fcb0f4e2f1c1058ab2a0db118c0cc506b8b2208da834c33907010c6618c84d89853419c614825f1839419e12382531881419635986e09f972a9455e8bdd03f23012768c4dd1da23f2a831c4990899014e0298198a04f051423f43df8d760c82061c0c307be0fda2d6d0270ba616b437a506189d211327aac0a311fd1e5e2c08f548d9f121c3cb46c98d9212b4367505f894234ea82ec4e12029416e0bb8d88a0b305dc81f4fd99fb2142282bc02b20ab151c1ca5053809e03ba52bc005000e034a41bc093106d294e5298a56a0a3148c121501d86d634b43774a71855a2512534c0292039299e2a18a5f8052076a52ec6350595296e5338a5d14be096c52d4a6794e2299c1308a6894e309741338a708c571774315504d8a8608ac01181da844b08948264a6b8e8a1c4402d4a598e221d122eac5230ba9294e5298a59041629aa529c20d14a529d61758f3894af299c52b821314e93a6e0998e9a94a708645294a6d8ace07aa532c56103d5295652a8a6d14ae07e45334a5594aa07d40ff8a5294ab29541058a648b87168c2e1504f807e07a2826c03f0ac207b2537d04d209e29941068a6ea09f08040fa8a6aa09b299c53a81fb14d9412e26484bf1ef54126081862ea08f0d341a588f8a08b05d43785043817a02e4477504189c2122480a503f8d4e362281ec35b064140ee01e80d2a07313ec27e8606a06f15442bd503589f613f43108606a06705dc270818c9f97120c7e550318cde120c6f5502f8e1e1d4216dc4a70d410b6616d846305b140b600b81d0a057337c1c88025047140a63bf8712942711f476a86f4880328542008a1e8807100c5094a11880e103450850278b56174a810c49909da19646d44fb38a7a151434c4097822e025c0084f4d808a193a773c49b00de049c0b6412f891210340974bd996162f641358c489ce709bc01480b29cb309c43f34df791660bac4aa4c2b83c60d346044c218c960de25e8c5470a961b72553c9530ae22522552caa7041a080410c8aa4954f2a9c10981fb155d2c7635683352042147c69586f91bfa19dc33c83791ce6192c5e88b1d18561b7c36e8cad184133e667c8df718952a9e72c8aa69bef2f841338b1899f333e45f6825d164133e612d826115e530ae35683350a3e0de4325837d1bfa19e423c847d08da1be469585450a961b846fb8f4d060a130c263901b02c60f548128605085e0fdc61082830512024c67c80ac98430cd46fe86770d5a3eca5e8c5df1b1e3d9258ec677163a3b9c36e4b1d8a9a198a127c24f18562fa41238c46849f093c124825b17a1093e5ee824f18412bbe5778be9163a09746234aefa04e2c4412d8aeea04f099c1308bdc9ce713b473950258bf610a4318502383c62bea810c3351bfa1ab437c8e0d0b5616dc80286e0a03f38a4370501d8a92076a76bc4831dad406e0d981a880a7120c029501783823a0a806c54d03b13d962ef85989e9b0df41bc81bd1e3f192c1824e73866a37f423686ad0df234ac7a686e1192639ca788c0910609065e7b181969dcf16ac2a48e0c992713b432e8c931b513b4665f81909d4b2f84579826517ed3a5e5728bbb04b22e4a4c5c98b0d11396e0f18c0e9cb3081c5e04b8583c62e126eec4e102ee3dcc72d872c99eb003c0964a63812a3fd405547e78a9207623e2c0270259064e2b38cf48317062c25781928abb157433d47a5805e0042048c2f7012222a237fc48b0a0d145627685cb0cba1b6a258c3e507b312ac28242358b2612f20a7c4b10f05024604889db1ad61ebc6e183d90dfe123417c88491e021e14740866d026a053c278864b046a125c28a8840846b02444ed82e307b21bfc09a82f9109235ac3d7848d0cda08d440d814f0c963364276884b1e1e3a5c42646ff85f2277c04889db05c604d43f3811f029e08d432589ef0c8a243437f8dd908a11bfe04889db05c604d42468d6b0f5e370c0a8814f0dfe038c5d146ff8122276c1718135029e12346b587af1b8605441ec86fe87b700ac1ed46ff95ca00ac0568ba3011e037459b43db811e02b20a7c2f9029e277a0bdc0930159053e09a837306ea02444ed848d0c9610ec17b82e303e6) (ReplayFast.packedGroup 6 0x3a9a0e7c075028e417c0e78e6713e9073e1958329091e0d8417181cf131232bc2e787390dba1e1432290fe839f2e8c1af8aa30652123c1d480d51962073c0c483b715ca2ed45e88f369b57359c89e8366996305dc3d487ab0f5a336c397819b1b5640ca1b0c3611749165e6a1859719621b6a2f1c2e90bc53296849810496a309ac5cf49698f660da23f4c40d0a150d865d1836117591d06335875f1b8e1e043ff90848a2f1f845a887e8839f2e940f98bb90a2e08a41118b81171a005c12d803900b61c343a081cf1949145e1b385171c15178e33e90fa846b0ba47178177046a178c043848f224213dc7338ec50cda39442b8897b12de04dc1a08caf09d61284289831f0e7e10742598465073225a2728c087075219f47178e509d8b399c0438e2f046a178c890905f12de19b46f2ccaf1f0a3792717d121010e123c83d8caf06520cac39c89830f0a173c71790fe8ccf11343338dae9c17382c1b34e859efe1dca705cd311c161dba6f3c66b119e1a242568f80919f19ac74242f1805a075a11ac2f10cfa08d22f1c2e90cfa379a184c2f105e62232043d1210612021c27584a120be22fc66b8513083a27543358349195e1cfc2f18ec485870b0c3ec4087810e233a7f6caa3170207e45c648cf832a0d048964087a2120c2489c80772242065446782e92266021c7f65133995e336c4fa876b2275233e33e88cea24b0414086841901a5444e245913ea2130c2489c87a90f56336c3d6872f02ee01dc889811f206602841a291090335444e0bb84a5222605b27f6c4251a8e164c7f6810ca12b12940939124919f0ba411ac3011749021e212843509fa129403b88cf00f208d48998087212a034a89fc76b0ee62d466bc8da716a144f63b6872f1c95145e3b984af1efd0c268908309227a145a70bc2e9203922fe2758e168a2f13ac66b81770a2e109c09b82e9223222fa89ec67d05e643ee1818ba49bfb34ec2368dfc9e2f191468043099cce0c244604d2f85721f62184ce6722720bcc8908345026619f418490fb02ee34ba77ec66b0dde1a242ee8f16861310945d283090b263bf215fc32b057d44ee1a28d92a273399c4e6513786a2066a71cc137069638e2890d121137137c62a385451b511d7609b834b0eba37c203cc47908da164c03c51358ffe1e14340513380ea04325ddcc9f1775264e24289929ceb0da45d9ce7503212d464d38f0895bf0adc15c886a871f167c5db8ba716a2062421e8adf071e2eca3ecc341026e34ba3cfc79f0fb1399e73387a8a22704c48895131823e2602897c2e31acd44b61ad8bb0a257128488842bf857e0db2894c0450195449e7fa80aca24b0e243fd8ff5139600ca39ec73d0331448e28785fb0836130c26283f508f21bd2553c2b70572204a50ac48b223525865538a150aee2582890d10f13c135763d98d5ca23f0ae415b8846a23b108c2ed4ca5a1fe1f843f48cdb1b4e32942578506a237137c2835119868a0ae46974e439c861faa790c4591e4139961798e649c17118c7054d07889a341c6d75117884a18c288acba31546082c5c04dad82ee36b2889c345033144462138518a1fb0d0409b90fca21f0cb483d4f75995e19b41748f74a21b04fc1d04ccd999a27e2687c26f1a1d442e2a3838ca21302dc08247e38cda1f8a883c39d08321a2a882c41b1c81440e24e84150a21247648e86848b7716ec1f04e9b858a0db2680c4951a013a562948241199d356e24a8ff521b9044e20a839d093a044c6ad48398ede0daa3c4c2f3092619ac1a48e948e533a6c3c487288a1f17ec20d88390a1e1442880c24717d943fe33682e90d0943f61628d2e8b2f14f42cb46cb8c921b2a37ec6790df9197632e8daea1f70ae44fa404d874a013203cc07907ad43e601490b89f1714747c543fd83e20e8c2b383fca1ef11fc860867b219b14748664d09845e342411c50f58c9227ca718c4851c6143ce04790f1807a032a7e3c0771f8d43be32583809ea335e4377403180623d42876c6230de943ae28f85230b3143a601681dc9d2b1a143f08cdb1af23c6c74a50e7805a42f2872c08f019501b67a2806d0471438e4d18d0c82a715c40a950e199be41c286fc1e903d6012468b50dd892a34043339060a1b71f84224cd791a350e861d08448a1b3096c5fb45838472160c11c822f0ac232c20a9c2bb02a52a9e3068573154d3a761e38e9ca1af046419050d585de22da869c54903b943462d885d2a19f14fc7c58598a19b148c2e950cb8a3e149c32f50c981760f8a808d0c12021431e01e807ca18b08c4852823888d311a426c50c38a8a151c22950c18a42149c2e950bf94da1e9a85ec54903bd42ee11f8322a17315340ee50b7883e0fe2165ccdb00a1018e16e82e1059615640314fb58e723ed285acc31184a096c5ea50b386e62eb2858c6ad0dc11c8627d839d08910b7e39082dea15f13541fb50ad86aa32e27a2cf450471171e2e385289e8b3d1403f5025a04a18a2855c51d03e110b61ea842d07a542a61ce80c2a14f153432f50a5807e07c27f2c51f1fc9428e2b783d6a143124c0a88689009e15bc11b444b892e112a84fc4bb0335427616182c51061407615c866b0bca0d1c80e509b800a001c0654d5b893a10546ad4e4d86d6393416e509989260bcc3444e9b89263a6a568cbdf15a2308a84bc9c30c9226ea84ac4fd086a)))) (q (q (ReplayFast.packedGroup 6 0x5b4062812d022e0464667409b837a01dc252816d018a26a4096800f0872045c08c8539001a07b40ee91070a0209dc6fa84251cc61a2c23a8def09de18b42db809b1bc137be31685b71bde182a6fac0a1037a01dc252816d018a26a408f85990f4e0f4c1ff80f5034e1f5e4b187d7121929660bb8d8c8a7307740de8077094a03148838fc7051245042cc85b107aa0f8429485d308f211d435786430daa13621d0c1770cda1d721c4ca590f6903160de80771d920e24050909320da047c1d080c50a721f5c88e89da945f139c51747d7891605dc3eb498b8916262a29cc0c5074201dc0de8ec90712424c836813f1c320bdc08f80a1223a0ffc08580b70a72122c6f249c982ee3bac819453992a204dc1a589c90d6d031603b81bd1d920e2484984a50152029c29c813f1c320bdc21a80c512190e862528077037a3b241c490930152029c29c813f1c320bdc86783a08e0b1384819872f0f5a14221d0c1bd027e386417b843500ee129406289290742437c0f5856114a6258a1d0c13f1c320b8c03b8705016e258c52a83a1026e0d2c71c89c99df21d7a062c4ff018a437c4e44389837a01dc76484a51f8e04146fa917705ee0e241999141013214e486782890b62174c1c390cd1a1a0f52867cce903ba150c1ea438980ee12941c48ee7024e11448678de2832f05dc24584e1032d45de0de9094a1c7122c777509586660e026fac077037a043421181051f8e129419c8df509da42541c08339016e3b2421a82f703ba0a24140809920ea004409f804521c6258c4af88ed091604dc77750e394aa438c3d34cd78372335a538c2b114e145d61ac81811e4a32e423e87c9035d45ce8148384a2e3434c14381d693db121424589ec9a6b0ad46004503891615c42818d350d0145be011916d8a8607728b5c1e312a145a617689589c5b10e421a812c8a2b13b428a8e2d0db5459e01b801301ae017a26fc40909bd2f6600380cc95db2f645764fc19e0a3f028b2c1810d7236c43e483228c9f193c7a68143035d0f9e3c58d7907cd458e24982f30d093c5e08f8f16a10b19d433885291a7e42121fac3f507f20e940654beb894e1a72044c08901492f8e5eb8be304022f0a5eccbeb17b2096c12e8b1e97b32fac589826717b12fae134826b04be2c2a576cbeb15da2ba41368bd895db098c5764beb97be2bc41308beaa2c3345c7c84d9d8d5a36728afc35d05d232828aec66f05c1456e09e81b3198d456627686ad0db5455e08b8128a2ab10d421b8664a2a70d1c7635151836a04f476e4d93867e364a25bcf1106050f9e1f383e508be12da83cc0c920f206e426184c707ee11ec0d34e038a7a167225cc7ab1af21edc3ba875b05e619ac09a834305c21bbc14a836a833706740cd846108c612e425d83e91c061bc2258c7ab0961304e1a681e31825453e35c86f4a29b09c485e4f719ee2346a8a5c2f90701452627686591b75451e1a18e1d1ae145161a0813702ee1cf2864c4271db5427e3398f689c8b0b147228178a11716c467e4ed989c2141a733c1230fbd11761a48d7919b61172258c19d0336116473344558e7612c43c7845507cd137e26f85088957102476c87ab0955420e3cb86a09e3f3c7c18150798372420a04dc4d50135267e241899e89bb120c26e4079884a01e228dc0f10a3541b6252908a99b30bbc66c4a63886a298a7cbc4ed1f2d406626f90789fff101480c4f2382823ffa72ac4871ca90f66244840f01760f626ccc63d0cc9142e1a8850a863f04dc18f450b99b6427c6cc44ab81761024836850b095e12ac22a819b1e464322894c0992251427e05c909e87b30e641ec514388123b6222ec19b033a12ec22e506d8812142476c87aa934f336c6bc86ed0dde12ec83647e586921dac3b987e51af2369c4d3845ca2830a1c86982809b3335e466d835108ba3662576c26515d944fe3d58508a27b01446c5cd8b0a1144ee2a18c9aa2731a9c3665133887210dc167479f8f3e1932898c6731cd61a642c882fea2430e8c1fb511985d61f52884c7970471428e02a90a2863f19bc18f50a98b821b327b8cf711005428e1758150a10b161434d4ed98f16336c05d819d0336118476c4f8180f63e0282fc2ef1149145e2458516a0a70bcc454470d8ec61c327c3c5630cf5106620c90a89f0700a46874f81894a378c0b84f7f826644627a8c25518493d3e05090529dfb3d443d543a18cd20e8226ec4dd087d217e1b582b710950f8e05f885e8777122c2b887e9081a1ebc89883ba87b31cec66d878f0f560f641f14ec585961eaa753c19b05521d3439d4de18a521aec6f04e67895e1412258c73b19b61e3c3d584b09cbb04043184e518dc21b7c2e586629c5f0e8c3de4e1582ee138472e85049c171eac66d8f869bcb13847c19032888738542214ddf88e604fc6ef4087810e26e26bfcd7f1b1d32c62368f4e8e830bb43ea875b0e821f841cb90a31cbd1ade33682ed1c71178e091844288cb36bc229849719bd0d8635b86f6846b229417a8946839f2e040fa8b8c810f021c0e7866d05d237920e7c5e302ee08d4043848f224213dc83d832b039e0d8427584a1117e144c3368a01083a04dc1a08caf13ce0c7c39f8399096611921b0c36113ea1de4500436182ee123c27b8e6713f60d043368989026e0ba46578fb50b9e0c7c39f8785096620142328efd0732) (q (ReplayFast.packedGroup 6 0x39ec72051dd891e3ffa8edc4211c81476632d91d78ca6363a287c50f0bf647562628f5ca3a7338c36d51d187ea033a79bc5411e6d017601b80190a660ed459a80df00b9473e24d8da8a39b1e842bd51cb848a37b252ec02303ad043e0878a5c976b10f45da51c98ce20b3a8e3c5270cc92dde36b90cb0bb12b6e5bb8adb048e2b5a5bbc25d04962dda8e2c2450161470e03a91128e530b0473445718266124c17985710822015c394896ca383028c58d51bf837e021a8dec76f1bf146ee0bb8f8e92d305dc19684e112d146e615b891ca36f06d46604cd9826a33624d3c349134d358e89b81751ac53dde24e84151fbe3dda8dac045019946ce19c8f7aa36307340e5813d1de146be1a082e71e7146b6771847ea227129c17e81729c9f19cc7274f819f0221027d1c2b705d2444c1b54997890a192433589968dff3e8c37f51ab85d20cfc15b8d80a353048c22051a789da373c32c90210db600bc5554dfd86b237f28d2c3491b993bf677e8d6aa347192477451a18ce63c928cfc1c3198146760db83808bc713942f1407f803e01fc8cdc00b015906362728123031946660dd8e82a32f17c4378501982ee40628cac4a109d6144432c90211b9e049c1f48e9d0d35464e0df8d448353060409e81b103513b7609e81b11db946460df8b2aa31f19d43388caca26f02e489b518d86a23e4a4f5c0a313d53e3e1a28f8e8b6b16d41f048399b8620e28c5c5410d31462628e855b0cca1a628c3c4a307ad46161f78606a3071534874518183021ae41ac83229aab19ac37746fd83d629b437e478f89c619246aa43e99982057c680414f8e761e3c39c84f7073202fc0a783e8a2ff0d446b181751f25331e03d8cc69b07360c6b5517d823e34028bdc1770fb124461748d648eff244448c40d795ba035c54e405d8efe1c4c02e49118c922442020c13f008145de8bb8b78a2f309645e55177971e094456e4d679092359c42a515b878a02026efc13b1bbd359e324884a9a630d240bb86a7065a359c2318d30a24b12444e4511da2260da258ec355163942ee67b90ba9b6f0e6420280bb1b6d441e0d88ea2a19b129c339813d09fe06d471184c1098a131c23f8f5d19ce069a861c1b5165542a625382fd1f3d1ad631286b4a0f3059c0ac847e9f8706ec7e14e6389d6398a836c4e7065e42a2819c33906f13df66b58f1b88921eaa77fc3591a553be62458efe9d0b3a141b44eed82ee0cb439e4e639cc641f2775c1b51d4537e61748df89bcb0cb43538de49dcb0ba46c94ec985e64072756c6731e55398e356867321da364436d4e0b8ce6453a35acd410d6a3d726fdc2fd19fd37d63ad82d88fcb1dac3f287b31af2115c78d406b827e01ac6634def826a3b926f2c2e71ac936be6418bed04a630c26d1c4eb1923173c5c5c6b3066e1b823fdc4e90ff643725a5d0c308a636bc24b8f36966b0ed41c24b2b8942146256cc59f0a7e3b3431e85991346125c3314049809607b4024847e951705dc3ae499f8796267a153c2a717422e2c59a42a795160a6c1538b8295172cb414a8b2a950f002c0038080950b2a145a78b4b03ea2d32542ca8516f6062456b4a85950a062456e81f515b12a165ca81f5170d01f6005800700f90e2600c838900bd27b61a487de93930b9c6d149a9837239da0cec1370339267e2a0859c8847108c756498b837e388a4b6c4911bf51f5e08f899e8e830d5c58e417d82fa069a382c1c11c451a3620e90788d1705bc7be816a83f307e41058c06885b14e4216842e8c032b1c1db8c7a8a73128c24f842e88eb14fc346865e87a7003400780cc832f184c30a8c9081a7001c06940c5800a0034096906c81370ccc83a819705ee026c06281bd1cee0df44a889f713da244c19e835509ee04dc4fd86b71b8e1ffc03b84a51a361d0421289f487870a248668d0c832f06f403b8cc7027604fc849915b02d603140cb409b818a06f403b809b0c96331c0b5813b078602a409643c3813606f403b80c50c96331c09f813b22b605ac0cbd125000e04b204dc1bd00ee026c098813d027604fc84984e1032e24a408683ff020a02dc1e14197891606f403b809b027e04ec84984e1021a0ffc08280b71f8e04f409885050f5e1e140cb89151d5223b21e1c1771dda142204dc09b000a02a400381bd00ee41d489240d38132450204dc077037a0314252816d025a3ef404d851d037a386403b84a502da0314096800d03da003c27080d3023e0b8c1e1848b07a611d46f243d391da1e9c67483d307fe109429c857312290f0e0de8077094a05b408f83c3016e042c08283ff01421c1449443c389c201dc25281bd02da047c49487d702ee028408683ff1c161422069c1bd1c3201dc252816d0136147c28e80c5220e150c2c3853d0a7e1504096800d001e07b4300868b0786034c08547d79bca11644e440d3a0ea034a345c4a50ade0f441ff8fed087211fc33484e105c6262c4aa460189fa2954300868b14f22a1c5458a850c2225b2345c4c9097e0ce4371409b837a386403b84a502da03144d481dd01360e7c1ea83d107fe15842b782e309c204b421c89a314aa255429cc66d1315026e0de8e1903ba01dc252816d018a441c096800d001e026c1b78fe10a72034c7314539837a01dc06281ed094a05b44d4811f0b321e9c1e983ff0fae11d60509124813706f404d8077094a) (ReplayFast.packedGroup 6 0x29a45bd4f7b850226d44d04d758a9235d27b1cce908993c560df8f609dd310dc7df4def846208444a24de7846208e46ecc03f1da9312621b8fa6984703dc8634b1f845245b2012c02520a92c4e2ad84370a7a3e92234c03701ba017a233c46708d12bc61248b1e84b32bc412c8afd04ae2c2a12cc26d04b2307a578cb13184609546244ae795ce0974132824b17a52b9e5738af1048e2c0a573c24d04be2b9a6bdccdf230636a26b1c1770d4e358a6adc51d0a3e180a64acc95186e0a8460d4d23995a2e2a67ec00d001e032a18cc31b0631039600980e500bd2c5e15b82b910c12c3e58b8b0e95d72bac67e8bd704962f3267ec25d04a2307256dcadb22ed31660c08fa087c702e41f1438d871a3e248c5435f86be310a62bcd7b1e2930fe04780f507de46d23f2c3490fc9305e1ac916481a7023c069453b8916379a00ec01d0a7530362418ee8980b124c6f743d9880a0f620d6c3570359300e24391a88ff712543fd4b358a662cd2045c25901152fc60dd8dd896df19cc5b743db81ea0f6a546c0f121e5178e24385e288eb18e423a4a2f89c228ba534c023151909f613e8a688b77027c2dd44618e92148c67e406388c2018a2c1d1090b05110e242844280db001403647e98cd6421a2d2c49b1f2d022e2d2808a861312243f44235861208d25f1c4eb1ef52f6e2748d5a978f00b40944bc58462058c1194bc38a3a149433a858123e219925e0c4e11ec52b5e0bb89ea895f0b143ec836b095e2b0e3b98da702f12af609b8d22956f007c7994ab3824622da3dac01f012603fc055453b8a76315c3da4ab18056415c7fd8aaa8bff097c1328ad6843717fc6324217842e086c5ed820117e1086e0fd81f518b1085e60b8c03041a2f12101c2031562086c10b821515652ac61018ab117fa0864606420384062adc0ff820115852ade1018ab7040e30fa101c1fd040a080c55e4211842248445f181fd040a2f72108cbc123de08241088c0497832f0c5e08217178d48460fa81fb242149562d880b4a05b14d48165253894a01cc0b64eb78a423ada928ccab08fa36c27d5c35301923eaa927c2bd06560da2926c0751ea5492e0df912aa49304b4008813f0fd945fe099917ea48f11f479552458cda04d43ce524395da2512774c1231dd112e625c87a8a36346c47d55241866a1b727adc2f71eb51e3e1a3878e9abf0cb46af513f838639da822c34f0cde41147ca445586860cb46b888050eea366a1f3c3e7227d066e05f85f106a211540cd523f86863c1a755c5911d551b0e3618e4aa47b0cf47c94d8b995e101c6c54b4d83c62d327e9c13302ee3f4a6c1c2e71b053f0e0c08fc2a47706c409e8e1897ef2fdc5938251186948e66188c4b049a320a91bd061136641c27cfc4a305f23e7a8fbc35723ed3d8e7b18f92a46b08541018c06a38706c48e152339af235c2918c1231391360e19f8d82a347122c8d1516f845645ba917c48d1f89133e1a890588993133c264847ea45b12fc26089a2a0df131c837501f8d66407a915c4ed1b510ef609983bca4530cd419985d6a44f040405845c78b9a171a5b7c49f0d312c9663d8b6f03122c926ccc54d1b3148961bc838101ee06948784f038c2e039c1634a8d844e42e206cc0d915192f66096800517b12bfe01e8a8701992bae5848aeb048e2bfa467c4991e0515de2bb88ce8b7316e41218527059d190632082cea447082460350dba1b63aa241ec22f107a08e28e1c13d2385488619a8fbaa43f2ef45368b8ca43b02441c04d9385ce364a376c2b90dd9486e2c886309c0b1dd41a18e04a4331dbc6c94491826a124244fc2e705d2227a8d3c6b3234d485e0958b66a42b04c4778449180ae1244173883902a147e617991f88b2f1ab42cb4f7f82ee3dfa909c2f3131948460fb8c3ea41f181c631520d8bc646a43cfc5370f3d482e1f68606a41306ec66045db884e176a65fccbf0315481e174917a9ddf122c09b8eeea40b3b146514eef81723bba901c1371f6e4572900c32d134124463538910a3ff0d0409b8eec8fc7121432487e28ddb387437651fd858a2e8a8fdc12b16a9146620d85189bb3376474150c98372432225acfff0f0612d47a4454b893e381c210858f1afa13a434d84790a9547e61a28f389e6b02ec202839902663cd44b65161883a46427eac9cb13610ef62488057077938d62728e348a970f3c8c3854b1fa933c66789160a38f0b9c7085143a38e1812367c1770d9d3a767208d0120e200bc74e44b18b1e12c2691c1770c6e348c0cc44b1894e0b6c23c869b079e0f5c32c86571fa90f6605d83d9228612c28e9c6750afa1a82664c6750ce2474a351c47d195201ec3518cc8a3a718c47d3862ea23304d488c4aa9956e2ac40fa8aa888ef13b421a90210cb2373c34d8d1d0a8200bc23b86750ce2455c2948e8f23a547de0db837e9e5300847944ddb89da126432c8dda8f4b06f41c0406b80ee3864035816b02761e927adc1bd1eb547d60b88075039547ce23e86ad22ea06041ac91071de21be419385fb07a642228f8c4990d4147be606820d17f947b60de837ea3d71a5c3d351e99d5e166a8f3c1bf2191479624690a3826a428a781d0210cb213b45e88f0289af07ac53685690df506b60d681ab08fa135c78651e38cde2a2a8f0c5250b39477e3f3900d0db9399e2728e669b6f05dc6db4e7b9982))) (q (q (ReplayFast.packedGroup 6 0xd745828002813f2a4c0ec40838106027c0a88335038606dc36e8b1d160613b4513415182a20b8c45f809f0106063419a922116061b7425f84c109da192c78f819b013a477c3498695183e437c3da825c82a30cd41c0409f8762070c04189da813b44244b54083866a06341ae809d09da020c36e819b084a054431485df08ce1bc41c0800302022bb48ef809f0b22198a233c5250afa198a0a8c5b702a1066e0c6835d0c5a1f2468c810702122bf437f4151963a488404186dd013a13b40a8819a8107063404e84ed06ba020c00185cb106e119c0ef8cf888cf17140c6889a813b1acc37088370d661b84041818d0b8a05447dc8243013a119c00780070dc217142e586df03be332c1908373112e296c2f18de1086a10dc8e98e5087630cd4041409f8a4e226c4d8408386fa0e040c685c5106e090c04c809f02121094041864b09da2c4436884da84bb097472b4151866a0542041c243106e0dcc00580070132020c0824151a4420ec40c6815109da233c6dd86450e1a1ccc6e6833d096e0de2399c9ef12051c362e2818d106e13b421a86b30bc7090c0038b9b217a296a0a8d221121a0ec441b8b1d091a3a441bc82e30c9604cc0a886090e46336c7ca89e282a326640998e0f1e621ce47fc8dc31b8e27cc4a7815103fe45721d8c18d07622c1419a86dd0c8a0eac386862d0b6e090c68c80070bc51c3619a86dd06ba0ffc7e6833d203e0df467081010dff2bb400145e393622bb44c343b1960a0ec226dc007013a1fbc233866687634904270848d0c8a0ec42db862d07fe14143d68cc30bc6136a378c64b0d2616721d8c3b109b70cd47dd8922876319140918ed707fe18b40c687c909c2048c09a8e55009e3f6c083418d86ba1afc12285cf06721b743228fbb1b462c745c5824109b613b451384f10336123409a86ff1246048c2f18e111b2a3b5c72a87930f360b8c17783ff0e660de4316833d0bba063447c921b128106366bc8123086204d433786f10f3a12ec725803b07620634198870d01c91bfe19c85cf0dba19141d58a290dfe0d3c7e683ff0c62495c4f843ab826638ac2f182e30f260de466d923c83370eac46988810ef2234492b863107fe107c0cd88c8875722dc43f866f090610c427886450ef204dc7ca8177069e1cdc39c805319861e0c1ff84dd0c620eac459858f114d289e3228a411182244c3228133231a1cdc66185e3144d290649b8a4111b605dc1a5907f0bc5307e85f862892d725ac4788f3911212fee316855b0c612d7627686af0caa1b7a588c7ef001e001c276900708a6125c5554b0589da2c0e19a906495f338ac4574a938afe3a3a547ca8f040207fc5494a8f951e086457c4b0195222bdc1038b1095fb040c8b7863095eb21e445b88ab033622ba12ac25516312bc660f8b5d03122bf212cc2590497092c1248b2084b309641308b05052a2bd212ccc2f052a2fea126c259049a2c041258af0960309346168261160509361318265049a2c025f2c00f17c9419e88a89449caf25145d18b8d039e08046a68bb8839f073c5d14bcd99d6075c01181048da71b5c3698bcc97af109472b4bcd8c861dda570cbcd15c12dfe25391d31a7e42145f54b51801a00140964ae1a0ce2f5a178c1d705e243ca2ffc629084a423212ecb510bfe2dfc12e8ae096a32de45a88adc95d3032485b4ae795ce2ba2713c12b1c4d45e6011904d13621a6a7eac4ed1bda3f54915445389da114a681c24704ba2c1a614d25d17c12fde2d586211a052ba65fb8ae904d645e2574cae904a62bf25e6cc2917992f9600480b2979b2f341268be4a4c3336c89b525f93461672055c00f001202aa92ecc2504a22c6292dcc6104d62c6267ac00719e92f565798be104962f52010c15d004204a292cd15709b1495e2be8d3ea42308846a65067a0ce30728f8c091047147be752825f04ba2c9a6e9c7ef22ae374a37dc35506f916666a583550b3233b433c86faa0370d545d84fcd826612345e04e158906385264ec05711d505fe2098fcd1939033601e80cf019a05fc80d807ca36b181c6ad81128f2b20b442a8795106546a68c1916f0d3533ce2928cf29e7f0c7479f8322a31723c41a8897487ab14fc1ea51778a4207728b2c73f100a346a884c34b11e143ce0de806f02d541c635c8d429eb70d3477c43618d720d825ecc3d317b13c560df807509420bdc7ad8f15027e04ec41e802d1f8333040964f5383723512726c2fd1ea605ac09e81ca9c871ae41934e1d856e0cfc7264ca9856e0d1c70e8ee097672ecc1b14c5985d2390c3444b9b84863ee40c284d88b1b16346544b3388e23f0232ec4ed0cb916ce23885b31b812cb68388d251a012b2e17389c91b8648622e1c35918b114ce01e83ef01f22a521c2c60f0b85006e299801b07091e8e30787a2952b026406640df81be2b2c59980dd1735037e06f80e101d22a5206fca9d01be2cb20e8c53104260742870c70f01c9175628e85d4a18f19443214fffa2aa1a627f9cf33000a3fca7a4cfff1e913c9e6258b47052630425d3c0051e4d2a7e5c38a9f174d1fbe00387eea10f429c87050578932415432d8698a0ab150429f8da89ff7336c3d58ed88f7313843dc4ac39586366a7dfc1c917593e9e339849f210214fc3504fa5892a341a7d0c00d03e13e5e0c98c1096f7108c0e24a9f8ade081c0fd8699153e) (ReplayFast.packedGroup 6 0x48bc4e140fd841209fc05a85cb071203f4064841f020e0e44264c02922d90e46064841f09920e444c140fd836e03f48b78aed05120bfc37f438980d2032420f81070b9616241c48221009a3ec21c4c0c9083e041c2e58591041206dc13f80b507220e242fd87bd074a0c0c41e4391848a0ec47dc8d1907f10e262e585890b22032420f81070b2607cc2b78209036e09fc34680d50f2602a484985e3072200d41c4915f20be32823c9c9911312263c44b898d068e484c29d45e3841206dc13f841f0bc51bce19688b48993032420f828901fa132402646d38f4e0ec44a245cb883e18c2104c0c90411119e69f86dc84ff032476e40b5819202d4104c41f041209e6085801f021108d64ac888d128e25441738da4816b03240d8818d046a107c06a80b50676091423385cb021a01a4083827f04f2424c01a85e30472164c79b838998e631d45628be7076a0e222f1d21b0605172e1718467031a02d419d80c9036208d420f868d021a01a40838279015208e43ed8591067a457c65089c3137a3be44e2446788ce0b942e5404d8192041c05490931e4601322e5c467019207cc26481b1031a0bfc05a833b0b9607de0fb82108b9707cc0d883290192107c3468bc704f2041c01180110fb642e4063833d098611944ed855f9b0a2762233c0c903e606c40c680b50676107c3468467178e09e40838023002242e406384c308ca157c4de88a50c3e26ea2afc2eb1149119e06481f3099206c40c68466899329b402587bc88cf07cc17f821103e60bfc0fb411b83ee04364ab8959111a37944a340b58192107c19b80b504863ee42fa83f8816b0cdc0d8818d08ce03f436880110052107c19b86d1016a20f41818591023608ca05ac337019208d420f868d05fe13242fc85f514da178c08680b50c421e9c34d84b992aa2564446894709722542086c2ff0d662b84318810d24ae161469c90850a523bc418590c68993032420f84c888cf0cdc06481b1031a107c0838069209e297423384c99ffa1ef4185847907461b4c316446785fe17e42fa8467021a2bac4a281f71bdd119e69f869b0c422b9c37f42358192107c2fd83591ff9082606480111e4641ac063418d836e3eaa086c2351941027e359818d1b75020e04181bd066a119c1048627013e043441b87a505ee173c3f384da813f082404183350f4a0bec17b809f08ce172c2ce855f0a4a3ac4037816102b605a491684c90cce3942104c083066a1e9417b84670b9e1bcc10481bd0afa395a379c20908ce173c04183350f4a0bdc3f38cf88413119c2e78083066a1e9417b87e7106e082231cc49b086a3fd467d4209833608222efc6f30c7219ea233c3350dba020c3d282fb0f2613b47f284670c62107c2ef8629163a182a3c9c083066a1e9417d84670c62107c2ef86290dc242c4358860a8bbf1b7428e8525160a198a233c3350dba020c3d282fb05ee027c2ef859d160a119a399cae71bdd1c3629091e08dff07dc4a246f1837a0bdc7b0409f8106109404f82fb0961027e04181bd01362f5a041c09f01060ce42e7828701521b7483789ad0d662e2c19284ed10a242e487781012435027e19a809e8dab172c8108dc1005e3af4555457d9c76413c082409f813e15f401490bd13621b720f6c1ed0da3001400580b2895300e42aa8fa88413251425486d118be07ec1098c0704122afa368c20d041607d45668209183112a65fa8be1043208045568bc9041303fc01f811b9daa18ba04fc09f0106046c4da8209012212a2325c069046512a604f811b010626d410484a9119e0c12104c3811bde192c53689450c5e109475c820917ea2ab410c8be08c9708c411c803f1daa4122254c35d00060e04325894517022ee41068ba28237020c08d8ce1095241bc12544a9823615340ef802323be027c2e284a907020434325821d0c462d747ea852908d611b42b644a9813e046c2a681df00461b5476591df000a33844d981f30106183406a86bf036e2c7418e8373046e3b5431783ff083e03ec25486d115ea09647a88ab916c2052461c46d1930a263c2f88c6289530d740a882c70e9e1d8c1988b47051a12a225fc28f16bd12a6617829b167109665698a9102922c2212ac66323a614a208dcded0dba439c08d424b8d660c92112c15118963d4458c411ba3be351c36e809f08a6192c1c0869b038606dc25482250236001485e411b81063b540f8862f0ad2107c3598dbb097e13042638cf1064a046c0a242258dba477c04f823700e242f20c6c4c70649027e2be809f0bbe020c0ef92111f6200b4126862104b22bc412a8c4a82a3092c6188261160d027e0a8857d031a177c1ae800309da2d740ec809f0afe1ddc370418da09a0e040c6810c83ef1b44104822503ee310c0fa8c0e83ef07dc91146d197ce2f8410a81fd155a08945e445e3928a083e1048be717c208545564209841e2b141048abe841f083c7cd457d8106136e4c1819ba16a066c8808c4a833726741248be082a3020c3138151020203fc1c0818d0336419c1d8cdaf0762136c124826317a5136e5ef825717950ec66d78cb504d22b420cdc15102020e0431385df0c9615fc2768fce831b08a453341518c4e1b742128083049a05441c08693031a08a4182418d8dba0e042ef818d0c961bc44a28561039d063636e86930bbe13b43708a93060905463138083049a)) (q (ReplayFast.packedGroup 6 0x1a2c302832d0fd21cd442589e907b2274a3cdc6b91eba19cc2fd85f70be6468484f84fd1e562dfc4f7868b85b618842c28d7d17d6129c1ae8b7f1dd2181439a81cb175a0c3c2778de107c2001c67a868a8e77003409d8f908e6b13bc17f86ff061e37841f08007014e077414246ff850643e414346058676076430286ff1a322bb2302c28307621bfa293c6270c42475477b436582461c9a154c9dd0d9a0aa4293817706ca0b1433986b90dea177425386050d4215bc39a907d07fe18743cd87ce8e6b19cc39d460582ee0b8c87e45278876137448643658a4e0b8c3c583648a4f149c1b286730d721bd42ee84a708764204350856f20e21244302884b20fa0ffc15c861d0e6a1f3a302d19322c2450a293c3650ce61ae437a84a70a3a147c7d38fb30c0a0b8c17e9161135205dc29387d8935313ac32b86da8fb342743ec4527865a34ca1b2c6730d721bd421d84dd13520d9458282fd0a4e209459c91610a4a2bd259cc4a70ce620943329189037e2dbc73b859a960b137433986b90dea26a45828527a326206a1b2c4dd234219cc35c86f513520cf435f832d160a0b8c15c83650ee21f4c59c85250a4d2ce62ee866516de15bc30e83ff23222072582c6730d721bd426e84a721021a8433290710a4f149c3029161103926a628e851f1f4e181417e8a6d0572458458288188e77453c2ee91a1067a32bc66d876b0e761f4c09b82c51dda18747368411142e42a44b244dd894e19cc27e813d219a06d48618e1f1352105426084c708fe069c1e28bd901690aa615484dd1d5a2ce226ec2a909ba0d7475681cb23fa120c27285070f56336c657881a8e9b0cb442542a993ea137436682a9162e0d740e58ba2855304f458b835d094e19cc0c083591dfe36c48d885dd016e2dec721823b0fd20cfc56982a90e9a1dc25bdc4fd226611fc1f983d30c812d86172895092d730e462282d517fd137626e896b0d9a441c59cc48309ca2cce28387ab19b632bc493496b93ea137636689db0906139428387b10fa61edc3ba87ad1986129c33991070d723c948a7833d0bba2ccc15c836b05c61a7435086450cae15bc6a18d5709ba25ac30e811f07060ffc2068f5907a2271a599c48309ca141c3db87750f56336c588ccaf13de2b4a582c1e3180d1cf61a081370e792c0e8dd880e93930b9c4e48e491d352bf6657880695eb149c3024af1865a2b4a366cead15e11b0e1968123090e139409a82e7139239e4392872f1ab21b0c3664af1921a46bc4544ae18f6e1dd4569c2b9067e0da2565c3411b1927be19689188fd30cb44fc4759890e048c565472785ce1c9c4e44491857247fa090c5cd0b1218c2087c2b709260bcc19f81350cda12441b58e1d123a1dac3b7875b0f0a370c17090991392428c0f3852d0eb2043a031cd6b0f5e370c3c287ab1af21d6c3358493069a04d417789ef1d02301478482dd0fd218d429681210d56018a3acd1cd0eb12b468b29136959b078c7238ea88fa30d648d8470196f61c023c5c1771a5d160e14082410b050f9630d87cf0fa21e2c6ac8d4f07c92ae61ee85bc956306f48954a9386660de2548ceb30e5905ee0bd828294b70ad462f4a4199b60d447074a3f945220f21e7c3cf073e182a2c3c5cd0b0e18c2514c0052335289e337875c93e70ccc7dd49f1869a2db2269c4c309a61b7a4f5d0a31fae44624e5c69b0ce219923c8c0bb073210143c849b182ee20ea4d6c0a315c9054e2088152933b104c89e499981ce14220bcc4e102f1261e05182bd1ce9261603d8e4c92d701dc83949698eb6391a4a7cfaf06ce19141948cb6924747cc7954903867e078c17287290ed61dcc3ad8da71c8e141a469c32b055a4472468ccf9119f20dc0cd48c9837a11aa459c35523d9220678d87a88fbf332434d47a585f61e923edc2b316cd1ef61a887de8f6b0d1415c89688f37336c7c744cf89c2133a3c9c66d05de42823bbc9eb097641b22fcc4490fe1178e1a985cb869a31e22d9c33f05b901361a1804c8abf104c7b844d5866645d2266d1752301062e051818a89730d2c79844818bca3f22235c34b203511969238caa87931ae41c843a585762e8a1c8c18109fe0d647958b3319710c6614482811be2434217fc5bb0631082627484951f1a415459641a38bca179c51f411b862204362dd84d881fb272c6bd90b908c9031e24a90111be22cb205ac4a1036a04f40b64069915a068c083802322e101366b587b70eea1eac3ad82e7026a19bc8ae836b052a3bf2013c41f019203f402681a3021a0b8c13f8209004e172c0db80b500d2041c18185910466046c0f080c90b96107c34684ff0bf607c441b80050286031c1d286d10fb6130c26684d309aa2ac42e785cd067a418c2d98389064a11fc164848105fe22bc379855e85ff0bfc4fd8de513f10bfe76c8df50f55068e4568069020d043602680c90b9603f408680690472188408dc7bd074a07c2086c069045d013606485cb01fa08240db827f016a1a3417f804d0bf618845368391021a12e473086510eed013620f80c9036e0bfc7fe87bd0346012c02683911295013620f80c90f7a012c026847908d60fe41ee84d3099a0f2417f84ff0a7a497c73e811b0d39009e0948021004e041a08dc2ff24ae046a026c04d21a5172e2fc8e2e809b1f9c011804c87230844101802321a50e264e288a5137a) (ReplayFast.packedGroup 6 0xcb426445f79bca35c4402877515e222c2287c05313c50d966f288788543014c150832d140e27e42418ca30f561ebc66d8d791b86143c2fb8caf1a360d922fbcedd036203243038bbd034627fa2c4c6ab2419143e1a1866f24621bbc2f288de85430a841f1c17707c60d246c68dbf13f10f8e56589fa85430a84272891b12262454241850e86cb24c449e852712750a861b291c303523b740d88e3b0192181c5d68b8d177a0c341508b9286cb0d941f144378bca0d1c35386ec86cb0d9421b8ca3026a1eac45b9233116910de21b88b7116a22bc293c343206110de17384370b520d0c4fd450f85720f661a38e8486cb0d941ec43e3867e10dc46f83e311a910de09184870e4d0d9621b8365090e236226ecae119450f661ec84c98bca0d1c3764365886e293446c834306c910de35388db0d861b048e343e389063f8c6c282e711c10f663ac88da80a7014c4ef438d866e37fa187c33f1b350b6e19f8ac285830b9469942a98656260a152c33f056239a214fc177055a1cf214ec34102ee0cac4c342078a3a162486241878146061a0fdcb0d162a0a9457b418786b202848ba85fb1fe62c8c583829d15f501962ee806481bf048c243833f0e4d02a627286091aa2300a032c0651b6102861ac8cb880d33cac032c35908fa3bc202ec35903020c9a029c2a90d9a014c35c8f5d0bee17cc84f86731cc601745b782db14da01942a290ed0bb2344c76d8ef702c6131c050827b00d102861928e5900d31e9c4a5406588761b3402984dd06ba0aa435c867300ba2dbc84f8f5d14da0b6c2878e630bee468492584fd0c621084032830d067601a405090b90a9a29a40029155074e41e415880a797062e741038a9c81430a143d3808b803e2a1c05640698d72029a032c05305521b3402e86310842427c21d84dd0d723d74536867305b62dbc2878e630bee177492584a709fa019487c90b9201a15345348287000a455411d83a720f2468419e86b90ce6029c1588b01153e0cb44f7818707c63a9a032c05305521b3402e863108422dbc84f835d0876137435c8f5d14da19cc2878e630bee17cc92584a709fa01a471184c1098e1cec665832501160a2411f80ad003e0192045c0b1048607ec54387a680d31b34339843b0552014c84f84dd0d723d7453682db0a1e492c0b180658f4e029a02ec50f0d6a13f433984a706ba10ec26e86b91eba17dc2c78d41086e1cec1c685270b0a398c92580cf0bba468419e909f0c1a1a2c5368605210218f4034830d00ba43e405080650d720ac40534065961230f460e808b188101760a384fd050a028402e804100c9028635c82e5014d017606786b90142029c55482b1187a310402e8b3a814f23a4414894d129205dc3c840a19686302c14f8c2680d3051c264823f00d243e48c1916f02e204c40508c8318fa2b1c592805d168d01a60a38289015a1f1400f8171026201a4050c32d13de27a44e98db7109501a60348c6705a63042034cac118da31a4635805d1681014e15486cd213e468419e83d905c6129c339868b0d320d7435c8f5d0bf636440508f2b14da17dc2f984fd00a6151462490ed1a26029c85c900d14d209ec13880070012295c03481cb01be1d3454f40a785c61e9c0b1816102b6010423f83a724a633dc08e80110bb208fc66783291b0a276a050c6d31b0a2542029c0a902ee0aa41ae86cd0d723d742fd84a70ce6427c1ec868b0d32364479585f70be6468419e84fd087618c41ff80a121f242e4806854d21d229a452b91550e6a072c0b6813100a62794450884481430aa4366835d0d723d741ec84a70ce6427c34586991b2202a431883ff0fb205dc79591a114da0b8c19e84e50876029c0e587cf061e0c3414280a10f362ecc76882c110890c3e1448a9f01420c3a3ecce150fd11e6e18786d3865a255a187c1771da22542053c63114da17cc2fd84fd222e1b4c3e7879b061a0c3c053479b8dfe1e6c14447cf8676395c12e8d1907611b4e0b18e5d0f4e07ec142830d051107ee19d924281530aa4366909f0ce63cac1ae86b91eba17ec25383d90d161a646c888e913de29b43e781fb21f242e45348a57015243b413d810703961b4a054c2a906ba1b3435c8f5d0bf6129c339909f07b21a2c34c8d9103f615348aa8a6921d233a427e91a10bee29b479587cf0be610ec05487351bc6072c0b641fb85521b3484f86731e561ae47ae84a707b21a2c4748a6d0f4e058c1588b9d16f207ec5c147cf91d227bc1ae833b201a1e9c0b186d385622e52054c2a90ce63cac36686b91eba17ec253909f07b21a2c34c8d9113de468453685f70be60cf430684fd08761b4c3e7830d061e029c87c90b919d21534534800514ae45541d390790e6a02a41588b99173e2b740458b8e8153206482185e0814f18c435c84fd050a409408080ff0152029c27783e11bbe1364716816c8f9f3cac27e86ff0f9e0a2485c854d000a295c8aa83a720f22cbc5c3829317291f3e31884fd204a1e6e08080ff015213bc17f8e2d211d1b4e4f782e306ba0cec80686d31a322bb46c289008da71b4c0b18bac8d171ae47ae91a114da161434986211c9e0c2c18a86dd099207641d889a1128a0cb45f68c4b03ea3042264c28309920a1a1ecc6b91eba17dc2f985fb2342427c33984fd08761e6c0ca843b05b618842c28d7d17d60cf41ae8b7f1dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x103e3588dcf0cb2126421a9007022a3a3c6e089a30d310f8e1738994853b0cb4503405380a6277a0bec11f1a4d042e77d810a825b05f401340df898e372a05ad05d1a3624e2029c0df016a16242878053121a479c09684e51b46260c14e8842825b04b44864255865a2782096ccaf0e7e20146b889e080a7143c02980df016a16240968255081e143a12ac3e3025a0d240bb84a708760d743378caf026e1cdc39c872f1b8e1094194832b1312173c648838d0cae19441ad901f200a0b2412082dd05c60952212c4e506ba063c08f842512a22d843ea4425894e0bf47b48f6d08fa47d21f1c3e30259103e1a48a58825b04b44928ca30e6a1eda1ecc077084a461a096c8e906ba0bf47b48f3d0c8a04b40e58f6b023e355c489412d85fa3da423e84a723a6164421d8075047208dc0b8802d1f4204b21b1c2c112b10aae4ac83450d1906a633a86710b8d069e6f2893482df3a6446240b581be014c2c480b503520b8c0b781a713c6328c70287b68353014c06f8589035202d212ec5910d4506a6253816f027a278c0d38ca30f6e1dd438f8347249e260c1c686451aae047c0b8804f056e0da40c480ef07fe103c25889c6834f394c4ed416f93c6394c0b781a705fa06a20d3ce53034e06a64228ca30f6e1dd41528828834f129c8e985911ed23cf40d385cf066e1a8c3148631085217d423341a789ca215c2418835055a0cac1ec416f93c609fc8e18edd1c7602dc0d4833d027a394c25384ff02de0b8c0d38983065636144c1832b05c60cf453883630ed61d2c4f285f122d60aaa0d3c5cf19220e34260868f0d26445c23f8ce70c5105be8e181b1027a129c91d816f1e9646a428d80f916fe1714316825d0b6e0a1205ac58901be10ec293813d036a387c26381a72186106c7a190c917b202d47b68afe8d1b0b940f18c088a4f1b0c029868d0b4e149c4258ca30f6e1c7c3ba87ab1af2162409e84a709ca19bc1a18d6f0e521bbc35586a912ae17bc15b830f05fa1b3408f818902e2013c03d80ef081e274a293cca30f6e1dd419687090a4d169e3f488450b4e27e2346c9fb109a281c19684830d1a446a25dc3431cea12ec1b44709868e366a361c58900a606a419e89e313b640c44f046c183c625d22c4c5891151181619686a70c09162602989e31bca16222f6c12316d517a62f485ed0e111156195920081bf277406f86c300a61b0439384550bca1e441a3907d06ba0d6c6439185169202e44864791a326210a22ac727232611544264727a0fa35141ae81c5083a181c39382b90bca318a393c43b02562acc15c8b668d83037c361907d00a63d4c15c87911ca60ffc2f282b909d613943938d1b101a200436087d31e162e2a3c8ce53156610ec90b46c38f361e4402986c3146e120c2729015124d1e6e3cd813d094e1e4402980df0d8628dc65187b70e3e1dd43d58d79068e1afc272866f054a35bc37786ab0d5217bc4a986cd23860bf408f8847223e05c46cd804f00f60624077840f139d1e6e3c886c319461ebc6e1868b11611e463618a2a8eb30a6c4d3473d9a5a48fa361c50f0d86276a39ac77505491c963378fc880e301c441e471b9a3634b45694635824622c226ec1230d16062e6cf818a8993451448644558d660b1472984eb094e115419482a90dbe1b8448d86570ca217246e0917b05ca0b8c841895888ab0b147299145123505ce09f806702e51046091880c85430b9c6dc40ed9c9635ba06fc455146a115406f84dd0542014c42d8a3901da24640bb8ad081db28e442d82c522a204f40da80b7082203b471d8b8303c6255a076c2fd2226331c02780ec8823112438d40ed858a03b42088a1688ab132402982a110b2115450045a7856e451a264c4c90a1d156674c881881bf014c21880df0b4e293c46f84f50ab1162627a84310ab304d4243866f0d161c8c3ce834305ce1d6c8ae8559238e0b7431a8725198635e427285891add169e06f85a711891b061a182a913060da44c384bb8ed612ec6cb45a78542037c02986c10b4e0b14393c3430ddb1a2c17388388dd7053405b92148b4f13d42728431102a121c345813505ce471c1a1866f0b4d1b063ac88e683170aa40c5898281bf0a84029832d01be1b0419688e110da1a2c1738dc30ede386a06fc32d086e037a369c32d0d833794553914681bf0a84029832d01be22dc09184871391037e19680df102d137602982a109ba1b044ff46cd99461eb466184830da51b06150805309ba1b0436689f9082613947b846d39aae1e7c22046cd90ca1b0e78d8ca28d83014c15084dd00a628e226ec32d09ba35c48a388031b4e328c58b45278a4e211235ace99103d137619684dd148e21b4651868d8f6e1dd418744dd865a1374518463d85ca23da302c2e51ac905d61a4845908ae06640ba915281a319bc27a8f95026e0342240c8e7235e250a150c2a10902014c3028a0713fe18f468d8803100a34f43ba8b108c7b06fc34686b48903014c3028a0705420d0c337848111be46bc345893b0e461a346bc8f0714791206337805305421b04240863c8d831a340dc86b58c0e068c15c8ba08d17121c918463d8cde0d0c27a84e5086222242438135238e48c417385a78e461c943ad8d790f3a330c8ae82dd0dd61bbc2ac86350b4e4832302c50f1d3217de353832d1aca17dc17284c9124e470c4a944c98d4e) (q (ReplayFast.packedGroup 6 0x5f46e78913204200bc32c8499034e27d40bb81cb16c20b0c4a841cb8d6605f44fd83411b9e408408f865909da126417e81cb06520cac37189891be217246928dc119fd072e0bb8d27095a0c7a0d3c4ed2012455c14e86b306ba0ca481e417d8cb213b424c86731a563d7c356915920ae1a6436f85ab1a860c2c8638528827b04f403d8053034e095411a890d02fa0d740e5827f1b5a213480c884a84ff13840bb909f1c16468453685fb019e0cf45c687b3166e0a4c1b44235921a05f43f489f905ca0f4a0d3c05300f604f40be81a704fe138411a832d13fe267442542359b5a13841ae8caf0582349c66d88471052047c3d58985061221020d3c1a713de207427082db1229069e1ae81cb103e47f4498417d82fa27640d3835d046a0f820d3c9d902fa069c4f7835d046a0a820d3c49906ba069c3398e0b226212c48eb417d82fa0cb44f787e90de627fc42582e7068212ba0bec17d05b20c742708177195e1cdc397819119b61eac4cc9144863b0d046e6880c85b305f414ec0ed115d05f6492881b10f213841738e45122904f618e807b0d1a04f41b282d907ae05f41f9847d00f2493408f84bd065a1fa482089d282fb0a741b1847d02fa142492643d786ba01ec346813d05b20d6c18e83650a1e0f5c1f9c3f309c240643f282a512ad0fce0bb8b611a62289c4b943d7869205dc24c807505fa164411c869f0c8a194c3e589f909c2362435283d7065211540c18fd90e4a09c426f43d789c21f941a4836907e61cb43d586370a0e047c24483d713a5143e18e807b0d1a04f416c829d06c601ec346813d05b20a7418e836505fa27ec2708caf1a4e336c08f87ab07ae141c24489d48a13293408f84e71a4d137e1ff862a897b0d2455e8669069205dc4fc84e71baa3b7a0bec47d09c205f492644b18932196c2c28698863b01ec346813d06ca0b64489807b09c227bc25884bd063a18f429388f6897b0d1c48d44b193de126417e891b068e24642c88d610c8a1a7c33480791bd61176244890a86cb0b641b243f38eb211721b2c36507c30f641f09019234a22d21f0ce6f116d0f661e989f886cb069c4f782a192360d9415043d780ee163c7ac83d885430a8444441a79106069c49b42d986ba08d416c825507ae13840bb91a1067a12643d9836705c63d9c73586531a810f5e3f482e5a13e32bc66d876b1c6e257a16cc35d046a427c8d0833d1c1627bc16c84e111d20b9429342d9893223c45b08e3703c61dac3ad82d90592476472742359c1612648ec9130827b01ec346823504fe24340bb84e109320f5c1a08caf13fe1ecc5998cdb065a0a9424487ab1a66349c4a989cf0a120b8c09e43d782ee13841eb832d07e60d143d983e1054a3afc4ab43d782ee13841eb413d823e01dc2ca83ff02790fce2708d8b13d10f864e98137091210345e0431d923618144744183863a060c19143d39d3227ea13fc9f500f6249424889f8846b01ec11a827f07a627fc0bb84e11cde1bcc1ebc3451ab90f4e3da8e6f116109fe11a8915096221fa11ac9f9124a1fa424880ed11a904f67ac83d681db0b9c699407b80a601ec22589d8818702c458c407b80a6030c03d89d909d2387c4f089d90b1204f419686a709d2381c1a382350c8a03b211ac4e9093e2cb482a90570d3619a489741b187a632ca09ec6d30b1103b62738d5e80f704f4061805300f61acc4ec84ed0cb23a346e7811f068619bc6d580ed05c6376c88f40ed868603b41b4407b827a030c02989d90b4e06c44f083430cde13841968d71228e36f43028deb10060b8c2448da70a120ffc15b8499223e20a4420859100f63de46be41b1818604f42d381b1009a23120d8c0c3027a0cb46f29147056e203209ec05313b2112c09e832d1d5a28e209ec053018604f44ec850f036213847568499046a28e415b833f12060c3c74289670ee612242c88da71432137c03d84bd144908d67568d83118d06c6756885c827b014c06189d9027a217451884e105b628da09ec499086a13fc1ae86730fa236c405b85dd036208d409e847f072e0fcc51789db05b628d450f84df0812241a11ac1b1145e276c6c182db118506c63398db10bba0d743e880b7093210d427f81b1027a11fc1cb83f3145e216442b8853080e241c28441b190ae360c40740c38b12030c7a990c9032a17dc4f040c38b12014c4ec80c3036103b63b5876d1af21cbc07641b1889606c41968235238609fc4ab89e9054a19bc39e42358de606c61f08235238606c468f833d027a06c46c386b10d4619bc27083671b561dac3b9811f0eb6369c74485070912391c0f1895c8d6336f4351c2e30fd908d61f086a3046a22d2351c8b5068613846de8d5f1fc60b8c32284890e36229c458807919fd08d61a186e706ba181411a43e18fd222bc8e181b104fe347c5b0833d06ce1dac6bc866f1ae21bbc2f88a3a818716240268181028e014c2c489d9093210d427f80c306520cac3f489890d6613b432c8dcf2042136437190070fde00bc2e885c9022a2aac6e0872107c1030e35189d8804f030c01346a38cde0d0c1738de51b56047c6e789f88d1b014c4ec45c58f8a0412225cdcf0cb213b421a84ff03021acc8d386df0db60cdc67186d50895162675689e28a4f0d9c0f182b10ed625a4742450f9d5a28c2258cd6b0f6e1dd46c944259bda1fd21c3c38708a1) (ReplayFast.packedGroup 6 0x46a173c1b51ae50b0e0768649090a0d6a150c0ed090a192433682e9067e46e208dc0d913b1040e70f882081b303b41ae8103023646fc06c860d050b447c1a4411b850a243206cc0d902363a1c27481031ce203b417482e701b2046c74382a082370c2408d810301da0d7416191bf108d0c2606a80ed05d2046c16182e7a23e45ea161c11b05430a1448a411b81b21acc081849509d210d427c82a1220a368c2d2898305523f5431c811b04a7028c421411b8d662c8457986d7164e094c08d8b06850b46dc081c35d09d2040c380828505ce0b0a162c76106450b0e25884e90206335c4238309050b03b417484e9079222dc07684b1203a22c2081c0ed099222a4179901d050a03b426488a905e612c406c849509d200bc1ae82c509be34ec2cb85110606040c63b82c312c1137e07682f31efe246a162c285099203b445482f301b212541ae81c51a76246c162857113a90a1626488a9096203b4179901d09d20f2407682f31c660a1490c44c989622772162c81b058a2132075c3ff01d512c607682e901b20d7401784b0897b3ca43fd44b3892a13a47fa80ad0fde2f6a258c49509d214448828e831cf610d427c81810d66368c26c8303244e260c7ea85bb15d512be1328f0289231dfc48b445585d220fa21dc5630bbd0e162958384886f46ac076441da0f603b2204cd8101d9017635c805c83a3005c0e843f38ce2431a1f4c0f1156d09d613a925487cf139460143e380322cd21f0c7a901d900be33e802e871f10ec1c743d7813248921dec4e30fc50e9e1a38fa287231a4c56c4365892649121b1c54516ed0d2690380ec868715443d1431d880a0ef20cbc4e715ad03660cb8cc081af178406b80dd01b10b06274849505120a0c0499126834703b417482c0832f0d8c1a181970542212c07682e903460c741b1819706860a841a4885f0a161daa18ec363063a0d0a04ac095224d068e0d189e2868703b41b28391032e1834274849519b21dbc3ff82df9ade12cc33583430dde0bcc1b5813509ea124c3df923f0bde0a548ae875f0eb61cac3c087e11e0200ec84c9163076614b416f436586c6068c1c88365128613a424a80ed19b21ce4657436586c6068c0dc887301da0e441b2819685830d24160439186c623121b2c60d021d0d8e0d180ed065a24444f142c581da124c0bb8789069219148be89aa83470b140cb8e41084e476c89181a3036a216c49580ed0cda32bc09b8a2323ba285a0d1c0ed032e448c33e835d034639ea162c2c5221e03b2162c197058a06d44864341968e0a4c62542c58d7213a41ae83911cf5065e0cb81b5058a0d8c49d81bf068203b21b1c0ed058a443c0cb81b5124d0d6e87f87eb05b71dd46fc42c5832e06d40df82db06b60b14076920712550d6e076882506832b7c903431d836a24aa16dc32d05b60b140cb81b509910b6e0cb81b5037e03b4887881c850b1e144c08f170d05065e076819705b60a1418e810f11bd0c7614280ed05ce385c47342e781da12542748cd90ede3b92142c0ed065a0b9c1428309821e03b2173c32d086e278a142cca911c1068e21a84f909d2060435c84d90b76402c02e419781da0b6c0cb81a3102a21ac764887283470cb416d819701da068c07682db032e203c76489e28347204c43682f30fe5065e72084e90372108c20e80ed0cfa13a410480c7050a181c4ff81a318c6065c646429d9bda48da142c28510fe0a744f14285921a0a144f142db89d20d7416d83c903890b6e07681b905d20b9c0dc82da85cf0b9c46f878b11110b9e07684e9092a336439c876f195e0b96772893a85b703b4887887f01da0cb4274849519b246f216cc1371b9232ba161c6b9092a324c596865509d210d427c902b047208dc91b8a131a2e348a160d20322f60a5439242ab90de3a6443842a1837e176a14ec32d09ce05dc1a487cb0d4e1914680811f1a410a1619684e713da3c5c3e5427f848216f212ac5f504822ae211ac4090be20f9a0e5c28d186105f60e686b906b206048d89251195605f432785fb02862e2454a828b1721069e1818c3a82fb0d645cb413d949624cc74c8a4881db00bc4ef407b981e0a44621405386b23152017c05300f600bc076813d13b2069c32c864502fa24343e589e082fb13e424f8235086a069c0be90df1c82106c2748e071982072c347815f20f2437400283a70aca382c4f141cb86ba072c1ad82aa846b427c4f1417d834e194c32d817d1259072e35c8f5d0c4a3d9a0d3ce9d07d21a6a0becd8f1c1504f61ae8e7b13b103b6017868d00f603b448689dd092204f48ca8234827b12440be89e081db00bc34684e900f60d7409e81a701da072c4ff8caf0e7e20146b88a0081db072c0768235995e1cfc4028d1b140d03b61968e9901da22da0e5c4e9086a13e41ae8673234232f482b8e410e02071420e81010b5a0bfc1ae81cb13a608d408f906119be0a1419d8f7a846b32bc39c8dc3224a23120e5c32d01da22a20d3c701234d04f603d890c805f04f4017868d02eb126432c8e3f09da375c6e786d50d661452017c07b027a014c4ec81a702fa373c0e5890d0d6600bc4ee905d02ee05d2017c17d02ee13846e79021005e047c32c84ed09320d0469387b314020ca41958e6d0dc6263c4ac8df10b922aac6e08dfa8397047c0e58235234a22a211ac3e3116d072e1f18878834f))) (q (q (ReplayFast.packedGroup 6 0xcac156835d0fa202ac75180ed05d2310c0b1815f02ce0282055c2450b86305c84480ab02062c2a050c35903021ae4327835d00ae091408787d1055a13fc0508f2b22ea11c433b805d059e06c405585fd07e219746ba84d913b22b9c08186d91bda2c3a087c33b0999040e0518856810f030c029832b00f603b40178103065603b4174808682070914538835d12460cec17483011871036686f8c0680a7014c03d89e301b20d7488380ed086e115488f833f081103661ac910701b2248c76983370bf63cac2e181b12111036688383e10f6e1dd407684370e9a37e2029c07b00a6441c061c05713f5018602b89da80a701844f1833f00ae2c5c029408781da015c58b836d0ede1e143b5875b005e0d7458b833f010e0d64081408792ea2b34523406180ae03b403082e9067e021c08d836a810f015c19f80ed05d219b4194876b0ede1d6c3c289fb0b860b2416e8f210c8a015c4c4838d0fd1018609c80ed05d2021c02b80c3131201ec19f876b0eb603b433680d91a3e060402b810f0d72193c030811b856e2112030c33f03e6183461d8c451802057c0b181e716c62aec00a811b00c21c4c3d0817d0b2627320bec1f3189e2f142bd827b0a56314208dc66d0752123c62c856f076e2f1466f8c4c821f219c15b8c548187021c017835d067e030a081c3011875030e1808c70810f015c1ac89fa80f7040c08d80ed06ba015c0e4810f010e01ec43b832b0185040e0768103068e05f4469810e82fb0d1c076866b00f6015c017889d113e14ec24583e10a2e43fc204852d0f561d6c6bc8d551e1217ac2f78111852a1aa408840d983ca0362090c3e10f6e1dd409c4103805e03b402b81030656030c090414b87c21edc3ba832b027337e4076412191b60ba41ac835d055a0cfc0d3410380f6015c44e83e10f6e1dd40768df90652040a08dc14b01da046c0be83e10f6e1dd40c3817d07c21eac66d812100f604e4405417d824201ec02b889d1022220c1958dac824304840be418785d20afa0bec05706ba073423288da8237046c0a5c14b07c21edc3ba807b01da05f4405832b0f8d05f621b814b81da015c03d889d10220cac05182bd05d2359425684ba827301ec8dd88768237046c09c811b07c21eac66d843715f904e603d8057113a220c195829e8237046c090c05706ba073423283e10f6e1dd403d88a3102e0cac187411b80ae0d7446d88d5067e05f203dc07b0236385c076411b8236015c1ae81c900f61b9c1a3912c8237048408783e10f6e1dd43d787850f5635e4076848b00f60d1c77c83471aaa177433588b105d222d42e7923f129e046c4554121821e03b403d83a71019046e2618ae880f701ec02b835d032a0724076810f07c21eac0438cdb1605043e02b88ae80f701ec02b80ed005e0d7408780a9839202a2087c337020703b4017835d05d20c0c45b835918e20d7c63740d982720b8203dc6f300f5030e3d482db0f6d01ee076802f06ba0ba418188790302030c19e88b70d72193c03d40c380ae0d9c638877306b2369c1f088da81530d7417490fa80af03b406c805713b247e402b81a300ae030c054833701da03641ae80570152040c8df89d9090a22dc6ce86451eea03b2081c1030c1a0a1402b410393ba015c0548da301870aa420e4057818624340548e5301b22764076812100ae03b470b88c280af02a46f4805701523a1c06c89d9114e21046d184dc80af02a46f480d913b202a407688431152414c02b81231b46062c0a540c3815213ac061898b0206043c4f180a909d6030c211802f0b2e03644ec8879024623cc0958b72821f030c0dc80a91bfa278a081c0c3015222fc0df8de913c6448c06c89d9086202a474380ed10f2242c48784f307320d94391868a818702a4061811b1b46043c27582b70572040a08dc2ad1305043e061811b09ca02a40768da3066e2a9c1748123061219146ce82b9021e21b2075ceb70ab9030e19f82a105520da43b8871d0152260c0c384eb01d63bac40d80a3018503ae250891b109a06d48a880a30a2602dc07542a1867e02a419b80ed023612144f18d9d0c8a19b4174891c830f0cfc0c3811a838b02c4590418781da00bc1ae82e9096e061c5d28c7106b207120c3c6ed116d02a605489e082433b240768ec10e46370c6bc876f05bd02a607680a901b20cb43c789d8815303b4054812106ba46fc183412181520a845038eeb123102a6054818702ee0a8408d80ed068a04dc0cc873919b6370c3b582b11dca237c2138120856303b424281231cc9048608d82a1032a12041a28177026e066466d876b0e72371c3c280ed090a1adc6fc866d05d20b6487f889505521a241648645024215bc6bf862e830f02a4150818701da046c8fc881481530d2405482a1030e046c15888c50542046c076868b1b861dbc16182e48563205456f835a81530a8408d843101da0c1c1a4912305862224174892f06b60ac409a868b015213cc47b872307060d946a3839912410d261508a38860f061c150884a858706e423242a1865a0b0a0c3c2b70692046c4f182a1125603540c38adf1dd60c1c379835b867e1bb2183ceeb01da0ba41b6876f1b863b0445a4187856e3bac23283c90a1a0d641b086b906b20604327806901aa03b401783070242061c4d0430786ba0c1c1748c4285430a8408d43099aa6118c71842c38586) (ReplayFast.packedGroup 6 0x4060808bac85bf150c67742c5858a341216ec1e903d6002c82842db892a03f20b2c0b90185055e0b2815708fd0b663298d1c85a714948c442c997861a6a162c4ff235906be77181ae8587156c2a1859c82df05bc11c42bf8026017a15ec25f18fd0ae6074823c856f03cc1c042b181ba08f2156c3a90ef61c3c00d80e518f60f1c63e42a99c762d1a07bc0f7175902061378d18807b00f404042a5852231e418a82d318cd0a8629980f4853f0a5464287c901e909ae3728b4683170a2c61840af815e30c2080c163039903d61498b46815f0a2c608405784ee040200fcc4b003e03fc6878c310316312c014808f01ea02bc1378c310516304461f805681f3183c81b408181f20202129c0f31759094614d8c84840f337c30041e7a2de0a220dcccdf18f505f61f78cd0821f100c50e4101851e30c2061c0c310fa016443a40c380aa3272030c20103ea07fc640806117d9021e145828d051e043a02bc28f1909014e0298245010e051c0a5818f01861fbc6d98056818704040c7814b010e014c0be80c313f605f4061802f137a020c4fa8dcf13ee19ac5d681b71362244a080c14b0372014a02bc245164204041228c830dba09ac02b4101a1ce2fb41288100838b04a48ab90d6831f052c029818f010e05f40dc919f1f7609ea0dcc24504a607120c7c14b010e051c029802f137a079c061812b0bda26ea061c245053a030a080c7571861030e24a84e91c8233042138101018505be00f8f448297021c029802f031e0cd44e289bd028e0914017816f025626ec09181b9029624247a98207107d06e60a389c106060bbc5b4416f8d6613ac01781b90896373c0b789088373330424a802f09f2051c12289c106060bbc66c8fb5121206e441f8a632381063e029824506760a844ec80870246063c4fd8147025609ec1a989f0831f091419d89d902461394243814702560a9409a8b55038624345b38177031e1cb43988cdb1b863bcc0a680dd053e2132152c1bb16a90a8602989db048a0cec66081bb121a278c74c89e0853f3a64425428583fe2f22043c08713b509ee1ec8912834f403421281d681870914061416f823e052a043c9e300a603b40d3827b02de07040438843156209142eb8bbb13b909ee45490751219079e12280b103ce2c82103c0a301622b520f3c02f0146213a061caed136a37c466e4087848a0354043405793662fb2029c9830186014c02b89e303ce081c4fb83511cce27648a483d8840f014c02b80c313c6079c335820713f21acc0bb83511076399c4fa89d909da46ca103c05300ae23f44f141e783ce081c199817d22922782103c33302fa12542748fb519b2277a0f3c4e70f7a047c09189d91a0219140908a410fe1030e0298057015200bc0618e990296047c09189c303cb373c4dd40c3828e00bc1818e991386270417780c2837f1ad443241b5836a31ba02bc05713b506d68598c78829705dc0da8f190e5a392a02bc05300ae069c0a541b5869e0c7a0d3d0171151061e0e190688297052c4c14095886a02520a5c0a91b460b5c09c405780a6015c0c3816f0296260a0c3c05300ae22dc4c7814b83820ccc5d6406b80d60f4202bc0a9005e3a64506405380a6052c02b81871226262419c84ff028e05f427681a7096e408432c8bd1081e1b7a0d3c14718de11dc17789f683170a345a3418793060ce40be8495233224320bec14702f9015e0a58053005e26444de8909005e27140a38057025626ec091833716d5015e225802f13821254275802f1b46015a0a5c05301da052c4fc891313f626240c5809112a2061c19e8f570e0e44620d1c6bb0589062e3c38333131101c600281d300e1061e19985ca82fb276409585ec829f17942f889e6829724340dd81472412389c4ec4139805e282a02bc9bf19b21ffc68d405380a6015c09c814b00a6015c08d413980a622bc02bc02f00ae053c80b8138829f127c026919910f1015e4c18057202e00bc09cce531211015e017805710f60ce444584eb1b462e2c44285e5190a181c5fb910319aa320202bc04d0672015a029c053005e264444b907511f504862738d2880a7048402983330272052e83a89248273236c2f188828243014c08dc02f141101868b78ac680a7014c07683330236018444388891116139c337834d175a3b7c63c81c318961ff41b988070566356415d88751a523aac442411b8666015a076c02f137102a60178a0e80a7014c199805710f201860e08bac80af06ec5d640538cfa00bc0268053036a330484b82e680a700bc484404d914a00be01780ed00a6051c030804d0236015c1ae80a882370f843d5875b01da014c17981210652170c164811a809b01840768053028e00bc1ae83030cda013208dc66d026a16ca026c05301da0f843d78785213215bc3db87751b861eac3ad82f3009a04d419f8f01054a0b840278fdd12b104460ea8206821f32147cb8b4682073be447c405380c20f843d58cdb195e040c195806107c21edc3ba87af0f0a03b42458053005e0ba44f7863b11f61a14322838d1dca2452081c12100c1030e19b8c6e8157437c60740a1891e053a043c0b1135901ee24d90de80a7014c03080ed05d203b41f087af0f0a122c7d7866b0d1214b43db87750f5635e43ad834706d6355478485510d560442029c053029601ec06191070186014c03d808700ae)) (q (ReplayFast.packedGroup 6 0x1d3c38a8193168e004c62580e319060994044401b99060054000805b04423204295803d1896185410f8ac7043a07cc0178c85008a0e041bc829b168e007400d8b2101aa03ec13282c718fa1d441dc87c301f1011600a800100b608846408c830c52312c30a8138807f321401ac29b1895005601e800100b6005401a8567007e34541aa809106f100fe0228bec806b005402d8c4b0002321401a828905320a6c63c8b47003a487201ac001007a312c642829b04d5005602d81f317da320c625825f007a00040308567008a345476a819300d200d401f8b47158e037400a81471f7d01160f98c831896097c29a802f0c1a064c5a38dd9008901860178bed1906312c12f8991051200046428299053631e45a3801d1759016e625800114da321414d82a8808b2b1c00b82b0803b03cc00e403d98620004625828f190a04640c98b46803f15847b2401d808a0694872401b834a44a2000c00103e6320c608805b1896021c00e8b2100363204295861505262d1c00f803d00c1006e6418c4b1642099401781f305262d1c00f822b04522b1c1bc829501c632142ad83551a2a18342c98625058e31f466f875118f61dec1da801a803f312c14480e6803b312c608801f05262d1c07b8c4b18220074119401f9896320c00f860d0c22185c6428c7d0ab605f41a040af848a090a00fcc4b03e60a4c5a380af17da007c563822d07ad02be7c18229056d021e0578c4a80b700bc6088c83000207cc02d8c810a56312c30a8087164209941498991168e0a241438061029226fa030cac701c6004c0304087989630440838101010e09bc1f480f48203041c02d8c4b182200041188293168e03c408041498c6214cc314410780b6312c60880010466021c137829e80c312a41d4820680b700bc6088c830002016c2c885811896041c3088617190a31f40308b2104ca26440f382868233072c62541078002016c2c8813881ef09bc073c7c90371016e0178c11190600040f98c4b00c22c84132899105120a1c1158ac701c60a54642855b00b61d4425782c718fa18340f3405b805e312c6088c8300c22c84132800103e62644144822b158e0a54642855b0026038c01c822918de074c0ea870f055a016c48f8147029218945d68b6b039a07248ab8129020e069408c83de80c3312c6088c830002018430686110c2e321463e855b05262d1c0be818a80c3312c6088293168e018404382531f05021e0c58c4a80c3320c6088c4b05262d1c01781f317da097c4c88283003e2b1c11682a518dd007e29a825f005e005c14a823d190a03a463e8625003d00f611383d6803f156c0be4015802e29ac8164001805e320c6088c4b003e000464086150402256c00a80610046021c4a281d1050e039c1498b470a6600f464283a90685039e62582011642320c30a8c7d01ce0a4c41680f7168d07466258c810402251400f802f190618544ad801506020182043cc11003e00046408015189608040178c830c2a256c0308023048a48e413281db0ff22c82030cc4b0402320c5f6825f128a0a2400ec291052631e45a3835315190056625820119061854017895b0a561554563801d00c2251414a8c85002a2c8414380e3002616dc14984a9168e0ee43008c7d0a9e46147068d48802b080400a40619896320c122923904ca2c843fc8a5e803b2b1c641852b189618540178bed03a2097c00b82b918f900066088001158e45bc0008ac71906312c1798061128a2fb414482f305420ea41e5801d18f5000600f8c4b00c2320c043800118fa0a5464282df07520f1c63d82c31642038c15f902900350b0e1798061002b0c044a2400180720184179802f0c2e03a44b78295058e32143a882df0e1e0ab41d4805f0002005465f8d6a810f320c62582f300c225145f68283010e40b41d487450efa0a54642855b19de150463d83e318fa079e0be80f483730a5464240878072312c6418bed0506005c81687450e220a5402f8469190a03a45a3855b02fa31f200fcc4b1906183400f867d0372320431886290aaa14ac10082930af22d1c3d08755010e14cc0c54087989608042aa802f158e07440438c3101021f24590824501c60b1a0dccc4b190600bc2c782f300c225140dc8ac703ce312c150c51b01e906e62c7806105e6183414a8c850c4a31f407482c70ea21d0c3bd902d07c606e45f6401f9896320c1618c810c6218a410082e505d2007c5908265128a0a8414342e9989608046418bed04be2514150828285cb312c1618c810402320c29585550c62183456381d105d2035488b8cdf18f6180417242e98c1a0b0c64086310aaa312c10081d1158e00e41ff8c830a5629fc540802f05d22c84071801304ca20bc41584a9058e138424583b30ea2141438787ab06ca016a174c02918960a4c5a383011e6507465638c830a56312c0178bed04be005c0e88945047a1d1c14480dd0f422d1c2bd83db0c010b0e6258c83005e0ba41618ac7060e0a4c5a38c8318960bcc2ad899f18f645bc4a28bed051200741d4851a860f320c62582f3128a18b41e68293168e00f428d802305110b0e17989450c1a00e414a8c850c4a31f407482c70ea21d0c8168bed05860ab4590830184de062a179c24504ca097c5908a6717d90ba60308c4a85cf008c85c42e5803212a215fc039057d0b86766847e83b307640eb851f1135) (ReplayFast.packedGroup 6 0x330c3d5848d09e205d407389bb1c7a0f9c07d89470706351c4db404d816e0132064c0b70a0200bc1c440b7810222a404180b713c612347e28063140502de0db8dd108e611bc1a984ff06fe2ec45d182f921be0a445c64027883e02dc23d8141004d02de0648d870259020604080a9016e04e2073c02f023e048c0f240b79efa00bc45c8081a44206dc270818106a627cc0c68fbd035602dc06081ff065202040738106829f19bc1a69196820f181c0a78bbc81cf35ac07387aa8103181c04088e1020e266c46540818c0e081c47380811145081e1a689ae829f053c50040e78892278a040c2af0b82039c04088cc83ff16e479f41e794da299431441db83c60d3460a41d185da30aa0bfc2b31885045e1ab8378821f0cbc50a87af0f0a1eb46ac848b09c2192436383850d0103be246841301de05fc0c486ea80cb043c08b8064839704d43c940458b020b2201ac2ef006900f601e8044839313a416d41b98d7a09520d2c0210701066e33882d8832300845f1418b8d5e0fca0bece2d1ba504a6924812882a310e439d414985fa09720a1ca8f1601027e19a809e82332f0c7c54117816e34dc684410f8c3a186c2b785bf04723d3c144410d9c7607a40a18ef0820f0d3447041018c0e238444988cb0be2304a07dc43102460f9c3ce83af029903e61758c0e81d303a44ec40f783d607da07ad1ef24b63a92079cc291a062f52074c4831f89039e2fc913881cb391c88d40c785d6396a05dcc0d13b100de27380368103179c20383e480c3125c1c3403782f21eb43978d590eed008607680811a9603b419a80ed0042020401b832913be467c33089d9227e3c740798f150b3e25844f080e7191d0086076833501da00840e090770cc227840738bbe80430204076803709f2018421a8e4119821254274837506e21ae404a86f70df211e433b8fa5174e008420a83ef07d60ff40638209210e136419983110e6500863f78435085616d426c8117200e00841e083d50cbd018604080ed1e3a0ca44ec80f313bd00de03089df006e03b40e08f4320ee2764040924b224602ec242817713ae210c4e381370cda3d2205dc0ed01023c74074833311fd00de030808101da03a405d80f5006d01860768081093e19cc8d080e51c1500de07689d900c202040748f1d0652243401b8333113103d6660849509d2467c07a4061810203b407b81c300c2444207bc67d010203b407480bb1e3a0ca407989d91982125427480f5a3b612f41ba837106c214742909055210e08e40f583331bdd03ce48680f3115103a604080ed1a9603a44ef80ed066a0204076912306523524856847101ea22a40e0924b1e862cac1ff89d71086021c4e340f58be61ae412284f9028e03cc4ec8e4109d2467c14e91db0966188c5cd8ae681e705dc71289e081d302040768f1d121900de0bb91230d9e00dc3228e3505c61cb48408cdb1fa62882073c9d90c92277a02bc9df138e243442188a900ae275a072c37106de3b6c31286a081770ce44c1408f9f121c5c34d408996aa2ed45df408781760e6424784f7026e19b425a878c81031404034c329029501862368d4880af0e6420284f3092604cc05d8f35063a1e3433f84b48093121c091814c807f2a440c84039953a2e741098b78806f04cc0bb84e50246368430440358cda3ad200ec3130219005e27186ca80032b1c0008c4b006a005c10c82151902188464282990369005e00e80390552007401a8c4b00722b1c12880dd006e183401780010c46188463e8c810772005c3888753058e0a3412287bb186100766258ac700020124642801d01aa038c5908057016100760248c85007e07cc01a860d18962b1c017800100d200746404049807e064c01c403f806a312c01c8ac7168e09445a38c4b01ba00fc64081f30c1a00bc000862318fa0ee40248c31106e2c848b387110ea60b1c12287ba80932d1c1468c4a807f0004310803e806b00e401a8e3b009100d601c804918962b1c01a8c8100c203540718b21011e02b401491f080c3312c0008193190a184c10c802f003b0a3c618908b00c2091400e8bec8093312c5a3825118962d1c01c80010b56159c14b80870c0500d601c8561009200d43a48069807208841118d08806b321401a8b4680930004024822306f20d545fb40399822312c0dc8c11158e01a46258089190207fc3068039005e00043118c7d01d20ee41498b4701ca0b1c145875118621c3c41b80808113000431081b880d3304462581b9182201a41a08ac7189607fc01c802f0002022464080e501ce31f4074861907720b1c817801681cf0a44043918481cb09143e4819b115a0542044c0010a7a16645fb40178002039402f8b21002e09f45f6408181ca2c82034c1f3158e304401c802f0002312c6ba806918fa03a414a8c850102022464082330c320ee445682c7164243843a84089989600045fb8291010f0d5463c4081800209147a34069800235d46258f27182201a411b82e3037200042d591851c1a1ae437b833d036901a66258001037216ac1f78f3a80c309c4845405b8a3a016a024c5611a1a14f42cd84a30b562c4c81a8dc10091016e29185d8808b1004515403d9422043a00ec531002e08f200dc5b10d662e6a00ac56d1a7d00060008c83005e00f400a8c4b00b607cc110821f19022b1c30a801b01022c8413280e3058e)))) (q (q (q (ReplayFast.packedGroup 6 0xccc7f4404f8d72013a040c29318a9013e040804e83972d4c5d5818915c5071616b88e4835b449c18c41ab9c524014665823f001202b4032854500bd06766749183217211340048ccb1c5100ae24d8e29005611440938c9921820192015c19d071600ac02f419d815a01942a3805e8327126c67491cf08a238a409391771931063624c8ce920c61144263865b217200246658e9482f705c419986c482eb25844aa89fd0aea27420b8c1771be612346df88b682d7078c1a58c1480c3167c2cc851d00c10536177896282930fec01e8c8b0432316a030c5991a160182090ce091fe1017e14082890482174a008c12113c6276424184e10022141c02f80bb121905063d58cdb0161048658e805080bf05dc93087aa8077014402f82fb017600444ec848309c2141c3d58cdb007640cc19e890d016302e40ce403b8076014419a805f05f6129c8e980bb163a004406a89d909061384058812103d6477c0a48cf90281052606a80b111d23d54811412f97d6463c36e403b8076014458e801101761384074c12f124d01464ec848309c2004428387ab19b602ec0748051123103a64ec848309c200442838ec501d1050680a898e81d3276424184e10a0e1ebc3c2805f017603a448d83551a96198448b84910c7635248d18993191211b423e8679023e0b8c16a8171214a306a09cc0bb09c200647628506825f157c49640c1882e0502035c2ed02fd017e01d85010176004406a89d9018221e200cc93b0abe250a008c011003201ac58e805f109204a63bc884c8183048c09c406b93b2004400c8d670cc2017c0358483086213c44258849198a28548d183830f561ebc08f8785026e19b474f879d0d021a14414856f075a0b8c7c0406b8176140409581c708222d4a02fc0bb1035006600c801113b213846a58483202a213200cc0bb0022207200bc2fb01dd00464ec8fef13b202ec00c80110106198424880bb0106246402f801712360d544598c89215a319417b8a6d0522306a00bc0bb002e245a008c9d90032017c0de84830176138448b89150c7601ac58e83351236052447480750de20bdc67a8b5106ee20f419e85e5005a2694008840d02763864485406b817618ec48b89d900be06f427084911232140c4858077013623ec19785c1077a1b2417181290fed017e05d8917025e21e200cc9d90176352c00c808300be1e9425382fb0666474c09081eb05e207dc474405f890602ec270814d0a0e21e43d587ad024635e46ac80bb12323d5c71e833d018223a200cc05f066a1e946a589d90176246c05d801910f1017e6a589d90176017c49682fb094e02ec48c81bd090602ec27086a7122a19bc2f2834d00d6269202fc0bb029a21e448c8c0d09c2120c28387ad1986048c22085370d4e017a0a6c0bb1235005e77c86a70cd6120c2708507002e315a0a4c48321b505066be858f0fbd03ee80a886c80bf191c0a0403b9fde276200ccd6b0f5a330c1f387af1b86048c2418135029a006471e8c0d0a6e1eac21884f10cde03ec3ce803b22e6017a0a0c48309c2141c3d68cc307ce1ebc6e18123026a053400c8e3d0f5635e421884f10cde03ec374879d0aae00ec02f870b0e2617a41cd41398256071c5aa412f85de187a096d18305ce05aa094c7990fae05aa087c57314b503be0de906880d70ffc09784071216243c03b839d083201aa073c5c70372043a05ec149215102ee00180ec816f02f411a40a993461e9a032c17b05110176002800d0251013645690f90db900de33a8ec2800741d4001802f114a013441f8501039a35ac3d787851b8600dc8f2894724a21f44756819313820c0c0e54037800600bc45289c5025a000c0178501009a07344528d6b0f56271422489bf0712039c0ba91fa8007013400186b9006e013e1ab8f0d0df217ec0d8908900b900de001874113c200dc45480030d7235ac05b87af1b860d5c8d091e5096e1e140c0864f0396252a01bc8a91ad61ebc6e1800306ae468405b91e5096e1ec43e987b70e3e1ae40c0804d13fa25542098037131a0ccc2e191810c9e02a411f8241057601944b5826f03aa074c0778e0d038a06bc0278db104b20fbc0c48b64816f0134421401b88da19dc683400386a602dc19a81810d660c8489983231152013427f8139017602c400184ed00361b82001c02f13b204ac610812316aa477c5b58ad50006099c5ab4139915235ac3d78dc30f0a1eac6bc8353016e0cd409a8141096e04e47608e81194e30144ec856f0c8a047c2768cd908a632dc24b8547205625820a0c3352292276448285a8827327f468d8a04806b072c0f0803481770e34648864509da02ea090cf3d0b2243142a681df22f200140f88f72821f075429440b7816e2782083c1810282032477140b7816e278a064c23f1e7d030617c8f3d06f219141948120816f48bc454405d80ba13542e140a98362190200bc7a90f5e1e143d68d59091613846628649002e264c34086c7021e0b442a8852f0b461f342198702809b02a401780b7138222940268d6b0f5e1e146e18f011d02013c2b7830306b2060435c802f0c9e080c11b8946816f3ab402640a9809a02061ab91a1036e3f843a086b923ee3c3c78681ad1b6a0c1478f867701823d3480390a708ea192a026c0b7009a02a40648081005e19bc083812d80c62702083c135005e35ac3d78dc30f5a) (ReplayFast.packedGroup 6 0xc14043837306660a9c80b801f03d6413c0f4804b0a3a149400281dd14a603f421a807a81fb00144ec80c516a2198c1ca842f029204fa061c271039d021e00d8b1d0d660244199808722920bec1be81c709f213ac83e849f1b762e2c32b86930ca21a3c2e48e8b030609c407e87a7018646d404240fd843e08b486f40c38f4e3a4c2b640a9a2660b3c004813b03ba11fc0b487a6810f0244182801b0d660ccc0438e290642134426580c30936064c86f837d16ba05640b180a91a45030e00d86b30666021c19084cb09a202441829017163a0df40b390df0081021e00d8091060a405c58e83332266087c1be816302be01040c9844f14aa0e443d3404193b20824242801113f6436c4fa401b8082006c0dd81cc80b3436c119404180360244199804103861bec1148333003601040e1919f13b20b8c02c837d067a3ce448640598666006c02081c30df60b8c02c82fb10f222dc08788c480b3024400d80410666070c37d919f13b20b8c02c808701362ac433084910b42167c5db405993c20104199801b03861bec171810f13c5010600d809105c601041b981c102da352c02c9047111a03f44148151018604044744151893e0ccc0a841018266383c39c8dc312da252207ec9d91e7223a202cc091003613e4020816d093e072c0e0837305c601640b280c3010a03f44ec812b0246040402a8a9881fb024419980fc82cb0164048801b008205b424f833306e60704171815113b204ac09187db0201054606484e9035a33a40ce8da88203048c24384b9103503f62748e4101fa054416040598122006c02081c106e605b41998059018621fc27c849f039620340428101030a106c77b900504e218c458f909b02c906160e58085101a033c0b2c2b3041605941a58b3c82030acc0c240c3893e352c1998e070842163c27490051aee161c31782410352044c169860a80b313e424f81cb1a960b8c06182b30202077c0428059157622dc1a8887880b3016445d420b83c62aba0efcf77220632ec6798e2919fa0b3a080c87f03be04020e5c1eb14ca437c28e86751ffd06160398a7721bd05b600d804103823c420a8c6270f4d04fe5678ac9087a2a62068c073155a07d455a408b904e20941058822810f222c1a6808680e72afc0fc8be08083006c27c809105c601046b48cbd1a960bec24f89d9098204ac86f81e1067a01cc0688f43010a022c73f888c81a303440918f39169e0acc47440d1911e13e486f83a50c6a2d32039c33d1ad2276403980c31e72206a061c81701a22052045c1231e72030c54b4087911622244cb888680e7202479c88188083006c0f08cc113b20d5419e84f901220ccc17183050cc212843828b2b098201cc020808702aa33d45a88c9721d200b406580d70a3a14842a485431f82359c33d847f01163d0c28c81508117482c4bc886d10d6265c43440878122006c27c81e106aa0c142508b2b0e0a13040398041098e13146608661066605b409f813b0196021c06b8d670395021e1378029044e0c92020c30502b6008c0ee851d0a4219ec020915b08fd01ce048801b060a128427c81e10e0a130486f8b2b198227641aa833300e63d0c28c808b07fe3fb44a6895511d220a40438948811705840458a85129501ce18284a109f2437c6608073023e058467a8b51192e08d406580d70f4e20c43ca882e80e70c1425084f921be2cac660866100e63fb41144073860a056c0c28073078a43dc0324235992e0f0a119c81310d60874436418582ea0e3a064c1850191032e06980ca845b134419040c9801e0322114c8e912b23a644ab4227a2ee0b3a111c2b3056a218210fc1eb03d2149400682ce842b08744a040e58566208a068c10f100d006e07280d106a6024400d810d042a25cc1a681e318020acc4f98844842b41d4457821d12a1006e072801b1461039605d80d180360244072802b05c60342106c3d31225039610a801b01220394823820d11f223dc9178874843b44641a687071ead085600d809105c608540688950842b024400d82fb01ca23a44ac84cf0ef225f2072c2e30036085448d892b03c60d347ab87ff1006371c6d380e4842b05dc3ae8ea108ae3fea109cfb70d6d08366e6888c841744641a68dc70ffe3b820d5c91b1eb6245a087c6a71ada19bc3ff8dc71c7103464898a8b07a6115c22f845b01a22932030c49313d500ae4ba88f11d3225ca00dc0911a96043c1aa83331a96024400d837d037a0c1200dc06106aa3c9433b86790666352c048802b06fa171c00d81c680570ccc04883551a963c94030846d060a064c35c81ab005501866a58061002227da104c0110411064e24d819d032506ae0058007217500ae0d681ab005508264b8816b1265081e01c820d04162a820f2c01112a10186048806103c907fe24286870fc21d6c71c891283cb352c3308011199a0d5435c86fd22d6306a030cd4b01220184087d075060901860f2833306aa352c048806106c20df479285cd037a006e0af801b1c52422400481ff00c90186199809103ca126c0308207012223a4087891480c3352c1aa8eb700c2166464c8e2920a9081e1aa86b90122079424d8d4b06662324235816302be1be4792806108f219e433b801b0306130c714824119a2422467e8e0d07ee0efc21741ffa172064a0f2cd4b1e210786199837c83bf0d2c0f18d34839b)) (q (ReplayFast.packedGroup 6 0x352c1a9810d00860d4c0ed404391b61b0407c40198032018401281c7094e352c02182b314ee078c04e4043837e219a00cc061004a071c04080430022129c0128005013e352c27081390112006422c833d1f26336c3d5817913fd010e0128061038e020400884a7004a0014021809f8336474c0f580f7031a0574093916d0405010e6a584e101d23a6402140819096352c035c81b099e2132030c02500d60184002800306a606cc46b810d018d0186040806b000600940d9809f10ca293403088d8813f02040358003004a06cc0028353021a02a417a80ab043a027a055c353021a000c0028bfd043a1b02054c1d111b50206040806a813f0acc4334089800a0de2035c07b000a022409e866d05da2a2c035881e8113009403d81c7002210d424d808903c6027407282b30555027653c80d8811300940e38011093610d400287a909161ebc3c28089000a0bb4621408985da397c53e82010155021e00287868103001408b407b800a1b12024c13300921ce2039c8b11ac621e2024cdc30091019641885591065014e40b88071d322052026c06906ed012e1a6834b126d011e4fa8d631225010e4ce8a00808300141c0403d894e04b434d869d22de32c201dc00506f500e674f8f851d9d00960029094803719ac32491351dc1005e10e8870802b189c1604005802e0054322800500360b8c01c802503863512012d14913b2488400880248073005c788402d965206245ba401f8072081c54d821916f9005e17d801b000a020c04881bd0136167c0ba8bb8802b006c0028b1d01220b8c00f835306e636ec27584ed13b2005c01e8015039e33a40958088802f006c00f8dbb09da276427583330dba0dcc0028091002e026c885803d03ca00ec869802d011100f619986dd0afa087c13b809e8077001400d80170106024404d859f0666037c6dd84eb0dba134c3d3816100ce00ec04f811d047e384a01dc7a7062a0a04078909301fe0b3410b803d1959007e00d81e11b7613b400281c3037a06dc58e809105c600540488333003607846dd8e29000a087c0de84ed02561b74802827113b2070c0db801f002200ec0918b5703ea2d6a01ed121007900ee0b588828067034403981f90509009657c8912803f01cc012821a802b276400888f11122462c79c400580361acc0488333002a173c8d9838d006600246658e2906a60ccc048801b002a173c1c680330012001437f82410d6646cc260904b1b46007c17d84670d261a54347814517f600dc314847f07da10a200fc3330122006c00a85cf071a00cc84d86b3236613b46d1801f03c900ce85c8064803f006c359801523660ccc2e7838d09da007c714837301221bfc11f803313b219140f38da305c6004401d80d7103e0e84431403b809a2a944fb866d03fd00ce7cc82e7179d007e66588510012019200ac01f003600540488bf10075007e00f82fb00364524048801505c600ca00fc3330122007c069801500362c74171830520ea426c82390f1036a02b4020837315462e8c57280e3105101061be8b2302be06245b6401f802a024400f8fc3007702ec4af401f80360054048833305c6007c8a482fb006700cc1b98d4500760272019c01501220bec00d914913b21acc19982e306fa071c27c84eb20fa127c6dd8b8b0c8a195c349868f0b923a2c01980410642134423f81311cf2223a020d13305c100ce1cf83a30855007e3598b1d003e0dcc5d18b3705360a4c90f401f860a411c00f81eb14da012c10f856906421344265907916622e5c14d8bae803f411c5a480811829005600d86b301220ccc00f8e3b002a13fc83a818106a60c141918321229244cc1be812b034201040218009059e332c29085250c7e1b7413882770f4e07bc01940438122007c00a907506a60c1400d86b306660604190837d03420104899832301a638ec0568043008e174413887a70d261a5c3488dbb245a47a2023c6dd21720a22021d13309fe38ec0d88a95059e011c290863f03ba47ac1624041a266021461180cd09463abc00491c8802b0ccc048801f01a638ec00d8b1d2136032c06790f1008e010c0569141048201048a482fb0256014c0e3837d00f60c540c58015066636ec26986dd07ea09c46568539245a1e9a029c4eb20fa36ec71080158d261a3c00a4041a13638ec87880470086033c27d8b1d060a405c02083730152167c043805281531294062910d219e2d742ae87a680a743c484d859f085e1e9c8e890b909a501061829017163a014c02040879ab63f2a029c4350936064c23f80eb0f4d007e00d86b3163a0244199801f20ea06041a98fc3021a32cc1828323064245241678ccb025633cc36e82770176014c11181fb031245ac5ac401f8122021c1b9801f03d6413c0f4851d000a077488a401f803e0bec00d808706e635148a4812b163a024419982a70c0e33cc6ad807b015233a402681dd050e00240118bf7195a0b3c2168565215e092a054c281050628a45fb8ebb0f4d01ee6ad90390d6608fc1208d151b82156c2b2807b04e2077436e86e1000a002434a84c1204d01ee3d38f991509007e00d808706e62c740488305003e40e45368cf31ab63e1c676807b0cc610d424d84ed171632b42b2847f02b605547b187a680f7024400d8b1d1ab633b46798f8714da40e418283330dba32b42b280a90186027a00fc01b0122) (ReplayFast.packedGroup 6 0xce435f8005048a0d7402a860d0b9e412c8198c91071a1304322843f00721a041d6856f0aa614bc2bd86290f8210ec3b181570662000202ac00d006e06cc80b804b145619b40bb813703321cfc40280359d8e28c2016c03703660034016802b002213b4648803509c200442768c9101d100b60069017005600442768c91005a0ce4044833d028205e43d48a32808f48144ec4035904620844408826805b1384016803510d101160068339000a04bc32c8010808700444334037800a41a40064035891603ea016c02d02520b5c433402d85ae21c2015cb1d0019006e1768916801b00344f04017800a0ccc0128054802b19bc4d8400d805600340028017034a070424f8045002a00b42c881112056006c83084bd174e07c411b402d802a00ac0068017000a01140d281c1093e008427c802d086a13a4720819b097a12cc6e2842b0b06196c35d852903a60f7492c8666805b005c002802b00420034022849f034a070400a86c5006e010c0ea801b0442023c09589d90a0200d41438bf7218219940c78b25005a086c64a843d097d00d6002801700560084362800d034a07040dd8379002a276424f8037008a010c0ea801b0442011c35d82410f2e37043218645121a3a6401a4047893e006c010808f025613e48998d99062a0c5c34e82870ce237045fb8ce50b5e0b3c64a850d19fa2c9421e83f908162dc2021d0c50b16017a01bc04500ca28a40ea81d304de33dc35d80ad064a003c6cc82cf0ce21a7201ac91b075622da00dc9cb0d410056015800d002e0014022802106f20cf424f86c509f216547cf90c50d3619a433881d50c8a199429486bb09d2090404a82870b7e278c3538edf0ffa356427386c6801b00dc002802b0042005c36284f9006a044400a801b008e074c021849509d200347208f8b2196400c20d817d0ccd010e002802b00421b1402181bb006e015c74c890c808f001400b802b00421b1401a8111002a006c0448043006e13e411890c51bce08e403680610ad215ac08c862f1e263cbc023850d0836276417f803195122a0c21e8a608037381c24e842109d23fac31881131bce16ac01883ce802b00ac010803501120cf401b8005002e1b1427c856f0b260054115801b086a13a4720841b0c4e12cc17f82868037276433083930035015e4ec8a05116e246c86a8fac803704ac02c801b027d005601580350042015c00a8e4080af00d400b857f0b2600ac0108089008606ec01b80050cc2019414482810c42189c11f831b062a171c321805708da3f7a02bc3f500ad019603f8a3e80c305bc140405989c6281455990f50cda110a01ac02b008606ec01b80050042005c3628059067a278c4ef8843006a01ca02cc02b000a00841bc400d892a10d427c900f1a02003408a8f29200208da00dc01b12ed011e8078d01022a334a00dc8bd0035010e00281a5005500de002802b004207041c0402b80b2010c6a58333002e27ec353802b0b2200948a58913038e41147b485dd035218a2015c0590086352c42289fb002e0ccc6a589f5000a00ac023834d0bca13fc0c0907506a6314c0648a731ab633cc0d185810ace379c11b81d3020e06bc01b8f2c80b302ec0218333002e01648a581c7000a004424c85910d4219a479e80bd15260cf405d8d4b09ce018403286a71bd6416c22e4065800a004424c85911e7a02f48e990c515260cf40cd80bb1a9624b425580b119b61eac3dc80e71435018605d806a80b3010c02c8d4b00c2019405d8d4b09ce1a9c82d80e880cb02ec03287ab19b602c448d406582f228da030c0bb09ce2174353905b1039016619980051fa101560e383808087006400b8005008627ec4fb820d20ea22bc1a680359eae1ffc3c28dc31b8e00d2021c0190176015405d8043035501564268e991035014e48b8ef91235010e74c8eef140900ae15d89f480470d2c4894017802e008c4b24025800a0d4c5494023802e009401181bb00320162011c019000a008c00180690f0d008e0118043002e0064273800500560194549833d00aa23e47f180b7091223bc06088ea8087005c0218017003200ac032904700a6040c47a40539d3204dc05c90e312fd008e00b896500a6009400b80230376016647680559d32259a011c02500a6008c00b80051a9606ec1aa90ad09ae016402a88f480b304d41778e0118e2303c4ec82a31c8238845a240558696053463840538046051c01281c7002e010e001895e8047005c01280230382223a011c017004a008c0d980031121008e011801711d9008e2738017032a05dc00c802b208e40fc419899d12f50066199807a802f0ccc01280190376070400280171a96127c1bc833d00a6010c2a591d3010a07ac07b81c913b2016402a8023010207f455a405994ea2072021c053008608cc17582b51885014e02980438566008e27c8c4314ee437c04e81f7246a081455f8c5f010a01f48788023079a2cfc0568c5b01b62c6200bc025003200140dd81c10d8a018400b804300b10206562808500fa43c42108b4501c231d202cc4f901160bac53d8fad13b2125427490df1c0e07240fb4017838206ec0308017008621bc439849300b1005e0e081bb00c2010c045801705d60e82030c05300c2239c444821311c501860bf82ed110e3a644724037894600da021c2b305d6310a00cc005004a00640d9800300c2))) (q (q (ReplayFast.packedGroup 6 0xdfc01e81f300020b740de800103e6004c7e381d906222ac4041801b0eae001c04c8109020a107c313816102d209d45558a6f08a2276427780310039006e0f9800103b2006a009c013012620dc68c804b8bfe3fda024c6230211011e0008983037a2b6a01ec1bd03e60bec01e84a723a603da022c1f30059010e1948011029501060008983047603cc5a589d90436091c5fc8bef087a2d5a01dcc3716be10f461940398002260c4ee9229055e000419a8c9f18c100a614183b11305005e3f381d70052005a01bc00109b500d60f486d10af900ae03b807514ba05d42cf824e804f07a4005c1bd00020bdc37880750016009c41e90ab1935002e005805c804f08dc89d822e804b000400dc0f5130500661348be0802f09341438982802b005491c8c2504ae318200ad2390492098c61a401384e63f6a002ca5d03ae1f9c6a68029000900361368c60800b09340828461014e050c13082651751000e3f38ceb1d2d000601280190006004c48989fb000200340418e9913f1000e00a8001001a020c002800306661b1400b40038002003404180150176000c2468333000a1b140bd802a802b00040068083002a06f4002807519623da40139075006a006c5014035804e41d448684cf13c5009e0068015000206f4002807519623da4378808309fa1ae48f680410dea0444038830b1c5a35fc3308447088a04940b98ca5012e3c1200ac015006a00040068013010627e44578951003227ec3539119069a1d7c6e38d3d0ffe383c0a7891313ca06dc0134035801a00040418015003202ec01a891912ae22d450382eb23c500d605d8019002a00140bd88791236087447440158002005419987a4802b005401a8001001a020c00989f8806b006400a80130002001410681b706a6013200bc0bb006e22d200ac001001a020c19980050d8a02ec0098015006a005c528893f12fa37dc8f14017817600dc00b4035802a0ccc00286c5017605ec01a8887042a23d201ac00502f60ccc36280bb091600ae7e2891a802b00040068083002a280c006800101060ccc00286c50176006e245891920ba281a00ac001000a06f419986c500760cf427080bb002a245c82c8a04802b000400281bd001a020c028849b02e607a419986c500760cf404d80bb002a45a4267801b11d1005624580bb002a133c353890b0aee23a200acb8512b1004e000800503860692006c00d006a000400280ef08ee276483481b7008600e4460891309ca13dc09184310002003419c8005006a0de419e867d0d7e0354122835d02ee383c73383ab00561cdc198801519861d943b3801307ce1f7438c85370c9a18cc3b4808d014900d6006804300720ce458e8087006a290c52582d7126500d601c800d00860ce40438913007200340218035163a19b44fa89fb136222ba021c001000a061a01cc00d0672021c0089149006a010c58e8045007212346b587ab1af202d201cc039110d0116270894102422392021c00d00860ce404380350916417403188788087003458e8035002213b43d487af21aa22dc50083bb19b2125c4ea4035801a000400280ee805b07dc827820e801b0ccc0008005233a003200ac1771e82383a006c02d000201040e181bd001a352c00a800d008200040de81c3005a010c6a5803513f5010e6a58042805b000402081bd008a23146b587ab1af200b40238d1b1275011e0168041000206f40228ef5118900b60068041000206f40228d4b00590116022922f001a352c0008041037a05c44964045801a352c0008041037a05c443f4015926a2914526801511b1010e4418e9911b500de5038ef5123100b64a1834b005900d6353891322fe27d2016c8e71b9a250a015c0491c1d005e46c88e70ef22222006c001000a0de41c081c3037a006419e827b0006373402989188007001445a817b10f1000600680011a96452400180370672276400b901709d606ec6d1812b1b761914015887902462d9c15d891480570eac0254017800200348a48d4b000a00ac0128017002200b42ee89250e4a28c2016c5cf0c5a18a42c7842903722dfa015c017000200348a48d4b000600dc0d9802b0022244a015c047146205dc89b873f100a346c5154003801a00dc001802b09d606ec6dd8645000200348a4885506720eac40d402b806e000c0a381c70176215a001c037005606540dd81b3000500ae000800d1a9600ac80b8da3005a201a015c0010056207c02280028057000400691490d66352c01b80050056173c64884c3038e010c3928b7f0bba09fa015c04300220b5c4304001805600d4000803700ae06ec494800d006e06ec275800500b2206c6dd864500a901660068037037613ac648888b100e22141a682bb0bca054c43e9103241d015e00080168007201c001881080ab0bbc6888c4301c6037458d8b451452439201cc1c511b900d64ef8001005600343598035007213ac0c88dbb0c8a012c65382cb0fc1012e46387250bca230a01cc195038e00da01ac00d0d6600dc7ce84eb032236ec322802d194e3acc3f0402d902e0b5c4094001805a000401b81b3001a405c4924001805a003480b8a2d006e05dc01581b3005a003480b804b026e066439f8805000213b46488a2b0cda00d2000c03702ee00ac0d9802d001a405c025813703321ce433689d9086213dc2428783072e13943c287371986) (ReplayFast.packedGroup 5 0x2342006c0031895002e0018bec800f002c003826504c200260018c82800f2c9c1318003164100160018001002216c40078001000a0cd400485490019001600980070009004e007801a80230894007c001115a000c46740058b620012003c007229900360018cf88017312c0068b18800b02bc00040038042000c08d800b066a000c0108329031e352c4fb8039009e0014489400b8042000c19a832920ea063c4898d4b13ee00e4002c1950042000c000833513f242b46a485dd0bf619a40118177026e279405f819f0e6e1ce4050872f1b8e27340cb86b7108a01e44a8400381da004c00280031151001605d890d002200141aa8d4b00020ca48e280391a920d84236800f0016151c228811f1bb9003e236803906c2000401080252396003c2a18091204a0dfc2c681c6802702ec7f3890c800b278c05d890d066a004c0018ef50009004e05d890d066a05dc009884d1b7e212a009c0bb121a05dc27080010652028c01f400f848a069a000c0011305002e1228362801309142ec4005916a22dc05d90128007002c4a58005000600e2002c00505f6000c0f98001001e42440008009000a07cc0078d4d13062bb4049800305f643ac121400f801207cc00081d9000a0bec00181f30002260c009800f002e01dc0ba801d17d20af4623401d803a096c1348c5c803b2fcc1318bdc802f06f400f40138012001417d800303e606f4000898315de004c3d384610209004e0f9807702e9003e00480030002024c0078be51c25003e0f980010f4e17540f6400983e6000400481bd0069002600081f3000a005c00182fb005242440f980050002005c4c182fb000600ac3d3400583e60004178802c800707cc0de8001130641d4002800306aa352465c85fb06fa004c004802700ce33dc7219089001e40ec00e800f000202ca013c1bd20ea000c6a48355197217ec004800103e60df4009836109ae00140138982801311f4004806f14ae3b9c2e28f6e804f1e9c29e862502162b9a00ec04915cd004e0eb8a571799000e0098003000a00da009c0030026009c00e80f100650076001803d00260074000800503e606f45eb802700622f9438682cf1e6e1b440208279007633dc2ce83270a7e13148e78042808303fc019403b807a0014001801303e6009c0188001010606f45eb8bfb00b6380a018c1bd00022f5c558808304221e9c0b0816900de03fc3188aab06c611444ec84ef008200ea013c0010da2009a00ec36f0089004e0018005008d000e00281f3037a00044c18003002d00160f981bd0002260c0098005002600f40f98001003620dc0498d190096090a00dc00119f2260a009c1bd061a)) (q (ReplayFast.packedGroup 1 0x40078009001a001c005400d80224362004c00d00223182001c0050005001e12f80088007000c00380008027000c00a80008023098c00c400f8006) (ReplayFast.packedGroup 0 0xbc4dc8003000239cc00280128003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26307 : (runProg 6 (evenMask 217) (s26307,get4 s26307 0) p26307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h38 h64 h78 h87 h88 h90 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4437 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4438 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4439 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4440 u26 26) u38 38) u90 90) u102 102)
  have u14 := (R (R (R (R (R Z5119 u26 26) u38 38) u78 78) u90 90) u102 102)
  have good : Claims4 f s26307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z996,(R (R Z5649 u26 26) u90 90),Z996,Z996⟩,⟨Z2054,(R Z7504 u88 88),Z2054,Z2054⟩,Z2834⟩,⟨⟨Z190,Z4931,Z190,Z190⟩,⟨(R Z1142 u88 88),(R (R Z6599 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2242,(R (R Z7790 u64 64) u128 128),Z2242,Z2242⟩,(R Z3073 u64 64)⟩,⟨⟨Z394,Z5217,Z394,Z394⟩,⟨(R (R Z1461 u90 90) u91 91),Z6962,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,Z2435,Z3321⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5434 u26 26) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,Z2663,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,(R (R Z5820 u38 38) u102 102),Z1019,Z1019⟩,⟨Z2092,(R Z7573 u88 88),Z2092,Z2092⟩,Z2867⟩,⟨⟨Z247,Z4964,Z247,Z247⟩,⟨(R u23 Z1161 23),(R Z6774 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2275 107),(R Z3103 u128 128)⟩,⟨⟨(R u14 Z460 14),Z5283,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1515 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2508 113),Z3401⟩,⟨⟨Z755,(R (R Z5486 u38 38) u102 102),Z755,Z755⟩,⟨(R u107 Z1819 107),(R (R Z7340 u16 16) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2680,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4829 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5856,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2177,(R Z7648 u88 88),Z2177,Z2177⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,(R (R Z5031 u38 38) u102 102),Z328,Z328⟩,⟨Z1218,Z6839,Z1218,Z1218⟩,(R u109 Z2314 109),Z3163⟩,⟨⟨(R u107 Z551 107),Z5311,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1578 27),Z7128,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2551 113),Z3489⟩,⟨⟨Z822,(R (R Z5614 u26 26) u90 90),Z822,Z822⟩,⟨Z1866,(R Z7399 u88 88),Z1866,Z1866⟩,Z2749,Z3794⟩⟩,⟨⟨⟨Z165,Z4894,Z165,Z165⟩,⟨Z1109,(R (R Z6230 u64 64) u128 128),Z1109,Z1109⟩,⟨(R u43 Z2223 43),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2995 u90 90)⟩,⟨⟨Z363,Z5053,Z363,Z363⟩,⟨(R u27 Z1385 27),(R Z6928 u16 16),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u45 (R u14 Z2333 14) 45),(R Z3208 u128 128)⟩,⟨⟨Z605,(R (R Z5393 u38 38) u102 102),Z605,Z605⟩,⟨Z1636,(R Z7229 u88 88),Z1636,Z1636⟩,(R u113 Z2605 113),Z3579⟩,⟨⟨Z936,(R (R (R (R Z5630 u26 26) u38 38) u90 90) u102 102),Z936,Z936⟩,⟨(R (R Z1939 u97 97) u102 102),(R (R (R Z7433 u64 64) u88 88) u128 128),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,Z2792,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R (R Z5763 u38 38) u102 102),Z1000,Z1000⟩,⟨Z2058,Z7523,Z2058,Z2058⟩,(R Z2838 u87 87)⟩,⟨⟨(R u1 Z195 1),Z4935,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R (R Z6710 u64 64) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2247 43),(R (R Z7817 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z403 u88 88),(R (R Z5237 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1465 u90 90),(R Z6972 u88 88),(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R (R Z2459 u16 16) u64 64),Z3328⟩,⟨⟨(R u14 Z688 14),(R (R Z5438 u26 26) u90 90),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1772,(R Z7312 u16 16),Z1772,Z1772⟩,Z2667,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4786 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R Z5827 u38 38) u102 102),Z1030,Z1030⟩,⟨(R Z2097 u102 102),Z7593,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z285,(R (R (R (R Z4983 u26 26) u38 38) u90 90) u102 102),Z285,Z285⟩,⟨(R u23 Z1172 23),Z6783,(R u23 Z1172 23),(R u23 Z1172 23)⟩,Z2294,(R u45 Z3117 45)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5289 u38 38) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1519,(R (R Z7035 u64 64) u128 128),Z1519,Z1519⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3436⟩,⟨⟨Z773,Z5498,Z773,Z773⟩,⟨Z1837,(R Z7366 u16 16),Z1837,Z1837⟩,(R u49 Z2693 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4835 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1097,Z5866,Z1097,Z1097⟩,⟨Z2201,(R Z7656 u88 88),Z2201,Z2201⟩,Z2958⟩,⟨⟨Z335,Z5036,Z335,Z335⟩,⟨Z1254,(R (R Z6868 u64 64) u128 128),Z1254,Z1254⟩,(R u109 Z2320 109),(R Z3180 u64 64)⟩,⟨⟨Z579,(R (R Z5343 u26 26) u90 90),Z579,Z579⟩,⟨Z1582,(R (R Z7151 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2555 113),Z3517⟩,⟨⟨(R Z826 u78 78),(R (R Z5618 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1877,(R (R Z7410 u64 64) u128 128),Z1877,Z1877⟩,Z2769,Z3810⟩⟩,⟨⟨⟨Z173,Z4898,Z173,Z173⟩,⟨Z1113,Z6316,Z1113,Z1113⟩,⟨(R u107 Z2227 107),Z7734,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2999⟩,⟨⟨Z372,(R (R Z5195 u26 26) u90 90),Z372,Z372⟩,⟨(R u27 Z1420 27),(R Z6934 u88 88),(R u27 Z1420 27),(R u27 Z1420 27)⟩,(R u109 Z2356 109),(R Z3232 u64 64)⟩,⟨⟨Z611,Z5399,Z611,Z611⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2616 113),Z3613⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R (R Z5636 u26 26) u90 90),(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,⟨Z2022,Z7456,Z2022,Z2022⟩,Z2801,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4746,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,(R (R Z5789 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2068,(R (R Z7538 u64 64) u128 128),Z2068,Z2068⟩,Z2844⟩,⟨⟨(R u65 Z225 65),Z4947,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1153 23),(R Z6719 u88 88),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2251 43),(R (R Z7850 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3087⟩,⟨⟨(R u1 Z420 1),(R (R Z5241 u26 26) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1500 93),(R Z6977 u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R Z2482 u128 128),Z3357⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z5465 u38 38) u102 102),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R (R Z1780 u97 97) u102 102),(R Z7324 u16 16),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,Z2672,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),(R (R Z5831 u38 38) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7604 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4987 u26 26) u90 90),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u23 Z1206 23),Z6796,(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u45 Z2306 45),(R u109 Z3139 109)⟩,⟨⟨Z512,Z5303,Z512,Z512⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z7060 u16 16),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,(R u49 Z2526 49),Z3454⟩,⟨⟨Z808,Z5505,Z808,Z808⟩,⟨Z1844,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1844,Z1844⟩,(R u113 Z2714 113),Z3761⟩⟩,⟨⟨⟨Z146,(R (R Z4868 u38 38) u102 102),Z146,Z146⟩,⟨Z1101,Z5872,Z1101,Z1101⟩,⟨Z2205,(R Z7663 u88 88),Z2205,Z2205⟩,Z2973⟩,⟨⟨(R Z351 u87 87),Z5044,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1361 27),(R Z6885 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u109 Z2324 109),Z3189⟩,⟨⟨(R Z590 u16 16),(R (R Z5347 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1592 23),(R Z7183 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2576 49),Z3547⟩,⟨⟨(R Z906 u17 17),(R (R Z5622 u26 26) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1885,Z7418,Z1885,Z1885⟩,Z2778,Z3827⟩⟩,⟨⟨⟨Z179,Z4902,Z179,Z179⟩,⟨Z1128,(R Z6460 u88 88),Z1128,Z1128⟩,⟨(R u107 Z2233 107),(R (R Z7747 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z380,Z5203,Z380,Z380⟩,⟨Z1431,Z6942,Z1431,Z1431⟩,(R u45 (R u43 Z2383 43) 45),Z3237⟩,⟨⟨Z615,Z5409,Z615,Z615⟩,⟨Z1654,(R (R Z7282 u64 64) u128 128),Z1654,Z1654⟩,Z2645,Z3617⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R (R Z5640 u26 26) u90 90),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,⟨Z2038,Z7474,Z2038,Z2038⟩,(R u23 Z2807 23),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4768,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R (R Z5795 u38 38) u102 102),Z1008,Z1008⟩,⟨Z2082,(R (R Z7560 u64 64) u128 128),Z2082,Z2082⟩,Z2859⟩,⟨⟨(R u65 Z232 65),(R (R Z4958 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1157 23),(R (R Z6763 u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u107 Z2271 107),(R Z3099 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5245 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1506 93),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R Z2486 u128 128),Z3378⟩,⟨⟨(R Z747 u16 16),(R (R Z5482 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z7336 u16 16) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2676,Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),(R (R Z5837 u38 38) u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7643 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z5013 u38 38) u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1210 23),(R Z6820 u88 88),(R u23 Z1210 23),(R u23 Z1210 23)⟩,(R u45 Z2310 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5307,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1560,Z7098,Z1560,Z1560⟩,(R u49 Z2531 49),Z3463⟩,⟨⟨Z812,(R (R (R (R Z5609 u26 26) u38 38) u90 90) u102 102),Z812,Z812⟩,⟨Z1856,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1856,Z1856⟩,(R u113 Z2725 113),Z3765⟩⟩,⟨⟨⟨Z160,(R (R Z4879 u38 38) u102 102),Z160,Z160⟩,⟨Z1105,Z6012,Z1105,Z1105⟩,⟨(R u43 Z2214 43),(R Z7673 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2984⟩,⟨⟨Z356,Z5049,Z356,Z356⟩,⟨(R u27 Z1381 27),(R Z6918 u16 16),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u109 Z2328 109),Z3203⟩,⟨⟨Z597,(R (R Z5351 u26 26) u90 90),Z597,Z597⟩,⟨(R u93 Z1614 93),(R Z7203 u88 88),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u49 Z2591 49),Z3561⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (R (R Z5626 u26 26) u38 38) u90 90) u102 102),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1889,(R Z7425 u88 88),Z1889,Z1889⟩,(R Z2785 u102 102),Z3842⟩⟩,⟨⟨⟨Z186,(R (R Z4924 u26 26) u90 90),Z186,Z186⟩,⟨Z1138,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1138,Z1138⟩,⟨(R u107 Z2238 107),(R (R Z7775 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z386,Z5207,Z386,Z386⟩,⟨Z1457,Z6954,Z1457,Z1457⟩,(R u109 (R u107 Z2409 107) 109),(R Z3261 u128 128)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5413,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z7295 u16 16) u88 88),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,Z2650,Z3632⟩,⟨⟨Z992,(R (R Z5645 u26 26) u90 90),Z992,Z992⟩,⟨Z2046,(R (R Z7488 u64 64) u128 128),Z2046,Z2046⟩,Z2819,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3885,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z997,(R (R Z5650 u26 26) u90 90),Z997,Z997⟩,⟨Z2055,(R Z7506 u88 88),Z2055,Z2055⟩,(R Z2835 u87 87)⟩,⟨⟨Z191,Z4932,Z191,Z191⟩,⟨(R Z1143 u88 88),(R (R Z6650 u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2243 43),(R (R Z7793 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z397,Z5219,Z397,Z397⟩,⟨(R (R Z1462 u90 90) u91 91),Z6967,(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,(R Z2456 u64 64),Z3322⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5435 u26 26) u38 38) u90 90) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1731,(R (R Z7308 u16 16) u88 88),Z1731,Z1731⟩,Z2664,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4781,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R (R Z5821 u38 38) u102 102),Z1024,Z1024⟩,⟨Z2093,(R Z7574 u88 88),Z2093,Z2093⟩,Z2869⟩,⟨⟨(R u14 Z261 14),Z4965,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u23 Z1165 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u107 Z2276 107),(R Z3104 u128 128)⟩,⟨⟨(R u14 Z472 14),(R (R Z5286 u38 38) u102 102),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1516 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2511 113),Z3432⟩,⟨⟨Z756,(R (R Z5487 u38 38) u102 102),Z756,Z756⟩,⟨(R u107 Z1827 107),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2682 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4830 u26 26) u38 38) u90 90) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5863,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2178,(R (R (R Z7651 u64 64) u88 88) u128 128),Z2178,Z2178⟩,Z2942⟩,⟨⟨Z330,(R (R Z5032 u38 38) u102 102),Z330,Z330⟩,⟨Z1219,Z6843,Z1219,Z1219⟩,(R u109 Z2315 109),Z3165⟩,⟨⟨(R u107 Z556 107),Z5312,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1579 27),Z7131,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2552 113),Z3491⟩,⟨⟨Z823,(R (R Z5615 u26 26) u90 90),Z823,Z823⟩,⟨Z1869,Z7401,Z1869,Z1869⟩,(R Z2757 u38 38),Z3795⟩⟩,⟨⟨⟨Z166,Z4895,Z166,Z166⟩,⟨Z1110,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1110,Z1110⟩,⟨(R u43 Z2224 43),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2996 u90 90)⟩,⟨⟨Z365,Z5054,Z365,Z365⟩,⟨Z1413,(R Z6930 u16 16),Z1413,Z1413⟩,(R u45 Z2335 45),Z3209⟩,⟨⟨Z608,(R (R Z5394 u38 38) u102 102),Z608,Z608⟩,⟨(R Z1646 u16 16),(R Z7230 u88 88),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u113 Z2612 113),Z3599⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R (R (R Z5631 u26 26) u38 38) u90 90) u102 102),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2018,Z7448,Z2018,Z2018⟩,Z2795,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4736,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R (R Z5764 u38 38) u102 102),Z1001,Z1001⟩,⟨Z2059,Z7525,Z2059,Z2059⟩,(R Z2839 u87 87)⟩,⟨⟨(R u1 Z200 1),Z4936,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1149 23),(R (R Z6712 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2248 43),(R (R Z7836 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z404 u88 88),(R (R Z5238 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1493 93),(R Z6973 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2460 u16 16) u64 64),Z3351⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z5439 u26 26) u90 90),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1777,(R Z7317 u16 16),Z1777,Z1777⟩,Z2669,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R Z5828 u38 38) u102 102),Z1031,Z1031⟩,⟨(R Z2098 u102 102),Z7600,(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z294 u78 78),(R (R Z4984 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1173 23),Z6788,(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u45 Z2299 45),(R u45 Z3119 45)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5290 u38 38) u102 102),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u14 Z1533 14),(R Z7054 u16 16),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u49 Z2523 49),Z3437⟩,⟨⟨Z774,Z5500,Z774,Z774⟩,⟨Z1838,(R Z7368 u16 16),Z1838,Z1838⟩,(R u113 Z2708 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,Z5867,Z1098,Z1098⟩,⟨Z2202,(R (R (R Z7659 u64 64) u88 88) u128 128),Z2202,Z2202⟩,Z2963⟩,⟨⟨(R Z347 u87 87),Z5038,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R Z6873 u64 64) u128 128),(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,(R u109 Z2321 109),(R Z3181 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5344 u26 26) u38 38) u90 90) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z7173 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2556 113),Z3536⟩,⟨⟨(R Z827 u78 78),(R (R Z5619 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R Z7411 u88 88),Z1879,Z1879⟩,Z2771,Z3811⟩⟩,⟨⟨⟨Z176,Z4899,Z176,Z176⟩,⟨Z1114,Z6332,Z1114,Z1114⟩,⟨(R u107 Z2228 107),Z7735,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z377 u16 16),Z5199,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1421 27),Z6936,(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u109 Z2358 109),(R Z3234 u64 64)⟩,⟨⟨Z612,Z5403,Z612,Z612⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2617 113),Z3614⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R (R Z5637 u26 26) u90 90),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,⟨Z2025,Z7457,Z2025,Z2025⟩,(R u23 Z2802 23),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4747,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5791 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2069,Z7543,Z2069,Z2069⟩,Z2847⟩,⟨⟨(R u65 Z226 65),Z4948,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1154 23),Z6726,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2252 43),(R (R Z7851 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3093⟩,⟨⟨Z429,(R (R Z5242 u26 26) u90 90),Z429,Z429⟩,⟨(R u93 Z1501 93),(R Z6978 u88 88),(R u93 Z1501 93),(R u93 Z1501 93)⟩,Z2483,Z3359⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z5478,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R Z1781 u97 97),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2673,Z3707⟩⟩,⟨⟨⟨Z87,Z4798,Z87,Z87⟩,⟨(R Z1038 u88 88),(R (R Z5832 u38 38) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7617 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u49 Z2898 49)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4988 u26 26) u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1207 23),Z6801,(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u45 Z2307 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u43 Z519 43),Z5304,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1547 93),(R Z7062 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u49 Z2528 49),Z3458⟩,⟨⟨Z809,Z5506,Z809,Z809⟩,⟨Z1847,(R Z7378 u16 16),Z1847,Z1847⟩,(R u113 Z2718 113),Z3762⟩⟩,⟨⟨⟨Z152,(R (R Z4876 u38 38) u102 102),Z152,Z152⟩,⟨Z1102,Z5972,Z1102,Z1102⟩,⟨Z2206,(R Z7664 u88 88),Z2206,Z2206⟩,Z2975⟩,⟨⟨(R Z352 u87 87),Z5046,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1362 27),(R Z6905 u88 88),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2325 109),Z3193⟩,⟨⟨(R Z591 u16 16),(R (R Z5348 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1601 93),(R Z7186 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2578 49),Z3550⟩,⟨⟨Z921,(R (R Z5623 u26 26) u90 90),Z921,Z921⟩,⟨Z1886,Z7419,Z1886,Z1886⟩,(R Z2781 u102 102),Z3829⟩⟩,⟨⟨⟨Z182,Z4903,Z182,Z182⟩,⟨Z1129,(R Z6462 u88 88),Z1129,Z1129⟩,⟨(R u107 Z2234 107),(R (R Z7753 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z381,Z5204,Z381,Z381⟩,⟨Z1432,(R (R Z6945 u64 64) u128 128),Z1432,Z1432⟩,(R u45 (R u43 Z2393 43) 45),Z3255⟩,⟨⟨Z616,Z5410,Z616,Z616⟩,⟨Z1657,(R (R Z7286 u64 64) u128 128),Z1657,Z1657⟩,Z2646,Z3618⟩,⟨⟨Z989,(R (R Z5642 u26 26) u90 90),Z989,Z989⟩,⟨Z2041,Z7479,Z2041,Z2041⟩,Z2815,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4771 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z5801,Z1009,Z1009⟩,⟨Z2083,(R (R Z7566 u64 64) u128 128),Z2083,Z2083⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z233 65),Z4960,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1158 23),(R Z6764 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u107 Z2272 107),(R Z3100 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5246 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1507 93),(R (R Z7000 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3392⟩,⟨⟨(R Z748 u16 16),(R (R Z5483 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1807 u33 33),(R (R Z7337 u16 16) u88 88),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2677,Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z5845,Z1042,Z1042⟩,⟨Z2155,(R Z7644 u88 88),Z2155,Z2155⟩,(R u113 Z2924 113)⟩,⟨⟨Z309,(R (R Z5021 u38 38) u102 102),Z309,Z309⟩,⟨(R u23 Z1211 23),(R Z6821 u88 88),(R u23 Z1211 23),(R u23 Z1211 23)⟩,(R u45 Z2311 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z542 107),Z5308,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z7108 u88 88),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u49 Z2532 49),Z3464⟩,⟨⟨Z813,(R (R Z5611 u26 26) u90 90),Z813,Z813⟩,⟨Z1858,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1858,Z1858⟩,(R u113 Z2726 113),Z3769⟩⟩,⟨⟨⟨Z162,(R (R Z4881 u38 38) u102 102),Z162,Z162⟩,⟨Z1106,Z6044,Z1106,Z1106⟩,⟨(R u43 Z2217 43),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2986⟩,⟨⟨Z357,Z5050,Z357,Z357⟩,⟨(R u27 Z1382 27),(R Z6919 u16 16),(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2329,(R Z3205 u128 128)⟩,⟨⟨Z599,Z5378,Z599,Z599⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z7214 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u113 Z2602 113),Z3572⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z5627 u26 26) u38 38) u90 90) u102 102),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u45 Z1905 45),(R Z7428 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R Z2786 u102 102),Z3843⟩⟩,⟨⟨⟨Z187,Z4927,Z187,Z187⟩,⟨Z1139,(R (R Z6566 u64 64) u128 128),Z1139,Z1139⟩,⟨(R u107 Z2239 107),(R (R Z7781 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3047 u91 91)⟩,⟨⟨Z388,(R (R Z5209 u26 26) u90 90),Z388,Z388⟩,⟨Z1458,(R (R Z6958 u64 64) u128 128),Z1458,Z1458⟩,(R u109 (R u107 Z2419 107) 109),(R Z3262 u128 128)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5414,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1674 u128 128),(R Z7298 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,Z2651,Z3635⟩,⟨⟨Z993,(R (R Z5646 u26 26) u90 90),Z993,Z993⟩,⟨Z2047,Z7492,Z2047,Z2047⟩,Z2821,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R (R Z5651 u26 26) u90 90),Z998,Z998⟩,⟨Z2056,(R Z7507 u88 88),Z2056,Z2056⟩,(R Z2836 u87 87)⟩,⟨⟨Z192,Z4933,Z192,Z192⟩,⟨(R Z1144 u88 88),(R (R Z6700 u64 64) u128 128),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2245 43),(R (R Z7795 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z400 u88 88),Z5220,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1463 u90 90) u91 91),Z6968,(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,(R Z2457 u16 16),Z3324⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5436 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1754 u33 33) u38 38),(R Z7310 u16 16),(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,Z2665,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5822 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2094,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2094,Z2094⟩,Z2872⟩,⟨⟨(R Z270 u38 38),(R (R Z4981 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u23 Z1166 23),Z6779,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2277 107),Z3105⟩,⟨⟨Z489,(R (R Z5287 u38 38) u102 102),Z489,Z489⟩,⟨(R u93 Z1517 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2512 113),Z3433⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨(R u107 Z1828 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2688 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4833 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5864,Z1095,Z1095⟩,⟨Z2197,(R Z7652 u88 88),Z2197,Z2197⟩,Z2946⟩,⟨⟨Z331,(R (R Z5034 u38 38) u102 102),Z331,Z331⟩,⟨Z1221,(R (R Z6847 u64 64) u128 128),Z1221,Z1221⟩,(R u109 Z2316 109),Z3176⟩,⟨⟨(R Z559 u91 91),(R (R Z5319 u38 38) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u23 Z1580 23),(R (R Z7136 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2553 113),Z3495⟩,⟨⟨(R Z824 u78 78),(R (R Z5616 u26 26) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1870,Z7405,Z1870,Z1870⟩,Z2762,Z3799⟩⟩,⟨⟨⟨Z167,Z4896,Z167,Z167⟩,⟨Z1111,Z6296,Z1111,Z1111⟩,⟨(R u43 Z2225 43),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z366,Z5055,Z366,Z366⟩,⟨(R u27 Z1418 27),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 (R u14 Z2336 14) 45),(R Z3210 u128 128)⟩,⟨⟨Z609,(R (R Z5395 u38 38) u102 102),Z609,Z609⟩,⟨(R Z1647 u64 64),(R Z7232 u88 88),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u113 Z2613 113),Z3601⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z5633 u26 26) u90 90),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z2020,Z7449,Z2020,Z2020⟩,(R u23 Z2796 23),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4738 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R (R Z5766 u38 38) u102 102),Z1002,Z1002⟩,⟨Z2066,Z7526,Z2066,Z2066⟩,Z2840⟩,⟨⟨(R u1 Z201 1),(R (R Z4939 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1151 23),(R Z6715 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2249 43),(R (R Z7847 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3080⟩,⟨⟨(R Z405 u88 88),(R (R (R (R Z5239 u26 26) u38 38) u90 90) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1494 93),(R Z6974 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2476,Z3352⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5440 u26 26) u90 90),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R Z1778 u97 97) u102 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,Z2670,Z3683⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R (R Z5829 u38 38) u102 102),Z1035,Z1035⟩,⟨(R Z2099 u102 102),Z7601,(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4985 u26 26) u90 90),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u23 Z1203 23),(R (R Z6792 u64 64) u128 128),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u45 Z2300 45),(R u109 Z3134 109)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5291 u38 38) u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u14 Z1535 14),(R (R Z7056 u16 16) u88 88),(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u49 Z2524 49),Z3451⟩,⟨⟨Z775,Z5501,Z775,Z775⟩,⟨Z1840,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1840,Z1840⟩,(R u113 Z2712 113),Z3759⟩⟩,⟨⟨⟨Z139,(R (R Z4837 u26 26) u90 90),Z139,Z139⟩,⟨Z1099,Z5868,Z1099,Z1099⟩,⟨Z2203,(R Z7660 u88 88),Z2203,Z2203⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z349 u87 87),Z5041,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1299 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2322 109),(R Z3182 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5345 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z7174 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2557 113),Z3540⟩,⟨⟨(R Z829 u78 78),(R (R Z5620 u26 26) u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1882,Z7413,Z1882,Z1882⟩,Z2773,Z3813⟩⟩,⟨⟨⟨Z177,Z4900,Z177,Z177⟩,⟨Z1115,(R Z6356 u88 88),Z1115,Z1115⟩,⟨(R u107 Z2229 107),Z7737,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R Z378 u16 16),(R (R Z5200 u38 38) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1422 27),Z6937,(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u109 Z2361 109),(R Z3235 u64 64)⟩,⟨⟨Z613,Z5404,Z613,Z613⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2626,Z3615⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5638 u26 26) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z2028,(R (R Z7460 u64 64) u128 128),Z2028,Z2028⟩,Z2804,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4749,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z5792 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2080,(R (R Z7545 u64 64) u128 128),Z2080,Z2080⟩,Z2853⟩,⟨⟨(R u65 Z227 65),Z4950,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1155 23),(R Z6732 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2269 107),(R (R Z7852 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3094⟩,⟨⟨(R u65 Z434 65),(R (R Z5243 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),(R Z6979 u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R Z2484 u128 128),Z3373⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨(R (R Z1782 u97 97) u102 102),(R (R Z7334 u16 16) u88 88),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,Z2674,Z3708⟩⟩,⟨⟨⟨Z88,(R (R Z4800 u26 26) u90 90),Z88,Z88⟩,⟨Z1039,(R (R Z5833 u38 38) u102 102),Z1039,Z1039⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4989 u26 26) u90 90),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u23 Z1208 23),(R (R Z6805 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u45 Z2308 45),(R u109 Z3143 109)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5305,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1549 93),(R Z7065 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u49 Z2529 49),Z3460⟩,⟨⟨Z810,Z5507,Z810,Z810⟩,⟨Z1850,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2719 113),Z3763⟩⟩,⟨⟨⟨Z158,(R (R Z4877 u38 38) u102 102),Z158,Z158⟩,⟨Z1103,Z5976,Z1103,Z1103⟩,⟨(R u43 Z2212 43),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨Z353,Z5047,Z353,Z353⟩,⟨(R u27 Z1365 27),(R (R Z6916 u64 64) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2326 109),Z3201⟩,⟨⟨Z594,(R (R Z5349 u26 26) u90 90),Z594,Z594⟩,⟨(R u93 Z1602 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2579 49),Z3551⟩,⟨⟨Z922,(R (R Z5624 u26 26) u90 90),Z922,Z922⟩,⟨Z1887,(R (R Z7422 u64 64) u128 128),Z1887,Z1887⟩,(R Z2783 u102 102),Z3830⟩⟩,⟨⟨⟨Z184,Z4921,Z184,Z184⟩,⟨Z1130,(R Z6476 u88 88),Z1130,Z1130⟩,⟨(R u107 Z2235 107),(R (R Z7758 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z383,Z5205,Z383,Z383⟩,⟨Z1433,Z6946,Z1433,Z1433⟩,(R u45 (R u43 Z2394 43) 45),(R Z3258 u128 128)⟩,⟨⟨Z617,Z5411,Z617,Z617⟩,⟨Z1663,(R (R Z7291 u64 64) u128 128),Z1663,Z1663⟩,Z2647,Z3619⟩,⟨⟨Z990,(R (R Z5643 u26 26) u90 90),Z990,Z990⟩,⟨Z2043,(R (R Z7482 u64 64) u128 128),Z2043,Z2043⟩,Z2816,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4776 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R (R Z5818 u38 38) u102 102),Z1017,Z1017⟩,⟨Z2084,(R Z7568 u88 88),Z2084,Z2084⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z237 65),Z4961,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1159 23),(R (R Z6767 u16 16) u88 88),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u107 Z2273 107),(R Z3101 u128 128)⟩,⟨⟨Z455,Z5281,Z455,Z455⟩,⟨(R u93 Z1513 93),Z7004,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2506 113),Z3395⟩,⟨⟨(R Z749 u16 16),(R (R Z5484 u38 38) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z7338 u16 16) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2678,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4812,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1067 u17 17) u29 29),Z5848,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2175,(R Z7645 u88 88),Z2175,Z2175⟩,(R u113 Z2928 113)⟩,⟨⟨(R u23 Z310 23),Z5023,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1215,(R Z6824 u88 88),Z1215,Z1215⟩,(R u45 Z2312 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z545 107),Z5309,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R Z7110 u88 88),Z1572,Z1572⟩,(R u113 Z2549 113),Z3465⟩,⟨⟨Z820,(R (R Z5612 u26 26) u90 90),Z820,Z820⟩,⟨Z1862,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1862,Z1862⟩,Z2731,Z3771⟩⟩,⟨⟨⟨Z163,(R (R Z4882 u38 38) u102 102),Z163,Z163⟩,⟨Z1107,(R Z6056 u88 88),Z1107,Z1107⟩,⟨(R u43 Z2221 43),(R Z7678 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2989⟩,⟨⟨Z359,Z5051,Z359,Z359⟩,⟨(R u27 Z1383 27),(R (R Z6920 u16 16) u88 88),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u45 Z2330 45),(R Z3206 u128 128)⟩,⟨⟨Z602,Z5388,Z602,Z602⟩,⟨Z1625,(R Z7215 u88 88),Z1625,Z1625⟩,(R u113 Z2603 113),Z3575⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (R (R Z5628 u26 26) u38 38) u90 90) u102 102),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u109 Z1930 109),(R Z7429 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,Z3845⟩⟩,⟨⟨⟨Z188,Z4928,Z188,Z188⟩,⟨Z1140,(R (R Z6568 u64 64) u128 128),Z1140,Z1140⟩,⟨(R u107 Z2240 107),(R (R Z7786 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3052⟩,⟨⟨Z390,Z5213,Z390,Z390⟩,⟨Z1459,(R Z6959 u88 88),Z1459,Z1459⟩,(R u109 (R u107 Z2420 107) 109),Z3263⟩,⟨⟨(R u109 Z657 109),Z5415,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z7302 u16 16),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,Z2659,Z3639⟩,⟨⟨Z994,(R (R Z5647 u26 26) u90 90),Z994,Z994⟩,⟨Z2048,(R Z7502 u88 88),Z2048,Z2048⟩,Z2827,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4734,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z5652 u26 26) u90 90),Z999,Z999⟩,⟨Z2057,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2057,Z2057⟩,(R Z2837 u87 87)⟩,⟨⟨Z193,Z4934,Z193,Z193⟩,⟨(R Z1145 u88 88),(R (R Z6708 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2246 43),(R (R Z7816 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3076⟩,⟨⟨(R Z402 u88 88),Z5221,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1464 u91 91),(R (R Z6970 u64 64) u128 128),(R Z1464 u91 91),(R Z1464 u91 91)⟩,(R (R Z2458 u16 16) u64 64),Z3327⟩,⟨⟨(R u14 Z679 14),(R (R Z5437 u26 26) u90 90),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1771,(R Z7311 u16 16),Z1771,Z1771⟩,Z2666,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R (R Z5823 u38 38) u102 102),Z1029,Z1029⟩,⟨Z2095,Z7591,Z2095,Z2095⟩,Z2878⟩,⟨⟨Z276,(R (R Z4982 u26 26) u90 90),Z276,Z276⟩,⟨(R u23 Z1167 23),(R Z6781 u88 88),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u107 Z2278 107),(R u45 Z3108 45)⟩,⟨⟨Z500,(R (R Z5288 u38 38) u102 102),Z500,Z500⟩,⟨(R u93 Z1518 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2515 113),Z3434⟩,⟨⟨Z772,Z5497,Z772,Z772⟩,⟨(R Z1833 u97 97),(R Z7365 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2692 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4834 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,Z5865,Z1096,Z1096⟩,⟨Z2200,(R Z7655 u88 88),Z2200,Z2200⟩,Z2952⟩,⟨⟨Z333,(R (R Z5035 u38 38) u102 102),Z333,Z333⟩,⟨Z1227,(R (R Z6855 u64 64) u128 128),Z1227,Z1227⟩,(R u109 Z2317 109),(R Z3179 u64 64)⟩,⟨⟨Z565,(R (R Z5342 u26 26) u90 90),Z565,Z565⟩,⟨(R u23 Z1581 23),(R (R Z7144 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2554 113),Z3496⟩,⟨⟨(R Z825 u78 78),(R (R (R (R Z5617 u26 26) u38 38) u90 90) u102 102),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1875,Z7406,Z1875,Z1875⟩,Z2764,Z3800⟩⟩,⟨⟨⟨Z172,Z4897,Z172,Z172⟩,⟨Z1112,(R Z6304 u88 88),Z1112,Z1112⟩,⟨(R u107 Z2226 107),(R (R Z7704 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2998 u90 90)⟩,⟨⟨Z369,Z5056,Z369,Z369⟩,⟨(R u27 Z1419 27),Z6933,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u45 (R u14 Z2339 14) 45),Z3211⟩,⟨⟨Z610,(R (R Z5396 u38 38) u102 102),Z610,Z610⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z7237 u64 64) u88 88) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2614 113),Z3603⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z5634 u26 26) u90 90),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z2021,(R (R Z7452 u64 64) u128 128),Z2021,Z2021⟩,(R u23 Z2797 23),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4743 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R (R Z5767 u38 38) u102 102),Z1003,Z1003⟩,⟨Z2067,(R (R Z7530 u64 64) u128 128),Z2067,Z2067⟩,Z2841⟩,⟨⟨(R u65 Z221 65),(R (R Z4944 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1152 23),Z6717,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2250 43),(R (R Z7848 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3082⟩,⟨⟨(R u1 Z414 1),(R (R Z5240 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),(R Z6975 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2479,Z3353⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z5442 u26 26) u90 90),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R (R Z1779 u97 97) u102 102),(R (R Z7320 u16 16) u88 88),(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,Z2671,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4796,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),(R (R Z5830 u38 38) u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2101 u102 102),Z7602,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R Z296 u102 102),(R (R Z4986 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u23 Z1205 23),(R Z6794 u88 88),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u45 Z2301 45),(R u109 Z3137 109)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5296,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u14 Z1539 14),(R Z7059 u16 16),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u49 Z2525 49),Z3452⟩,⟨⟨Z776,Z5502,Z776,Z776⟩,⟨Z1841,(R Z7374 u16 16),Z1841,Z1841⟩,(R u113 Z2713 113),Z3760⟩⟩,⟨⟨⟨Z141,(R (R Z4860 u38 38) u102 102),Z141,Z141⟩,⟨Z1100,Z5871,Z1100,Z1100⟩,⟨Z2204,(R Z7662 u88 88),Z2204,Z2204⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z350 u87 87),Z5042,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R Z6883 u64 64) u128 128),(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,(R u109 Z2323 109),(R Z3184 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5346 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z7176 u16 16) u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2558 113),Z3546⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z5621 u26 26) u90 90),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1884,Z7414,Z1884,Z1884⟩,Z2775,Z3826⟩⟩,⟨⟨⟨Z178,Z4901,Z178,Z178⟩,⟨Z1127,Z6384,Z1127,Z1127⟩,⟨(R u107 Z2230 107),(R (R Z7740 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z379 u16 16),Z5201,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1423 27),Z6941,(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R (R Z2381 u78 78) u102 102),(R Z3236 u64 64)⟩,⟨⟨Z614,Z5408,Z614,Z614⟩,⟨Z1652,(R (R Z7277 u64 64) u128 128),Z1652,Z1652⟩,Z2628,Z3616⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z5639 u26 26) u90 90),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2032,(R (R Z7473 u64 64) u128 128),Z2032,Z2032⟩,(R u23 Z2805 23),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1007,(R (R Z5794 u38 38) u102 102),Z1007,Z1007⟩,⟨Z2081,Z7552,Z2081,Z2081⟩,Z2856⟩,⟨⟨(R u65 Z231 65),(R (R Z4953 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1156 23),(R Z6748 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u107 Z2270 107),Z3098⟩,⟨⟨(R u65 Z437 65),(R (R Z5244 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1504 93),(R Z6980 u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R Z2485 u128 128),Z3375⟩,⟨⟨(R Z746 u16 16),Z5480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R Z7335 u16 16) u88 88),Z1784,Z1784⟩,Z2675,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4804,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R (R Z5834 u38 38) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7632 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2916⟩,⟨⟨Z300,(R (R Z4990 u26 26) u90 90),Z300,Z300⟩,⟨(R u23 Z1209 23),(R Z6819 u88 88),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u45 Z2309 45),(R u109 Z3145 109)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5306,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1554 93),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u49 Z2530 49),Z3462⟩,⟨⟨Z811,(R (R Z5608 u26 26) u90 90),Z811,Z811⟩,⟨Z1853,(R Z7390 u16 16),Z1853,Z1853⟩,(R u113 Z2720 113),Z3764⟩⟩,⟨⟨⟨Z159,(R (R Z4878 u38 38) u102 102),Z159,Z159⟩,⟨Z1104,(R Z5984 u88 88),Z1104,Z1104⟩,⟨(R u43 Z2213 43),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2983⟩,⟨⟨Z354,Z5048,Z354,Z354⟩,⟨(R u27 Z1367 27),(R Z6917 u16 16),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u109 Z2327 109),Z3202⟩,⟨⟨Z596,(R (R Z5350 u26 26) u90 90),Z596,Z596⟩,⟨Z1608,(R (R Z7201 u64 64) u128 128),Z1608,Z1608⟩,(R u49 Z2587 49),Z3559⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (R (R Z5625 u26 26) u38 38) u90 90) u102 102),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1888,(R Z7424 u88 88),Z1888,Z1888⟩,(R Z2784 u102 102),Z3837⟩⟩,⟨⟨⟨Z185,Z4922,Z185,Z185⟩,⟨Z1131,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1131,Z1131⟩,⟨(R u107 Z2236 107),(R (R Z7762 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z384,Z5206,Z384,Z384⟩,⟨Z1456,(R Z6947 u88 88),Z1456,Z1456⟩,(R u45 (R u43 Z2395 43) 45),(R Z3260 u128 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5412,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1672 u88 88),(R Z7294 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,Z2648,Z3620⟩,⟨⟨Z991,(R (R Z5644 u26 26) u90 90),Z991,Z991⟩,⟨Z2044,(R (R Z7485 u64 64) u128 128),Z2044,Z2044⟩,Z2818,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4779,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,(R (R Z5819 u38 38) u102 102),Z1018,Z1018⟩,⟨Z2085,(R Z7569 u88 88),Z2085,Z2085⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z239 65),Z4963,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1160 23),(R Z6770 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2274 107),Z3102⟩,⟨⟨Z459,Z5282,Z459,Z459⟩,⟨(R u93 Z1514 93),Z7005,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2507 113),Z3399⟩,⟨⟨Z750,(R (R Z5485 u38 38) u102 102),Z750,Z750⟩,⟨(R u107 Z1818 107),(R (R Z7339 u16 16) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2679,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4828 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5852,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2176,(R Z7647 u88 88),Z2176,Z2176⟩,(R u113 Z2934 113)⟩,⟨⟨(R u23 Z320 23),Z5025,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1216,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1216,Z1216⟩,(R u109 Z2313 109),Z3158⟩,⟨⟨(R u107 Z547 107),Z5310,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u113 Z2550 113),Z3467⟩,⟨⟨Z821,(R (R Z5613 u26 26) u90 90),Z821,Z821⟩,⟨Z1863,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1863,Z1863⟩,Z2734,Z3774⟩⟩,⟨⟨⟨Z164,Z4887,Z164,Z164⟩,⟨Z1108,Z6068,Z1108,Z1108⟩,⟨(R u43 Z2222 43),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2994 u90 90)⟩,⟨⟨Z360,Z5052,Z360,Z360⟩,⟨(R u27 Z1384 27),(R Z6927 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u45 Z2332 45),(R Z3207 u128 128)⟩,⟨⟨Z603,(R (R Z5392 u38 38) u102 102),Z603,Z603⟩,⟨Z1627,(R (R Z7226 u64 64) u128 128),Z1627,Z1627⟩,(R u113 Z2604 113),Z3578⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (R (R Z5629 u26 26) u38 38) u90 90) u102 102),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u109 Z1931 109),(R Z7430 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2789,Z3854⟩⟩,⟨⟨⟨Z189,(R (R Z4929 u38 38) u102 102),Z189,Z189⟩,⟨Z1141,(R (R Z6597 u64 64) u128 128),Z1141,Z1141⟩,⟨(R u107 Z2241 107),Z7787,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3061⟩,⟨⟨Z392,(R (R Z5214 u38 38) u102 102),Z392,Z392⟩,⟨(R (R Z1460 u90 90) u91 91),Z6961,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,(R u109 (R u107 Z2421 107) 109),Z3317⟩,⟨⟨(R u109 Z659 109),Z5416,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z7303 u16 16),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,Z2661,Z3641⟩,⟨⟨Z995,(R (R Z5648 u26 26) u90 90),Z995,Z995⟩,⟨Z2049,(R Z7503 u88 88),Z2049,Z2049⟩,Z2830,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26307 ok26307)
