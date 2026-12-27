import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s26264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893987373086) (lf 57349) (lf 57349)) (node (lf 6789194545579406164104) (lf 136353669906516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1843409) (lf 6493992585651732906004) (lf 1843409) (lf 1843409)) (lf 1990771)) (node (node (lf 1138699) (lf 1008911880586788928) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 14966423564) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 1098976176351641650) (lf 1007643) (lf 1007643)) (lf 1121530463204868280)) (node (node (lf 83418980840616371454885892) (lf 1117024657037197340) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956063) (lf 16376291444) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990819) (lf 1098981674178215972) (lf 1990819) (lf 1990819)) (lf 3293455)) (node (node (lf 1843361) (lf 9298059825442386935848) (lf 1843361) (lf 1843361)) (node (lf 128106595147913) (lf 6272631652368769122316) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 12617908272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375457))) (node (node (node (lf 1597587) (lf 1008898686447255592) (lf 1597587) (lf 1597587)) (node (lf 7315169293) (lf 1144024264971190330) (lf 7315169293) (lf 7315169293)) (node (lf 134704470204565) (lf 12617678868) (lf 134704470204565) (lf 134704470204565)) (lf 112434528969722038816768052)) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 950360687451242532) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 12751994942) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756252)) (node (node (lf 10671546503) (lf 105563719991326) (lf 10671546503) (lf 10671546503)) (node (lf 106115691421873) (lf 936836692550746120) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 8560118003799113007142) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 1026913085091496068) (lf 136351522422836) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 846773496364531724) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 129754318340146) (lf 16980484331) (lf 16980484331)) (lf 3195245))) (node (node (node (lf 11074117765) (lf 14227767331) (lf 11074117765) (lf 11074117765)) (node (lf 12819161231) (lf 8855365002464456196160) (lf 12819161231) (lf 12819161231)) (node (lf 1827033) (lf 801732003874881574) (lf 1827033) (lf 1827033)) (lf 139104664330421)) (node (node (lf 14026924173) (lf 864783491727163420) (lf 14026924173) (lf 14026924173)) (node (lf 1515577) (lf 1062965521677123622) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 7674593222366639472676) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 972878684649324680) (lf 9371810767442782191646) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 846773496096096264) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 96768432144426) (lf 16577781927) (lf 16577781927)) (lf 3277113)) (node (node (lf 31339370061863) (lf 9150666023434607001652) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970472298791052) (lf 107761535320076) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175194319) (lf 13154877508) (lf 16175194319) (lf 16175194319)) (lf 3473785))) (node (node (node (lf 1188972292462395396) (lf 16912769148) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1581233) (lf 9150666041026793046100) (lf 1581233) (lf 1581233)) (node (lf 8120967257) (lf 801737501433020464) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 936836692953890952) (lf 138546787074076) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16711622825) (lf 1098994319904112696) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 9002803831672416895012) (lf 876645) (lf 876645)) (lf 3260675)) (node (node (lf 10551960965571011592206) (lf 116559507521576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 6272559594774731063308) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 9003074050948594499626) (lf 136904835915945) (lf 136904835915945)) (lf 3293509)) (node (node (lf 97318121824421) (lf 123158187999296) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125265038) (lf 882808890587643918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 127557308317776) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 107212987383838) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 136354475212896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948553) (lf 90169885884436) (lf 16174948553) (lf 16174948553)) (lf 16577880243)) (node (node (lf 10403029131) (lf 1080971125838446656) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 1062965520066510862) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 936849888300892216) (lf 1810635) (lf 1810635)) (lf 8523833459)) (node (node (lf 12147925125) (lf 6641584558137745408030) (lf 12147925125) (lf 12147925125)) (node (lf 140200686117023) (lf 76974940848136) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 319523) (lf 9150666016837537234984) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 8707601870102859120652) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 9003056039848619868208) (lf 7449960491) (lf 7449960491)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (node (lf 16040468651) (lf 1117015860944044090) (lf 16040468651) (lf 16040468651)) (node (lf 9002984002601856041108) (lf 765702107344224292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320661)) (node (node (lf 13892706443) (lf 1117015865977405536) (lf 13892706443) (lf 13892706443)) (node (lf 101716973625493) (lf 950367284521107492) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820701) (lf 1098992669026058320) (lf 6241820701) (lf 6241820701)) (lf 139105067245757)) (node (node (lf 10805764233) (lf 123155906297886) (lf 10805764233) (lf 10805764233)) (node (lf 106115557171361) (lf 10738532360) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 936852087726800934) (lf 16443547845) (lf 16443547845)) (lf 3309863)) (node (node (lf 1324114368224616482) (lf 7600923348458071916596) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15906463885) (lf 8707664920497642422284) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 1062952878501363768) (lf 16980484325) (lf 16980484325)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 15033172003) (lf 13221798021) (lf 13221798021)) (node (lf 855780697633505422) (lf 8855392024062220468288) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728711) (lf 1062940782262845478) (lf 1728711) (lf 1728711)) (lf 9298276040563618382004)) (node (node (lf 14027071631) (lf 1144013269854748700) (lf 14027071631) (lf 14027071631)) (node (lf 66524816023593) (lf 14966669354) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 6567806592340562624548) (lf 1843297) (lf 1843297)) (lf 140204578889919)) (node (node (lf 2080612379) (lf 9150666011339979096094) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 101164197019656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 846777896424374314) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 57728185999399) (lf 12885426234) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139599) (lf 134149814779916) (lf 44535523139599) (lf 44535523139599)) (node (lf 9372026984762366017742) (lf 13960183888) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3219847))) (node (node (node (lf 1188989886728839174) (lf 116559171977274) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 16174686377) (lf 9372081019704308629600) (lf 16174686377) (lf 16174686377)) (node (lf 16711885013) (lf 882802294725836848) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466033208)) (node (node (lf 936845490254872712) (lf 1080969471201902620) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11584834533905444192282) (lf 129756533588076) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 8707664933691781955620) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 138549740404776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 738678309214519308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 8707664940288851722288) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 97318121824393) (lf 139650862661696) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434569) (lf 747685509006147604) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 129757942218856) (lf 132507192107217) (lf 132507192107217)) (lf 10939219996)))) (node (node (node (node (lf 1138823) (lf 1080953531370700830) (lf 1138823) (lf 1138823)) (node (lf 3288686605) (lf 138554572243056) (lf 3288686605) (lf 3288686605)) (node (lf 1728707) (lf 8707655917696434176020) (lf 1728707) (lf 1728707)) (lf 68727597867123)) (node (node (lf 11476787339) (lf 1117002671837872200) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 116011094409236) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 104466222415934) (lf 1826971) (lf 1826971)) (lf 17114833147)) (node (node (lf 954862087049461892) (lf 9371702681051725103134) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356228145) (lf 846758102933078024) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852630117) (lf 846770199574429734) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 1368227) (lf 9372080988917983051816) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 6494019602851450667020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 130853695766576) (lf 16040943819) (lf 16040943819)) (lf 3195235))) (node (node (node (lf 2483134469) (lf 1008905279020490804) (lf 2483134469) (lf 2483134469)) (node (lf 16040583345) (lf 1135043453861691450) (lf 16040583345) (lf 16040583345)) (node (lf 729111) (lf 855774099891798052) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 1302671) (lf 1135039060579942512) (lf 1302671) (lf 1302671)) (node (lf 134702859460773) (lf 1071972720797663268) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980386013) (lf 15570567272) (lf 16980386013) (lf 16980386013)) (lf 139104127525053)) (node (node (lf 12416458901) (lf 139648580960286) (lf 12416458901) (lf 12416458901)) (node (lf 869299194305118384) (lf 7231862342004387381256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 129753513033766) (lf 7047274535) (lf 7047274535)) (lf 3244337)) (node (node (lf 11342766215) (lf 7822320306140008218676) (lf 11342766215) (lf 11342766215)) (node (lf 15906513037) (lf 101164465455116) (lf 15906513037) (lf 15906513037)) (node (lf 13503584177088541573222) (lf 129754720993336) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3277173))) (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 7822347338732888768584) (lf 1450033) (lf 1450033)) (node (lf 2023623) (lf 801734202898137130) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 14026907785) (lf 13825064988) (lf 14026907785) (lf 14026907785)) (node (lf 12953526453) (lf 14161412144) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348688) (lf 9002776810074652622884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555359906676926)) (node (node (lf 10671579275) (lf 98967321215016) (lf 10671579275) (lf 10671579275)) (node (lf 13490495621) (lf 1044938476770623496) (lf 13490495621) (lf 13490495621)) (node (lf 108807751488355205487820872) (lf 936852087995236394) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440961)) (node (node (lf 57727649128485) (lf 15033172026) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 792721504877281294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946225) (lf 1071986466303623276) (lf 62129856946225) (lf 62129856946225)) (lf 3441021))) (node (node (node (lf 13490004103) (lf 136350381572154) (lf 13490004103) (lf 13490004103)) (node (lf 11289920812058490978322) (lf 950340894362599432) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843417) (lf 1098975076840013872) (lf 1843417) (lf 1843417)) (lf 136905775456441)) (node (node (lf 12013707411) (lf 954876376337989660) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472885) (lf 1827004) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925351) (lf 8560118002699601379364) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 8191210140077751713934) (lf 1134999473396072488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 801728703997820940) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 8560118009296671146032) (lf 136905372803273) (lf 136905372803273)) (lf 3342673)) (node (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027448521) (lf 828750302298963988) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856689) (lf 134156391448686) (lf 132507057856689) (lf 132507057856689)) (lf 116561319460892)))) (node (node (node (node (lf 1204363) (lf 13087604776) (lf 1204363) (lf 1204363)) (node (lf 7315218445) (lf 139654889193596) (lf 7315218445) (lf 7315218445)) (node (lf 64327135043605) (lf 846777894947979284) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867061)) (node (node (lf 1155085) (lf 1135020366734786638) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 950350791846445092) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056395) (lf 129754989854828) (lf 2056395) (lf 2056395)) (lf 17114816747)) (node (node (lf 1237139) (lf 8855247890182446678046) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 792721504474628104) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 8560081975002093977638) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 6778331173) (lf 113261777895476) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 8707628891700623392780) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 101167015591986) (lf 1941613) (lf 1941613)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (node (lf 16040419495) (lf 7822320312737077985344) (lf 16040419495) (lf 16040419495)) (node (lf 581655) (lf 1071946882005975076) (lf 581655) (lf 581655)) (lf 136905641205941)) (node (node (lf 13892837519) (lf 954849988058529820) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424759972) (lf 1004399485067329574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794719) (lf 16375873652) (lf 794719) (lf 794719)) (lf 1139548160517701820)) (node (node (lf 14564139145) (lf 1144001175226892318) (lf 14564139145) (lf 14564139145)) (node (lf 869298094524989600) (lf 846767998537875464) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257863) (lf 846773498377797674) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 26940786663461) (lf 9150539922645040398388) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906611341) (lf 1062952875548573708) (lf 15906611341) (lf 15906611341)) (node (lf 140203907735783) (lf 1044939579771912254) (lf 140203907735783) (lf 140203907735783)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446953) (lf 9298276015816687157320) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 1044928582776586282) (lf 6510288981) (lf 6510288981)) (lf 16712130791)) (node (node (lf 14027071625) (lf 16643981340) (lf 14027071625) (lf 14027071625)) (node (lf 16711622837) (lf 1062965522482430002) (lf 16711622837) (lf 16711622837)) (node (lf 1013431976714764448) (lf 846773497975144484) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3187075)) (node (node (lf 1279072873654468628) (lf 9150395800859894513704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 14295801989) (lf 130851011411976) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487591464) (lf 12617859114) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178821)) (node (node (lf 31339370061833) (lf 17046683706) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532684431) (lf 846766899428884494) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 129755123646526) (lf 62129722695761) (lf 62129722695761)) (lf 3383707))) (node (node (node (lf 1384585) (lf 900827140743299136) (lf 1384585) (lf 1384585)) (node (lf 1089970077883973778) (lf 1044951121154342920) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007709) (lf 855781796473192498) (lf 1007709) (lf 1007709)) (lf 1121531563521933496)) (node (node (lf 46731190509573) (lf 1008922871206674460) (lf 46731190509573) (lf 46731190509573)) (node (lf 16912982196) (lf 15570985064) (lf 16912982196) (lf 16912982196)) (node (lf 1990891) (lf 936852087592583204) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 12953329823) (lf 7822284270745919422504) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877828) (lf 1044923083876270092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063176) (lf 936852088397889584) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539285)) (node (node (lf 128105521160357) (lf 131955220676686) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206729) (lf 1062937482922655764) (lf 15101206729) (lf 15101206729)) (lf 8892402629997261095088) (lf 136352529055772))))) (node (node (node (node (node (lf 155655) (lf 10940039198) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1974481) (lf 846766899831537684) (lf 1974481) (lf 1974481)) (lf 7852679219)) (node (node (lf 1006739467) (lf 1008913531800387648) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 950349690858405902) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 11946688562) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056315)) (node (node (lf 12147925139) (lf 1135039055815114780) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705567) (lf 720652915320127496) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 12617809956) (lf 1597603) (lf 1597603)) (lf 3326223)) (node (node (lf 15101075617) (lf 9371846801737359360040) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 6493992581253686394892) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 104465416306736) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 1008913530189774888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351139265060618276) (lf 1144027563506122810) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9003002018649834406084) (lf 129752305074196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676543674628493180980)) (node (node (lf 1216014781350232070) (lf 1080980471888609364) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103916265447589) (lf 1004403882979688484) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389402717) (lf 1062957274937262148) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 10805764245) (lf 109961766567966) (lf 10805764245) (lf 10805764245)) (node (lf 106115691421857) (lf 1044923083607834632) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443613413) (lf 101166210285606) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 8412526037914533249156) (lf 138550545711156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027415693) (lf 8707655913298387664908) (lf 14027415693) (lf 14027415693)) (node (lf 139104396091621) (lf 134152364916786) (lf 139104396091621) (lf 139104396091621)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 14228414548) (lf 13221601413) (lf 13221601413)) (node (lf 16040583335) (lf 9298086860234290741312) (lf 16040583335) (lf 16040583335)) (node (lf 1777863) (lf 828753601639153702) (lf 1777863) (lf 1777863)) (lf 134705544077493)) (node (node (lf 11879440521) (lf 12080021532) (lf 11879440521) (lf 11879440521)) (node (lf 35737953542185) (lf 14161330214) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 8560036937906308562980) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 972878685320429704) (lf 7600959365160463040542) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 8560081958509419560968) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 846774597889441834) (lf 15503777959) (lf 15503777959)) (lf 3309881)) (node (node (lf 26940786663433) (lf 9298239976024551850036) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970471896088716) (lf 114358605185036) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17114718443) (lf 1044949475376562256) (lf 17114718443) (lf 17114718443)) (lf 3506553))) (node (node (node (lf 1188989884648439812) (lf 16913031292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174817457) (lf 9298239993616737894484) (lf 16174817457) (lf 16174817457)) (node (lf 8120901705) (lf 828759099197292592) (lf 8120901705) (lf 8120901705)) (lf 66528306077753)) (node (node (lf 936845489046913160) (lf 139646432919580) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1116998273120764072) (lf 14161477688) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 942183) (lf 96768029491236) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 123156577386536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 6493920523659648335884) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 129753781469226) (lf 128108608430249) (lf 128108608430249)) (lf 3342661)) (node (node (lf 101716168335525) (lf 131954281152576) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 1044938477173276686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 129756331606096) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 846767999343181844) (lf 16175079633) (lf 16175079633)) (lf 16846315699)) (node (node (lf 11476770955) (lf 954873085252239432) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 14161133582) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 1044936279357980728) (lf 2056413) (lf 2056413)) (lf 8523833451)) (node (node (lf 14295408773) (lf 92369580261406) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 720654014831771656) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 9003074047650059616292) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 352291) (lf 9298239969427482083368) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 90169349013516) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 127555160834096) (lf 16040960235) (lf 16040960235)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (node (lf 12819243175) (lf 1144037459110920250) (lf 12819243175) (lf 12819243175)) (node (lf 9003002017000365523092) (lf 792723705108496420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320629)) (node (node (lf 10671480967) (lf 1135030264486920288) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 950373881590972452) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369885) (lf 1062977066146562152) (lf 8389369885) (lf 8389369885)) (lf 139105067180221)) (node (node (lf 12416458903) (lf 131951999451166) (lf 12416458903) (lf 12416458903)) (node (lf 106115557105825) (lf 6125057697579801018376) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547813) (lf 1044938478783889446) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 10847144904496058220550) (lf 7822284277342989189172) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906513093) (lf 97865930522636) (lf 15906513093) (lf 15906513093)) (node (lf 1135039063399416036) (lf 1098981675520393272) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 15033720928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071953479747289230) (lf 8855446067257749012544) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023635) (lf 1098969579281874982) (lf 2023635) (lf 2023635)) (lf 9150688575524852891828)) (node (node (lf 14027202703) (lf 475164) (lf 14027202703) (lf 14027202703)) (node (lf 11511308769138242388008) (lf 1004403883784994864) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12986944728738600517712) (lf 6789167521225479897124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 3959660571) (lf 9298239963929923944478) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 855787292420718600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 8707691958588081111082) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 57727112241161) (lf 13422362682) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 720657313769357326) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 1062977068025610344) (lf 1974385) (lf 1974385)) (lf 3375485))) (node (node (node (lf 1188989886728839172) (lf 123156241842234) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16174817457) (lf 9298276037806919712880) (lf 16174817457) (lf 16174817457)) (node (lf 1777877) (lf 936845490254381104) (lf 1777877) (lf 1777877)) (lf 13872496543862660726840)) (node (node (lf 1543675923) (lf 954873077803057180) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 129757338894444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 97867541135396) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 139649252048936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 747685508469276684) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 97868346441776) (lf 136904835899593) (lf 136904835899593)) (lf 3457359)) (node (node (lf 128104984289447) (lf 123158724870216) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 765699907515662356) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107185) (lf 130857453863016) (lf 132507192107185) (lf 132507192107185)) (lf 105564055535644)))) (node (node (node (node (lf 1204359) (lf 1080971123556745246) (lf 1204359) (lf 1204359)) (node (lf 7315267627) (lf 139654083887216) (lf 7315267627) (lf 7315267627)) (node (lf 1990867) (lf 96766955749396) (lf 1990867) (lf 1990867)) (lf 68727329415253)) (node (node (lf 11476885643) (lf 1135017070347386952) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741415444) (lf 1062965520469164052) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728715) (lf 107764757299268) (lf 1728715) (lf 1728715)) (lf 16980599027)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 738678308946083848) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 6789194543922755797030) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 1400995) (lf 12080070708) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 6567806579146423091212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 134152230699056) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 1144013272338382900) (lf 4630618117) (lf 4630618117)) (node (lf 16040468623) (lf 1144050653250650170) (lf 16040468623) (lf 16040468623)) (node (lf 679959) (lf 882795697656070180) (lf 679959) (lf 679959)) (lf 139104933028053)) (node (node (lf 13892837519) (lf 1135043458626453624) (lf 13892837519) (lf 13892837519)) (node (lf 134702859460757) (lf 1098994318561935396) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810645) (lf 15839002732) (lf 1810645) (lf 1810645)) (lf 1139548161054703836)) (node (node (lf 12416360585) (lf 1008893184392511518) (lf 12416360585) (lf 12416360585)) (node (lf 869299194305118368) (lf 8560027915313891016712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 134151559610406) (lf 7449927719) (lf 7449927719)) (lf 3309873)) (node (node (lf 15503532199) (lf 8855337974269622157364) (lf 15503532199) (lf 15503532199)) (node (lf 15906611397) (lf 882808890453426188) (lf 15906611397) (lf 15906611397)) (node (lf 13503521126143666995278) (lf 134152767569976) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 4362477609) (lf 8265096218100487585864) (lf 4362477609) (lf 4362477609)) (node (lf 1630359) (lf 828755800662409258) (lf 1630359) (lf 1630359)) (lf 8523817079)) (node (node (lf 11879587981) (lf 14227767324) (lf 11879587981) (lf 11879587981)) (node (lf 136902151184565) (lf 14966718512) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457315920) (lf 93469494558756) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148553160883421374)) (node (node (lf 86871821664394) (lf 7379508369780556333096) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377215173) (lf 1071960074534895624) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205487820840) (lf 1044938479052324906) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497)) (node (node (lf 31338833158153) (lf 16107044922) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 828750301896310798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 15839232108) (lf 62129856913489) (lf 62129856913489)) (lf 3506557))) (node (node (node (lf 1122437) (lf 136352529055802) (lf 1122437) (lf 1122437)) (node (lf 98968060313746) (lf 950349690455752712) (lf 98968060313746) (lf 98968060313746)) (node (lf 16711885001) (lf 11812470832) (lf 16711885001) (lf 16711885001)) (lf 136905641238713)) (node (node (lf 7748434236364146507923) (lf 1080977167783411740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886450356) (lf 14161526846) (lf 12886450356) (lf 12886450356)) (node (lf 1990887) (lf 8707691955289546227748) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1319071) (lf 1144006672785031208) (lf 1319071) (lf 1319071)) (node (lf 48933166948361) (lf 828750301762093068) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803241) (lf 8707691961886615994416) (lf 136905372803241) (lf 136905372803241)) (lf 3391829)) (node (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712335) (lf 103364831641620) (lf 1712335) (lf 1712335)) (lf 132507057660081) (lf 123158389325852)))) (node (node (node (node (lf 1335435) (lf 92369915953192) (lf 1335435) (lf 1335435)) (node (lf 3288637453) (lf 927847081589604410) (lf 3288637453) (lf 3288637453)) (node (lf 102762974726248130400632900) (lf 7674674278363839266836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528305913909)) (node (node (lf 1206980094170578948) (lf 1008922871206674467) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915996995749) (lf 1004393987374891044) (lf 103915996995749) (lf 103915996995749)) (node (lf 1663131) (lf 134153036365940) (lf 1663131) (lf 1663131)) (lf 1144052860663513322)) (node (node (lf 1302679) (lf 9150395795362336374814) (lf 1302679) (lf 1302679)) (node (lf 1441187619047669808) (lf 828750301493657608) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 96768163708966) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 88255274414891845003001860) (lf 116560312827956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695947) (lf 93467883945996) (lf 1695947) (lf 1695947)) (node (lf 8389533805) (lf 1098981675117740082) (lf 8389533805) (lf 8389533805)) (lf 3228009))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (node (lf 12819193999) (lf 8855337980866691924032) (lf 12819193999) (lf 12819193999)) (node (lf 974871) (lf 11007164452) (lf 974871) (lf 974871)) (lf 136905641074869)) (node (node (lf 9597722761) (lf 1134993975837704220) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424759956) (lf 950360687585460262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778319) (lf 6494001601647080685604) (lf 778319) (lf 778319)) (lf 9335178535360133824700)) (node (node (lf 828750302433935496) (lf 7600923336363444011038) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 565315) (lf 8560036922513145774088) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8560081977201117233194) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 31338833174565) (lf 8855446060660679245876) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791108) (lf 1071960074803331084) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194343) (lf 12752224318) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667154984) (lf 8855392031758801862734) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5973385289) (lf 1062942981286101034) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 14027202697) (lf 16912449564) (lf 14027202697) (lf 14027202697)) (node (lf 12953526441) (lf 116011094704184) (lf 12953526441) (lf 12953526441)) (node (lf 1013431976714698912) (lf 7674638258362913259556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195139)) (node (node (lf 1279072873654468620) (lf 11274764328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670170696942895236) (lf 134149546344456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 104465013653546) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205)) (node (node (lf 57728186064937) (lf 109964048269376) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297862) (lf 846767998940528654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 129755526299716) (lf 62129722695729) (lf 62129722695729)) (lf 3408255))) (node (node (node (lf 1646729) (lf 927847081589604387) (lf 1646729) (lf 1646729)) (node (lf 133052920774802) (lf 1062965519663857672) (lf 133052920774802) (lf 133052920774802)) (node (lf 761883) (lf 936846589766008882) (lf 761883) (lf 761883)) (lf 1121531563521802424)) (node (node (lf 46732801187861) (lf 1117009263874179100) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1071986467847127148) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 1044938478649671716) (lf 1925315) (lf 1925315)) (lf 3162383)) (node (node (lf 15100813471) (lf 8265006128515753967656) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527523827993837576) (lf 1062937482385784844) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579048063144) (lf 1044938479454978096) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424599)) (node (node (lf 128104447385737) (lf 139651802185806) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948553) (lf 1098966279941685268) (lf 16174948553) (lf 16174948553)) (lf 1085498367919390896) (lf 138551552344092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087522846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353737) (lf 7674584206371291693076) (lf 132506252353737) (lf 132506252353737)) (lf 16846332147)) (node (node (lf 2885787659) (lf 1080969474624847936) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 950360685974847502) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 103366442352696) (lf 1827037) (lf 1827037)) (lf 8523849851)) (node (node (lf 14295408787) (lf 1144050653250650140) (lf 14295408787) (lf 14295408787)) (node (lf 12953575583) (lf 846753704886501384) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 104464611000356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 15101075617) (lf 8855364989270316662824) (lf 15101075617) (lf 15101075617)) (node (lf 114912455598217) (lf 846766899294666764) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 107763951239216) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (node (lf 11879669927) (lf 1008922871206674490) (lf 11879669927) (lf 11879669927)) (node (lf 8117540287063797563540) (lf 134150351650836) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 112434676557187076642734132)) (node (node (lf 10671480971) (lf 1144030866671910996) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 116011094540324) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510321693) (lf 13154648132) (lf 6510321693) (lf 6510321693)) (lf 1711436585663037532)) (node (node (lf 10134659209) (lf 113260301500446) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 1062937482117349384) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 855787294433984550) (lf 15906676933) (lf 15906676933)) (lf 3227943)) (node (node (lf 1026919682161262724) (lf 139650057355316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906463941) (lf 96766418878476) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 855787295641944120) (lf 16175177957) (lf 16175177957)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (node (lf 16040386703) (lf 9371873836529263165504) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 103365234393126) (lf 2023641) (lf 2023641)) (lf 9298276040563618513108)) (node (node (lf 14026924169) (lf 954862082686615580) (lf 14026924169) (lf 14026924169)) (node (lf 66524816023605) (lf 122608164356138) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 91270471270436) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 972878685320413320) (lf 9298059819944828796958) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11953868501719538221060) (lf 96766150443016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 8707664936990316838954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 57727649128487) (lf 9372062981116543303732) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472298741900) (lf 127552744914956) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 17114718439) (lf 1062963873886077008) (lf 17114718439) (lf 17114718439)) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 17046986878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1974449) (lf 9298276022413756923988) (lf 1974449) (lf 1974449)) (node (lf 15101272277) (lf 103365905481776) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164312)) (node (node (lf 936845490254889100) (lf 954868679756480540) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 34638576115755) (lf 116011631607876) (lf 34638576115755) (lf 34638576115755)) (node (lf 106994141370981130044981282) (lf 846774597486788644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 131952670539816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 8707529812508821061644) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 134151828045866) (lf 136905372803301) (lf 136905372803301)) (lf 3424585)) (node (node (lf 92919941079177) (lf 136352327729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 1062952875682791438) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 130855843250256) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1335324)))) (node (node (node (node (lf 1335429) (lf 927831144039825438) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 139653010145376) (lf 128654337392778) (lf 128654337392778)) (node (lf 696403) (lf 6494019607249497178132) (lf 696403) (lf 696403)) (lf 9224480056519836713138)) (node (node (lf 13624254603) (lf 1008916280780783688) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 950349691261059092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 1098979474886524984) (lf 1810587) (lf 1810587)) (lf 8523833403)) (node (node (lf 14295670933) (lf 756691602709479454) (lf 14295670933) (lf 14295670933)) (node (lf 139650863194270) (lf 846754804398145544) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258181) (lf 129753378816036) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 417827) (lf 9372026945722454507560) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 846767998806310924) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 9003074054247129382960) (lf 15906726059) (lf 15906726059)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 864790095440904244) (lf 4630585349) (lf 4630585349)) (node (lf 11879637135) (lf 1135039055815114810) (lf 11879637135) (lf 11879637135)) (node (lf 729159) (lf 828752502127525924) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 1171591) (lf 1144037461594194016) (lf 1171591) (lf 1171591)) (node (lf 134702591025301) (lf 1044951123033391140) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305045) (lf 1071984265401319528) (lf 15101305045) (lf 15101305045)) (lf 139104664527037)) (node (node (lf 12416376969) (lf 136350046027806) (lf 12416376969) (lf 12416376969)) (node (lf 106115288670369) (lf 6493992579054663139336) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 1071960076548161574) (lf 15369543845) (lf 15369543845)) (lf 3391789)) (node (node (lf 10847144904496058220550) (lf 8265006135112823734324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027366541) (lf 846777894411108364) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 12617973816) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731369614) (lf 9371954901322555981888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728663) (lf 11141382182) (lf 1728663) (lf 1728663)) (lf 9298262528114529304756)) (node (node (lf 10805682313) (lf 12885426204) (lf 10805682313) (lf 10805682313)) (node (lf 1405189058262892584) (lf 116011094638640) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12986944728738600517712) (lf 846770199440212004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942)) (node (node (lf 3959676955) (lf 9298275992726942973982) (lf 3959676955) (lf 3959676955)) (node (lf 14295834821) (lf 882808890184990728) (lf 14295834821) (lf 14295834821)) (node (lf 62129453998121) (lf 101166478721066) (lf 62129453998121) (lf 62129453998121)) (lf 3375425)) (node (node (lf 31339370061861) (lf 13825065018) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028197556239) (lf 738678309348737038) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 1071984267280367720) (lf 62129856946281) (lf 62129856946281)) (lf 3391869))) (node (node (node (lf 1122439) (lf 131952334995514) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 9372081028500401651824) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 1044931881311469616) (lf 15101272265) (lf 15101272265)) (lf 13872496542763149099064)) (node (node (lf 3422724115) (lf 1117002666804314140) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 134154580099188) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 846777896021721124) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 8191210140627843104910) (lf 1008898681950650408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 765699906978791436) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 846777896827027504) (lf 136904835899561) (lf 136904835899561)) (lf 3244369)) (node (node (lf 128105521160359) (lf 131954818023496) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192777) (lf 792721505279934484) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 134155988795496) (lf 132507192074449) (lf 132507192074449)) (lf 107215269134364)))) (node (node (node (node (lf 1335431) (lf 1144021518340046878) (lf 1335431) (lf 1335431)) (node (lf 2885984269) (lf 138555109113976) (lf 2885984269) (lf 2885984269)) (node (lf 1728659) (lf 846774596413046804) (lf 1728659) (lf 1728659)) (lf 64329148440629)) (node (node (lf 13624500363) (lf 1144024267454660680) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447603) (lf 14161510560) (lf 103916265447603) (lf 103916265447603)) (node (lf 2056403) (lf 114361827065936) (lf 2056403) (lf 2056403)) (lf 16980599019)) (node (node (lf 2080563219) (lf 810734798238023710) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 747685508200841224) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 846773498109362214) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 6789167508031340363788) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 846777896961245234) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 4630683653) (lf 1335354) (lf 4630683653) (lf 4630683653)) (node (lf 12819194023) (lf 1144052852273938490) (lf 12819194023) (lf 12819194023)) (node (lf 778263) (lf 1044925284241702948) (lf 778263) (lf 778263)) (lf 139104933028021)) (node (node (lf 1695887) (lf 1144052856904466556) (lf 1695887) (lf 1695887)) (node (lf 134702322458773) (lf 14161313828) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1099009161700474990) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703804)) (node (node (lf 12416458889) (lf 1116979577060016158) (lf 12416458889) (lf 12416458889)) (node (lf 869299194305052832) (lf 90169080578056) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040927463) (lf 6567833617236861780010) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 1035920284480454790) (lf 9150485879449511854132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14832672909) (lf 936852085981970444) (lf 14832672909) (lf 14832672909)) (node (lf 140203907735787) (lf 882809993186279486) (lf 140203907735787) (lf 140203907735787)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 8855392028460266979400) (lf 7583703081) (lf 7583703081)) (node (lf 2023575) (lf 103365502828586) (lf 2023575) (lf 2023575)) (lf 16712130803)) (node (node (lf 14027202701) (lf 15033171996) (lf 14027202701) (lf 14027202701)) (node (lf 12416622761) (lf 950360688390766642) (lf 12416622761) (lf 12416622761)) (node (lf 1013431976714764496) (lf 6567833613938326896676) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054)) (node (node (lf 1279038238836817932) (lf 7822230227550390878248) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 12617580552) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1062952877561839658) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)) (node (node (lf 57728185999397) (lf 16643981370) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 103364831592462) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 15973449838) (lf 62129856913457) (lf 62129856913457)) (lf 3539325))) (node (node (node (lf 11342520453) (lf 139651063988282) (lf 11342520453) (lf 11342520453)) (node (lf 133052988022946) (lf 950360685572194312) (lf 133052988022946) (lf 133052988022946)) (node (lf 1777865) (lf 828760198708920370) (lf 1777865) (lf 1777865)) (lf 136904835801273)) (node (node (lf 1220629) (lf 1117005965339246620) (lf 1220629) (lf 1220629)) (node (lf 138551351550132) (lf 14966833214) (lf 138551351550132) (lf 138551351550132)) (node (lf 1892547) (lf 101166076067876) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 12953329823) (lf 7379562412976084877352) (lf 12953329823) (lf 12953329823)) (node (lf 57729259970569) (lf 103364831576076) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 101166881374256) (lf 132506789159081) (lf 132506789159081)) (lf 3424597)) (node (node (lf 128104984289445) (lf 116562057658446) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448521) (lf 936836693356052500) (lf 14027448521) (lf 14027448521)) (lf 132506789224625) (lf 131952334995484)))) (node (node (node (node (lf 1597579) (lf 864783498371137576) (lf 1597579) (lf 1597579)) (node (lf 7315267621) (lf 1008911876090232890) (lf 7315267621) (lf 7315267621)) (node (lf 102762089264516544363790356) (lf 1044938477575929876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329169461)) (node (node (lf 1155211) (lf 1008922875703066708) (lf 1155211) (lf 1155211)) (node (lf 103915996995733) (lf 1004399484933111844) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056347) (lf 1540256) (lf 2056347) (lf 2056347)) (lf 2072701)) (node (node (lf 1237127) (lf 9371756724247253647390) (lf 1237127) (lf 1237127)) (node (lf 175926222979120) (lf 103364831543304) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443580645) (lf 846777896155938854) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 810740302977712260) (lf 123157382692916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1925323) (lf 6567833600744187363340) (lf 1925323) (lf 1925323)) (node (lf 13429788193594314408036) (lf 12617924658) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 16040583339) (lf 9298059838636526469184) (lf 16040583339) (lf 16040583339)) (node (lf 103367511432038938879508502) (lf 765703206855852070) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664461525)) (node (node (lf 10805698701) (lf 810740295393411100) (lf 10805698701) (lf 10805698701)) (node (lf 9002839869819446395028) (lf 1004403883113906214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1040479) (lf 6789149506826970382372) (lf 1040479) (lf 1040479)) (lf 1139544861982818492)) (node (node (lf 972865490509791368) (lf 8855301933377975222302) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8707655929791062081578) (lf 16040911047) (lf 16040911047)) (lf 3522869)) (node (node (lf 22542605918217) (lf 9298167918430513791028) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280788394124) (lf 12617613324) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 140203907735759) (lf 936856487249707076) (lf 140203907735759) (lf 140203907735759)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460905) (lf 9298167936022699835476) (lf 12953460905) (lf 12953460905)) (node (lf 8120901717) (lf 1098971778305130538) (lf 8120901717) (lf 8120901717)) (lf 17114783975)) (node (node (lf 14027202721) (lf 17046683676) (lf 14027202721) (lf 14027202721)) (node (lf 136902151184553) (lf 1044951124375568440) (lf 136902151184553) (lf 136902151184553)) (node (lf 1013431976446263456) (lf 8560081973902582349860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227907)) (node (node (lf 1279072873654419468) (lf 105564391079976) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 846754804666581004) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 9003056036550084984874) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)) (node (node (lf 57727649128457) (lf 113262583201856) (lf 57727649128457) (lf 57727649128457)) (node (lf 8191291231262545068174) (lf 846770197963816974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 130855037943876) (lf 62129722499121) (lf 62129722499121)) (lf 3441023))) (node (node (node (lf 13490266249) (lf 927847087293972544) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 116011094343692) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 1044932980823097394) (lf 1007691) (lf 1007691)) (lf 9187586568371679461560)) (node (node (lf 10182836931262867980292) (lf 1144030862041055260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244511) (lf 1099008065611399276) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 1062952877159186468) (lf 1925283) (lf 1925283)) (lf 3211535)) (node (node (lf 123708011454623) (lf 8855301938875533361192) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877768) (lf 1098966279404814348) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 1062952877964492848) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)) (node (node (lf 128105521225897) (lf 123159530176596) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712329) (lf 10738630676) (lf 1712329) (lf 1712329)) (lf 1085498367650955440) (lf 139651063988252))))) (node (node (node (node (node (lf 1106053) (lf 89620801339422) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123400) (lf 131956428636256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15101206729) (lf 8707601874500905631764) (lf 15101206729) (lf 15101206729)) (lf 16443662515)) (node (node (lf 2885804043) (lf 1080969471201927232) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 116011094360078) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 855785095008075832) (lf 1810643) (lf 1810643)) (lf 8389615675)) (node (node (lf 117110136283283) (lf 1144052852273938460) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 7231754255613330292744) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 303139) (lf 9371954888128416448552) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 7231862344203410636812) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 114361021104176) (lf 7315742763) (lf 7315742763)) (lf 3473761))) (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 11879669903) (lf 1117009263874179130) (lf 11879669903) (lf 11879669903)) (node (lf 9003002018649834406036) (lf 747687708834709540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 1171595) (lf 1080987068958376032) (lf 1171595) (lf 1171595)) (node (lf 134702859493557) (lf 122608164306980) (lf 134702859493557) (lf 134702859493557)) (node (lf 8389369941) (lf 1044949473497514064) (lf 8389369941) (lf 8389369941)) (lf 139105067245805)) (node (node (lf 12416376981) (lf 116558836432926) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 1098966279136378888) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 882808892198256678) (lf 15906676901) (lf 15906676901)) (lf 3260711)) (node (node (lf 1324080283297005574) (lf 1116991671687921716) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13624713357) (lf 846774595876175884) (lf 13624713357) (lf 13624713357)) (node (lf 16980517101) (lf 1044938479991849016) (lf 16980517101) (lf 16980517101)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (node (lf 16040583311) (lf 8265096213702441074752) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 1044926383753330726) (lf 1777815) (lf 1777815)) (lf 9298276040563618513076)) (node (node (lf 11879587983) (lf 1008905279020367900) (lf 11879587983) (lf 11879587983)) (node (lf 66524279119913) (lf 14161362986) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 6494019616045590200356) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 9298086841542593069086) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 846777894142672904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 31338833174537) (lf 9372080995515052818484) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 129751768203276) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1071971073140834384) (lf 17114718415) (lf 17114718415)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 17047249022) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460905) (lf 9372063005305799114848) (lf 12953460905) (lf 12953460905)) (node (lf 14564368585) (lf 855780696961564720) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164280)) (node (node (lf 936845490254889096) (lf 1008911876090232860) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 67623924949035) (lf 127557510332520) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 7674647265562168016932) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 136350717116456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 81373255860236) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 8560090987698906873904) (lf 132506789388489) (lf 132506789388489)) (lf 3457353)) (node (node (lf 128104447402149) (lf 138551351017536) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 12617629710) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107241) (lf 9003074085033454960744) (lf 132507192107241) (lf 132507192107241)) (lf 1597468)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 3288686629) (lf 136355548954736) (lf 3288686629) (lf 3288686629)) (node (lf 1745107) (lf 8707628896098669903892) (lf 1745107) (lf 1745107)) (lf 2007157)) (node (node (lf 10403045515) (lf 1080973874818842696) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864341) (lf 950360686377500692) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 12349341752) (lf 2056415) (lf 2056415)) (lf 8255332411)) (node (node (lf 117110136283269) (lf 9297915704756752678942) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 720657313366704136) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 1351843) (lf 9298275998224501112872) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 91268860657676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 129754184122416) (lf 16846282987) (lf 16846282987)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 1008905279020367907) (lf 1409392645) (lf 1409392645)) (node (lf 16040468647) (lf 1144046255204073530) (lf 16040468647) (lf 16040468647)) (node (lf 974937) (lf 103365100175396) (lf 974937) (lf 974937)) (lf 139104664576181)) (node (node (lf 13892706439) (lf 1117024662070427760) (lf 13892706439) (lf 13892706439)) (node (lf 103915996881045) (lf 1062965521542905892) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843421) (lf 1099005863165591656) (lf 1843421) (lf 1843421)) (lf 139104664395965)) (node (node (lf 10805747849) (lf 138549069316126) (lf 10805747849) (lf 10805747849)) (node (lf 7121298999747529801888) (lf 846766899026231304) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449944167) (lf 12617826342) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 1324114368157466630) (lf 8855301945472603127860) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14832771213) (lf 8707691942095406694412) (lf 14832771213) (lf 14832771213)) (node (lf 69826572574799) (lf 104465953177656) (lf 69826572574799) (lf 69826572574799)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731336846) (lf 9298239982621621616704) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1827015) (lf 792727003643379754) (lf 1827015) (lf 1827015)) (lf 9298276040562678857908)) (node (node (lf 11879424137) (lf 13422362652) (lf 11879424137) (lf 11879424137)) (node (lf 106115288703145) (lf 122608164405296) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 8707628904894762926116) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 10671579283) (lf 9372080983420424912926) (lf 10671579283) (lf 10671579283)) (node (lf 15369576645) (lf 936852085713534984) (lf 15369576645) (lf 15369576645)) (node (lf 66527500509225) (lf 882808892466692138) (lf 66527500509225) (lf 66527500509225)) (lf 3408193)) (node (node (lf 26940786647049) (lf 14227767354) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 765699907113009166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946257) (lf 15570796648) (lf 62129856946257) (lf 62129856946257)) (lf 3416479))) (node (node (node (lf 11342520455) (lf 131954482479162) (lf 11342520455) (lf 11342520455)) (node (lf 11289668610479358230546) (lf 9372081032898448162936) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16711950553) (lf 1062946279820984368) (lf 16711950553) (lf 16711950553)) (lf 136905775554793)) (node (node (lf 10403094675) (lf 1135017065582231580) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1728700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 7674674287159932289060) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 8191210140627843072142) (lf 1080956277062320168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874309) (lf 792721504743063564) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 7674674293757002055728) (lf 128108474212521) (lf 128108474212521)) (lf 3293521)) (node (node (lf 128104447402121) (lf 136352864600136) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271052884099144) (lf 801728704534691860) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507057856721) (lf 134156257230956) (lf 132507057856721) (lf 132507057856721)) (lf 116559171977244)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (node (lf 7315218469) (lf 139654620758136) (lf 7315218469) (lf 7315218469)) (node (lf 1744981) (lf 7674647256766074994708) (lf 1744981) (lf 1744981)) (lf 68727597867093)) (node (node (lf 7453250302387237781643) (lf 1144024269602144328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 1310803) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 127555966599272) (lf 1728667) (lf 1728667)) (lf 17114816755)) (node (node (lf 2080563207) (lf 8264952079822667284510) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028280) (lf 765699906710355976) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 7674638259462424887334) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 3557105701) (lf 109963242962996) (lf 3557105701) (lf 3557105701)) (node (lf 8560262142083443753096) (lf 846770197829599244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 7674674294856513683506) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 1597498) (lf 4630814725) (lf 4630814725)) (node (lf 11476983951) (lf 7600959383852160712768) (lf 11476983951) (lf 11476983951)) (node (lf 974919) (lf 1062939682751217700) (lf 974919) (lf 974919)) (lf 136905641205973)) (node (node (lf 10671480967) (lf 10603446300) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 14966620196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2072797) (lf 15973220462) (lf 2072797) (lf 2072797)) (lf 1139548161054572732)) (node (node (lf 14564139169) (lf 1134993975837933598) (lf 14564139169) (lf 14564139169)) (node (lf 869299194036617376) (lf 6494001586253917896712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577798375) (lf 6789194546121779052586) (lf 16577798375) (lf 16577798375)) (lf 3195187)) (node (node (lf 1384489) (lf 8855392017465150701620) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 1044938477039058956) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 936853188714823742) (lf 16175194347) (lf 16175194347)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 8855446071655795523656) (lf 7583834161) (lf 7583834161)) (node (lf 9076798002143725928598) (lf 882798996190953514) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114800375)) (node (node (lf 11879587977) (lf 16107044892) (lf 11879587977) (lf 11879587977)) (node (lf 136901614280873) (lf 116011094655026) (lf 136901614280873) (lf 136901614280873)) (node (lf 8302034753247350751392) (lf 6789194542823244169252) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162371)) (node (node (lf 10478164980977407000588) (lf 8855247895680004816936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369674949) (lf 129751499767816) (lf 15369674949) (lf 15369674949)) (node (lf 108807751456828358694338600) (lf 1071960076816597034) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 57727112224777) (lf 16912449594) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 1098966279539032078) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 16376103028) (lf 62129856716849) (lf 62129856716849)) (lf 3359103))) (node (node (node (lf 13490004101) (lf 900825489529700416) (lf 13490004101) (lf 13490004101)) (node (lf 1089970077883973778) (lf 116011094310920) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2040025) (lf 103366039699506) (lf 2040025) (lf 2040025)) (lf 1121531563521933528)) (node (node (lf 46731190509587) (lf 1135020364117164060) (lf 46731190509587) (lf 46731190509587)) (node (lf 16913006781) (lf 1062977069569114216) (lf 16913006781) (lf 16913006781)) (node (lf 1892515) (lf 882808892064038948) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 15100813471) (lf 7600923341861002149928) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874249) (lf 882793497290637324) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 882808892869345328) (lf 136904835670185) (lf 136904835670185)) (lf 3490133)) (node (node (lf 101716168319113) (lf 123159127523406) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948559) (lf 1044923084413141012) (lf 16174948559) (lf 16174948559)) (lf 1085498367919587504) (lf 131954482479132)))) (node (node (node (node (lf 1335443) (lf 878307491728326696) (lf 1335443) (lf 1335443)) (node (lf 7315267597) (lf 1144019866924613690) (lf 7315267597) (lf 7315267597)) (node (lf 102762974726248130400632852) (lf 1098981673104474132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434676557187077582389300)) (node (node (lf 1155205) (lf 1008922871206674499) (lf 1155205) (lf 1155205)) (node (lf 134702322573477) (lf 950357388916310052) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956932425629850) (lf 1098982773421408318) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436586065756268)) (node (node (lf 10671546515) (lf 10603675678) (lf 10671546515) (lf 10671546515)) (node (lf 106115691421881) (lf 855771899257929736) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 7674674288259443916838) (lf 15638241477) (lf 15638241477)) (lf 3178789)) (node (node (lf 1026919682362613922) (lf 131953475846196) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663115) (lf 6789194529629104635916) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 104465550524466) (lf 139104396091627) (lf 139104396091627)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 13826023502) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 8265069192104676802624) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 792724804620124198) (lf 1777875) (lf 1777875)) (lf 139104664461493)) (node (node (lf 11879440525) (lf 11274616860) (lf 11879440525) (lf 11879440525)) (node (lf 9002857885867424645268) (lf 116011094556710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778271) (lf 846768000416923684) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 972878685320429716) (lf 9150449838557864919070) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630403) (lf 846770197561163784) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9002803834970951778346) (lf 16040911015) (lf 16040911015)) (lf 3178809)) (node (node (lf 57727112241189) (lf 9371954894725486215220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963874826322060) (lf 104463000387596) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114734831) (lf 1044942878306795588) (lf 17114734831) (lf 17114734831)) (lf 3449251))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (node (lf 1450153) (lf 9371954912317672259668) (lf 1450153) (lf 1450153)) (node (lf 6510288969) (lf 11409817642) (lf 6510288969) (lf 6510288969)) (lf 1144050661371822310)) (node (node (lf 792721504878035080) (lf 116553870163996) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16711688377) (lf 1062965522885083192) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 8707655926492527198244) (lf 843877) (lf 843877)) (lf 3252619)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 720657313635139596) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915977) (lf 127554758180906) (lf 136904835915977) (lf 136904835915977)) (lf 3260741)) (node (node (lf 57728185999369) (lf 116561118134336) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 8560081961807954444302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 134153572876356) (lf 62129454063665) (lf 62129454063665)) (lf 3473791))) (node (node (node (lf 13490266249) (lf 927847081589628992) (lf 13490266249) (lf 13490266249)) (node (lf 31339638579237) (lf 14161117196) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 1062947379332612146) (lf 614427) (lf 614427)) (lf 1121531562716496056)) (node (node (lf 10182981059645083369476) (lf 1080987063388209180) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823350956091) (lf 15839518828) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990851) (lf 1071960076413943844) (lf 1990851) (lf 1990851)) (lf 3244303)) (node (node (lf 1581217) (lf 7822320299542938452008) (lf 1581217) (lf 1581217)) (node (lf 128106595147973) (lf 10738565132) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 1071960077219250224) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3318163)) (node (node (lf 128104984289417) (lf 131955623329876) (lf 128104984289417) (lf 128104984289417)) (node (lf 16175079633) (lf 6272631656766815633428) (lf 16175079633) (lf 16175079633)) (lf 1085497268139327664) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p26264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c38ec4bd0e393a267878668821f12f47444107821e041c0114f2f8c3239c2796c4b50d753cae1cd849e9e5318b42824ef58972128c3428ef49e4f03ec254861b0e253c9638a878b0fa53c8e3438f218c321a8238ec71d02c53c7e235813e9e0313147804f1d881a185c20f4f1b8a92178a78cc65305fe3a2272fc1631cbe0c6a78bce5d06313c5607a81589e2711ac7684ec181423b02735c4b91cd63bda788c07b1c1d3bce2608ef29e1f156c3dd4f0d80e601b40114f0b84d60ce2784c6531cf539c625c8461094639c23a3c7cf0e8d3c1e2e18f058cb61974282442788d6109a3aac7570ea91dae3d7876a9e07169c20183c09e031a443674eff8c8212d435b4efd85a204ea77dc6190cd13be617882d106713bde23084a5099d3bd63608e8f099d3bce20584da9de304342134eef88c63bb62a4866a8997117c1f684ca9dd714ec2be43ff895e0ffc26a4ee98aca1414773c59f0d2a1aca772c521033d3b8e25a84269dc302d47024eaf8e9a1d4c3ec878b0e321e24757816289af12bc20084d69dbf127435b4edd8cb219542824edb8e9a1d4c3ec878b0e321e240b1847b099d398673081629cbb39743eb4ed9898a0c240b5849d0d9d3a6e74d87189daf1a6434b85049dab104c34b860c9da702cc1ee4ed1881e12cc2134ecf881e109a766c34d08453b2e1f9839b07793b2628d85aa9d8f0e641e14ec58132056a761c15b1d83026406f4ebf881e108a75ec78b0f113aee07882729d73052c0ac4eb785f60c6275ac4c506163ace2df86d29cdf15947374eb18e321f643a683188dd314d428d86e89d5f10c42674ead9b3a340c610827f1d5704c46d64ea98c5218dc753c5c30b8a1412752c62b0c721412751c5bf0d9916e632b84c50c4e18c434885b88e2710343894ea18a3a193274fc6870d4116e636685b58b6a16e42824e9d88ee04fa73cc4bd1cf13a6e3ec87809cf3133c3c087d90e321f5c73c4e87897a3a1a74cc151014a05a274bc08d1d2b0c5c749c7890f161d4a748c4730ae219fa747c7811d1b1f643eb4e8b896e169c35c4e898d821f5c3ec874d062d3a1e2518e5b1cf61f3421787cf0f06133a73bc4c11ced3a163e787cc9d0712fc17e814d02c51dd63e88775083d3a063c1808c9cff1a84634808c9ceb11dc16f8e748eeb1efc3ba4e7d881a116420f8773011939ee25e86851cb61b043e687cf0fb539e60b1843b0d8139de2378e668e27107c3ba87bf0e26056273ac175023604fa739c5350d9939c635084cf18d331a43e64e6f8cae13142ae85050d3216d43664591881e18dc2c885049cdb189c31885049cd7382c0ac4e698f9e1c42733c4b109b139963348e638f121e2c3e14e61862e397e38c8e5d8fb21d3272dc6850d4139660ac8e578e321f643874e258982389272ac6570c7611a433d472189660d34212454380ca1c843e386ea8a83150c2a0845680b706442a1805a9ca7146c2bd4e4f8326393a728c58d1c9f022c1064e4d8be2146c29d81eb0af50a860ca82a09c9714a432342a181e20a8413c4e4988e615dc33e4e478a720e3a1a5c33b06951d863bf87608e3f1e5438f43b987520ee424f4e4586ca008a1a4c33b08320d22721c2fd12252cc60ca8b308f6b119c22b46e98bce15f202dc05b03691a0637487b48cf319e422286808f371edc3cd4e418b1616aa37bc7c90ded38fe25b86b68daf1b5c00246db8db6001271ec5270b5538ee2ea85528f6738b412d47358676145c20c834a8dcb063c02282af03491af61d983a5093d188e3e387348203188c08086e50f651ad635a848b0d7938e602d84569c6f14d42be4e358a6a15ea719c33b0696188c718c75f0f631e9c3d846d981da180c0c687590db21cd41384e2f831e01040ce47958f8e1c82392c18f009214b40d146df8dbe1c921ecc4e50dd21e5202bc33f00ae0f6429e83689c5b1c843e3872e9c4f063c713426f81da09ba715c7350f8e1cfa39bc33d009214b41ad41a98a6206240d4470b81fe1b96372870a878b1c8c1cbc7c90e6d000e0c681c9072e000c13843bf878a12241df4e298df21d763db875c8b2f063c024852d034102562cb8095041909e630382789c4f14ac303827900160692712c4ad08ca135a0d5c18b00a206aa711c7d90e31388628f85789c3714943594ddf9c360dd46ef4df19be237b270fc04f072d37c66f785cd1be1387610382010a4215e270dcb490cc62d6a70cc6530cd60c6c3de87bf0ea11d9e3e087af0ecd385e260846d0b07101c26b45818b06139c2c04b33838a06e45994e03898211bc26c43878986380a1bfc38706fe115a70ac5910b91384e0a88022872f14c40d64391872e110c1c845918b22163c24f4e1188ea0502707c47502851dce3c1855b8f9e1dca2acc55b09be1562706c151012d382e3888c698f9e1e0a619cc3303e231a2704cb6903e22dba364c4c508ae1b2424f4e0785aa04340a04435887610d43604e0589860d841cd83f107b9380e1b083e087f313041fc84af09a91c76360871d0f161f820a2c14b05d904ee0a284470275024e049820c9c0314bc2c485b29bff14742bc4dfd858a0c5a6fdc5a11bf316a42824df780fe0e4a6fac5d30b9e372a6f9c13d027e01e4171408d8972116425084ce81130224046849e970f13f4274804503492cc60788276960f2cc4018802b160d2cc65c380271661) (q (ReplayFast.packedGroup 6 0x3f6e29185aa9fb311bc26e4fd788de13527eac0b501cd3f4e2508617011a1dcc20d4fd1894a133c0a487811c4605827e6c07d1f993f3e74784ce9f9b11cc2bb8fb29f87128430d8fc29f9703bc0b44fc98ca63f1e34286c09f8b126c1f1464f86163cf2324c64f09d619227e1c4cd0ee6107a7e0c11f01e53efe371877a9def12ac74f4edb8f1e3b6c77b83430c1e10aa7dec6d70e093eb62c9820c9f37012429681a49ebf398c2694ef78a9219b276dc7650f1e15241bc84370cd53abe34886cc8b6b16d43664e7f87360f7273ec0830dae1cfa719c25f01c5387e07a8ed09c0f00e401e842496670d5c75f47d9808a10a23e7c5990d45178625d85e08b2318a42c847c988d63eb2315c4770c551f1e2548f5e8f7f128c73f47bd89723b6a3dbc4b91d5d1ea628b8e328db30a0c36c47a788ea3e6a3d1c4a11cf91e8625c8ef68f3f144c1a5479383862cca137c18d04dd1e2e0e58e1e8eaf11ac7034165897e05920d3c189034d134e25c84d284e3063413841af831206ba1a3c33b068d0d1619d8344883f103420f441b881a106a268c4b909a11b0625e86c082c312fc0b04167897e059a361c4bd0d851afe25e86be8d8f12f436343d389760f4a1e7c4bb079d0f4625d83d08337061c0cd473d8eae1cf238ac78b0e291b763db86dc8ddf1edc37746e78f921b9a36dc7c90db51d6e3e4875a8e0f1f2438347918f921e8221ec7bf08791e3e3df87bc8e5b1f3c39644838fb2120a3a2c7d90e891d2e3a587a88eff1d2c3cf47718e961dc23b1c74b0ec51dbe3bf876e8e031dfc38046f18efe1bc23a0c7a70e811c263d3870889cb1f1c27246d78f8e1b5a3bec7c70f451bee3e386fa89cb1e3c272477b8f261392373c79109c9120e3be8482887b1dec21e40058dce0012370c6e100091b7636e80049e631a340a68f309f7714c40d6c1890359132e25c84ca82c712fc0b144cd89721332766c46709663b327dcc11b02d51b1625e86c4884712d42114e73898a39ca26bc4c109ad3e1e23a8f869d77065475d4e67898a399a39ac0350e6909e60ca82789c4f0a7c71341a5831e06920d1c18f03450d6e19e835a8c1b104c30640938326024a079c41501e5067e0c7819e8343063c0d0419d831e06720dac1910369136e26084da89b3130426c44d589821352215c40f0855109620784248853103c21443dd89860f7226ec4c109b90da619f8368841b064c10643df89860f7a1edc4c307b50f8626183e087c7130c1f146d5898a1b52366c4c50d991b4626286d084f7065413d4277832a09da139c19504e509d60ca827482df131c0b74169898e05a20b5c4c702d505b6263816c8d9f131436746d3898a1b4a2c1c46d0b053cf63488f3c9dab196c76a4e518326394204ac19301290fe623683f89f6f046409e4ee98cf619e47a086551dd105c626381709d67131417d8eb29f6b0d8c22b4fb386c20fd41ca47bb89461a1432987ba8847103c31e84229ce7197473945b58c7a18b42da459f8b3e3c127d8c4c306c2115a7d7c7470e353eb609f8143020a3c3274cc4c71d313eae2cc83be8eeb18743ba4583898212bc2c14fa989563e8a7d3c4ab1d713e7630e8f9c8eeb103425587749f4b1ddc3e943ff89820ffa7d1c14902b13e8634284ab0d411dd635080fb0ee918ae32b82d90cf619fc3158e6e814b029405580229f3f0e441c7851d0a7215ea7cec4ab1ebd133e25c84ce9f37102403d813d08a60e523ddc4610f751f363438e708f7719a43dd87cf0f9a1a827ccc54f07ce3d8a7cbc3ed0bc53b960c78ee49f2b18d433d4f9381ea3b3a7c8c2fd1cc210c438c4e5d9cba0c527c7c54f0cd51a5634a86930a091d963df87649f1b10bc0874f8b9ece0c4a7c4c78d1d721c5e3ab87169f0f046c0b9807b02793d563488f549f0b1a447514f83854a0bca78cc4bd0d1a3c623dcc66b0f721f5e3ec84bd0fae1b027c0c4c11ccd3a8e2628ea29eff398c3354f7d898a195c7514f7b894a1a347bcc14b060639e673c871d886210bc38e4f778c6a3dd616c86789d8f05cc08d84c704ca02c4073816900da01cc0a78e128bc317841e785991d8d3b4e263836107ea3b4a778c46b1de13dce263848d061605aa7b8c09f00451076206841c9edf131c258847102ee13627b6c11b02e63dae26382fb016205ba72fc4bf1cbd1c6625f831b0e9a1d443ec87bf0e321ef40b18f69887619aa7b3ce690e9d3d962c58f049ec70d7c1be4e178302385a771c4691dc51c4e25487129ec3195c33d4f5381f6056215dc2b91ea60aea7afc0fb0e251b8e002877f0dc53bc63208ef09ebb146c2824427881e12d42134f5984ca3d627adc07b1eb310240734f57881a03d420f47118f061f3c388815a9eab0bec3d74f53808a06827a8c2e302753d3e229813c8eef1e2c3bb4f4d8b0232c23b4c7d90ed11ebe26287ae9e97120423c81589e930a240ac4ee3881e3b8a7a3c40d08ba03ec30d84a9083d3b362078ecc8e43103c3904e9389723bdc7498dfc8f5f16fc36847ad8f5e1eb27a2c44708aa19ea7a1c4b70b4e1aca7a0c6590aba19da79fc4b70d65108e1a984229e7b131432b86ce9e7703d40a381589dc718cc7714ef1881e12d47784f378236131c0b98169028604fc0528f369e7312dc35c4f3782063c323c4c7890f161d4c18e4e61897e398279ac40f1de13cce742874e9e63) (ReplayFast.packedGroup 6 0x35627c0c1831f013d96295819e8527186c1494e1ba10615ea6ecccf9176a086c6bc4d0b84423332670c73d1e02111434886d11e7a418435c8c251ec933562c98e4e99a3162c293815d0349304e6b58d7505060a0413f8d93182642b46714c25896a18f470d8ebe8f83052c3e34779831e064c669473d82fe1f02149cf4701f61de439e8292917b3344685821319c11f0645e8cd521de3c042228f8105e21a4436885ad0ca2112c262910d066e0b048808dd90b2608347279109001200642df85c7096a1ac435781110f82443c14282871849443e6718b8b043e34323e0c951133a267c3e089989bb33c0417888bd221a4404877910f0d221b446ec895b032e338c12a85bf13a5443645e8cd521de0bc434886d1064e08a4887910d1c5e43f45bf8cb30432317a886d10d12b6065c1638cf4a21b442c172910ca21f264c65082e518bd44366d7827f1a09442e6a6827f19a5442604a8593220f024c24f4dd9977e0b946a08d5b99a60a1c10e8d650d5a358a5dfcd5b1b06083c10982111a0a37648338bbe917b0b6c88347c18a960fac230866b0f821f0c3d68ebd0bc6133412a84a51179441e12e8336a20b072c65d4f7f88c2152c7bf84ce99ab3cf417890ef1e021a443688cd50b7e283a66ac455088a33541938143027e00e44d089d519d24414172822904ba08bc61e8c2918a606ec4b35105990e09fc6184ce983e6067266ac33705b644044d0896704aa065c6154cc9999233546b4820f19d13356109821719a9440e00c81109993351469a821d1991440622a8445033a00ec022813ca1df0bc48778c82a18f0ee48638152a1ff007c0108f04a1fb149c0cf403f807e04420aec00d001e3c120aac15508f6057287dc461099d168e25a85a30c7a1aca87cc60f1d9943de0c8818f040943d6022842aa1e7011402484249ebf0d3485a416f8d7205bc35b4eed88c20fb47af8eeca1e3128c26644d988ca12b426c50ef84ea182c30486cea1db12cc2154545881215d41ca41b383661512709c691093d1c861d080228b6b119c3904121807e010c212411f823e04820b7c6910b3e16d20b6c51b04090486052811f02de05b40908e12a1d7029c0568022a1d33b5c873c6cf1e0f3c1c36850e580fa039a871c179218d00160028554a1c31a3485150df89320eea86ec44708a60e4a86dc3fd072143661dd84991e85435e1a3875b0df902be1b380af07b942d603e90b488fb11f417750d598ee2fcc1428c2e9f5f3ebc176411f829e047c0b550d38c3a1e8a868c785099d433e20480e89f83053c7e04df98b1637e2866c55500ca432e378879c9d13117474450619e021a4432d86b720c21ae2864c4af09b5431e18290c5816205ba7ffcfff09b211142238ed89fff123424583091ffe0c2436750c3860a05ba860c5bf0bed42fe2578ef2a17b1e3c33544db8802136a202c46d080a137285dc3070da542e630c87cca16f083411f86990da942d62ba8409072142be85790b7216a34e285bc20f04362e5a85ac215174142be66c90af199942ce107821d1aa942c610b8d7ca15f08445c250ad808a42ae29581a4a15311e426750a78d8a3a3c26650a58a7214dc22b50838a3a420a84cd0991935428e84884cca143149c0d24e5b9f4a396a84fcebd099942763348e630999426e3298a0ca13331dc1438c2ea12f268430b89a2a12b052c255815a9f4712947d1507b894a41ec3d050938296056a848c7d70f011d2638a87488ee71dcc7a3508f9cd23a02846c4b70b4e0eea845c4730ae20e32844c4a920f60232843c40301c5421631a8678a107146c35a508181720f8a83fc6850ee913962728758a0fb163471e507b8f0639a47d150798682127a83bc2cf040d41d62df86d2800b1dfc0025073894213322dec5bd07b541c61178330a0df0c1c2e386d2a0db14d476b506b8d9e1b4c7b0867f0d321a5c29a851d0a0941a60a683030d1a39e2833c52720cb01040d250638ca619a22b7c5630ade1412830c5230c95417e2c58504a0bb0c1c367477b8ef61d841a3505b8aee19fa82cc25d0661415e74284a70d4141560d0853b000e06d2829c1cf1ae941462b98678a09f05240b1504d86d2115a81fcf0f0cc910f63c78765087a19ac1be8113058240fa279c51d1bfe13cc323471388ba185c389504b9f46412670584cea08f1f0c822cebd099d18163028646a0871e3c334504188a20e5281fc05f028540f61b083da9bf737ec34a86b2a07701bc08e813c8b3f168c2cf50398b4e100c2ff503788aa04fa81ac52906b540ce23b857305c219fa818c0af004540be2b982e10cf140b61ad8525078140ae0528170a0531e5c2a950279d361332812c2e1204701e409d50218d22407e32b86cca03b01e40a1501b8886114c0a050198ada141280bc11302c1405623b82e10281404e22a8142a0231dac3c3500f8236050a806c38f06861072805c2fb0d9d40262d686d4a00f17142e18e6ca00b0d0c3078ebea0070bec0b150018b7e1b527ffc45502d53ff624c83c286a7119c31b83531d7d3fee04c83c29ff31a147f9c6531fe53fde34a849e9eaf183c7ab4ff5887619a27f9c5af0d7d3a267a3861b1d113fc66fd839d07753fbe23e86be9fdb12043604feb8ca61afa7f4c4190cc93f9e3468fe58ca61b027c9c60f1f253f8e1b083dc9fc31a5435b4fdf873e0ef27eec6531de9))) (q (q (ReplayFast.packedGroup 6 0x3f0e2308fc28f7f18743df50b1841e42c27e9c4591fa514a6262914685d714a417550ad8a6a444a674c03b19d13ffe2378f608f3f00cc3cf4f8188e23e020bec17d1ffd3f5e15a90ac88cf12c47eb442388ce108a8aac68d05fe3f928a9c45d2295422607d9088a2a31a141808e788e433ac40b2436787c20f7c1b38720a29f132c1f687870f5a17928a6c18309b11ed620787b4879f0f9c1af83cea2973e742408774a29305cc08d81431d323c328a3c411067e11dc32b8456a28b1a3435f5143860e05728a0c4f509da15fc595857aa27f01e42be513d88060ef284fd09f0fa5119623284ad1d7d44ee19e833f09ea13b42368407071a0e3c03e857aa273185c6f6513785be195c6cb5135860e0cda899c3fd175d44c619e84ff09da11ac2128ebf021a191a34dc69b093d2d0e16f84771ec12cee0f981a0911b22344534b2b88122eba3c9cb2b16861e4c66181cf167544be19e833f08ea0e4a86ed0dd1c1d21c64388d50a25b0c0c360912b8876058a894c4032119449e8928d4b043a34da892c20f042e35ca891c3e5211b0cf41a0908c975f0cf419f8b9f80f611d41c745bd87ee16f25cacb9f175e084c5ca45bd86820cfc2de4b4396562d0c66e81bd1a31422e19e833f2115448625087111c510aee0fa82baa23f07d4564511d88d2109288cc2df1d39406631a847705b23d825d6c217044235247278bac884302a41d083dc85d710841ad42e985d612041744e678ac240622c7c5350b1e1412352c46f0cae41aa34fc69f08f21a92567c4711ccd2b161ad83ba954f2b3c5538ac48b7716ec2db8504a21307d40d050c78486081a3c5c1890f1504063018100954f083c5534aeb95d62b3c10e8aa695eb01048844ac98a422a7602081a095032b2410a8a8090470c3c863830f153a2bd2410c82310423c32565c52103f62af601d81a083df07bc88c4ab98de20182551c53b03692a7687f84c5098e24844f4830313912a6e54d8acb153a06ec55c4a9b95462a6c0e68abc954707040dc8aa2a23314ec88bc053036938061e58e00a2230134030510585a63e5238fc71f202128e622f8a38a1ff131c87f910186020bfc48f50ff898a131c4ec82fd126143c62509068a18f1314263830c9ef312ac3438f78a0e7013c74d5071809e06b2830c5d520b314bc2aa501180a23a6a7fbc051034d3eee18089729e7301440d64f078f2a069a780c535098613142c585e70b913a6e29981ac9d2b01447dd4157829212940ab4e2988b241ca6fcc77f0e55365e23b867e9a8700cc1a38e29013534960328ce78ec61bca60dc30502f1305e23884d78302135a0bcc1791f710cbe130817f065d301622a86cd04861b3a5dacbb5183633bc1428d96976b2ed460b828b19cd2ed613f828118092e9e23484b50c663afa59bc4b71fed0e261c4851f007a0d6a596c45f07ce1332047c0ef011e008a3efc45f21e11dae22f84d2885b10b421c84cd1d36058a35fc3eb0b5e1dac35f842f086e133480883ce8ed71f7c3f0876b1d7a0f3c21684cc90db11ac039810b02791cf62528e95099d1b4622f83ed21450ee65d08cd9044235f20aec73d1e7212dc34883b910da3c0427686d121fe1a4439e83b910da1adc00784ed02ba06940d082ab20b1057634884c5077221b41a08f010896127c010801d08aa0574863817902a5057639e83b910da3c04010815d0cb609ec5d343b983261cf40ca818f003e006c0ae8f010896115434884c5174e12dc35c83b901a6431a4abc6911d1521b639e8691176a21b24a9c9570a92254a595cb2d03a207140ee8b2a965b2cb40eb81bf166d342e6858d80965b44145964d0b9a06086c5de4cd19aa633ec1078d7a976f33ec5db821b1af52ed625b85a90d712e9e6728d43042a2e9a439d1011a0521c667c8215176921be078827a90db3c043488f068cbb19744368b97042e2e12436c2191a1519765dc8cfd042a35520aecf010d221b4488b8cd102ba16a4830415d9e7a1a443688f010cba445c66891131a4a057439e865b1a5621bc436887110e637e2437ccd11a4a256a436c5bf0cba196c2a5886f10da37e2668c73d222a3342692c6910da2445c2c5815d19a21cf4780865d2232444487f8d2520e206d288cd1170e7a3344136863f0a4e0b4415c51178e7a3ce63488f38a0e30b3c8384d259a4a3442830c65d036a170c888415d8d221cf46688f010da241840ae86b50c7e43fc2e18ce1106a20dc782415d99a21cf4780865d0d221b4479e815d22264456167905882bb1a4436890610e7a3344780865d0cb6057416783310452338441a88371bf1057678086910da2418439e8f3d02ba08a46e78ce1222d05760ae9114a22f445c4ad415d9e021a4436890610b16057439e91190cba196c88d88171bf1446e0df81c519b144662768819106e43fc0df81c505ca331a88bc835106e27542cf854b13a5445639e8d7b0e7a1a4478086d10b16057467d873d041e086c6a98e51176d444e2f38e52a1ff064c2c990ff0419223645485491119444600a80171e090576293815d0341443601d91098a4e0682692c2e51a4943fe00e8f04a0c31cf46dd4ce185ca3562668c73d1e02112c22286910da23cf426284b720c21ae4612858b19a243fc670826107730cd485781790112054c1dc4ce18d221b4439e86b90b16064c106801d19c144065de90ef842a) (ReplayFast.packedGroup 6 0x3b040b051e781ea3e8a80bc4ab0292198417191eb00f63c4480b91e6a3d7265430c895d2362276a80bc0a1202d47a629285aa945711442228575145539fe1f98e7ea3cf102476280e0a3cb03ac46651e38cc216046588a5b8a92153c4be4a55858e258a528ca5107da0f9c52d4a5194aa0fac52851c980f247228d8c2c72361478613280e8a3bf1f4c75e91d6a39309a407451c5a1d6037a7d7c599172a086410f8d369f57185c3e64fa987fa0d341de4f918a8e11d478bc3fd072927c618c8f6702b5101678b915481d73eac7d480eb239e11c47d7840505aa0bf40a683190e9a1d3c7118e691d06044c09f88db01ea04340ac84a9140510160758405059225a2202cfaf1f563ea40758f9112d2152c2a78a11080a27c27d7cfa908e203ac8e48faea387029c06f51af85aa323a816d02d0779402e0ac8f67063101d603a810902753ebe12b8a109f533ea40758a0a9f5311840758fab1f521f8483d82c1059203d481189689f5703ac4eb4fa981d6236a347c68f04e13cce04e80e08fc30bf439e40eba19203ac8d787e11d7a475c46a91af0fc61d543ed8e851cd21a1418081490956056c18c8713843e1a8a321c4a70c2e3a7a075c6432192473c7d5814901d603d4086871313f903ae7d586432192473c13e80ea94c7100c1df470b94c60c5a075d1a713a203ac16082c9027601e44b140eb82921a1c8f08fa901d612ac0ad802f1f5e3ccc39c86170e153eae32190c911a9190e8e7846122d61e343aa864311ba41ec07a915b12d60b248d2426f84de39960768faa8c87473c8e190c9119641ec07a8643139e185c73282c922b6256a732c46122d61e0c74284a30d421a0c3c68755062e39948054643a39e470c32182c900d6256a321d1c3119641ec07a84a308c245ac3c1878d0eaa3a14864831705f63c4c3078e65238a1a82215c6431da10d5e1ab842aa38711848b5878d0eaa1e0c74287810e8a128c0a691de9f5f052434391e11f5203ac25591c31e661d34308874504e20bb2075c0eb01da3eba8f0c7170faa39a43a7870f0e8a12ac0a491df85fa1a1c177831923bb084c3514fab8e161ce2703c25101c90d567348e8502b61a7c04c8faa8243095c18e404b86aa381c09090f300953ac67588162a3b7056c050809901c93ebe7d78e82a3b3188c13751d788c245aa8c4c4a72311270e0ad8161063a02644e151b18a9e199a86dc34d00f6436a3e8c7d10f1e46c28eac0f520f5399632889d108c239948b546058932122c766834d0c0a148c1dd51d38d0639c28b5c4a3099d4276230909c88f7186416283170ea21e3c7fa916b08f639827fac4311fe9298e5318e60a17b10ec85e51cf861e473a8e8c2fd13ad392e2128e4b1d9d473e17a8c9c9e4b3c940ad4a638ea210c4531466d8a92118c3c7866d086e3bba8e6c0f50279472e12c831ca393102c26e51c788ba186c0a487c6a38b1a0c36751c385fa0c5a6fec2fd1bf947061718f10a3630b1c8d851bf85fa264a4bac54b0a9225d28dec2c912c546ee12c854b05923e424e1c0a113850c561298314a3730bf418a51b786f646d602f813a9cbb094c72e462f8c7e18bc28251b3858a053417e91b3086239828d9c2fd029a0b146fe8e6114c61d42821c6df0df13cc61628f188fbb194c8aa8f310fba10c482151b18a96199a799c2fd1d3e3ccc18b51af86023f22531c78f1fe9270e12880de936f298c4db89c29c8b0cfc72250058dee1bb2336c78f0eca19b48028378a35b083c68151ab860228328d4ca0704b2258a2a1c78b009e150a8d3c2fd13a14696129831c949b18fc3178ea68c7b18f47674a2b80fa0e5250eca4d143a0c045154a4d85fa0c0c52651a38a02191a60ccced1b2a0a1460c4a63936e186c53151a18a8206d28cfc4f509fe197c6c6469b89fe13ec1a0869aa33b13b427a8578a33713bc27b857aa19f01ec8674e1b9ce6386a8ccc4e909e215ea8cbc04503453f561fa8fd4a32b160464547b586ca1ed28c9c095093d46462c6820ca31f27441818a0ca31b0824100853b1bfd462e2e5854b12a5462622e8f1ca30f194c4b551858a562a72529c45d08c6294a818c0a92061460e1358336a30314ac0d1517f98d23a7a8bec6170c32266a83ac30720e945ee1818fe6a2f3194c509517790a6215c011517586c210828b9c52b0c8d26de30b8619136d45c60c782b6a2df14ac35d516d85fa2762889d101222624e28b5c3171cc21d3c2408e851e413866799831886370c0418d84311c313e460a68f90a2d33a9c36a4e5f86023984240810e8637194c180831b1cbe1d3424087d6a2cf388c746816509023f928b2c54913c53ede32989e89bcf083427481a49b1b0cfc20884569b13131420784b50d2202226b0c46b020a3eda69fc44508aa37ca45ec8bd1a7e08741078d609a7f363410b8d3e9abb36246f382131ab9458e27484f10afd458608c80f2a06f111481b405d823a01728afc26507ee3f528a0d0fd033e14ac3594f4f88863d3a897c07b228244ba889c2fd22251fc623a813d027e01fc17147ef8fde1fc4011515d8fce1f94011406b821a456a034c069000201aa333c667085e19b28adc2d5204545664018805004501c608e807102793f8e1fa8fe2984b1a4436790e7088a30928abc2570629451e17f88dc87c302d42e383e0a1cb1024872511385fe24c285bc091216d)) (q (ReplayFast.packedGroup 6 0x281c134907b029246ac5068a0713fa12a40ac870f22ce028420180e6887b10f40358acf04de04048ad80f51de2052483d89fd09520564734874f159e469c58f443d80d62b3c080915b01ea09bc83d8a07087a32721bec7950359048677686510a92052423184a50f420fb477687810f061e143c38121087610dc7118e690eca1eb417d816106fa1b54050805f0b5a3b0c2f1426f982e2354056826f08c612fc3c687551b122c7a137c26f11ad0bae02382ea963f095c18c4a9787da118c25a8eda8ed71edc18c44bf87da134a137c26f058a230c0358ef1020209bc16284bf1de6237446988d521e2232a25fc2c120463274461843d8d220acc7a1436d8a5a0d6a137c26f00d63bcc46a426f820246bc03c80ad08c6057c1b6916d061a2c7c46e826f06ee1dac3c08e8d22aa232a1b6c10100f202b41b5806b0cc212fc3488a9716523e1422286511a7e0db4652804705d63d0a1b6c46306e20dd41b6876b087a1e124c6ce2d034d0c6e3a5872a82030c6c08080ad131a15244b2498d815a0dac330831b1e9925be17e8fba92bf25bc7bd898c8f8b15247cb47b981ea3ae218dc06b1de604044b1831b029212943d087810f061e347118e690eaa1ee417e87c502c91ee63dc810106361e843c687550f0639a43c084a5029225cc18091670f8b0284201815b0632026470347b980d602b4080831b0f720b043d087831cd212944ad8f851d7203d481b47b988c61f844ad431b917e04063308101015a153c1b58f4c820302b4231854f06360524164810107c104863c087851c461e3c7b48162820301ac77980ad08c6153c18d814902020b248d584a50f42048413287810f061e147118e690f1e19ac21d91db02c104861f2831b02920b24056854f08c612943d087810f061e143c68e231cd21e3c3b287550cd610ec21b816102420df21f0c3e1062d0c6e05687b902020b242a788dd0636096446b47b980d602b40808ef312be2354164854f08c609bc46e4719a08a1d4a1f0ce61217a1d42137c65304de19ac23c904684df194c3dc410180d60404056826f0d222b3c231854f02920b241f0871923521f848dc43e185920bec17e91a707c2274a137c6910592153c231836b0cc232c46478e730afe420c28f85210a3a329461d8cb9006e3e14171865104fa0a9414a866b17fa320c3e2841904de094c8db43e19dda0f843289008820301ac16480ad0a9e0dac330810087c30fb41f0876a9b130bf446541018d221a746588c8f1ce615fc28390830a3e148428e8ca5187632e401b82e304fa0a9414a8bfd190603b420c81008243017c78e40ad982e0482053c07b08123d6413280e9014e02b47b849c393fa471c4ce495f8602237247ec13d0226270a464cd892385012e23a810b0095231678a8ece8fbb095c6c0412192be04844e8814d00f601ac46a87dd0582468c788813b1de2044c07a89fd1d0612a472c47dd85fa053423a8e61062e044c3a78751027a39a43c780f51d723fd4254860f1d9a27f2211c74f1cd23d2a090c95f00f601ac230812108461f743f082c1011241ea3eec07b118a12844698ef11fa60b143ee48c5a0d223723eec7dd23663c643078ecd11f91f7646488c521f21f72211c15f061a27641808ca0824301ec035812105fa108c7e991b31d26183c30d8ecd11a53f4e2308fd3094a230a7e9c2fd029a133c3db87810f06388c7348165118602847e9442388c23bc421182c11e22044c7418e230f021e8446fc08d11a5108e3f082fd029a234c2509164824301ac34884750cc2048413e88cb106a20dc74991c720f60bec4e780f5084612d47678d3f0c5a45a2090c06b08c211d403d89931de20ff446f87830ab6273c250812105823c4409d845301ea403246fc7a1011a237a8f2c4a522c9048646587a121ca1e344e98755024146e64ad825913a546de3aa91b8a3470b144ce516d860245b21f0c3e10f0d439613285bf0b4e100c2fd495f92be43941628996a2cb1edc18b495fa1ca257c8ad80f5119e41ec4f5495f8592257a872c9eb08c2272c3f088ce87c31eb41f04ef389623bca82bc1c320e5405e7118e829fa7129476183189f5309a487243e18a9609642f1436186c20f82796c6411e593c76050831d1d8709447614ec59e860a9c7454ec18d223d0a075c0a101cd01ae07589e701d6305c03589e0811303d409d406b8cc202248f2814900d6117430b84a7082e03ac0468fd319721e0c1a186491cd2156c7428ec51e3a03d48ad869f0b320efc1fe90168113479460b806b01d6278420181490c2e129c044808c86ab1a1c82b40899fa61e0c1a1835480d703ac4ef80eb0cc23b0404489db00d603ac3308fa9197213cc8b28cb09f5318644ca406b81d601ac8f1408987fa0222760cc1701d627847d480eb0cc2100c04491e513b6118c255814922d63b043c182e31cd201e41348ec501d13ea60758c170cc2100c04489db096611ac035810d1d9e10941a189e10c1e118c075916b0f0a18142a7895c8c0b1d943c784630cce19941608437236d02262da810b021a3b3486d80890a3a468a044c46b0966103c2da834d00f61814082838f089e3914044839f1f5147be230916b23db1e0c7348fa280ab01540da51eb9ac2008a80bd1e313b53b060a480eb08c245ac3c087830f0a388c734878f202e11ac03c82692046050c07a811302ae) (ReplayFast.packedGroup 6 0x18123dec3010e9a1d4c3de8e8d1d7a42a421a49ab8a9a453a4d4c21f170925e62908045034923a62c685aa86af42ac1ab81a491cf0d0419e83c291931a1435148c1843a340a441c415082609da440c5c70c090d967028233015104861b2812114750d961f68364905b128c2508a648fe311a476845658aca19e23f6c2d306610d861fa836082af0b540ab47eb87ea45d23d3c4a31e451d9e20890788e23334c6868219171518fe0ca91708c0b02d41f9857587360f7a2b1c0af0045151663486a288430bf423d43f1a2fa280c30d89a2873f1c243af435d882a104c13d42938d0e166c35141b18b36374a02ec1b100b909e61628efa82af01fc708412589863caa080c347015b1d6c3cc40a987360fc481e40a784ca4302035c66100d602b460b84b7014e0dac31f80a900be01e40808883110226b44bd854f058e055c13c81250266239c14980790f920e7c472919484f3305c4bd82c70a9e239c13c8293948e186c7a38f0f0ccd09e660b897b0a9e12dc2358ed1084a183c1a1876706be28fc1cd88e50ac5055e03c8c1712f60b1c2a788811106017c04e80d10176239c78681970526291c23581051da210943078343074e1d9c1ae835f0ae9040605480790c7e19840ab807300be029c231836b00d612dc05681010c0a160452d842107da09e43d385448c0b02a403c863f0202055c053806b015a100c2d383bf132a0e2439286050a9e25e43b988c08c0b118c4668711186a08846554101814e118c08045458fe2230213cc9ab011a23243c283f30eca3d8c4d44157814e02b42a280ad00d612dc05384630c7e02a403c866105c6055c2358073027e3b4421281190c1e460413c833d06861fac52d860511991fae20188e507360e7c3f541578fda03d409281568fdb01cc03c819d0176034404e846b027e3b442128453023209e419e83a707ba1fae786882d10fa0f9c5da4157813202740ab87ed0fd61f22472c4b71e05181630284a521a11d9e23186670ece0dea054c0ad182e2784054863f015a265446687a78ee6277a210c9af11d102a605688cd015a029c23187a71ac201ac472842101ea042c0548889894a47b426640a987ca0fb409088e9111222141cd8157015e026401180a901c110866b084b720463d3c16084211386129446649c388c613343c28a9713c510862358425067a0f941f68121110a10844e149af935e1dcc52448e58c7e029c056866105c604ec2a2c0f50a8a2332090c3ed02411fc6472861b1c52398c8d847a7814e118c20187a72392040604c871102011e9e201863f014e02b433082e3027603d48f084630132055c466463f982e02b44f087a700f2017c03580a708c60dac05686610c7e04042c08a5b094a133c3c2876513c60fb46538f6307e6277231fc0731de20dac20185a70fe20efc1ad88cd0c7e3b0463347f188c6026446687118292129438884ce8f4f305c05689e100d63bc40538463015a1e9c0808149094a133c3c187851cd21e3c3b28f150fe1255e12f91c491930dac653902d07da0f9c1cd8a408fe3118c1b5866122b604ec2c082c114b619ac333843713be278c1f68d3f06f11e9e056806b12ae319c080457587ba28fa2a2c4631c0d05862a4914e82af1294824815681d740fc20f40a7982e02b44f080a711920ff476180ad0cc211844668ec50292129426787810f06388c73491e708ea01ec3f890231e9e044c1ca80eb02c1029e60b80ad13c204040a488c900f60ff405380ad0cc2118425284cf0f021e0c7118e690a8a03d40ab809901c202840b0811308763c4465c89e28a8b01ec23a8bfd07fa44cc8ad8071027a3d3c0898395071e05848cd835101423ccc011436587d628da053cec300d61984201908d119201ec23a80a71d8a09a485a8fa90aea15148e490f706a20d3c1d387a70892113c1b18365011e2cda762c47500f60b8c7a88f1108a604641c783510221029e464847500f601ac201908d182e02b45fe8edb12ae3b1444080a69d8b02b463349578d223b044ab8ec5056604ea76dc8c908ea01ec5fe806b0806423405687eb014d01d616a80749d8702b4035866108d63b0c464807b22660ff4766834d1f3e20e421e4ec388d601ac77886610806232403d834d071e114c7af91c08ee71dcc0464e598a9e0b1c3354e2d81ea412a703c4a52095362622290129a7f10645fb4cb985820b547bf895c98cf27a47bd89c897fb0464081813c91fb19ac332828f02b1232605689da8ac70dac8f1443d896e0ff403e8ecd069a18b41c885631fe215ba0fec39b015d03ae0fe80ea84df1d1c177412187ce2902080c8cd015b10f4137810111fa09bc05688c90a9210f4080814908c601ac3488acf18ce04848d383e0938711ac81d842506b2008a464c43d04de040446488fd982e01e40a48c6711fa398418b811308761d4c75e87a11386283423591cd084523f60a483012356269425287a120f6471c3c087830f1a03d45028e231cd21d5423588fc8847043c21183169193040412f810104de10f40358acf00f22ff4503899f20f6471c07a89ff096a11ac6b088c9207610941ac917697fb0404137843d00d62b3c6338f5517f9319e16082c5204647544ce4bfd84de0524056846300d60f842a39038887b2ff421e810104be057c8b6830d04ae319a5fec43d04de040403c915b01ea01ac778907b182e)))) (q (q (ReplayFast.packedGroup 6 0x278c0a4808d0f0639a40ac80f902b61e0471181650106215407b904f022e1b5c39f878d0eaa0c6474b84591f3a46248c08a0ea313198489dc25305993e3e4f1892b198e27fc46b88531f1e388c3c08a4508be3ef602589ec9f1f235c25281490f6e0c5c16089ff08d62154428904f02ca044c2188115022e45ac0a0878300f239a44b2815902b60b0c01780831f7a03fa47ec92b227627fc32b8a0f0ca2115422288d71f1e278c47e80f5228647bc50848fd888a11543288657141e3e3c4f1817f11ae40dc09e82d105b601ec4cf896513da153c47e4f8f88c2235c3d087850f1e3e3c8c486690c1e3b448ea88d6a3130b041628141021a267a89dc657141e235c89d8a112303185c63489d2a27724ac89d8657141e1184328845108aa111446b817f13c61e848e38785133e1e3c7c7918102820b0416a866b12ca151c2a78f1713d9460646b91d5141d45fe3c18e6923cd3e3e03d807913da25941648f8ea2fb235c3d087831cd2118425287e11d720b0416480f512ca45de03c8140a277195c50788d70ee6267c89d806a9fa7126c24683fd06a2027c1de4f0f88e60e52227c52b1fa50e062868f0e83ff113c2218453089242940ff83810af937760d68df90aa52d665ac8deb06ea3772583c02d160d441e18580b90daa126424e83e308a605c2715c2831c55220e4418b310c16127a859c11902063fb2858c0950b1a441a6fac63505ae41426e8c2fd13a9331e17e89d294c329846154a6b8432331a530cc4f042a2dba4dbc9b714d6270430e8a609b9b0c040a48685021e371e21d8e6099fb33f46fa8dc30b9a371267ecdc71b9a17646e84ccd999a42cc8588d38999b336467e821319993e9630b8ef71f4a46227e5cdad1a0606ec69740c38236050c8a480c31f95386e6eb86631b9d36563488e1a99cb3654141828d19c9365667682871b2945d60fa8ee49e073c0c28e8b42a02f05247ce8f530862405c3874f5389523d4a82dc47705c2416a8b8c1ed154538ae1668e2b04e145a609b812b08ad4546329866491fb11840a484a5099e1e0c3c28e690f1e23f289dc2f1193944b674282929b5f1a1c0a24d839b060c8418f8d749b0736bc1938d829fbb11847ee47198e320c62822c42f20893dce0bb811b1ee6136a737ce6f0d2e407a889c2c3239539261708e489fdb0b6474e4fcf88c23f3c8aa47bd8e9a1ef43db8e8d085e3fb229bc6b70cf219ec29b8694a1ef374c68190f1842e356238ec71d147e1e023bdc33b0ef5438e32b86d29c63145c71850d18a3e0d6a861c371068d137623884dc9c6310641a48e310c49430620c83491c6218827a7c5cf1b370f2c1f74447888e0162680c4f10af91c7e5ba8c990432315202cc05b036a016422b419b8e3e066a60ac21718bd300e62f821718750a466398b7f04363d3a142c285180634041448ce4850b0a1460a8287183d0a1614882851b3542f601a839ea15303b407f42718c0609c2846c0090341328664e8ca1064231ca83cc51f0afd135623684d4a0eb060426d504b86120572062c11b02864524062814f02d13f7e0c184da815704740b980ab02d1012e03d847509660d342da83fd00960e3c0828e45013a3f7a823c5f10b010e7e07f839f06951ea620c86030f5103f607680fca07f06f40e78d1aa07b340c61082851b3940ee5aa83751b8101c60038013022201c2077c0ef02a5404e89d884ea01b18743e05009831e064416d8200911311844444efd82fe01ec77e4ff58f2a188c83884e304e1398e286837500d2339e67383469c17382c7d34c87990e314c1728c748ccb11842a484cb1cc6199276cc1750236195c76c4de18a42068a4d9d02300f21b941004305860a0cda4a9d18b12a6153c4d94d879bc2362c2e98d869bc3175c2ea8de09fe3046c0ba90c28c0f181c13a4fd98236438a794c11b1d3205a4073814f1e19168e25a85a31e521aca7e9c2b5232d3eee0268fa9804e01927cfc5090a620ddc2ec855493531434795878a87730ee44d44f3588d63cd22cac59504193e5e6cd8d0104fe36aa7b4c197185d3d8e2698e8f22a91f5e342830102923ac418c843b0fad134e23084d287a31da474683d098d302346348ef68acb196432a85051cda15927afc4770cf53d66326911d0c8d3d5614d8f1d04ee00646f34f51855646027a7cc2b1e9e30da678ccd719e2071465e43b99ea20ee410d8bb89ea3088410e8ba0935333f44d483b89e9f087c5b44f378a82413221bc5bb0bed0f4e25a86910d650f461e983d1086e3fba799c21102b53cae391875b068d3c760058009041a13e413b4f19804e1424787c375068d3c0e16f8d969df7102c7ec4eed85b23b6e79b814f22913b1632b90329d8710bc73d4a45894a133a511c14d05fa05920b3c30102cd16e62dc8ec086270b0c189471d829a1a3438e84d282cf3a3471181669437286c18182fd1489286e50d83011445381e2518292966718dc2348b329a7f45b488947af860e1eba515c4091455294e2308a5280e311d40384cb989464542410c0791041304e13e8c1298cf47a41de4bb58cae41d254bc5fd075617da532c4a322fe45aa524c6331d99291e14f86070c9928fe0a68e8d1c461a348964a37860216bc3624481860228120b3c16502ce120421a45a58b4a17fa4e1c3eb09a11f5e3eb874c8d8b388c74686c30d8a120489549af8b5a) (q (ReplayFast.packedGroup 6 0x31541ab819d055e0a8c09d4357982a30a42cc8cb9142601046278c55198e31742888bcf162e06dc1ab86e50a4214b462c8c5706ea176c1b687610f3a31fc7b5855886db00b41c04357836e305461485991972284c0208c55198e31742888bcf162e2fac0148c4918ae0db41da841706ae09f414d82a318a2314c076860301fe1c143868ff50d0230f431081e71ec531260db8c151852166465c8a130082313c62a8cc718ba144462487610ec61e743798c7f18a61b640348c5106ea0a6c62c8ca38a42419263fc1b703c607e461e8c590a620dd42ed85549893305461485991972284c0208c55198e1cd462e4bcf982a30a42cc803b159631642848c491972313c50985db18aa331c62e8c7f036e07940fb8c3d18a614c433185530f2e1e5479c80bb179d31fe01d8cc718ba165c0ce8c5705360abc1518c5117d6314c36c873498933054614859919d22cec295852d18ba315c067871f16da0a6c15782a3206d2fe60f58eea964b3d947eb852b215641940db8025009200ec86d8cb9164a45d40f090f518b62fe46518cab1892062c042833b009e019c37586d701da389c63f50f58432315c62c8c3d06ea3c640278d24a1b706dc5098b7b16ee2c0c8ba81e10a262de45b58375009e41ae67380669bbb14c46ee503797d6314462984190db21e7a592cb2504322c5a59dc03b1675317e62f82151875401e15581f121f93fbe6fc85569f7b1bac7ccc7950f153e3e0808556995732ac1ba8ca29ed7198c6294f638cc63162798cf3116da083c5b44f31843608446144eed96fe31cc1088c5e9cb302b42ac4cc7856242aa65cccb9043e08646274cb998b608446374a1396de2dec1098b6c942301e446b406b830201aa503c3010d8910d63ed871b0d1a10d4741473d85fe1cf24ffc04921e927e60a68eb091af11dc46b492b84ce01e406f48d785c2050a428c2fb1d2d1dd62508fce8dc70524758831908761d343a78e8d1cd23d2c36043cf9fde0f3a18ac63b0fe1041e0838ece82fb235c0be8a13062a1b8c4288a110eea281c4cf892b13a705cc8e7499f829232e23bac77513fe25960c084d88eeb05f4509885114221a1418a88d709561b8c4cf87750c3a10bc73d82ff13a5214646b83150dc6267c0be8a1310a2214c50384a512ca05cc4958301029242244ff8ee301ea3e8c3878e691c461e0c0b18431099d259646b831510a2214c503817d1426129423b86e3133e27e449583010f7a422418b89ff05820b0c771896501ea01e47d181430e1e044c507ce23209d27e646b831510a2214c503817d142612944e9814b05fe1a344fc80f513db056442bc70f1cd23a343c186c1085e133a429c1811ced214650786e3133e0c540be8a131e62274a371c85113a605f4509831511ae129437183e509a21e044298857147e3d8c4958855141d23f623b82d902811b8e46b831509ba281c252817d1426214c42b86e3125621545078fcf13a5215623b8eec8dc7235c26e8a0702fa284c7bd89d289bb060426e468f82920c040ad870f1c463a34827843b1f8d0c564f1868f058f0c5446b84a513c605f450988fd1cd2156c0bf8855141e118487d87850f1e331c1638a111fba0bec1308336858f23f4734855b10aa283c23088d7094a43ec3c2878f198e05fc6478a0f02fe1b8c46b815901ea408c09d896500f60b1c4f68581133e153c1788c96998f05f48bc88d705820b4416d866b133e25942a38f471cb227fc86d89ec90ab274c23b82df02fe235c25286e310aa28440ac80f5206e3b8c88289ff01f6267a47ec17f0f06235c25284cf09a2117c1f289ed00f60984073485582fa284c16f88d71f4e3dec07a892b023605d474e46e391ae052c4e9464f82fe0cda18ac17d1426274c46b8f7b016224aa0bec3150236193c4f181750612412c0be8ed902d6274c5088a07141e12348ef86e28f131e8416487888c9f235c42a8a07094a0c544e9814b13f203d40ac8e690f061e84507864f11fa28424fcc11b02e63a64429885713f23c340a78a4d816205a24fccf8713da117c0b9811b11ae04ec1608f6b0e7923f6429916b011a117c7de89fe8dc7235c2558ef71e46183c30b86e3133d21567b98315862a214660b8a068d1f281c0c1c18321910c5649588fd062a214c42b830702ba284423e8a0f0d1e267c85c89d28d1f235c183815d1422215c429847d141e475c3c18e85094a1a3c36a848b0d061a8430786170dc73cd44ff468f85a20c1c0ae8a110d1e475c3c2876508c2171c4fc817f1dfa456c09d89ed12ca017c7cc468f91ae45fc8eb447d860e0b7c23b906a862b24ac4f18315198e03d446b84a50292214c42b907b02b2283c3878e6908ee388c3c1904f02ca10c4050916b099a28441f2868f1e7a401c1188f61026204cc073431593c623f44958f8f1422331c46b8149149a1a3c23e8a0f08ee40647718f61133e27fc16082e112ca3d4c734874f062911f62e389f90b5a235c25281490f421e043c187b71c461d143b48e69209e044c4e9917d0632056c23a89ed042211f41e7468f8d22235c252814910aa214480f8a0f0f423a4c3db89d30f021e0c4cf8e230e8a39a4778907b0632056c827816513fe03e407b8083022e1b8c39c821105de1a3c1744a4d998e235c42988572302283c749899f149a3aba8c0d00720413e3e4f1892b1f1e331c42888d7094a) (ReplayFast.packedGroup 6 0xa6c5f68c7118c209de20c81e981da0e7a03fc005193a019c10c8213182a01fc60181e916322c0c88f8b2283d32b2c01d8c6d1916331c6748caf055e0a6c5fb838118f901fe27185511855001664e80670432084c60a800506ea0dbc0f4807f04ee138e15184e31c5e067401d8b0289c707c40fb8b1883d307a413bcc2b04ee2da20f4c1e916de2c640688c6a83d30abc6748277160506a62358ebe80ff00141ba80670432084c03f8b0f16be033c5f641018f2a06dc0d481e880ff305461d800506ea144c1a180670432084c2cc807f164a040420c84e316de2c646318e2f0cc60a3c0db81e5187e14c439a875f0ec21ec43ce86250b36154a271c1010a8e33a458d8663051e43b433c89b8820331c46748b2680ff00141ba8c9d00ce086410982b100fe31c459380cf16f901fe002837500ce0864109807f1636318c0678b7280ff106464e829b006a00141b783750a26019c10c810104ee01fc5b84381883200d4289807e84ef033c06a8b208203106401a851300ce084c630807f8db20d2a002cc9d00ce08641098c15020200146158b6f008238bc663827d055e0a8c6388bed0702318a002c277019e300c64e810104ee38bc151829b055e09f48c28005163601fc59340059806327408082771c5e0a8c157827d230a001414f8556800b04046018277230a3274717827d055e0a6c151800517f601fc5f840058202300c13b9185193a38bc13e82af054608b4271804d00ce021c117822b005a0a6c289833b031615646408c8d196a03b40ef85cd0a5e00122accc03193a040413b8e2f05460a6c157827d0a2601fc1a48c8718ea47643ac427780ce32740808c030a2608642cc8277164a0674674819f16fa001c0228b0309ce2d7c1a487590f2a1e2c0da8b6a84ef09f415782b105462d7c5be838116e501fe3318277161e2fbc301807e8aaf310c5f483811895138e5eb8bcb17a60e063318276820332740338219182a0404012802d09c60e042a8cb69019e2c4a1c0c4e303d214c40db85130432084c0f881f3198e2c6c1c08b270356198c7f744e3836e144c10c821318562c6466381e50aa207dc6388c3f18c6198c2988fef0355040664e80670432084c60a810109c614c42ab8c2b16de30fc02081e303ca331c6318b1918e201fc13e828f050641945f6855918c1155e080853109c632740338219182a07a42ab81f103c2310c5b58041198e312c03f827d051e0a0c8328be9188215662758b308aaf305408085310a5e2552080c1b7193a144c03382190426305408085590aae30ac5b78551187e01041c081e3198e318c4ff8c708aaf04042ac81b7193a144c03382190aae1c347c74557982a04042ac8bcd045a309a080c1b70c3e327428980670432084c60a81ab020206dc28985570aaa17344d48c2b16de30fc02081e3198e318c3318c7093531c344aacc27045e30e2386c1f103c2310c5b586630082331c62541e983d22c540f08b1283d307a40f98c268c3f144c7954559853e019c10c8213182a0e042a881f3019e2da22a8cb6f01762f421c0cb19160602fc58543578f2a41c214fc375005a26a213bc0350a260d2471890c10ec2166c271879d0aa101fe3318513005a077c1a3875f0ec21ec43ce861f0b361562033cc5500fe314c0338c570a260a7c60a8c290b320a8c592827703ee07c40fc8b17189e31643868c7e84ef3174151819d033e001c00580450076139c275852117d62c5c62c841904ee0d5c0e581b518790d5e766895480ff019c62b8513053e0dac60a8c29058201fc62a8357033a067c01d852121b901fe62a81b700ce315c289829f06d63054614859906ae01fc592917519d2078462e8c59162e30f43318531136101fe60a8c2900ce315c289829f06d60d5c0db85991972313c5098041198e3174832852118b2176c33185590f321d6c1b6807f162d0d2601a834886af0e04157803517d5019e14f836b182a30a429680490b2e06940db827d06ae314c0338b1715962cec0f28c59189e30f428485db0a62155462a8797198e0a6c3ca862318ba3144301800280cf0d5c6298c15185201240338c5d198e31521abcc151852012429681a505463152033cc151852165c0db829f06d6019c61e81e103ce313c62c85db0cc601a62ac879d0de201a2033cc151852012429681a504fa165c0db829f06d6013c1ab8beb0052019c375851118a20a6c62a451181da3fd21abcc15185214b4655429f982a30a45e78b1706ae14440db81e1187a2db414f8c5699571b9462a429f809214b40d2829f06b631262598f348e0b03b4715429f84fa0124296835b082e0bac14f8beb18a200a407690a91fea1c125b6c357182a30a428881f518b2078461e8531179e14240f881b70b32315458b8375005a314c1c08b2518ba27fe33189b18aae1c363cc875b06d90e0615782b117d631741c083488a230d5c60a8c290b32165c62b851118b214848ba8ac903421c7c02282b117d631741c087348a2330546148511008a06741578c548a232f3c58b8c151852165c62b8375005a16645f585110e3e2db478c870d00160e047b2819f18ba13ac20c89b104ef0a2413b8c50936326c425989fe87030ac41c0470d833a331c1c0c38118b914462cb8c570a2601048c2819d18ba0d2462a838185360a8c62886d918a50d5e5e78c151852166465c8a130082))) (q (q (ReplayFast.packedGroup 6 0x1ac0be84ff09da18945bb864510be20f42a484c12272211a260c62510c501ae0d1840b0d3622bc260806b10251a6e0d1880b10bd1306260869a901713ec20584f50b92068c8ce883f179620542d7818100d626e4405481580d620525e5c4fb081613d42e481a3233a20fc7b78bcb112e2f462a482f71b9d2f2e2d7817b196d2c861f48f1a938734345e382151ac5102e20589c289bb1a44080440b881613724e1c83d107e270c4274a9b9ab236041098dd293870f9c894840305ee37223fdc4b322611a6e08d8471233d189626284b10d223dbc080446588d212cc21243d18cae42ea182cce51f2d0b1e0ba830483471a6c232883f10760f443fd8b21058e270c0be82fb001e008400e8017165620f48ae845f07ce068c089811b22b2409c82741a3965620f422f84f5002e06d440c82df02fe09ac19c8477001e13b4294911910ce1a3431281a31536363432890a28c4b0abc2018624938705fc16f918302f90b1e16382df08ee40cc22a85568ff72f443f984ab09522f2a1e8c83f07a21e0459083eb138638a43fd49c387a21e044e1883e8ff7128c3fd43d18d360f444274b218d36213a1e8c83f08ca20ec1f583d116412f462518bee87a33a345e785af06060f44050800f0042007400b8ff122b12c862e58465107644cc43382df02fe13d427691370afa099c89a49f984c244d234dc465030620ea232c46513f2214c431446593f211945f5814d05fa003c010801d002e054c8ae869b0a52044c8278e610e360b047428fff0c1e3bda34dc69d09821044257869a93f327e4427446593f22c84232884f02de05f2590c2ff17d2219a232c9f908ca213a526c173149911965f481771cee11dc263811b1b1a194419e800f0042007400b886710c645747e384ab1cf6183c2328b21108d2cb62e886a293f32cb40078021003a005c8ac883f165a27e419e8bd310ce195c29481131d06388c3c0808d0ff62fb42688ba71f0a2f423fdc4a50ff52f4e17e883f165a27e438e906907d62f5c2508bd293f31a1c25189f917d60bf40a68e7910cd2fae0078021003a005c8ac49f98a52044c0078021003a005c8ac84a30d0e0bf40a68e8313f21c6c3a38e85179b47741774b2d97d220fc5f58687098e11dc08d8d8d165a2f343c04b2d88ee131c08d8d8d0d0e0234596870f179b3a345e64b2d88ee2de42518b2d098e046c6c68651067a3ae426880f507ca2fc417f8e7b0c1e10a44234bf1975e225a5f5cbeb10c52fbe25284a10ff52fb641f8b2d112613441f28bae97d711dc263811b1b1a194419e8ba710ce211c34682ff212202325f4c11b0a512f5e41f83e707ca448c845889297a70cf44518ba711612f461f588a2979f1a342d786c2916b0cf44528ba711692f2e19e8bca979b194443382ff0d812f2e4558ba711411fee19e800f0042007400b87ef174e1fea5bec6571d692de60078021003a005c8ae4b77895a44c25b9c0f5029612947354b7188b63e725b7c495091e115a5b6d0f31bc12dae25a8ebe80ff161403f4b69808a0abc0ce4a478a56291a5afc29b1bcd2c9e11d8330964b07dc7a84b0b85e22c2a590c7db1d0a129c1494b1b821a3c7a58bc68d1fca3a3c87d4b1585f63f72587d16b085e3f1a585c2d306712c0e0e68d1a949b046c5084a1382d2126c7694351872a0e441a88e4493ff06ec6b849b98a9232b24d8c653058a108a18ac10d062926a626784311d05255608d8a4c880b0bfc202486f82f63bea3d8d0f321551d7e71c8f368e3f05247d18e5702c51c3604f90d08e0b311c0ea8c268abb19642ae867e8db30ac47b246258c4a35bc68f81b919dd18963128cdb03823302312c1bb039a345a182c2630609002e437827b057e002c88442bb85760ae230fc6931c7d169625a84690c663ba22b3c17f1e15156613191348aaf05fc80e45538ace16922a8cd2103a2344a288c3fd0781138e32b90e320da1b3a23ec6571cde365a1bec65708f905be0c08efa8203007401081530ecd019e25a869102dd00a628d85e70b55001660a8c3b000a32941be84e300ce084c60a8c73009214b40d2829b0b2e06dc66386e5043207d40148511075a2dcc5bc8b7d16be04045b84511994e322463d8ca917ea040633187048053165c0f081f50a5a2cec02481a5053609f40db86e502022fdc63e8b23188e00a4288804f0dd60182080c59703c214b459d8049034a0a6c0db8cc70dca0864080870d17d2312c6208705188504062ec8509036e14c413b8b1b164e198c080902884ef09dc7cf437d800a019c10985990e3e324c632852d0b2e2cec0db81f503c22c7464b8c450a62013c1d68c951f3e0df43cb44e3800a019c10c8213182a138c6178c9318ca07c42cb44e39876138c5bb8e090b2d138e15190651c5e14b4619439f827246820d5c53103550e06297855504ef3e643cb41ab8aaa37e40d5407f8b9e14cc1e580a30b661d2c381400580ce08641098c15193a001403f8c3b054609dc5b78ca318d909de15181f122ea38bc5bc407f982a30ec03f8005193a019c10c821304ee31b45bc8041198e46d437282af09d62cc46458c7d195e0a0c02f834321ba265c1b880d5194d07a620c851303d109de03f802d193a144c03382190426166429086e50702284c5af917504fa0ac414d8b7d04ee2dc21c0c5210dca00b428980411592419466381f504fa) (ReplayFast.packedGroup 6 0x2b5c5768a9115ce2a1c1ae8abe872f084456381930b261d04165827d08262a3c56e8adb1eaa0ac411f823915aa2b845428abb06bb03b40e28e95078a09c2165c211158e08f41ae82cb05622bba165c211158e0d7411f821f04fa239c0e0839705951d0620984110a6a1c9e2908504872f104c3938ae915122a4c57e8f551fee2b6439180ed072e09c2393c7270cc62c02393c193112e2be2165c27d03822a2c57983111fee0b2c3a0872691cf08e4561435d858208445638593032622cc1ae82bd1086104c20886ad0a4616ec7ed48b384362a9214dc29b052a2a82458c031005e2a32457c50f0a162aca455c52f03b6198c71d405d80ba008a454c1c51559229e53a82a314ed229605685549147103c20a844d087e04440a048a18a1e06fc2988554912f14d420984110a36417a449c04d00c922462999011111f0c6c2d9488d84262e5c3728b60911735f45d082191a7122267d78b950422352a433cfaf1ae5211e423821b043e08446674847908a2e241078b98908b084c10e8b809087086c10f8aae908334cc6f681cb16b520fe1708d9680ff014403f483d8ff60dc43ae876d1e9d01fe041807e905b3cc453047bd86021ef240ac0351c61111e22a8446901f00b473147a985121ea2405c027222101be25588c880bb01bc02e47fd82fe24aa2dcd1290b711fee28990c28ff3195c78147c38a321f0a3fbc7f316bd00a62c5802880bf017c58343498a2e0d223f9c29b1e391fbe01d8b248fbf12cc59945bd8b7a01aa075c45d01d512fe22f84be8f8700dc1a547898cb214ec6cb476b991e31cc0ec876b03de2ca23b5cc73191e07046264767829a128c3b5411f823621b408f473d85e2269238ec045055206722a8c221174907560ea871d19e207040e48cdc83ab1cf42a881cd03aa346239eccbd1976076c661471d837206fc4ff4709896e0be2370c19f033a13a4004820c8c8b458c2fb44d99786378c1108d06834f1b7c0d344af89b212bc2c18ac481ff1cf4502814b094a21044228767124e0bf43db83170c8a1e043c18e231cd23a0c5118eb902b6044c08a8117010603d401786e10e1203fc16282c31402258403c90148c8b12943d084d114021c74322817c8ecf1cf41aa8a048e7b129442188470d1a0bfc7e78f7b1402249c42a8a4d133625841618f8d0e791c761f5888113e91a6e2e3811b061602e4883817108a23f12322c843108e195c762862b12c2266c1618eb3062d18965008f2f1335155e16f847702ea403a27dc111004604743e444f584a61e2226ec2d522ed13062a582550bc512ee08d86248817100c0be43cf85b6155a0b2c14902c905ee257817b1c050f3603d8e10834716bc1e7406b80d620da0c2c17f05be0cda035c4c116f201ac25d81a3079901ae899883f00d612ec26e84a508c20fac26687811d1a13d425b840b030a225a205c4c508150616035818509ba15240d1919d02fe32c227ac68d1fe513760c2817c8977213c0c1806a885303d430781608817412c26e418596f20614035883f081610a4433800f0042007400b8f7b22b110a67ec806a88173f645958429029611840078021003a005c8ac883d10560f9c7938889108e03d4235840a885309ac0bf82d1226906160c2884e879b218c3fd8fab108d0c261848178830b01ac0c290be80d701ac59583cc88170cf42128429096a183c3e68862879b1304035883b0346003c010801d002e0f348ae8461001e008400e801702961e8425287810f06388c734815901ea102c793882b225e3e1c0ab915902263a0a205c4a502961e843c18e6902b203d42da8846879b068c809806a86ab05cc08d869a85cf05cc13dc11b1e2105862558fa70e2e1f5474f406b8346102c035835502c212d413d82e71152224422f833d08d61fe421284a501ea3e2425f42e7834620ec205806b06aa058413d84b5067a11ac7788ebf0c1e0b9c1e684bb0a9220f225dc667058a20aa1e6c00f0042007400b87c31d7a1e848ae42e780d6213a13dc4b5115e229c19e846b0fee2dcc2124161881613040d1919d107e13ec27a81611116228c2a4827b0b921914452427b907601ac1aa840b098212dc0b088a114a2228c13d84c71116152419e800f0682008400e80170d221d9c3f781470f4212943c18e6902b6202c7fd427b9142203c17e871d114a131426e4161907a1034035883b08160d542608a530346467441f81610fbe12841f384cd0f021e1c3d687f30fee131c7469155107e12dc25d833d068213ec27f8021003a152440583c30776035406087fd041a1a4412b8767164234ec5ef827b028e0f346b382e70905202e2cc8257229d1fce41d806b06aa130441f87df07ce294c26687811d1a455425b83410822008400e87fd02a6208c70947df80d61fca0b0c3551076102c03581608d370c2c86246458b5e37aa0b0c84f0952052c25b84c1107e0f9c890809911ce16640be825702c118960b990c48983068c42f435580d6068c205883f09820d5432288a9112220b445983eb0c4a1f7a322c4ff09da01ac0d1840b098219148ce869b111a22ac89c88a08d3701ac41f81a3081613041aa919d0d362f44449469b907e068c205806b09820d541f58a53094613343c18e851d3e185c4234355911e22bc45388b111460f9c714861706aa1e0a312d12d0f05130625981a3226101ae0d1840b233a)) (q (ReplayFast.packedGroup 6 0x29407a8fa713a90a3e147828313aa05de7d387491b5d04de1608131062e02943a6874f144e23ec3a28e691d0a052c17684ab1e923bda09ac41100ee016c348830f05ea1a5c341848b058a11ec30c83170e9e3a1479084a7095636b409881371c9604d20b8c3971a5504f6786813c82d70f541b44135917223ec0bb8e7111f102962358e4a80ef0bec02d86910d2e1274341848b026a05ac03b80a51f7222dc49686191ce2454c0b08929124e03d42388e4a814b01dc02d82fb02d604d43418181014a1cec0b883c501f605821e2c62513f905c630c861d14010296348830f05ea016c34b8699093a122c23591310d4a392c082810b0262048c0b882c50c3202920b8d02b125902966d5864722e6148c6768bad1b5101de26d805b05f604d424e8683091601dc701872680ef136c02d816b0d06060439d873902d61a0c02d8691061e0bd434b827505f6136c09a81810e76052c364811b093a05c45f483c522c2195c30e87bf01f62dc44258c1f13d60294326851d21c6416c03b82450c451cee46a87bf11a5188e311873981fe27f2311c7bf01f6258c6058b11039630721e2c4770cae04d424586231c060f14098867f0a3a19ea311c4db00b60bec09a849d0d06188c393cfb90d93249c3df89288c4711dc32b86970d2204c433f8ea10cf5136e348830f05ea1a5c13a81350c46136a296ce670e49136e17d84690d4a122c75f833d1d9e136c296909902620c12311c13505f61a943118be910091a9625d88028c4718dc26dc2fb0d2e3a9c87143c585f61a5c2458e0302ee438c40288031d4d05ae09a82fb123e127408d817302d504d617e88cb029220d441b82fb00b61a5c348848b026a272c5b889cf08d60f144e884db1c963b3c75490e289b7052425582fd106a20dc17d8683091603d40ac87170faa3c846e88e0302621a921a9c4ab0d06122c7348e8506a605621e2c4ab0d06122c22f916b0f0639a47428fa306a73e4c350413585fa20d441b82fb0d2e1a0c245813513a21efc79789cf1ba2195c1a9822b9d4e1b4a09ac48b1c2d016e348813500b6474431141358d2e09d202dc4db08ee195c348805b045619fc430813512d108ae1708968826b1a5c34c869110c6399a02dc4db08ee195c348830f05ea1a5c24e8499092a122c0db82c3026a32146d28d971ebe14743268b6d183233b40978123168e1b240de805b1a3904d60db84db08ee195c348830f05ea1a5c34c8495091613141158131025604d48b48d8d00b60a141e28d2b1672075c33b854f197d0f160db83c509b61a4418782f509161c9c0e581bf16222cbc07d8725223a280a393c1b70cae1a5c348848b16a206f433b8cfb0a9f1c942958f58850b19cc8528285031e1c9a115c1b70cae32441298c65045631142a78c970ce6188484c80451bc1153e2a381cb037e19dc58e87ef185d136e2a7869109b624bc34891d089b71a4450a83c50d220c3c17a854f0e723a4c3488a0b238e1a4450184db08e20b1434b869109163aac72544db8916136a39cc691125d1a063658dba8c471a442a7892e8c4331dc5f98289193505b6293816c8a9f05cc208c691239d0f1634888da872f075c65f438584ae05f21a4c301059744ac7e342a38302408a14dc5d100dd0a5634682ff062e043c822875283670b6433e40038006086c55a400395de0a541658211158e112422582b10546087c001829b11ce06cc1a4429b85362bda1a4c527031b06840049190800710fc14a82b108960a8c33e818d12ce087c15182b1082608445638f55052a0634165827d06922bdc57d8ad915fa2b7c301850b11561e5c3ce87950c461bc40018ac1046e0794544880b14f50d2614a844b04222b1c16584490366239a14dcafd0cc62b7a14acaef05462b2c0dac43f089a05020c6c18d0382087c0da884315d20a8c56f41b5831a070c0dc81c1036e0844563840f036a22c454683c5154229cc4598295054e2a7c55983890a36163404c8493090e2aa43d4869d227a16aa0dad10d114d06365618211158e06340da853b1086064c2098411072d06d60da818d0e820b2c1088ac704fa1e7c10d884304aa08dc5588aad1506076c550829b054e2a7c55988af01da180c13887390e761d843b7868106922aa4292838486930d2420c854f0c410e16207803d06b60dac1c28d9b155506d60c681b50a762a940e88ae68f3f1e7c0e881cf14f11e7e53981dd155906d60c681b7036a014c55281cf14ed06360db88a9222e084456388a911ce063410f8a7a831b266c1088ac71152239c3a081d903ba0634151821f15bd0636017809915d22bb456d8ae7052e08dc4958ad7150e2b940c680ed0106013419d84190dae1d643cf499b85620aac53b81d915b524ae249840f090e1cdc1c183c091cf064c20984110b1a149c28248a98a7622a40ec81dd15ba0a8c57348a98a7622a453c81db114d22a627381b715791d061088ac70e8206dc4548a7103b22a3c1518a909153064c20884150076014c011908d0a4e087c54943978b1a3d72165c39705961d0610d8a8c85970844563823f05950f160dc88a886bb071474a42cb872e084456382cb0472086c54c42cb872e0b2c1088ac715c6064c1ae821b155a225c421435d84fa22cc14a82a706ba086c541435d84362a7c1ae8ab2872f0e5c15182ab052e084456381930b261d0413e823f0472) (ReplayFast.packedGroup 6 0x84410c8c108f532d8c1098b648f3f22244334437a0a21ab421b4789841e084c686473b841e086c5cd46b38e76338a310c6210d66088453546b39706085c5c842a1a24e1aca078c2a101e11ace665821319e5182e34c8213180d03c659880f10c1600fc25a86b28eef1654359476785e2264a3a4c19719c51d062a090a503a91cee6a0821517491ce62a88d8e8e4f022c2ca47158012440a382cb8b19c60844669428b8416083c14546e58a421b9221bc6270c6215cc21b426f8a5641920a6c68d029a0c0c8bd8bbf0fb6082c13746cb982635341078213042233d46d8906717611b260f38ee489f300ec0ce448f84ea09cc27c801904191216242848f0d650a2e352828b181a085c60846a5a24a34da34ccc0f181a08745ff469784a2443c10e821b178d1a06659832b1b1d19363268705188519363268c8b037630d2326c1bf039230b231ec98b0a922602312c15f12d1188e32b81230d9d18260bf80730275108625984691d7d0d2625587d706921a3c38d8e85043e01ba1a4c14906910da673a80f5211e3e9a0afc90b0d3a057c1b4896312ce256c21087cd1f56183c6248960870b0844177436986d222fc4b1895b1ef225ac32b83851ef225ac1698e5512c231a43078b42895b195c1c2c12320b90da61b488bf12c6206440b895b12ba12ac17e90690ece25ac315838486d3254413e88bf12c6256c4ae84ab02920da407f906912d6048c32b84a3203e171c035881712b62574754852905823d7a210c661084218244b1442192a225a44ad88bf121612ac79187d30eee3d1c4b084ad1fbe10844ae460992ce25444b484610c3229944ad460782fe01e413389b30402148410343bd84ea181c3048f5e807b126c246809f07e602cc1de803d01c118864238cdf1a7a08545d1460d86321d343a98e8d1d7a2c3a2c8cdd11259163e252854f9f1202322a1c27f0506343a29ccfa320f639a47408a008127024c8c9452d896a18f2294c14d05fa4592291c2dd1cce19e226dc47705b23e52194c32918e511f610a8aa488df072c208444f8c4e1832208c0270a850ffe0028b7b18b6085461b43f18a4207d42be43d58a4207d42bd43d1896e0ef21e2c06b21d217221bec5270dc908ae34b86991e0a08aa1a9c2e522150c266c18d0504fe367a147c14b09563c9477b42859b7633846ce41798e1e10c4507412380b605fc348807785f2327202dc3c506120d4c23b86570d220bd40918077051e052c02d86970d32125424584c5107209d44f0883b06d2277c0bc850507a22dbc142895d07aa3d143c4837d1f950f568b481270c420df486a43d18cae14e41b1867713b6183c22f8a6486fb113c2a7417182e22ce21b4c4591f390d4e0918077051e016c4ca84ab0d2e1a4424589e51e46454c3e987151f4e03d405289de8613016c4ca417988d205e2147c99307a2122c7ef830902460da40a480770d220df4435908910d211a41a9871b0f0645ac21882df02c60bec0bf828e86fb0c2432b837d20de01aa1bec37d061105e60bc86370ced0da602d836913910f4602d89c886d30c2476c83091012201c1be430980b627244c98077024612ac34b8691093a1a0c245836906123f7c51489330c32052435087d30e2a1ddc7a38a251e2a02921b4c3f113a9048e465836907fe01dc46181230fce0f541be8bb50fe9048e1ff88c306d201dc09183d107a9048e1ff80771186048c1b486910d96104446a82f906660b6c46c88bf0c321f443d344118d960ffc091869105be0a3a091c8c306d201dc09183d591b242e446a412387fe1a5c348848b168644dc28e864d024610443f283d488230c1c1ff436986d20ffe02d88cc87e318648e943d58d2e438c89b87f90b1d01de34888db093a01dc18483f080ef1a4403b805b13ce1a442458fdf141501de3488077125d05e628f851d1d7d01de0bc807707aa0fc2126c25104990f5618390e30d220f547348783148a118450a43d5a1c61a5c348848b02923e8c7a980f5014a280a0bcc3f10d2e1a4424e848b098a05e45a191370ff214d432683d5024621842c84123867a14a4091911c87ab0b7c3658691051d05e636583f1093a05e41ea80770d2e1a442458a0b094a24bc50a814908c23c9c5018e2d01490fc602d869113cd0f5602d869113ce0da62458fde851f0be419940778d22268a02dc69100b601dc4d1410b82160414815407786aa01da142ce67107d01de02d81370d220c3c17a86830d0237541b483c5051e12ac0a48c9d104e267441587b7050a0c5c0be82c108fa01da1e2c48b20e90e5e1ff817c86d3016c4894285850a13446e4878301ba3a145968d8080ef268473887a107e201dc3c1428f80b6230a142c5cf0bae386435142718452356209bce43237e245209ac0ed005e3994138407788d60d4a02dc691061e0bd4208807700b504ae32b846f1ffe147433f40778cae1a5c24a84c508ee09d403b80f50262048c7af8d970a52429428e8ed7031e3ab203bc69704ea195c34c8691091601dc0958d970a3a3d6419e903d031e14b2095c69704ea01dc348848b05c2153c81e407788ee195c34b8699092a131433d8677025614a4142405b80b61a4418782f500ee105c30e839680ef04d4208807700b61a4418782f50d2e1a0c245813711b236b4348868309560a3c35087d30e2a0da41cbc6491bad0da634b86910916))))) (q (q (q (ReplayFast.packedGroup 6 0x11c6343814909521d1c74282ef04321a8a1cbc6cf072e060456743978d9e11c402d84a9142a0e5c7b982570b22266c4ea4713888a115426e46cf86aa09f402d84a91412116426787810f061e347118e691d0a1d542c887191d2e2c7c129871312924394367471380b612a40a48fa3209e05940ad80f701f2217442c82cd022e39f2367c935129a1a1c389909286273ccc17743119b760c446d6405b862605bc02d462b8586242a02dc313061e18ac02d464d80260464826462ba032195c16c8f5f0c1e16f4315884b106a31a4430405b80b63df2189c31302f905e60a481788627193418946a18302473a326c8530cae0c3c095805b0d9a188c17a82310fb905e67a981790f8d0ad62e3806b1d4d04ae32b847705b219fc0958fff030241d42c1848b1ce623c42be813b02860ad4602825f04010c4e189817c89ef05cc526811b08ee0b6476d8fed201e13bc27b8191031e03d4478864d1d72206a33dc3eb1249170e7a9899c862712a412b831308b2133c3c1878d0f0e3a143aa87ad0b863adc31145c388ee195c16c84db0cf619fc30786390a8e0c6417d86d30d9e16b42e385c50b861a0c2f183c50d420fac44c431386aa26cc311830f00b6407c11882fb131e05244ce898b1ea6282c73489990e9e0c4c4b149b38cae136c2548929141627444d4c2fd13370c64896874e933340842e3806b1e7a090c23b865705c201e433d8201031e46024c7c3551251262e4ce901713a1243e0af890e9303282c84489a292ff03ec8694933816639fa0bbc70f1cd21c5c3a2874f0faa36bc18b831912663a7a0b0c2fd029205640b081770e1e39a4711874f1d060c5c18c811512670964715475f982e1d7a495c14905fa27c2458c9cf116227f248dc18313bd246673488b38e8e22ca48bc8f11b1118260848608921301ec7ea48f989321ada473c2d31e15060e0c1875f8ebe27f23d7d12d0fb51d7e4698077939e01dc45844ad8e1e39a4711878313510a4e03c908680ef273c4738077095a450c3af87d305251d7e75e87a1140112b62528b430c1e450c47c84cf08be12b45a1913705be1d7c0bf8c9d06420acc3b588a71dfa25fa2acc1230f5d01de0bf855901e205fc168807691f31e0c7428ef71405239e4e78fd911cd23c603d913e852712940be82931405239e4938f7b140922e63c087830e8a39a4459ce85026922c607f89de915f048c80f48ab88063b1a0eac1cd03a922a6162831c911712043ffc149094a1edc3b3cb1f02f91c362d384b70806239438683ba8ebf09840c2473d85be159a32fc265207118f63c18a448c43166c03744d3813a3dc21b0c4d307d60d844784135829636bc2558ef71f4e42547a481348acb18f44c745418ebe150432f4553846a20aa2a1cbbd1ba610ce10c8d5885d7205c16188268517364c68781cf16b503c6078856705be0b6c2a9826b080640e42d3873d111503c62a9826b080640e42d3873d01e2169c16d82df111503c63ff826b051640e437285a702fe3be431080f119920f24201873d0bf644a425b8553066e0a8414188bd05d60eec1ce84330a86222a219cba70866007c01f45438486181a28ecebb051b150c6cc8ceb051a368a145c5a70806229c2a9826b02fe3be42ff873d0ece3b94145857f09d6147413a856485173be477282df077a0f241458cc8914f05fc16d9022911712dc2bf90790a3a43622a9c26b02fe433c77c84090aa641943ff85a70fe915962b283c88a87150c67a82871b650a2e15082810515159645e85651991222685090ab0d6921a602785312199219e3d98e948c97192c2ae850487ef0d041fb40978912123404b486386ea11ba423cd810d331a646ac48438a7601520e6c843039a07bc4238d750372348a423c1bb1605210e67a8ce303b2070459a81ef198920fe0e68cf519c6076459a41cd907e2d240e68b44907f074c82944e189c216ca415cd59235a36021edc33f06820f6c035480783f22b22400c08b1ca2165435c47ff84d6100c2d380950bf6335447247ef85a642123b3c5fb047e3354072473d8bf614d42ff46a59a22083c68a43f7867e0fdc03545c18c961ad22ddc5c100d616ea34cc2111779182e445860b0d3208445dc46999aaa182e10f8213172d0a2e34c828b0c1630022b2c2870512302221bce2f033a00ec06f43f787ee0f72006c00d003e0442150c2a10d4910ce23b855d1cda15947af43c982fe201c779826b0ece1fbc0a5873d0d1a3f6417883c90ffe200448b84a508661c3c73487450f0643ec48d8477030a0b7c17d82ef041610dc40287f50d621ab477444339de6245c252882b02b50f260bf88071de60bc44ce87670fde052c39e82f1094a0f2441f815a87931294181814b0d1a12f43878e691c463a343c1816302ca10c4219843b0142133424186c707ca0e641e485ad07be266241fc80704d605fc178882b8132100c81c85a723923b94148480785e21d9c7ec873d0fde3e044158807137520ae130882b1f020bc44ce482b8ece1fbc0a5873d0d1a3f640bf82f1094a3dec639825512120b6c811833701ea0bec4f6473da2861cf240cc013000e0442352c6a519ad202623587b0900f3dec48c4805833a2da430447f5800a20143fa8c6e900b001462d47f5841e30da3f7c2f11185188642386208fa302541e147b1896a3e6c3d88b6a8f7f087c69a47a98f52) (q (ReplayFast.packedGroup 6 0x1d3c3c18317099e0b0422f827b05dd0bb608d8173021a3fb214ac3dd00d505de7cd87d882ab05ec006830f02ee0c7489482ed052a18cc7718a4908d21f7c7a18f4101ea126434a88e5115a225404c84a508be41240aa42ed8b720bb403b889c863b2df414a8173062a473a0bbc00d02ee0d5414a84770d3a22d452481731dc6041407a84bb12aa0bec0a38a0d094a0564734874f0f060c5c26782c108be0bbe44a914885db11a47718633096e1a447b08f830d6d0a6e006830f11610a5603b8a5e82f301dc4fe4145a2b6040c13282d500f201d44c0915f01ce01be03590ea80b70b5403c900e801b305c02d806f001a05144ea406f82f2016c006806f052a269a0a2c68d05fe03ec2548eb90e1e1d140a28e690e9e3a343608317085e0a0c3e0405b801a01bc02d84a914ce271414d8a32859b123476f40c5818a0ae214ac08d0f0639a43c0874508b212a40a5868d05fe424c17782110e31059e17f8301126901be14a817900de02343c18e690f02388c22c827d001a12a420b892d10ba216429c81490602059c82780f901ee056c38c8e970106045c36b873f22750a560bc806f011a1e0c73487810e8a12f400684a9081a0b340a5868d05fe0a5475c909305de0bb424182c110be216c07a8099041609b41cc817302763f040588e0d1e190b3600689d482f30034504406f80b6285c006c00d02de0d24166806f001a016c254831d02f241a4126d089132505e618e8301029212a4187899d01f605e47a9870f1c461d14746830d13a2413c0b2868d0876028417782ed0d8e082c14185ad049a0f8a18ec39d12520234129c78d0eaa094c18e82c31225102603d84091e1d0e7648582e120a240cc22a84770ae609a403c82091fae05021a4c00d02de0b34037800d082e0e741a485bb13150d261a482cc873b01bc166800d082e0e742dd8987126d0e76166869d00de016c69f830f061a003420b839d121e24a4129860c873b0b642e581b70ae609a403c820905ee36e45a5806906d60dd439b8db4869312a43eb868f06921f6c742821f11910b36037800d00b613dc0b7841d073a0c3c16685a705e61ad21cec16f083a283422c89d908ee100c1ce85711d2201ec820439d882e0c3c1ce854f0cde197a2a7c81b0a9e19e21ced12908ee105c7af8d970c1e18c4313870d0f820e74419864a89ef003420b84f70b7718d47bb85710b4e3cfc2a7c4990e1913de006816f00b601bc27b8d3f141a0524254808d0f6e0c643c0878313b228643a28e850d0e2f3227bc06f00b624c220eca0d083a253c4bf891c883b2864506897f0f7901be006841d00dd1376161896a8937258c161899c88ff16ec1a0908100d5107620e811b02e60c3c0588169093a1b3a20ec4171eee15c408d8173016205a424d870c80df0034437805b083a11fc037808d0f0639a44eb814b1ea6268a037c45922d61e0c7428e690f021d144bf84a9134a1a14037899302960bfc26e447f941628344e882ff1292267220ec00d08fe107404644dda1260864177447f85b2046c23b817301623a64859900f07ee212c786441d8f0639a4254811b02e602c40b48f3b1fd90f8e7c58eb8859b19cc32f429b81f6153a0b0c4b71bf500360be816110a605841f1805b083a003404687831cd20a6c4ec814b1ea6269214dc29b21120b32006c417023612ec0b980b105f605a40a7800d05823a5a20ec41d09522744506829b147e267438780fb1d71107620b811b097605cc05882fb02d2051c0a7800d05820c5c3a78e690b8500360b9811b08ee003409f800f02210f8e02d841d07c611fa166c08d0f0639a43c08e2308b212a40a48301146e059c0ad87191d2e413c0418259022e0b3405187010e850f8e2548459011a1e0c73483e3011a1e343aa8d3f163d0f8e4118477023613dc25d80b1067e0d040358d8d05f60f741f1865107ca16b4853447f883a02343c18e690f02388c22c84a908fe3e8c07a847722da1c648278259022613744b5447f883a02343c18e69095224c408d84f702e63fb43dc8874883b0c3c254841d143a283436189d0883b24a408d82d908ee12ec0b980b11d320bec8078fed216605a441080f5028e096480542b7823a01b40a1429b895224a422c808d0f0639a42ad891301f63d4c7a58155083a11fc04c83430d7e24940ddc4b71d950606342870f0e2e0a6a062cf57056d030e1138d58801b046c23b8e9d001a030c06280b11e51058602d816102ee0604187830d1a7e0bdc648416182c206ec0bb898b93ae261e4978f7b141506ee0b0817702fa06ec25482ff08e3095c4cd41bb923e267c4e8417788ee05cc08d8c9d239e3fb415282b3201e3d7c33c865911e213b4277885482c3016c23b84a902c228d45348a6d011a06ec3c087830f1a253c7118e690eaa0bf48448e831d720c644e3811301ea096426e899082c3016c4ec81bb02fa016c254893105fa058407b81772126283404684710f0506ee23b84a902e6293408d8c9d239e3fb415280f5055e0acc8078c8f1d7230ec33c806d1cd22a8c3c18c4d011a06ec4c346c3947e1d3458f429b9d1a1f5414d86c2930306440c78200929312a430e8ec320fd226672d841e8f8f146c5fc47bd934a26744cf8980872f1ef458f405b982e0e5c3e3805b06aa4224496481b896e0bcc35b47c780b62822367c2f31d150e5e02d83971341) (ReplayFast.packedGroup 6 0xb5403c805b04be2604221805d126601aa058c4bb05f6003460b91a3109e212c4e891550fc61d548ab88ab02f901d603a835504f61e0c734800d09ea1294058896b02e60bbc79d915a816326947b682a680eb0d541ed405d85de053c058817302363a6402d807508860172085c14702163b3a1eecc1713a10f6e60b8a0c83d314cc0d6831b0b6100d601a81e887a721b48f5439784f61e0c73484a51d7203d40068e85182e0c3c32187cd070222c21c2c6510da50e063078f128627100c2d385f886070184095425986020524346825906260c0a1bfc18f215d0c4e734874706250dee2c08c970a9615244c1412b88ba15247f4812a851f0a3c3e5874507090d9e1798066823f05cc08f43498a6616ca194c3db06cd016e0b9805a863b0c9c194430d805a20f2185c21f10890c162e98e008607101400642ff889a111a176c1cb1f3d0bae11d90b6824f0cfc093429d853a3aea170c2d10c110b0e32a844e856b00b43fd42b3a38e0032153ce93001909ee3d0800c808f198402342758d0a12ac00683011f921f6c74286a304f6087c3eb400b801609d2151c401095d0a6e0e5838084f712ac3474259860610d2129d07b001908ae2a5856482df16d41598ecc82cf0f2c4484131858a244a095c54908c60dea052c6670bb61a7a006c16712ca011c504822b001a1294052812b02de41a4872813084570c3c023829b001a3bc4235822b01ea05cc4aa814f014a02c41fb835504f60bfc4ea400d8536094c0b7812b008e1644252800d095a285445c84cf08623a0c459871a84a705cc12991ce827b046c0b98e990279059e023800d1401049e27684ff08fd02960be804704b202940988167024e12941cb892c84b3011c18780a5001a1d7c2358259024e285c4ea82ff01ea08aa12cc047014a00343af8ef1024e285c4ea83491429094e08d80b102e605a458d8c9d091a0a9c79a422b823605cc6f940a582fa011c006875f014a3bc425a846b06aa049c252822b01ea14b4767862d13aa268442d892d0a520ad416082c312ce01e40a084551d5d08ae09380470b22094a052c00d008e1d7c235830f0456048c17a83550b22049c6dd84b304b202942da8ed1084a196c27986cd1b9e08c46c085df0bb637241d58dd284b303d4129c2eb125908ae00680470ebe04341158591024e275450a88b9097e16d44f7422b801a011c3af810d08d60c2c34d806b0856216c0c0c22b21cd05be023892c8263011c50b412b808e2752093c047141101a66c4867c808f01a40b7806912ca01a44298069008e0034493812709020524501817d140a12ac6e687d703020564160825901ea0a8c4b0412782561a82034c04700d2094c14d8ee301ea0b841768ef1024e0dfc182886502610c1609389a485db3bc40938913100604c67788ba70c6640bc392833d08d23d0425a8ee71dc60c3c2d285a70262168c2428499093a220c1868d3f05d90b8677180f50c663bc48178127093624a48d582e114190bb664f8c31050e31e2129c04700d20034129817905da0c1477180f5063a0dfe18082ea863b12940938ee301ea05f44d28fa31cd21d3c3c1911309a212fc4b583eb13e63f344fd4305824e0c72176c12705d90b860a48dc70845049e5d38ee30c6611a420784c50cae40841e98f610cee0b84093837f0dd1094e1299019060a0c748b687fe863b24c477180f505fe247a182c2532032222c493425384a627f4176c92923563b8c07a817d141a095c37142538d2227f47718eff054a39520aac60f1c3d01a60aa825300d20b04180814923ca0b0418e406982aa094c1808305008e0a6c17683dd061e0bd41868da500d2189424d82c3133e268a034c5cb00d10c766e68a0a84a7011c14d830505da055412983dd061e0bd41868d3f0b960c74034c1b700f215cc5a58db900d20ddc2018db6863b12940a487b7062e13744d2425387ba28320aac04705da0a6c18283dd125224c41f18913125e242c315842f04a60c740aa425392161294228840904a510be48584a50ae2094e491845f04a6133a1f1c46905c224c469f892f0ae63a1c307867d0ca228ac77a845f12450f761ee85bf115d0f7616c8e54860b011c17683e302fa0bb40918657008e0a6c1ee83050292129423486230d9a0bec11885c50b8e1edc18b831900d60b0412c8f611b2e189431b8ea911e22602182c30507c51076770892287c70c3c17a830d1a7e36ea182c17d125e0f8c252830f05ea0c1431291130ea63af426884bf07d622044a1880d00950c16091807905c2097c4c083050c5218dc15a901e860b220420784690cae0b8403c825f1302392433e8561098a01ac32682731daa0c147338b870fe10f8e2528915026e11c21eec17d008e24a450589d10956095c4d442ed862a0a6a175cfa30e3e39a4218863c82f7166c0be410788d218ec083415588d219da023c17b02aa00340bc846905da18cc7718ba701ea0cf40238ef107ba129417f811b149a05cc0828e99106a0bac08f802305f602ac18b8f67028d0f767788ee3174e18cc1878a4d02e604143928273133a0bcc84c42ff85fe129434688571d710bb617689d2873b05cc64e42ed85da05e21a4c685094a0bfc45c8857161e22cc3ed42eb85820bac3e4431d8c1e3e843ea87552349051e246814711890bbe0b9895484f705cc25289550976051c17d81591cd2))) (q (q (ReplayFast.packedGroup 6 0x11e60b884b141201d417c817f005e03fc453807904ce0cdc17d81011f361b9440490dd008e060a080c2f904ce229c75d807901e2040414681830096463207fc80514aa03fc67a40699eca13e47728068821f09840be896304aa1d22085c25504c23362080c0fb0952194c30d80eb1d12151c1608a5500f2099c10440ff832e258a03acc1700e903e667f8bbb042a355a05bc2df08ee18cc3d883bd0519019e04e87c902320474269402f805e305c4df402f941a00bc033914d030603ec7c082df05f20ef46d68c211b3a0a0c13f8dd71fae340a033c02f016e060c7c086491f02019c17c8dd6816f45340174047a13612a407d861b01d628344f580470a92282c078817c814f0cb464e40a5801a2722047c00d13c500e673a8c1b1fe2155c05c80b7109600e4035808e80eb00344f040678c3a186c537405d801a279a023c4ab1e1100be4f4800d808e09ec3c18e69094a03fc75c80f500ce00bc3c6875500ea1c4c0538f8502fa003417e8b1e801b003402380ff005e09ec3c18e69094a3ae407a80750e26019c0538f8502fa0b5403c901b0f0e1eb402e80a504ae0bec36988810b5a24943e283eb12463e442f140a780ea01e412f804704f61e0c73484a501fe424c04c87811c460c3c17b80a714460284071840301f1029e02380ff00ba0e5c4974075801a011c07f806704f61e343aa87831d0a39a43c0874508c201d43f082fd0592042c18c896904ae029a07fc10100f2019c01782d5008e09ec3c387ad0f1a1d54006810f0d2203fc12980f50e26406c7c2888102fa273458f825707d60bec36a85ad0f8a178c7c889ca821f040403c825f00ce00bc023827b0f063a1473484a5061e275c17b80ff0292094c0ad80f501321c4c07c90871d460bac34187cf0c150406023800d09ea256a07fc05d123d019e023810104f61e047118067144602843c6875505fa0c6412887831cd21294849809901fe01e40718b1f0815019e023800d04f61e0408089d90602459c050814901fe1e343aa87831cd2129458f815b0632019c0be4101801a011c252805d02023f3c48f410180ba24c207fc02f008e09ec3c687550f0639a43c08e23001a129408080ff0292043c16082c912de058c0b2811301422c7c129831902b603d412882110132257c4b78ef10e8a045450385ad0b4e421c531838906250456778897305d20f342d3908714c609b40398737206a0af2087c0ff008e09ec3c68755001a13d44b783168203011c252800d01fe0404164810f1f9e09d44b8410f81fe003408082c912de011c13d87810f063a14734874512e6042c4c84101801a011c07f84610fc2011c02e800d1a7e27647ee89d681ff011c252805d001a040416480fe820324447e7890c81ff0174023827b0f1a1d5469f831680eb011c02e807500190296023827b0f1a1d543b3406781320944149402f808e09ec3c287650f1e1e0c73487811c460034252846100ba0404052810f132604dc41288291ef61f848498eb91d06288c03389a505820b2401780f5022610e421d8115022e020c03c8141079a1b6c222846b132e1bb47c280ff101604ac0be410f808e09ec3c68755001a017460b830f054e0acc6fe82fb1a7e22c441a883718490296023827b0f021e0c7428e690e8a01740528993026e042c4d140a5808e09ec080878d0eaa1e143c787831d0a0034230805d058a0a9c45482fb1a7e47440918279014a1944800817c8203011c13d878d0eaa1e0c2ad800d00ba04c418b82fb1a7e04dc87f81231e8e043c3af84b50202200c612410f808e09ec3c18e8500ba003448f87a7125d029630c80a480eb13d4485406784f61e343aa800d054e0c5c1648950808f011c03a806704ea305c0588ef107ba27f4254825881f31f740be4067801a305c8d1804700ce01d2058cc171415019e0338301029200343298c17021e0c5c72f84230e1611e434586890e9a1d3c2188115022e03d43078a0722ce39a41f0852f02b6142c0178083084e02c41598831105e3efa058c89b113e3efa033c30104ea05240068c17137a0acc4d8870b14ba03d41c040478162305c03a83db008e3bc409a81b705aa27f4872817d13a2095c17e800d0952305c4268849029224ac75883190e42044c21c843b022a045c3a78751010639a43c7876502b203d407c8066826b305c006896313a246ec053d0e502f9019e1e686d713d61bac18140478292305c0068047061e468c09a899d109e212c4e882b305fa27f4033817d1bfa39843a8843b0f1e3bbc21e89ea80cf16f47c2865b0b3e029c2b482f300ce170209acc17001a0c3c4ce884f1096258c4e882b3237627f41b3817c816302c460b8075028e282c0068c170292274417e8687026a0c5c8de807907c627f430b828f0c850f8e17e84170eae044c74189190e35051e60b80751416274417e8319026b1d343a787451cd23a14085c00d0c8604d2058c075182e00348d3899d08f6282a03acc17125201760068075016212947e7810b028e20dc41a805c828f042c0a38ef1001a12947e7895b139e12ec1648850828f00342528fcf13ae2c5425d410b93a609ec00687850f1e1e0c73484a51f9e1184329811b182e0c3c4c98837106a0b141538e8920c60bec458860f08d612d408540b180ea305c00680b1028e46f4058814709760bec0068c1713a2258c72e9154828f) (ReplayFast.packedGroup 6 0x62419d8be700a2061c0cdc1c91b5a1c7414b82591841061e0c485cd0a5e161474d8ddd0e461e4437386110b39059e6e98d030442043e0678bbc815b37546e9858500662d5408781671ab2062c10c8bbd0082447c6e785090a5e17340c38dc1207602b4016877b036e077c8c2819d1b5a375c14b86031b39061e88f8dcf0b2e0eb40f08dc91a5e0ddc14d416796aa374c2c28033044a34bc0c38dcf0a1217340e580ad02ce2ef4013830f062d061e01982251a5e013c0c4911f0a4207d47728bbd0342165c01380451b82308419d822717ce020c04d86f90dbe1d7436e90110e6a03b40e38dd71b3a0a646d6410f96aa37546e985850066340c28a8221042e2ef46ac82931a5e06f40878dcf0b9a02b40b3c3ad044e0af46e4410f9baa14cc0de8dd3042e35641108bbd005614542c2830f17ce066c8088723021e37041d68dc90b9e059a087c75b04fa374c1108bbd0a2a061c2c2833b061a1f0c3738dc9082e185430083af1bae043c750430f844e00ca149cdd31a06085c07e8d58815b2d540568dc084b336740d6c7350c06139207ec2250067360407e825900663724187831b0076149c1498dcf0bbe06840db81e503ee34bc0008dc1076e1a6411f8be706ba1e54397825b047a0c42000c5310bbe14341b785550f2e1e643ca875b035a00041a3429385260c6e0858258861f00cc6e4825901fa36046ea810b159617f4129c5d702f9042e0858d0a8067096407e8d8107560ec46e08bbd00660c3c01d85270d322b2c0d08dcf03ca34bc1298dd5047e2f9c041831306b9094e07e830f04b2149c01d81a103ca34bc0db83b1177a0eac6e0803304a60c5e5f3808320220c4e821809a84a703f418782590a4e00ec0d081f70762360434c8b270476094a187c25906070ec468542599b02374c147830f1b92374c1818dcf0a1236042ed82c901fa09641898d2f038a14c454d823f17ce08f41ae872b0f2a1dfc397855504b60dbc1888dc103ee165a189c23915350966181830f0bfe37246c08dd31b9e176c07e8dd50b0a2a6c12c8d2f038a059c05d8be684b337546e4823704b10c3e6e98d8101fa0344147430385920a4e56580fc84b32f9c2ba83cb11e5069e10e8d8081fb36045aa829301fa09646e482ed177a1a640d38dcf03ba0ddc1818be7046e10446974303804e020c7dd90050135069e5aa8d81052603f412c8dc905da2ef40138699060634bc02781c3061e375411f8be70106026c0d386f8861f070c02782ed177a009c2eb90570e461ca43ca86f70de21cbc04d8fa904b6020c1b88be71b8208ec2cb81f906210bb61db8af51b8206dc1b882ed101e373a12cc527031e0eac1d88dc1177a1a64016858d04b237542f4823f17ce0134041809b0df21bd43ae86fb06da373c29a80a3078e08f41e2425987622ef41d58dc1005a09646e783031a5e415c39186f7013602048c843038a4e079c0c642ed805a06dc0f38d2f009e0a9e03286eb0dda1e543ad834709be06b207ecd811ba603f4147c21f177903f66e9829316aa360454d83031b9203f411c823d1a5e0a3c6e7878b1bf20bb2147c5211592201c832911504a70c4446640fd96aa0c0c6e485dd1baa161407e8597036e0a9c6e7850906ee0a3c3cb879d0f2a1dbc82b8f4f04a50a9e0db880703ce34bc82b82a70f2a0f2c3978be704b608ec1884303831e2d541d68dc101fa37542c98239047a34bc14f8dcf0a4217b429a83f3078903f66e0851316aa03f46e781dd015b40ec1b680ad051d03f62c285d1005a144c19d8521159241940f3827d1a5e062482b85330e461cac1ec87910e0e1d6c3a5859d068e0d2c2d8869d0c260dcc20b84a71bae226452380fd1b390a4e5aa82c91a16360468181cf00560ec41db8dc91b8214641b8834710561d8c379889300ca2f9c027829284eb0c1413a43018d3a07d41f8917507aa06842cb836b04fa198431a80451b82375c40a8c2084b3175412c42eb818e3272174cbbd029a374a16acbbd1ba6087c6c040c981923272164cd811182374a129c2531a5d0b162ef8866857b059c5f342b396aa370481d802d0a1a224c8659060854f415c18d8348852708dc697428f8b9a416213dc22f1ba909e62938b3a84eb08b45f3426d86de0d1a12cc1dd0422356401383750a1a4184434879d1a5e1bc47dd8253846e2f9a0bbc36f018714346a14085810a020c0614165817a32720b1c0dd1939030e0618be6829b088468141478ce201620a0cf9b1b8104de88b8b54826b23348a388ca826340ec6e7412b920216bc47a411f842a2ef208ec22f1a5d045e1178fca822b02541dd83c100860d6c2748e4e821f374c40090f082173944415410181a6327207fcc6516ea086c61740b78386331203ac00d12b9011e1e482f8805f00bc60b899c805f00bc03a804705be05fc60b811505be11dc0bf896300d2065c39e810b02f9011e03a802f05be05fc17c80b7008e229c30382671422061408c803f04821ff2023cc17005e01d417c82df01e22014087402f808e01d460b802f1412194c08082c105b63a244b18183032e11ac07f8d02820304040bf811584ce0ce2080c65314aa3a240c1846b12c6065c67680ff9eca05dc0ce404780ea0be40788c17005e28244258653008e0b0416d831f064e3a240c180ff125205348c7817d12da09546c140ff88d6131c08d919f023d)) (q (ReplayFast.packedGroup 6 0x23c1128000811f2a6c87b808f1ab2374c00080ad04f504060ef830c815b17346e7911f04322ef2047c001015a023a05ec1ed04860cc2029c053025a0e7a047ca9b0002023c87b8dd31ab2098c10c8bbd223e01048c28a9d0336139c1868dcf1c3626240ef8136815b43dc0f08a9a811f2a6c132808f006100de05e8cd91682075c6bd4033805a009c5d940018002374c01980ad1b02040401b828e80a307e459340379a5e374c01b81b71a5e36046e785db00a22f9c10e80bb1a062d54103829f059e0502028c031001a219a01bc08b1b02374c01b85d11f5a375201bcd8100a22f9c46081f9006d040654d80ad8066097400040339ba602b46c0828f0066373c6e980ad1b02176c018800d1a5e00040db81010176219c5f341018066373c6e980ad1b02176c2848031001a34bc00081b716aa081c102804f0582010454d814710ce2f9c11f85f71baa221c15e8a4f0b0a07a40c387bb1bb902b66e98001015a2ef408081f30299040669780331b9e374c0008b55036e09dc0b18dc8815b00cc6e98001019e373c2848d2f036e02fc5f3810102ca17340568dd482cb14c40d585551ab21e5c114879520223752080cb5520760ddc1d68dc88067374c0808d81006617746e485d11baa00040b2856d0ac215cc54d859307e607bc2e440338202360400081650ae6374c15e828f0aee00c40068573147636046978dd3036e01441648be703f62d5454d823f018237546e4858507ce00ca0b2cdd30202360414781011b0234bc6e98001036e05942e585d10bba37546e48535075a370428982c903f607e45aa8e1d009e00b41b5831082cb3604697805102ca2f9a028c031001a06dc028898d04b50c5e3d9905686270dd472c836c861f1bec3754001820234bc1878dcf062636040e28dd30592087c2cb8bbd1b8203440008dc886272d54164859703590c3e080830e86230d1c7838758861f36046e98189843e08745de8ac91a0504066e98d2f02022ef464e80dd018e37245f3807f03123752186c0a71b590c062458ffc857b292c00688fe846340841188f3c8537148471b4299853236fc1bb8b4c85330dbc1b88b5084eb09d46e5426d84da37120dfc6ef0f4905c60df817085272f945ae822117b109d667d82171aa506fe13a81bf03962cba13accfb16a206f4695426d9aa2085c67c4181847a060212cc1e503c6059a0ffc3070fda188a0f7c5c700d6064c11e84e283372b240ce81a105a618e433c418b943624ea0b3d0c70661012602080490785051e35a82ab1111047e5768ae508322a4208bc53b0cea051a061c21d1b9502f605e8b2f03ba33ea05ec1d1039e2d4201bc0bd067100ce299888f20e500c60198031018617ac2c5803704f2149c5aa85ab023e373c08b81cb0239045e0198031018617ac01b85270b1616ac08f8dcf04f22d5408b8bbd010a009c1178d2f009e059c1d58dc906ee026c802806482cf00cc01880c3006e09e45aa85eb0a4e162c2d5811f1b9e08bc0d68d2e823f14d4180411784f22d541db911f15ea37046e781e106da34bc3ac853106ad00de0188033018617ac5778af11a0600dc0db8117023e2d541178d2f037e373c28d81ff0dd242b41c58671025a115a08fcd03037a047201bcd03006600dc5aa81671ab2033c08f40379a06030c01b8d2f031637240b38d59023e013c01583b71b8214641b8906a8317340c06183b1177a059c87740c3806600c46e980c31b9e02b40c48bbc815b14241148d590316161c0568d03008207bc0db9185033a165c6eb8dc1067608bc6978531033507be0f7822f1a5e096413b8dc884b30eb40d6c29f1b81030e6e980310066030c5de803300620626114843282cf00cc11480308187374c88f8d03015b08a48784037806208bc019403180663754056803104f22d5401b8dcf018634bc0e580db177a0214013831320e5036e2978b5507620edc6e48dc12076174c28688a506d9030e01b8dcf006602b4018827903c22bd42cb8bbd1b8240ec04280c2806f00cc056803104f22d542938dd5223e07d47728bbd0342165c0428027008a3704610833b006e35640c5858901b634bc299804f01fa1c8c83981c71b5a401c14b8dd71b3a145c0d640fd83160cec3ad86db0e6a03b46eb8e271b39036e01880ad0066149c0fa9054806f00c405680330a4e07d40c64031815a37540198d0301b6373c07e8d2f00622f9c1138d59042a2ef41d883b7006e37246e087610ba60dbc3ce88a08063340c06d8dcf01fa34bc0df80ad1baa00cc80887230dee1d6c01b8bbd010a00c404d40378a1e0ec41db8dc91b8200dc13640fd9baa036c6e78d030a1e02b401980fd1ab208545de83b1076e37246e0803706de0d1c3ac877d04e9036e68180ad1baa00cc0b38d2f01b6356410a8bbd07620edc6e48dc1031207be0678b548313146401b81bd009e0dc47958e9a81b700cc0568d0302ce34bc6ea822717ce01440c48bbd010a00c404d86f90dea1b7c37d9011014606f41e58b5501b637220c4c033015a089c5f38dd5076237242ba83cb11a1059e28d85f11baa08b45fc8be706d608946ac8215010e2ef41d883b71b9237041e580370a320d1c3ac86fb021e07bc5aa410f809a028a056cdd50066374c05681671ab2086408741679ba616140b381f3159633a459d82250b2e373c283852b1a5e370429782271bae) (ReplayFast.packedGroup 6 0x79c11c882a803b14d4000858b0a362f9c00e81a70066064c28280290c3e05046ff8e0503021722019c5350002162c6c08699105600a40c781e8803b360429a80010b16146c5aa82470af2061c0c98029096e0ec41d580ad037601aa00bc01704c6005c00e822d003a005c1128d590066005c5aa80650202373a032c0a3002e00745aa8af115de000428d8e4d20aa340c0e980bc80672d5400e801701462f9c06d8dd50066373c02680871b920ddc18281bf00c9021e051801716aa00745f380db1baa00cc6e7800107622ef4013808480670134000851b17f20dac1128d59010e00cc6e483cb00ca0c3c0874033810e0dac000851b009a0ec41c18bbd1b8200cc7dd86ed042a340c07e81a1008a308206dc017045e0072051c25d002d02165aa8be7009a00041d58dc1207607ca00bc01d16aa00046c08017010a036c0e781dd1a06373c57a853b0bce17bc5de8dd51b92028c5f382370d31028e57a85270b96013404183cb01461c0c3b8869903360fbc1b5857e81b7021400b801d01b62f9c12288430bfa08dc0c340db810a005c2e58d8116aa00c400680db1baa096c398872f0dde1bec0d68dcf152e0aca0d6c04d000217bc6e483cb00ca028c1b880830529036e02685cb0062003400085e90bce37246e7837700ca1bc4399825a810b00740e381b7002e360400e800117ce02146e780db1baa17f40b3c3ab0565036e0428166802f007400b817f0381005e0d68d8116aa005c6e781dd003a00045f381ef1baa0acc06d83ab01c507fe6ac882b04222bd45de41ef847220ac000852715ea07ba0d6c01d035a071e11b82410662078c41541ad9b022d5400b8dcf03ba00c40068be7035a375429785d50566096c398872f0f361df40e38dc906ee0f2c2709060838f0eac00041ad802e059c00e41879b0200041d8869882cf08e412c882a802f360400e8b5515e22bbc000853b0a36005c0db81d90af602f608b8dac802f007429d8017017a061c02a81670039061e6c08dd51b92175c000851b0a762f9c1e58085130a0e1c2be416783da090419840bd8002146c0ff808583ce07b42a98330802f000405e8016803b0074131801d0b9634bc5aa8031001a36040e18085062e3752042cd2f16aa00746c080851b9e070c2e58031001a0004433818717cd02160e18031001a00042f385ef1baa09dc6e4401d9a5e00740428dcf16aa072c02780bf1b920ddc7de8064817f00041d88bbd16aa072c0b38000810b06b400e8b551a5e013c000851b04f6089c6ac82331baa02fc5de8085004e085468181a10b2e01146e08c2101fa3274391832d20e6071c6d6427b800206b400e8d2f16aa2f9c1478dd502c6372414c81bd038e09ec6818dad1ca6447c80384f11d92165c0c442998796013c00090730e521bc4380806501460dc404282959b820edc5de428f800200743748e050a6a162c2e49143005109ee0de81c71a0636b41699174835b00746978b55006200340008d81038606b46ea905704ee1cac6e4877f051e373c13d85070a4a40ec830428f8002146c13dc00103ff0ec40f7c28f000106b6697801d035a2d546c0800103de061e11f882b030e1a620f7c00103de07fc6e4406580023ea40328bbd00562bd468141ad96aa36040e18031001a00045f3827b1b9e146c0d68dd504ee37241d8828f908e0634685427b9b022d540e18031001a00041ae82c504971ca46e486f107622d545de8d0b1f76165c81d41ad8002162c37485351c0a06b2123c36b03860e0c1238dc10dd61bb401687950eb63ce426f8346803b097400e405186ee013c000878b053e1ca46e086f1076e3ea45de401d803a06dc5aa8d2f006200346c080511b92081613b8dd503ff3604000823f10560bb434c40518002360400e81b71a5e2d54018800d00a2373c102818703fe375482b85d50f6507fe11f884680a3360400083b11a16014434c41ef8b160f5c29a81ad83de172200ec25d003905b61d581ac803b00c40068d2f036e2f9c6c08b5503fe37241628dcf04ee3754000816d003a092a13bc5d7062d091e1b58383112600b46e041ff83fe2d54000816d036e0074123824b8b1607bc29a85791c0a1722123cbe71a5e36040008dd50496415c7288729177a1bc440541ff9a5e2d540db80011b9e08140c38bbd02cf10441d5903a803b360400082dd040226041038561003a092c0b38698803b1634106801d03fe41f20e0c2410669016614c81c0802f2a8c00b853b1ca6146c2be84730322162c44b8f0100b104de2c5851b0052130c29f8191215a1ba409b82ff048d04de1fa8fe308e6069c2448136848f394c37488970ce219d47d8423197ba08545ec41ab83562c120f4c52720ce07a428241ff828239b429141f39a4a0db20c0c5c700d6064c0c041ef860e0cc40ff82db2159059e16e8331048e162c0b38981005205041d881a71ccd07a6317861e8383370c5a783751b7906ae59f8215165d069e19f83410529066e28d85730319062625b88f907a1061e833907715e905960e081c51b4d05362b982dd0405051e563847d14f90506313861e826f39b429b40ad9cda3f82047c2311b290006000808f047202b4000813703ce373c6e9808f044a17dc6c085db02f904de000808f0472374c000808f044a36046ea85d102fa374c1128d81031217da02ccedd00b102b66818dd3034e)))) (q (q (q (ReplayFast.packedGroup 6 0xde420c866482df129449e8941127e1a3458b8ff31fd626bc0c54167803a0bc480c89e9003a02c417881be8163050400e82f11de2059c0c081730162052c25284cf0f0639a40ad8159013203d48ad84b70b4e100c53181150b2e0ffa058c01d05e23bc40b3818102e6052c08d84a5099e1e0c734815b02b203d47f68355013200741788ef102ce12dc058817307ca0484059839b01c201cc8164141803a0bc44e440b189760bec00e82f11de2059c0c089e5099a1e0474689e91fce272200ec01d028202c200ec187003a050450c401d82de050446d801d028205d40bdcf7b13ad05d60a0892e803b050400e89e682df00340a088da803b007416882c682c7276c0ab895c82830bdc0bf814082bf075488b883e828b0ac41578f751e8a2b2c47e414185a2007413583370282456c3038079028a0abc11a82090bde05ba0a0cfd905a200741358c1702be04de19b82fb026d03f688786970aa21a02060c6970e72443a05cc6b30e761c1201ccb9b0442334a00ecc17003a282c01c8187003a0f6a01cc17d0072007460b89d1182e235460b86210f9628fc494403982fa00e460b801d0153066c0a04039803a305c1688175035a060c01c8ff1017227442538c170f5e28247fc89f68073007460b8038803b0074054805d11b502a600e81871fb202a4060890714de29b407e894e81833f6400e80c1120628b47bd894a818302a47ec801d01822384518893701fb04040bf88a71dfa08ac7a640c185a2236c34684a51ef625340bf865308c2098419b82fb0da2428c4a283eb1212251a054c01d030e28647ec801d13ae0c540c184a1015241a445d40a99ef624ba00ec0a9003a05f4060825701fa440430640fd801a0732060c685001a128c06088d8803b061c00e80a9830e02a407e81630386071c0be8685062a05ec0c141c78946238c51789390b3605fc08090251dfa25cc51082551355070e41b883510a9058e0be8187015203f450f8685062a05ec4ef40fd815203f40e3817d0386128c18a818308b2381c0b187d31d7a132c0ec88cf1dc223420eccf7b12463b8449241c3862a070c0e6c7e50fce21520e3c187062a060c22c816c83870da40c141c19c1645aa07ec18701fa27a40dfc9211ef6233207ec0a91072032641d88548153128c0c380a913b21a1406489d4815307040c381bf01fa070c0be84610d0e128c0b18e070f961f4c7468ebd22f63fac26589250b5a02a449141c3925a3dec46c40fd81fa11840b6c16d11b903f607e890483833f640dfc4a3030e05f44f489e50d0a03020d6c11b1635066e00688d4830f036c17b418188b228e20bdc4a10b361514046416f86460c843fa416d948a1e0c7428e0702f9059e7c382a505cd058e2518e0707d6427a08ec17d13ba04744ae4141982e278209bcc8f19421dac0ed8cb0823b0fac260410181ea04347d1908f030503f60be84ab1c0e1f4c75e808d0996216c0c1804b13dd036e168817f13f103062cd80c0819305ec060c54523ad00160028cb2817f363c3c48d62817b2ec46ba821f1b6102b60be89db0a922792047c1cd117d021e3568d8e810b23dc0068a4280cb10041df4017802e2792028c2370f2500ce58c8c6d03ae30aa018c00d119d00ae00688c28053233c0b788d2803b003446e4017801a2362000c01d05d6007400b8b55006200345f380331b9200046e78377005237541e585d3010900a61178d2f03960142000c0331b922f9c0008dd50796005c018800d0c0a2772000c01d0056000429a86e90b1600a41b2808f0b9100ae01582eb003900ae00e801716aa00c40068be700ca34bc0f58dcf010e37540158dc90ba60ddc1e5808594760e1c520402b803a019469781eb1b9e07846818b55005606dc0424087803a0474032c1b700ca373c5aa80bf00a23722032cb5517ce01340db801d03ea340c01580651baa404455c872880cb2f9c00e8271006637245aa801d03ea340c0158001009a06dc10a8bbd076e37041b882a68067058c00ec01d1b02005c5aa8031001a00cc0328d2f048a37540438dcf03ba17544be40878066007403288431a5d019600b8031001a00745aa8d81038625ec4be8033019237241f580b512ed00ce00e8d81002e2d54018800d000200cc0328dcf03ba25f42ea8dd5047207fa032c033003a36045aa8af115de000429d8e5300ca021c6e48033003a360400b8031001a00044be897b0bae0fac6ea813712ed021e00e80010a3600cc29d83fd0af901960ec80bc80672d545f3801d1b02005c018800d000234bc0e1897d0066373c1ae85df049500ce5aa8d811a5e070c00b8031001a007440e881f0002146c032858b0a6a1ba4019823d1c0a0f1200ec01d015a08dc06080871b9236046e785df002e00c40068b5506ee28ec1c88001076e1a62060c01d015a079c11b882a815b021c6e4801d036e36045aa8031001a08146974087800200746c0808701471634048820c810f030434c401d9b02005c5aa8031001a000400e8dcf010e37242ef83771476038c1db8390810f00746e78d8117ce06dc000808702ce3752043c0870472061a043c01d1b9e36045aa8be7036e00c400680011a5e0b140b68dc8803b06dc6c0801d1baa01940f3808704a63722043c303000101966c08be71baa00045aa8031001a34bc80882770e52372437883b110162ef200ec01d1a5e) (ReplayFast.packedGroup 6 0x2752005c00b00460172044c00b228612940c184590016008c04687830ab6022404bc15b212e31a44d1408982460b7c5a187f9226e183c739841f11e205fc044405d8c460c1c005402381b6002e0c1800b0046017404b80ab0ee6264a055d089134d025e01189d902fa060c005802300ba275400e808d0f02388c0a482d1012e01ec0bf8e0f0226400c1974097830602343c082d10ca6007474687691396068c19782fb139a26bc362405d80ae008e005818300ba016c014893102fa008c04b802902fe0984484891301f619ec7e14097804600a4252892322a2186c489405d801601747bd817d142e05fc00e8101114e3bf41bd405d805224c4005818308b200a425280230ca60b840bf868d05a20074130832f05f643840be83e50ca61b441f5892308ea01ec4848baf17fa039c40690ea804700a4496400b8016008c02e8073849a060a02ec2df0046002c0c18029122a03ec0bf83bd0f46323c1418c828047002c0c1802300b73dec0ad89a48047060c014815b1225002e0c1802305a600740bf805b0fde18d426d8b0b210601cc32a800a80b70b4c00e89d900ae052404687811d1a388c4eb805b0595008e169801d00461fbc26d90830cb205fc48b40238046060c22c816d1431008e0c1808d0f023a34169817f00ba008c3c18e8502fa3dec01480aa80470b4c23b82b705c242cc7bd818308b200a425284cd07ca02cc40888132062008c19487eb0742134c072902d0452025a059c4a508b213347bd802907da1072055ce07125d01760be8f7b003a00a44928bcf00b70bec19740578052247a01ec17b146900a60068fd913923f640068839005205f402b803d1fb2046c26384a5001a05cc74c82e7027e0b04035805b0ebe017405590f9213902ae03d86510f6a20e41e9405d87d621f4025405b807a016c02b8f8701ea046c0b9813f1fb2003402e83eb1f86265202ec00d13b9015e02d803d08c23f6408d84a5099200340b98e9900ba031403c80570ebe11ac43684b51ac2403c16080ab099a1e1433689da81570f9409083ed073621e443b856280af00f402d8fd908c21294006841700ae02ac26640579fb200341f2812107da02cc1cd83df126621e443b844300ad031608d81731d3219847ec800d05c603143af883b10721f22062c00d1fb2129406284cb13b5031600680ab8f06156c7a3899480bb1984006811d000201e4064405b818a11d400e803d1fb2046c252800d02e63a647c382e7027e016c07a810d0212040c156806b0ebe3e9402e80e1110a008c16680aa81c3046c0b9807b1d3211d407085470a9620747228f1681c33e1c07a80e0818b031403c801d09920002062c00d1fb200f433080c502e63d32070c35505de3edc166860f01d503262c08dcf018b25d452d8a3a80e706540c78134807b0d5401e4057823605cc74c853d00ae05a40a78f0d027a00fc40c816b01c100f67ec800d10723f6400689e502de00342528fd901920bbc0a78273018a044408d81731d323c3424b807308ee131c4f4817d007a276c0b381750ce615ac0b04175898e3ecc4ee914507320ff41ca8351072211241b1814f069e2cda01ecfd9001a27a40b984a509961e0474684bb05de0bec2468497093a2f3c01e89dc827f02cc5094111801a20ea039c47702e6046c807813f00e604448a4814f05dd0446010833d174e04420b7cfd9023a0e72053c31d014d004e003801309f5059e32c8fb482c720ac4008d0a82b703ec2c741599c3636b2053c0a71b01014e16d8052822f07b408b408f843e023a01ac2890069011e00e804682af007401741519de220220a5c01d1e59051600e87088283007415f4135803a0ae2093c01d05f1049600e82f2823b007417a40c58d260b0a058c01d0c7d02be00e8e2e815b007457840a1803a031204cc01d086d023e446830a80ef1a9465f4029824e22aa005c00b0575007600e82f1182e00a4054403d87360fcc057812502a2053c01e8022805300a400e90e500ee0034465808f00ee003400e8ef111b223743ba88d2811f00741788077001a04d40148df51de20b647bb8099028a0c64128808e805301dc00688cb014200747788029016205f403b80ad163d02c60148077001a0bf41aa88b6815b01dc00687531d7a023425f88fb06c223aa050c17d003a0bc480c8077001a04d47788099163d00a603b800d003a0bc409a87670ea6026475e841700ee00340be84bf005102663a98ebd11bd01de00e807705e2233203bc01d05e227240a580a1094a007417884b90b4e3bc403b840d08b202343c087831cd2156c0ad809911ca298c1cc83430906106c346860f1d8227a2050c14102fa00747788077011a1e0471180b102de052c25287831cd2056407a815b0132059c25b82f1110227944ee80ad06d6028417d904f022610ec1e6816305823dfa050c3fd00f611d400e88811de201dc04687870f5a1e143c78459023a044c22984551fa20e541c786d301420d3c7198e34823b0dac00e82f113ca0f340ab8163058204742a5866b0b5a0e12056c9e5011a1e1c3d687850eca1e043b48e2308b2129409080ad13b606041af817505f60de432883430da616b42f041818a9211642528180816302c400e82f1124105d61f584590a920d7c0ba416f803a3bc403b808d0f023a340b380b105e205bc7bd89e88303413c216843b02eb)) (q (ReplayFast.packedGroup 6 0x12dc2cb81a1015e00bc8b7404b97562d9c1448bc8807f01e40714039993230bc10e8c64801f003c0834037801e255a019c00f1ccd00a6007856e8043003c8c0401b801e1a5200ac00f1d49004e4e18711042e00e2008cb4f0ba62d42005c00b05b605fc1338011008e0ce2008c05700160b6c133817f0672002c453827d01e2099c16d864f002211ac38a8475088205fc0a280131f0201e403580331b1203d4121829d1d5e18147ec8235048203bc3fe80e707460ec41d6849f0d52005436488bd05420a0c66440158306005405b80ea802b040c476890502562d62008c00f00160b6c0bf801100f2099c453806b20120f3c08c824109a61ff2009c00b05b601e413388a700d605fc6c4847711ae061433f8f5f02321b24319803f046a03ca005c015117e012c0be801500ae006c009800b228602848c3846100520b043d080a70f021e0c3c28e8d1cd21e3c334866b0c1e175421380f51f463d2c7f589108037305c00980150111004e00a80511f02258c009800b006d004e0bf8c9d001e01440bf8ef10026006c0a8806700a61ab401040539de21474213401b80360434058405184c205fc0938338809703c402b4037917e00561308014806710fc2268142802b005402583c9032e016c01985a10d621aac03482d1036e43f40bf82df006e338c55a8d09156e07140ee8093198a2cd403680b8806700cc060817f00b601a416882df002a00cc0288037036e165c36c809909f2067c05a84e700aa01cc4db8255168a346c0e58d8a80a306dc25b82910b2e0c048a04033801e01a400a831f05a201bc16f81b702fe02bc04e803300f604cc09c812d01a202ec78684150096057425b87f5022a335424784270c5a02ac127860509221502025c127002900ce0bf806905a2005402d81b7015e0b7c019803780de06dc772858100f6012c0389171012d005603482df00b606dc0bf80370b0201ec00a811307fa03a200ac01500d20b440db80371dca0ee402d82df2332393a01bc01500d20b440db86e1001e005403482d100de0b7c02d81b700a2022c01b8aeb00ee01ec786841500a6030c02e8197223632fa061ccfb018635ea03bc17f0065014600a806905be0b4402d817f176e01440db807b1ed2017201bce51002b01a416f82d100b606dc00a8aa7215e33340898077006e01b600782d100de01b4072805280ef06dc03482d1002a016c16f90af199a01dc089ce530b020d8c1db83b1173d01de0db806905a2005403b911b19a101a60bf813680b7016c03440e5882a134a034c0e504d606dc03486e1002901a603481b704d605fc19a882b022608ec7ad41139056342c0458e51041a08f432240e581e2049a034c26b02fe06dc16f80e500d211dc2ae815e82231974084c229077101d603a88be816f060c00580b6820b007446141038016055a080cac715a2084453f40fd978a03ee68482151abd03ce8578323105903ae30d8d5d1bbe37c452b408f81d603cc140808f181903ce3df8b9281d71ea4109821905022e7205fcb09043e2d12043c79f017e0a0404340bf9ad22ea41088d44810f1ea4607406f80de006c41c406f801a1f9200fc19306fd006e03780eb063e0c9c05f83c90326063c05c8bbf096e03cc00d8ce31a820a1c10b80871b25006e0c9818f1ab6305c0c7801f00361e2410782e50d560ea455a8ab710d61fa424f802902a503ce0c9818f032a33ac6a3820f1ad503ae03780bf0792064c0c78195051a1ab4075825106420c240798ceb1a8e085c6d040f38326063c1a9883481d702fc03783c9031e065414686ad03261b2c6098cc904fe1e243bc40bf904e02fc03780f3063e03ac0c7819103aa205a05fc18f00de03cc18f80eb0322080c27e84ef01f615cc05f40f381d6063c0c880f301fa053407dc8610a0213bc32380fb10b503f60c9818f0322205c12480b90176025a07dc193031e18646c98d65041e343a079c0eb09fa13bc05fc5ab0326063c430817d0b3602fa075c06f09fa063c2778195064e218413185ab02fa166c6d08db104fe3432037c06f104e064c0c781951a063674415827f064a36b2037c83503260654142402f8916437a00ad0fd033a01043054011802a01b4008813a8027098400983c9005e12d423587b102c500be00588c28027305c4638c17001a00bc4d64011801e0044009406b840e25e4100402181fa0cac062400f80d60fcc281800f004201bc0d340e5803a239a070cd871b2237ac2ef8de481bf2a0455b40db84323502064c59b1355031661d8cb304422dfa05bc0b71f8502d625981a880df02d403740b782fa0fb446740b38bb235ea055c10501e501a623b806880a3014406f40a185be259a017d143005d022616d8962806700cc0448b1303ba30d204bc0a1012e40fc05b40a1812e2cd40dc8b3c812f2d1481f8ce2811300cc0e881cf164501ce1458521108101764a98959138215344da405782fe049c64e403d94ca05540e04023832a063c050400b8016008c02e85588047008c02b80730046002c0c1805701e200f404687811d1a388c00e814905a205fc19982fb05962762011c00b01e2017401180970305016e00e805a80bb0074005805b85a2159a011c00b176a008c02e805b030501760058183004600a402e80f1125d017622c8029201a244a011c00b003a1cf2005c1830112008c00589930ee6) (ReplayFast.packedGroup 6 0x17f208fce170115028e05180e2821f028c07185ef01eb100404540f1896e1dda067c3ab0bde0fec0988030818f031c04c405b80b617742e7813880b7016c08e40b382ca0542050c1db0392047a048c12101e20714087405181ea04540de8106808b3894022400b80160142047c00b10fd0226005887a80d3002c4f0403580d20edc1328035093a124424b848d2162055a034c26500e60eb413285fb0b6e393c0444035819e00d40348f9b011e02b435e4069806a01a40594035819e00d413280be806b033c1d580a100d209a401a8a9703f6055c07180910b2900d6134803502ad033e034826500e502ce067809701661af2050c59702e101a603483b70e4e022613280a080d3022404783b700d2034c0614089876e0e9c1da849f015a3e6c132808880f701ec018405980b20e44018417ba322055a0bac15700e641f405a413b8912126409d40178016005a052c00b014900c6018800b13b505ce00589e682e309940b74147828e02f41b880b080eb002c03a415b81a60262054c00b0151053e0ad86730abe006c0a7416f817e03aa036c4e91a01011e036804680bb01b402e40f980da03e2042c06d010901a60368068805b01b401640ff80da03fa0b6c06d052505ae03681aa82d301b413a416780da09b2098c06d026104460368110802301b4008401f80da007a0acc06d02b10596036816482c701b40c4416180da33f20afc06d176d0576036887082b701b4841415780da211a0aac06d1719054e0368cbe82a301b4695414f80da1ada0a6c06d176505260368be0828f01b46e0414580da353a0a1c06d1aed04fe0368d26827b01b435d413b80da1ae209cc06d1afd04de0368b52826b01b45dd413380da34b2096c06d19fd04ae0368b84824f01b467b412580da3332091c06d1af504860368da6823f01b468a411d80da35e208dc06d1a5104660368cf8822b01b45ed411380da3112087c06d1a3904360368c0a821701b45d0410980da2f8a083c06d17b104160368d50820701b4688410180da352207ac06d161903ce0368bd481e301b46b640ef80da2ef2076c06d17cd03ae03682c8810f01b404340e980da05c2000c06d21ee21cc41585a701a6432400040e780da051a067c06d15e100060368001019e21ca072c06d10e5029605288ca81b701b46ea40c380da2a5205fc06d021502f60368b5480c301b4697404fa0e61ca4378804f00c102ee1e5810e80ef0dc46738fba807700ec03b81e509ce068205cc06d1ba502de0368dd8816b01b4685405980da0162059c06d15dd02c60368dc8815f01b441540ab80da06c2053c06d192d02860368a9a813301b464e403980da00e204bc06d05d102560368542811701b4000407385aa01b6005812480cf0374002401d803a363c06d8ba4809302547cd80490786022c6f3405d9c9e0422025c1f71579011e02385dd0165011e6e185db1af101162c18736807f00ec8504035847e00fa00ec2510d2e00d40368bbd003a011c0338f9b1792025c0258bc1034a13ac2908f55178a2eac1418bb100ba078c0398b08806b094410f82111ba6358c02380671bde026402287f30069026610f8dd3003a3e6c6ed825100ce37bc02382111ac606940ce84eb0a423d546f48da1050636c402e81e316ae218c698404b808e01140254097808e00740ce8b6900971fcc025409380ce09bc305408995fe2b4c10e8ab6810b063c0c98ccc80ef079488b4051810a0fa403b40418082014201acda10512308a016c5930b163332014c099019e026402080350052007445140298132447c020802d006a103c0148737092a121c0da88a31fae022435d8ae915b62b9453b8ae701262bb43318096813300a42078737005a124c24383c2805b00b401a8279036900b603781e103ea06dc1be8279081e00a439b8ae514ee2b9c55f804f0059025e1ba83130b362962049c1df019e29da01ac09303e202bc57a8ae9012607c40578e2f052e1c748c2840f00521cdc5768ad7152200d4572409383e2103c01487370926121c04990fd0785024e20780290e6e09f400e82a9052e0aac5768ae5023e2b5c548851701da42f2014c029011f2bbc00e8f9a8113112c21f81b28053112421f8093005238bc83285211bed00a6049808907f6063c24984130892121c21f83c3214243f401d839322ea00a42d0808e81270074577408fa0fa0402001cad1000629fa044c449087e0e3c565838c805b0dd41b6802d1a49021e1188b5c80df149c02281a0805700ac00589948047008c037407791de003451e40719c9e02542748ac480d32a94574821d1599019e09386af0d5a01a403382c1003a3e6c13780471fae389c3e8808680d301a42cc8067003a09bc0238fd70a56389c0474069998e00243fb8067003a09bc7eb804700e2087c03440718582304c023406997560a045b34067811200741378cc700761b64033806903c607e403b8f9b1b1601c46c24089803a09bc663803b0db2019c03481e303f22d1403bc077017e2d5a03bc01d1f3601dc5e38d311bd2218c6ed4077843e2f145e0821f00e70a7c5c74071853e346a036cb9b04262f1a035cb7f1966087c6394069803a09bc05e80678d5a049a02ec1f709f1016e2e88de4804300847b040578a9a1792023c04700ae00340824057803a265202ac5271c81014e12f81a080670b5c019867880a3))) (q (q (ReplayFast.packedGroup 5 0x75c0e981bd01f6040403981171c9900a607780bd004a001c04382150022051428c805f001601dc0ae802781ba317a012c0070016089c072402180023902009c0bd0022001c00580b9004200a426c80b90026009c15a875d0eda0dc47a780248053001c027800a804f089c0b64021829a0884093400f800e025c00880210015001e008800b001e001c010c5f30be20162003c0ef0016004405e8007001e00840138029008611cc02e40438086022a014d17503ea411c0368e3d0c6a058c06580dd01e5009e008800b00b2032c0a4810910c60452010c0bd000e0044005802100b20374029811308de029a010c0f5001e02f400380210162002c0fa806f0022009c06d4021801645d4056800f0a4e07d40d08029031e00447208e35053614d406781bb029e11cc0108fd31c29009e041804d004e16b405d83cb0c0a1bfc37e86df0eba1bdc04d800d011e022436e80570a6606ba02bc13f021a0dc407b8344808b0f941fe80570061003e007808b0022011402c805b080e00c202dc04500a700440984045812a02e4003800b045201142fa80ef00c2036c058807f018e03b2022c01100ca022a021c1f50b020f54203846d1c8d001e0058225000e019c00581e100220164290905480370dc486b80ba800f002c0f085270342001c008801b0016078413280dd00ea05f41fe80310a9a1f1c053401b95460162008c00b04ca0044005817d0036010c06a80d301160114029851f074e0a8a029c0b902c208a40b385d902d1009611480248037002c00d817d002202e40058111004a173c26c804f81ba0312012c135044204b200dc25f0b2d0046008802500361494005835900a60002008c0250036003c1db8525001639042d583ab069a0d64008825f009d0046005816b026e06840fa801102f9013e018859700da05741bb80fc804b006c292800f069a0eac474800b044a097c2cb805a8037003c1db85250016006c39b835b004a0eac1d983a5009e23a4112825f00b701d4074858108ce022a027c03100160574000816b06ee319c72080fd00da03e43e381b700b6013c039c103042a055202ec4d70115016e027815280370eac00783b3003500b612f800a80371354045400f84ca002e039800b076e0482005c0b900e6028c071810f02fa016c0238535013e0274090851f21a20ed4710800b19460494016805c801702e4023805b0a6a166c042800f0c7607f400d800b023a084c7d681048243028c08781470061043e071810e8037006c79f410f87f2022a071c0a300e600d40a3816f0062016485a8ac88147100c07a4073814601ca067c4b10115028e0ab80a301ea043c06780e3047e) (ReplayFast.packedGroup 4 0x49c10d8142800b009405a80050a4e00640034005804a001400e80c1096e002409e8499060201242888ef10e6d002609d8025018212dc1e18511004d001600d8001800e0004012801101d6002404f809d01a2010403e8005096e16540a5807080230024012809f00020274009801101e1004e0048001004a12dc09280931f3604f4009802e802342ac01c4001801202748c885a9000e00640004009804a01ac01680250022030c0048eec803301e455e4011815a00fc00340098b1a00b42938025003e12dc8589191031a1a4c35380090032428401b80331596012c008402d804a03fa014c279000d009e39b86411f35009600380d701310086565800680370334003401381a2001a008c159002d003e46d800d02e5002e04880a10166048a003c00702b6002a003c011017a001c02f800f002603bc012801b024e041c014802700b2057428d802101f20dc4041804d01761bfc3778062804f001c01480ef004e002a014c00f0036002c009802902fa1664128820b04461cb43d5825f008a01d2014c0130b1a02f4003801b0022049c007805902323b241b880cf023e00c200dc01b005a01d200dc029004a03bc00780bd0022001c02f800b037a0664112822900a204fc099808301ea006c08d402981de08540098007017a002c07380df0052)) (q (ReplayFast.packedGroup 3 0x3606c8098801703840be4003800605da000c17d000202ac0074003982e001c03d80a90002003c0068003002e3eac0524003803e0044006808d0f06156c23b845b0002003c8a584a9005602b416c80230132005403a8007025204bc066800b0006139c55e8740802b01e4003401180020074007400b80222b2c01d800a8023050407580150b1a02ba006c01f001a0044235891a803b094412f826500ea05f4003801d00f50046000800f02f2029401e846108be005c00884210852119200fc00d00d1007625180c8803700040ba4019800223a2009c00100a900461a68030800b011c05c40018002006c0024009829a) (ReplayFast.packedGroup 2 0x2100c200800d011500060128005006a003c1df8001000e05ec040801500ea44340af80b70012000c08581d102550016000817d003602740058fad000a004c05740018002146c0088265003200a40ad80e48023000401080be80030004007c007019a0262000c3bf006a0002005c5fd0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26264 : (runProg 6 (evenMask 217) (s26264,get4 s26264 0) p26264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4204,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1036,(R (R Z5695 u27 27) u91 91),Z1036,Z1036⟩,⟨(R u102 (R u72 Z2090 72) 102),Z7190,(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,Z2893⟩,⟨⟨Z194,Z4570,Z194,Z194⟩,⟨Z1310,(R (R Z6100 u64 64) u128 128),Z1310,Z1310⟩,⟨(R u45 Z2311 45),(R Z7351 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z484,(R Z5187 u78 78),Z484,Z484⟩,⟨Z1582,(R (R Z6710 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2519 113),(R Z7459 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3388⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z5388,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1873,Z6933,Z1873,Z1873⟩,⟨Z2679,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2679,Z2679⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1114 22),(R Z5724 u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2201,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2201,Z2201⟩,Z2970⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨Z1343,Z6310,Z1343,Z1343⟩,⟨(R u45 Z2330 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5248 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1653,(R Z6773 u16 16),Z1653,Z1653⟩,⟨(R u113 Z2552 113),Z7526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨(R Z932 u86 86),(R (R Z5595 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1931 109),(R Z6973 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2768 102),(R (R Z7729 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4489 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1191 87),Z5770,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2227 107),(R Z7309 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2991⟩,⟨⟨(R u72 Z383 72),(R Z5078 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1413,Z6386,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7405,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z615 76),Z5276,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6820 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩,⟨⟨Z994,Z5647,Z994,Z994⟩,⟨(R u102 Z1993 102),(R (R Z7021 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u87 Z2823 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4506 u27 27) u91 91),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5857,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2248 43),(R Z7332 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨(R u72 Z401 72),(R (R Z5146 u78 78) u93 93),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u76 Z1459 76),Z6562,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u49 Z2491 49),Z7432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3323⟩,⟨⟨(R Z746 u16 16),(R (R Z5357 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),Z6904,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,Z7628,Z2663,Z2663⟩,Z3639⟩,⟨⟨Z1016,(R (R Z5667 u27 27) u91 91),Z1016,Z1016⟩,⟨Z2047,(R Z7138 u30 30),Z2047,Z2047⟩,⟨(R Z2861 u64 64),(R (R Z7836 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4212 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R (R Z5699 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u72 Z2094 72),(R (R Z7201 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z225 65),Z4576,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,Z6154,Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z7356 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u76 Z499 76),Z5195,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1608,(R (R Z6730 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5412,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z6942,Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7680,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4423 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1178 87),(R Z5744 u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2205,(R Z7294 u16 16),Z2205,Z2205⟩,Z2975⟩,⟨⟨(R u72 Z330 72),Z4700,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1347,Z6322,Z1347,Z1347⟩,⟨(R u45 Z2336 45),(R Z7386 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3191⟩,⟨⟨(R u76 Z596 76),(R (R Z5253 u27 27) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1663,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2556 113),(R Z7533 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3505⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5610,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u102 Z1979 102),Z6988,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2777 102),(R Z7737 u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4493 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1195 87),Z5775,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2232 107),(R Z7316 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2995⟩,⟨⟨(R u72 Z388 72),(R Z5126 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1431,(R (R Z6448 u64 64) u128 128),Z1431,Z1431⟩,⟨Z2435,Z7412,Z2435,Z2435⟩,Z3250⟩,⟨⟨(R u45 Z622 45),Z5307,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R (R Z6847 u64 64) u128 128),Z1755,Z1755⟩,⟨Z2645,(R Z7588 u30 30),Z2645,Z2645⟩,Z3595⟩,⟨⟨Z998,(R (R (R Z5653 u27 27) u91 91) u93 93),Z998,Z998⟩,⟨Z2000,(R (R Z7036 u64 64) u128 128),Z2000,Z2000⟩,⟨Z2834,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2834,Z2834⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4530 u93 93),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u72 Z1246 72),Z5868,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2271 107),(R Z7336 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u72 Z405 72),(R Z5153 u78 78),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R Z1487 u30 30),(R Z6586 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2507 113),Z7440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨Z772,(R (R Z5361 u27 27) u91 91),Z772,Z772⟩,⟨Z1833,(R Z6917 u16 16),Z1833,Z1833⟩,⟨Z2667,Z7639,Z2667,Z2667⟩,Z3680⟩,⟨⟨Z1021,(R (R Z5671 u27 27) u91 91),Z1021,Z1021⟩,⟨Z2055,(R Z7174 u16 16),Z2055,Z2055⟩,⟨Z2869,(R (R Z7845 u64 64) u128 128),Z2869,Z2869⟩,(R (R Z4146 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4238,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1098 22),(R (R Z5703 u27 27) u91 91),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7234,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2947⟩,⟨⟨(R u65 Z232 65),Z4612,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z6198 u30 30),Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z510 u78 78),Z5207,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1630,(R Z6755 u30 30),Z1630,Z1630⟩,⟨(R u49 Z2527 49),(R Z7492 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5417,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z6959,Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1183 87),(R Z5750 u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2214 43),(R Z7299 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4716,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1351,Z6338,Z1351,Z1351⟩,⟨(R u109 Z2358 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3204⟩,⟨⟨(R u76 Z603 76),(R (R Z5257 u27 27) u91 91),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1673 u128 128),Z6786,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3547⟩,⟨⟨(R u87 Z968 87),Z5619,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1985 102),(R (R Z7000 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2809 u23 23),(R (R Z7765 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4497 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5796,Z1201,Z1201⟩,⟨(R u107 Z2238 107),(R Z7321 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u76 Z1451 76),(R (R Z6490 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7421,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5340 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u102 Z1770 102),(R Z6851 u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2649,(R Z7599 u30 30),Z2649,Z2649⟩,Z3616⟩,⟨⟨Z1002,(R (R (R Z5658 u27 27) u91 91) u93 93),Z1002,Z1002⟩,⟨Z2020,(R Z7056 u16 16),Z2020,Z2020⟩,⟨Z2844,(R Z7791 u30 30),Z2844,Z2844⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4542 u93 93),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1278 u27 27),Z5962,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7341 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3087⟩,⟨⟨(R u65 Z440 65),(R Z5172 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1558,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1558,Z1558⟩,⟨(R u113 Z2511 113),Z7448,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨Z776,(R Z5371 u93 93),Z776,Z776⟩,⟨Z1850,(R Z6921 u16 16),Z1850,Z1850⟩,⟨Z2671,Z7647,Z2671,Z2671⟩,Z3696⟩,⟨⟨Z1026,(R (R Z5678 u27 27) u91 91),Z1026,Z1026⟩,⟨(R u102 Z2076 102),(R Z7178 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2879,(R (R Z7852 u64 64) u128 128),Z2879,Z2879⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4268 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1105 22),(R (R Z5707 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2175,(R Z7248 u30 30),Z2175,Z2175⟩,Z2959⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨Z1337,Z6294,Z1337,Z1337⟩,⟨(R u109 Z2325 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5243,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6767 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),Z7507,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨(R u22 Z896 22),(R (R Z5591 u27 27) u91 91),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1890,Z6967,Z1890,Z1890⟩,⟨Z2734,(R (R Z7696 u64 64) u128 128),Z2734,Z2734⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4474 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1187 87),Z5755,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2223 43),(R Z7304 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2987⟩,⟨⟨(R u87 Z346 87),(R Z5067 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1355,Z6356,Z1355,Z1355⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z611 76),(R Z5267 u93 93),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1677 u128 128),(R Z6797 u30 30),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2604 113),(R Z7569 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨Z990,Z5640,Z990,Z990⟩,⟨(R u102 Z1989 102),(R Z7005 u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2818,(R Z7771 u30 30),Z2818,Z2818⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4501 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1219,Z5814,Z1219,Z1219⟩,⟨(R u43 Z2243 43),(R Z7327 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u72 Z397 72),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u76 Z1455 76),Z6518,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2484 u128 128),(R Z7425 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3318⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5349,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u102 Z1775 102),(R (R Z6882 u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2653,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2653,Z2653⟩,Z3632⟩,⟨⟨Z1006,(R (R (R Z5662 u27 27) u91 91) u93 93),Z1006,Z1006⟩,⟨Z2041,(R Z7073 u30 30),Z2041,Z2041⟩,⟨Z2852,(R (R Z7814 u64 64) u128 128),Z2852,Z2852⟩,Z3881⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4556,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1305 u93 93),Z6010,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2300 45),(R Z7345 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z477,(R Z5178 u78 78),Z477,Z477⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z6686 u64 64) u128 128),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7455 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨(R u72 Z811 72),Z5376,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1858,(R Z6927 u16 16),Z1858,Z1858⟩,⟨Z2675,(R Z7654 u30 30),Z2675,Z2675⟩,Z3715⟩,⟨⟨Z1030,(R (R Z5689 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u102 Z2086 102),(R Z7184 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2889,(R Z4180 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4206 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1037,(R (R Z5696 u27 27) u91 91),Z1037,Z1037⟩,⟨(R u102 (R u72 Z2091 72) 102),(R Z7193 u30 30),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z195 1),Z4572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z6110,Z1311,Z1311⟩,⟨(R u45 Z2312 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3105⟩,⟨⟨(R u76 Z488 76),(R Z5188 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1588,(R Z6715 u16 16),Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3390⟩,⟨⟨(R u76 Z822 76),Z5389,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1875,Z6934,Z1875,Z1875⟩,⟨Z2680,(R (R Z7666 u64 64) u128 128),Z2680,Z2680⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4296,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z5737 u93 93),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2202,(R (R Z7289 u64 64) u128 128),Z2202,Z2202⟩,Z2971⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4680,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1344,Z6312,Z1344,Z1344⟩,⟨(R u45 Z2332 45),(R Z7379 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u76 Z592 76),(R (R Z5249 u27 27) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1654,(R Z6774 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z933,(R (R Z5596 u27 27) u91 91),Z933,Z933⟩,⟨(R u102 Z1973 102),Z6978,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2771,(R (R Z7732 u64 64) u128 128),Z2771,Z2771⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4490 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1192 87),Z5772,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2228 107),(R Z7310 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2992⟩,⟨⟨(R u72 Z385 72),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1424,(R (R Z6398 u64 64) u128 128),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7406,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z616 76),Z5278,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1731,Z6824,Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R Z7579 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3586⟩,⟨⟨Z995,Z5648,Z995,Z995⟩,⟨(R u102 Z1994 102),(R (R Z7026 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u87 Z2828 87),(R Z7782 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4508 u27 27) u91 91),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u87 Z1236 87),Z5858,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2250 43),(R Z7333 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3067⟩,⟨⟨(R u72 Z402 72),(R (R Z5147 u78 78) u93 93),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1461 u91 91),(R (R Z6566 u64 64) u128 128),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u49 Z2496 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3325⟩,⟨⟨(R Z747 u16 16),(R (R Z5358 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),Z6905,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,(R (R Z7629 u64 64) u128 128),Z2664,Z2664⟩,Z3641⟩,⟨⟨Z1017,(R (R Z5668 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2048,(R Z7140 u30 30),Z2048,Z2048⟩,⟨(R Z2865 u64 64),(R (R Z7839 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z5700 u27 27) u91 91),Z1042,Z1042⟩,⟨(R u72 Z2095 72),(R Z7206 u30 30),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z226 65),Z4600,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R Z6166 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z7357 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z500 76),(R (R Z5196 u27 27) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1618 87),(R Z6732 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),Z7484,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5413,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1883,(R (R Z6945 u64 64) u128 128),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4424 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1179 87),(R Z5746 u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2206,(R Z7295 u16 16),Z2206,Z2206⟩,Z2976⟩,⟨⟨(R u72 Z331 72),Z4704,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1348,Z6326,Z1348,Z1348⟩,⟨(R u45 Z2339 45),(R Z7388 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3193⟩,⟨⟨(R u76 Z597 76),(R (R Z5254 u27 27) u91 91),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1665,Z6779,Z1665,Z1665⟩,⟨(R u113 Z2557 113),(R Z7534 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨(R Z959 u23 23),Z5611,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1981 102),(R (R Z6991 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2782 u86 86),(R Z7739 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3827⟩⟩,⟨⟨⟨Z87,(R (R Z4494 u27 27) u91 91),Z87,Z87⟩,⟨(R u87 Z1197 87),Z5779,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2233 107),(R Z7318 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2996⟩,⟨⟨(R u72 Z389 72),(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1435 u27 27),Z6456,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R Z2456 u64 64),Z7413,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3252⟩,⟨⟨(R u45 Z628 45),Z5308,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1756 u38 38),(R Z6848 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2646,Z7593,Z2646,Z2646⟩,Z3613⟩,⟨⟨Z999,(R (R (R Z5654 u27 27) u91 91) u93 93),Z999,Z999⟩,⟨Z2006,(R Z7037 u16 16),Z2006,Z2006⟩,⟨Z2840,(R Z7787 u30 30),Z2840,Z2840⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4534 u93 93),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u72 Z1247 72),Z5869,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7337 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z5159 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1488 u30 30),(R Z6588 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2508 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z773,(R (R Z5362 u27 27) u91 91),Z773,Z773⟩,⟨Z1837,(R Z6918 u16 16),Z1837,Z1837⟩,⟨Z2668,(R (R Z7642 u64 64) u128 128),Z2668,Z2668⟩,Z3684⟩,⟨⟨Z1022,(R (R Z5675 u27 27) u91 91),Z1022,Z1022⟩,⟨Z2057,(R Z7175 u16 16),Z2057,Z2057⟩,⟨Z2870,(R (R Z7847 u64 64) u128 128),Z2870,Z2870⟩,(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1099 22),(R (R Z5704 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7237 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2952⟩,⟨⟨(R u65 Z237 65),Z4616,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1333 u30 30),Z6218,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z512,(R (R Z5235 u27 27) u91 91),Z512,Z512⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6764 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),Z7502,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5587 u27 27) u91 91) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z6960,Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4466,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1184 87),(R Z5751 u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2218 43),(R Z7300 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2984⟩,⟨⟨(R u72 Z335 72),Z4724,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1352,Z6342,Z1352,Z1352⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z605 76),(R Z5263 u93 93),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1674 u128 128),Z6788,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2588 49),(R (R Z7566 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3550⟩,⟨⟨(R u87 Z969 87),Z5621,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1986 102),(R Z7002 u30 30),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2810 u23 23),(R (R Z7768 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4498 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1212 22),Z5802,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2239 107),(R Z7322 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u72 Z393 72),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1452,(R (R Z6492 u64 64) u128 128),Z1452,Z1452⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7422 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5343,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1771,(R Z6853 u30 30),Z1771,Z1771⟩,⟨Z2650,(R Z7600 u30 30),Z2650,Z2650⟩,Z3618⟩,⟨⟨Z1003,(R (R (R Z5659 u27 27) u91 91) u93 93),Z1003,Z1003⟩,⟨Z2021,(R Z7058 u16 16),Z2021,Z2021⟩,⟨Z2846,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2846,Z2846⟩,Z3878⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4544 u93 93),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5970,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2276 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3093⟩,⟨⟨Z455,(R Z5174 u78 78),Z455,Z455⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z6626 u64 64) u128 128),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2512 113),Z7449,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z5372 u93 93),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1852,(R Z6922 u16 16),Z1852,Z1852⟩,⟨Z2672,Z7648,Z2672,Z2672⟩,Z3708⟩,⟨⟨Z1027,(R (R Z5679 u27 27) u91 91),Z1027,Z1027⟩,⟨(R u102 (R u72 Z2079 72) 102),(R (R Z7179 u16 16) u30 30),(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,Z2882,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4270 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1107 22),(R Z5710 u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2176,Z7251,Z2176,Z2176⟩,Z2962⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4673,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1338,Z6296,Z1338,Z1338⟩,⟨(R u109 Z2326 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5244,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6769 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨Z907,(R (R Z5592 u27 27) u91 91),Z907,Z907⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z6970 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u22 Z2749 22),(R Z7703 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4476 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1188 87),Z5757,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2988⟩,⟨⟨(R u72 Z380 72),(R Z5071 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1356,Z6362,Z1356,Z1356⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7399,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3209⟩,⟨⟨(R u76 Z612 76),Z5270,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6801,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z7573,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨Z991,Z5643,Z991,Z991⟩,⟨(R u102 Z1990 102),(R Z7006 u30 30),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u87 Z2820 87),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4502 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5839,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2244 43),(R Z7328 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u72 Z398 72),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u76 Z1456 76),(R Z6534 u30 30),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2485 u128 128),Z7428,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3319⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5352 u27 27) u91 91) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1781,(R (R Z6883 u64 64) u128 128),Z1781,Z1781⟩,⟨Z2654,(R (R Z7611 u64 64) u128 128),Z2654,Z2654⟩,Z3633⟩,⟨⟨Z1007,(R (R Z5663 u27 27) u91 91),Z1007,Z1007⟩,⟨Z2043,(R Z7086 u30 30),Z2043,Z2043⟩,⟨Z2853,(R (R Z7829 u64 64) u128 128),Z2853,Z2853⟩,Z3882⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z4561,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R (R Z1306 u91 91) u93 93),Z6014,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2301 45),(R Z7347 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z478,(R Z5180 u78 78),Z478,Z478⟩,⟨Z1572,Z6690,Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R Z7456 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3382⟩,⟨⟨(R u72 Z812 72),Z5377,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1861,(R Z6928 u16 16),Z1861,Z1861⟩,⟨Z2676,(R Z7655 u30 30),Z2676,Z2676⟩,Z3719⟩,⟨⟨Z1031,(R (R Z5692 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u102 Z2087 102),(R Z7186 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z2890 u128 128),(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4208 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z5697 u27 27) u91 91),Z1038,Z1038⟩,⟨Z2092,Z7196,Z2092,Z2092⟩,(R u113 Z2924 113)⟩,⟨⟨(R u1 Z200 1),Z4574,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z6130,Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R (R Z7353 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z489 76),(R Z5191 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u87 Z1606 87),(R Z6722 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2521 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨(R u72 Z823 72),Z5399,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1876,(R Z6937 u30 30),Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4421 u27 27) u91 91),Z35,Z35⟩,⟨(R u87 Z1175 87),(R Z5738 u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2203,(R (R Z7292 u64 64) u128 128),Z2203,Z2203⟩,Z2972⟩,⟨⟨(R u72 Z328 72),Z4692,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1345,(R Z6314 u30 30),Z1345,Z1345⟩,⟨(R u45 Z2333 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R Z5251 u27 27) u91 91),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1656,(R Z6775 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2554 113),(R Z7531 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩,⟨⟨(R Z934 u86 86),(R (R Z5597 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u102 Z1975 102),(R (R Z6981 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2772 102),(R Z7733 u30 30),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4491 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1193 87),Z5773,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2993⟩,⟨⟨(R u72 Z386 72),(R Z5121 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1426,(R Z6416 u30 30),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7410 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z617 76),Z5283,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1753 u38 38),(R (R Z6828 u64 64) u128 128),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨Z2626,Z7584,Z2626,Z2626⟩,Z3589⟩,⟨⟨Z996,Z5651,Z996,Z996⟩,⟨(R u102 Z1995 102),(R (R Z7030 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u87 Z2831 87),(R Z7783 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4510 u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5860,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u107 Z2269 107),(R (R Z7334 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u72 Z403 72),(R Z5151 u78 78),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1477,(R Z6574 u30 30),Z1477,Z1477⟩,⟨(R u49 Z2505 49),(R Z7435 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3326⟩,⟨⟨(R Z748 u16 16),(R (R Z5359 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),Z6913,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2665,(R (R Z7632 u64 64) u128 128),Z2665,Z2665⟩,Z3654⟩,⟨⟨Z1018,(R (R Z5669 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2049,(R Z7141 u30 30),Z2049,Z2049⟩,⟨(R Z2866 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5701 u27 27) u91 91),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7215,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2942⟩,⟨⟨(R u65 Z227 65),Z4604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z6174,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R Z7360 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u76 Z501 76),(R Z5197 u93 93),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z6739 u30 30),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2525 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5414,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,(R Z6950 u30 30),Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z7683,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1180 87),(R Z5748 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2212 43),(R Z7297 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4706,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1349,Z6330,Z1349,Z1349⟩,⟨(R u109 Z2356 109),(R Z7389 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3202⟩,⟨⟨(R u76 Z599 76),(R (R Z5255 u27 27) u91 91),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1668,Z6781,Z1668,Z1668⟩,⟨(R u113 Z2558 113),(R Z7536 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3528⟩,⟨⟨(R Z960 u27 27),Z5612,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1982 102),(R Z6992 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2787,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2787,Z2787⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4495 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1198 87),Z5782,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2234 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2997⟩,⟨⟨(R u72 Z390 72),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1437 u12 12) u27 27),(R Z6458 u30 30),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R Z2457 u16 16),(R Z7414 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z634 45),Z5310,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u102 Z1768 102),(R Z6849 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2647,(R (R Z7596 u64 64) u128 128),Z2647,Z2647⟩,Z3614⟩,⟨⟨Z1000,(R (R (R Z5656 u27 27) u91 91) u93 93),Z1000,Z1000⟩,⟨Z2012,(R Z7053 u16 16),Z2012,Z2012⟩,⟨Z2841,(R Z7788 u30 30),Z2841,Z2841⟩,Z3874⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4538 u93 93),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1254,Z5871,Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R Z7338 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z5162 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),(R Z6594 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2509 113),(R Z7444 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨Z774,(R Z5368 u93 93),Z774,Z774⟩,⟨Z1841,(R Z6919 u16 16),Z1841,Z1841⟩,⟨Z2669,(R Z7643 u30 30),Z2669,Z2669⟩,Z3691⟩,⟨⟨Z1024,(R (R Z5676 u27 27) u91 91),Z1024,Z1024⟩,⟨Z2066,(R Z7176 u16 16),Z2066,Z2066⟩,⟨Z2872,(R (R Z7848 u64 64) u128 128),Z2872,Z2872⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4252,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1101 22),(R (R Z5705 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7239 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2956⟩,⟨⟨(R u65 Z239 65),Z4618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1334,(R (R Z6258 u16 16) u30 30),Z1334,Z1334⟩,⟨(R u109 Z2323 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z525 43),(R Z5236 u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6765 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7503 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5588 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z6961,Z1888,Z1888⟩,⟨(R u113 Z2725 113),(R Z7688 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4470 u27 27) u91 91) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1185 87),(R Z5752 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2221 43),(R Z7302 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2985⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4732,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1353,(R (R Z6346 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u109 Z2361 109),(R Z7395 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z608 76),(R Z5265 u93 93),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1675 u128 128),(R (R Z6792 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2602 113),Z7567,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩,⟨⟨(R Z986 u91 91),Z5622,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1987 102),(R Z7003 u30 30),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2815,(R Z7769 u30 30),Z2815,Z2815⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4499 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1214 22),Z5803,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2240 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u72 Z395 72),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u76 Z1453 76),Z6494,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2482 u128 128),Z7423,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5346,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1772,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1772,Z1772⟩,⟨Z2651,(R Z7601 u30 30),Z2651,Z2651⟩,Z3619⟩,⟨⟨Z1004,(R (R (R Z5660 u27 27) u91 91) u93 93),Z1004,Z1004⟩,⟨Z2028,(R (R Z7059 u16 16) u30 30),Z2028,Z2028⟩,⟨Z2847,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2847,Z2847⟩,Z3879⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4552 u93 93),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5990,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7343 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3098⟩,⟨⟨Z459,(R Z5175 u78 78),Z459,Z459⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z6628 u64 64) u128 128),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2513 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3372⟩,⟨⟨(R u76 Z809 76),Z5373,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1853,(R (R Z6923 u16 16) u30 30),Z1853,Z1853⟩,⟨Z2673,(R (R Z7651 u64 64) u128 128),Z2673,Z2673⟩,Z3710⟩,⟨⟨Z1028,(R (R Z5687 u27 27) u91 91),Z1028,Z1028⟩,⟨(R u72 Z2082 72),(R Z7182 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2885,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4274,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1108 22),(R Z5712 u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2177,(R Z7260 u30 30),Z2177,Z2177⟩,Z2965⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4674,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1339,Z6304,Z1339,Z1339⟩,⟨(R u109 Z2327 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3158⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5246,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6770 u16 16) u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7522 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩,⟨⟨(R Z930 u86 86),(R (R Z5593 u27 27) u91 91),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6971,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2755 u38 38),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4480 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1189 87),Z5759,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2225 43),(R Z7307 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2989⟩,⟨⟨(R u72 Z381 72),(R Z5075 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1357,Z6364,Z1357,Z1357⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7401,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z613 76),Z5273,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6805 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),Z7574,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3570⟩,⟨⟨Z992,Z5645,Z992,Z992⟩,⟨(R u102 Z1991 102),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2821,(R Z7776 u30 30),Z2821,Z2821⟩,Z3860⟩⟩,⟨⟨⟨Z139,(R (R Z4503 u27 27) u91 91),Z139,Z139⟩,⟨(R u87 Z1232 87),Z5855,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2245 43),(R Z7330 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u72 Z399 72),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1457,Z6550,Z1457,Z1457⟩,⟨(R Z2486 u128 128),Z7429,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3321⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5353 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,(R Z6892 u30 30),Z1784,Z1784⟩,⟨Z2659,Z7625,Z2659,Z2659⟩,Z3635⟩,⟨⟨Z1008,(R (R Z5665 u27 27) u91 91),Z1008,Z1008⟩,⟨Z2044,(R Z7098 u30 30),Z2044,Z2044⟩,⟨Z2856,(R (R Z7831 u64 64) u128 128),Z2856,Z2856⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4562,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1307,(R Z6066 u30 30),Z1307,Z1307⟩,⟨(R u45 Z2309 45),(R Z7348 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3102⟩,⟨⟨(R Z480 u12 12),(R Z5182 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1575,Z6694,Z1575,Z1575⟩,⟨(R u113 Z2517 113),(R Z7457 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3384⟩,⟨⟨Z813,Z5378,Z813,Z813⟩,⟨Z1862,(R Z6930 u16 16),Z1862,Z1862⟩,⟨Z2677,(R Z7656 u30 30),Z2677,Z2677⟩,Z3733⟩,⟨⟨Z1033,(R (R Z5693 u27 27) u91 91),Z1033,Z1033⟩,⟨(R u102 (R u72 Z2088 72) 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,(R Z2891 u128 128),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4210 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1040,(R (R Z5698 u27 27) u91 91),Z1040,Z1040⟩,⟨(R u72 Z2093 72),Z7198,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z206 1),Z4575,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z6134 u30 30),Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z7354 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z495,(R Z5192 u78 78),Z495,Z495⟩,⟨(R u87 Z1607 87),Z6724,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2522,(R (R Z7478 u64 64) u128 128),Z2522,Z2522⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5411,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,Z6939,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4422 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1177 87),(R Z5740 u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2204,(R Z7293 u16 16),Z2204,Z2204⟩,Z2973⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4696,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1346,(R Z6316 u30 30),Z1346,Z1346⟩,⟨(R u45 Z2335 45),(R Z7383 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3189⟩,⟨⟨(R u76 Z594 76),(R (R Z5252 u27 27) u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1662,(R Z6777 u16 16),Z1662,Z1662⟩,⟨(R u113 Z2555 113),(R Z7532 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3503⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5605 u93 93),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1976 102),(R Z6983 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2774 102),(R Z7736 u30 30),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4492 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1194 87),Z5774,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R Z7315 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2994⟩,⟨⟨(R u72 Z387 72),(R Z5122 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1428,(R (R Z6446 u64 64) u128 128),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7411,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨(R Z1754 u38 38),(R Z6839 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2628,(R (R Z7587 u64 64) u128 128),Z2628,Z2628⟩,Z3591⟩,⟨⟨Z997,Z5652,Z997,Z997⟩,⟨Z1996,(R (R Z7033 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u87 Z2833 87),(R Z7784 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4512 u27 27) u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u72 Z1244 72),Z5867,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2270 107),(R Z7335 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u72 Z404 72),(R Z5152 u78 78),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1484,(R Z6582 u30 30),Z1484,Z1484⟩,⟨(R u113 Z2506 113),Z7438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3327⟩,⟨⟨(R Z749 u16 16),(R (R Z5360 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z6916 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,Z7638,Z2666,Z2666⟩,Z3656⟩,⟨⟨Z1019,(R (R Z5670 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2054,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2054,Z2054⟩,⟨Z2867,Z7844,Z2867,Z2867⟩,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1096 22),(R (R Z5702 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7223,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2946⟩,⟨⟨(R u65 Z231 65),Z4608,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1323,Z6194,Z1323,Z1323⟩,⟨(R u109 Z2320 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z505,Z5206,Z505,Z505⟩,⟨Z1625,(R Z6748 u16 16),Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5415,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,(R (R Z6958 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4449,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1181 87),(R Z5749 u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2213 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2979⟩,⟨⟨(R u72 Z333 72),Z4712,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1350,Z6334,Z1350,Z1350⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7390 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3203⟩,⟨⟨(R u76 Z602 76),(R (R Z5256 u27 27) u91 91),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1672,(R Z6784 u30 30),Z1672,Z1672⟩,⟨(R u49 Z2576 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z5613,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u102 Z1984 102),Z6997,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2795,(R (R Z7747 u64 64) u128 128),Z2795,Z2795⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4496 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1199 87),Z5784,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2235 107),(R Z7320 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2998⟩,⟨⟨(R u72 Z391 72),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1450,(R Z6460 u30 30),Z1450,Z1450⟩,⟨(R (R Z2458 u16 16) u64 64),Z7419,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z657 109),Z5312,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1769 102),(R Z6850 u30 30),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2648,(R Z7598 u30 30),Z2648,Z2648⟩,Z3615⟩,⟨⟨Z1001,(R (R (R Z5657 u27 27) u91 91) u93 93),Z1001,Z1001⟩,⟨Z2017,(R Z7055 u16 16),Z2017,Z2017⟩,⟨Z2843,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2843,Z2843⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4540 u93 93),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1275 u27 27),Z5872,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2274 107),(R Z7339 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3080⟩,⟨⟨(R u65 Z437 65),(R Z5163 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1490 u30 30),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2510 113),Z7447,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨Z775,(R Z5369 u93 93),Z775,Z775⟩,⟨Z1849,(R Z6920 u16 16),Z1849,Z1849⟩,⟨Z2670,Z7646,Z2670,Z2670⟩,Z3694⟩,⟨⟨Z1025,(R (R Z5677 u27 27) u91 91),Z1025,Z1025⟩,⟨(R (R Z2072 u8 8) u38 38),(R Z7177 u16 16),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,⟨Z2878,(R (R Z7851 u64 64) u128 128),Z2878,Z2878⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4266 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1102 22),(R (R Z5706 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2155,Z7242,Z2155,Z2155⟩,Z2958⟩,⟨⟨Z244,Z4620,Z244,Z244⟩,⟨Z1335,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1335,Z1335⟩,⟨(R u109 Z2324 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z530 43),Z5242,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6766 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z7506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3458⟩,⟨⟨(R u22 Z894 22),(R (R Z5589 u27 27) u91 91),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1889,(R Z6962 u30 30),Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7691,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4472 u27 27) u91 91) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1186 87),Z5754,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2222 43),(R Z7303 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2986⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1354,(R (R Z6348 u64 64) u128 128),Z1354,Z1354⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z610 76),(R Z5266 u93 93),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1676 u128 128),Z6794,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2603 113),Z7568,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩,⟨⟨Z989,Z5639,Z989,Z989⟩,⟨(R u102 Z1988 102),(R Z7004 u30 30),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u87 Z2817 87),(R Z7770 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4500 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1216 22),Z5807,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2241 107),(R Z7325 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u72 Z396 72),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1454,(R Z6498 u30 30),Z1454,Z1454⟩,⟨Z2483,Z7424,Z2483,Z2483⟩,Z3317⟩,⟨⟨(R Z693 u16 16),Z5348,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u102 Z1774 102),(R (R Z6880 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2652,(R Z7602 u30 30),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z1005,(R (R (R Z5661 u27 27) u91 91) u93 93),Z1005,Z1005⟩,⟨Z2032,(R Z7066 u16 16),Z2032,Z2032⟩,⟨Z2850,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2850,Z2850⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4554,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1304 u91 91),(R Z5994 u30 30),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7344 u16 16) u30 30),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z466,(R Z5176 u78 78),Z466,Z466⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z6674,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2514 113),(R Z7454 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3373⟩,⟨⟨(R u76 Z810 76),Z5375,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1856,(R Z6925 u16 16),Z1856,Z1856⟩,⟨Z2674,(R Z7653 u30 30),Z2674,Z2674⟩,Z3713⟩,⟨⟨Z1029,(R (R Z5688 u27 27) u91 91),Z1029,Z1029⟩,⟨(R u72 Z2085 72),(R Z7183 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2888 u128 128),(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1111 22),(R Z5716 u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2178,(R Z7263 u30 30),Z2178,Z2178⟩,Z2968⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4675,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1342,Z6306,Z1342,Z1342⟩,⟨(R u109 Z2328 109),(R Z7375 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5247 u27 27) u91 91) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1652,(R Z6771 u16 16),Z1652,Z1652⟩,⟨(R u113 Z2551 113),Z7525,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3488⟩,⟨⟨(R Z931 u86 86),(R (R Z5594 u27 27) u91 91),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6972,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2762,(R (R Z7711 u64 64) u128 128),Z2762,Z2762⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4488 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),Z5769,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),(R Z7308 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2990⟩,⟨⟨(R u72 Z382 72),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1359,(R Z6366 u30 30),Z1359,Z1359⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7402 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z614 76),Z5274,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6809 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z7576,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩,⟨⟨Z993,Z5646,Z993,Z993⟩,⟨(R u102 Z1992 102),(R (R Z7015 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u87 Z2822 87),(R Z7777 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4504 u27 27) u91 91),Z141,Z141⟩,⟨(R u87 (R u72 Z1233 72) 87),Z5856,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2247 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u72 Z400 72),(R (R Z5142 u78 78) u93 93),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u76 Z1458 76),Z6554,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u49 Z2490 49),Z7430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩,⟨⟨Z724,(R (R Z5354 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1789 43),(R Z6901 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2662,(R (R Z7626 u64 64) u128 128),Z2662,Z2662⟩,Z3637⟩,⟨⟨Z1009,(R (R Z5666 u27 27) u91 91),Z1009,Z1009⟩,⟨Z2046,Z7113,Z2046,Z2046⟩,⟨Z2859,(R (R Z7832 u64 64) u128 128),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4563,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1309,(R (R Z6098 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u45 Z2310 45),(R Z7349 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z483 u12 12),(R Z5183 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1576,(R (R Z6700 u64 64) u128 128),Z1576,Z1576⟩,⟨(R u113 Z2518 113),(R Z7458 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z5384,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1866,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1866,Z1866⟩,⟨Z2678,(R Z7657 u30 30),Z2678,Z2678⟩,Z3756⟩,⟨⟨Z1034,(R (R Z5694 u27 27) u91 91),Z1034,Z1034⟩,⟨(R u102 Z2089 102),Z7189,(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2892 u128 128),Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26264 ok26264)
