import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 8560090984400371990570) (lf 57349)) (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 1080966176693944378) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 747685508200841224) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 3490139) (lf 1044949475510779966) (lf 110512261111943)) (node (lf 101717107859607) (lf 123156845821976) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 138552290541646) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 1153049057083326472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159239) (lf 11544059928) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 7600815249972386922526) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 9371864829330008408128) (lf 2056347) (lf 2056347)) (node (lf 1153056760913395896) (lf 936856484162600974) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 55528088969221) (lf 112163273670732) (lf 55528088969221) (lf 55528088969221)) (node (lf 117111478853765) (lf 109962437656616) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 950360687853895722) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304359002337) (lf 130855843659886) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335431) (lf 3211577) (lf 1153049059365027882) (lf 1335431)) (node (lf 1400975) (lf 1080973874818842696) (lf 1400975) (lf 1400975)) (node (lf 1062970472298815690) (lf 1135023665873649748) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091621) (lf 7010501413119470108680) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 909820593553129611) (lf 3211625) (lf 140753059315816) (lf 909820593553129611)) (node (lf 1405158271937331240) (lf 900819985864507416) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777875) (lf 8264979114614571089974) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 855775192826560524) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 138549404860440) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 112160789856286) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229)) (node (lf 17114816747) (lf 747687708834709540) (lf 17114816747) (lf 17114816747))) (node (node (lf 10847144904496058220550) (lf 12483584058) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512007) (lf 8855274917277769089064) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 140750105501756) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1153012775078117412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 936852088934596664) (lf 2483200005)) (node (lf 1581225) (lf 1144037463741677664) (lf 1581225) (lf 1581225)) (node (lf 8781650092566125265038) (lf 109963645616186) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 8560054936911655288840) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 3441009) (lf 13892837519) (lf 13892837519)) (node (lf 105016045559987) (lf 927847081589604376) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 9371900852629469298742) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 127557308317708) (lf 2023543) (lf 2023543))) (node (node (lf 120958896832666) (lf 918823944785068062) (lf 120958896832666) (lf 120958896832666)) (node (lf 175926223011896) (lf 8855274911780210950174) (lf 175926223011896) (lf 175926223011896)) (node (lf 193520556818524) (lf 1004403881100640264) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304224768189) (lf 882798996190953514) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 57727112241161) (lf 16107462768) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9371864816135868874792) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 129756331606099) (lf 16040911047) (lf 16040911047)) (node (lf 3162383) (lf 1153029267752779812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 8707746011679214305340) (lf 11208302727)) (node (lf 1089971177395601554) (lf 11274616856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898653896) (lf 112163608428616) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718439) (lf 8560136001704948105224) (lf 17114718439) (lf 17114718439))) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115557187757) (lf 1135020364117164056) (lf 106115557187757) (lf 106115557187757)) (node (lf 614427) (lf 9371864826031473524794) (lf 614427) (lf 614427)) (node (lf 16577896633) (lf 140748226936846) (lf 16577896633) (lf 16577896633))) (node (node (lf 8191210140627843104910) (lf 1008913530189774888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 9298077834343338311710) (lf 581699) (lf 581699)) (node (lf 942187) (lf 116009886548010) (lf 942187) (lf 942187)) (node (lf 14093884496544365527102) (lf 114361827065916) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637749925) (lf 1080971125167358006) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769480) (lf 16107536496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 828737101985054728) (lf 15638241481) (lf 15638241481)) (node (lf 3359007) (lf 936852087726637094) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3195179) (lf 936852087995072554) (lf 90119)) (node (lf 15772115115) (lf 1080969474624847936) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285601153036) (lf 927851485944463432) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 855771899257929736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900812293645844612) (lf 3440993) (lf 1153049060707205182) (lf 900812293645844612)) (node (lf 105015642742935) (lf 12214255640) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 114358738862092) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573011789929414664) (lf 107214597963800) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 11544018974) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 9371873836529263165504) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 1071971070053826574) (lf 2056315) (lf 2056315))) (node (node (lf 10773348921001831055364) (lf 123156846370912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 123156577386536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 116012436766762) (lf 7047258181) (lf 7047258181)) (node (lf 17249067201) (lf 140753058922600) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597579) (lf 3244349) (lf 936852088531943474) (lf 1597579)) (node (lf 1958055) (lf 1008918479804039244) (lf 1958055) (lf 1958055)) (node (lf 12322920488879339946054) (lf 1144052855360962684) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590573) (lf 1153011673687425032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3178861) (lf 140753461969006) (lf 1171471)) (node (lf 12953526441) (lf 1135007169977434136) (lf 12953526441) (lf 12953526441)) (node (lf 1777815) (lf 7527136373262611120182) (lf 1777815) (lf 1777815)) (node (lf 1675407238955417700) (lf 114361155076108) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12550660251) (lf 94568603738142) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 131951999451166) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 9298113889528636407886) (lf 794719) (lf 794719)) (node (lf 9372081034555501134010) (lf 1044925284241702948) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15503532199) (lf 12886237248) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 7600923341861002149928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 114361960652862) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 1153019372147982372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 936856486981173304) (lf 11074084997)) (node (lf 16174653609) (lf 94568603435032) (lf 16174653609) (lf 16174653609)) (node (lf 132505178595533) (lf 123157785346106) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503521126143666995278) (lf 8781451894593591590920) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 18253725708) (lf 3539313) (lf 18253725708) (lf 18253725708)) (node (lf 138001260109995) (lf 1135012667535654936) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 7527136375461634375738) (lf 5973286937) (lf 5973286937)) (node (lf 7986798647) (lf 140753058463756) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960965571011592206) (lf 1080953531370700830) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559295) (lf 7527136360068471586846) (lf 17248559295) (lf 17248559295)) (node (lf 123709622460577) (lf 140751649439752) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304224653501) (lf 846774597218435122) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57728185999369) (lf 17046986878) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 9371900844932887904296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 17181597904) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 140751448342564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 1071971073140834364) (lf 11208417415)) (node (lf 34638441930803) (lf 927833887449874456) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 936853185225015304) (lf 1974385) (lf 1974385))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 139100906021037) (lf 1144030862041055256) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810643) (lf 8265096210403906191418) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 7010510423617259749390) (lf 17248985321) (lf 17248985321))) (node (node (lf 15100813471) (lf 1409187) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 9371873817837565493278) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1004393987374891044) (lf 1925349) (lf 1925349)) (node (lf 141304358985967) (lf 1098981673909780540) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12416524425) (lf 878307492936286266) (lf 12416524425) (lf 12416524425)) (node (lf 7181279307) (lf 900819992575541302) (lf 7181279307) (lf 7181279307)) (node (lf 15638012073) (lf 720654014831771656) (lf 15638012073) (lf 15638012073)) (node (lf 3490079) (lf 936853187238281254) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 8707718980185845383210) (lf 77978150488493595035746308)) (node (lf 15906218155) (lf 1144021520621748288) (lf 15906218155) (lf 15906218155)) (node (lf 130305886871749) (lf 1144024268058640456) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1062937482117349384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3539297) (lf 140751448604740) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 13690830872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680007) (lf 139653010145376) (lf 680007) (lf 680007)) (node (lf 16175145169) (lf 103364830920716) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028832560971784) (lf 109964249595928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117051) (lf 918828892587393054) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389369933) (lf 9298239982621621616704) (lf 8389369933) (lf 8389369933)) (node (lf 8523833459) (lf 1153055654555844622) (lf 8523833459) (lf 8523833459))) (node (node (lf 774711505958748292) (lf 139649520484387) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172895966150788) (lf 6863008542915004121128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1098994318964588586) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 140753864228980) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8707718984583891894322) (lf 1089541)) (node (lf 11476983951) (lf 1135020366734786638) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644899552838074382) (lf 112162400469046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 7010510420318724866056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794827) (lf 3342701) (lf 1153055660595642472) (lf 43432789794827)) (node (lf 34638710399019) (lf 927843783054671896) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 9298023804341949300790) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 114361826246668) (lf 16980549875) (lf 16980549875))) (node (node (lf 12684894363) (lf 819744752982736926) (lf 12684894363) (lf 12684894363)) (node (lf 17114325151) (lf 7084369466302363254814) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 9372081013107238862932) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 846768000148668454) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 127005875298439) (lf 13423370312) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101460469257547055112) (lf 7527172394363048755240) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1071972722542493758) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 936852087592419364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 140751448506424) (lf 13221798021)) (node (lf 11289920815357227327522) (lf 864777994168942616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085556937) (lf 109964048269376) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 7231952413996934955016) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3277173) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 1135017065582231576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 9371810782835944980538) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 738678309348737038) (lf 2023607) (lf 2023607))) (node (node (lf 86441664369572064459407374) (lf 1144021518340046878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559293) (lf 9298023791147809767454) (lf 17248559293) (lf 17248559293)) (node (lf 8302034753247350751392) (lf 127557509644300) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445872513900345131196) (lf 855785095008075832) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11342766245) (lf 864791194952532022) (lf 11342766245) (lf 11342766245)) (node (lf 128107668971721) (lf 12215222326) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 140753059340392) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 1153052357497307172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795335) (lf 3424597) (lf 1153049060572987452) (lf 1677795335)) (node (lf 93696104730989123407855638) (lf 1144006672784883736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317723713640) (lf 936856483759947784) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (node (lf 16980091053) (lf 1144046255204073496) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 9298239979323086733370) (lf 1827019) (lf 1827019)) (node (lf 16443580601) (lf 936846588557803534) (lf 16443580601) (lf 16443580601))) (node (node (lf 319523) (lf 100067102187574) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 9298167906335885885470) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 1044957720103157796) (lf 1925351) (lf 1925351)) (node (lf 140204578824383) (lf 1062953976402378814) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560118005452542083208) (lf 927848738104918074) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 1008906383632629814) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 7231763262812585050120) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 1062963872409681958) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1044949474168602666) (lf 1335429)) (node (lf 15906349229) (lf 954873085252239432) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 1080977171810222158) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 6125057697579801018376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033287691) (lf 3260771) (lf 1153052359644790852) (lf 5033287691)) (node (lf 35737953558569) (lf 16107044888) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 7084387493895012302902) (lf 974919) (lf 974919)) (node (lf 111830139851395719213236274) (lf 17181179916) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3959676955) (lf 116561319460888) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 100066161770526) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 9298086864632337252424) (lf 1843421) (lf 1843421)) (node (lf 16980599027) (lf 8707709960891962720276) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026915284114751620) (lf 12215148598) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528711) (lf 7084387486198430908456) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 116012436881464) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 7010510435711887654948) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 140751448457266) (lf 4630585349)) (node (lf 1071961176328683662) (lf 1144030864524427348) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967695) (lf 131953610063926) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 8781397851398063046664) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 33539064422427) (lf 1135009369000722456) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 8265060179407863906358) (lf 1630359) (lf 1630359)) (node (lf 16980549845) (lf 1044939574134423564) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607393) (lf 864780749256523806) (lf 14832607393) (lf 14832607393)) (node (lf 1441187619047702584) (lf 7084387480700872769566) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 87970057805832) (lf 1843297) (lf 1843297)) (node (lf 14020088513050138345532) (lf 140748629737510) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 22542605918217) (lf 13826023502) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9298059825442386935848) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 116012436979780) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 936853187104063524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 936853188714676284) (lf 2617319431)) (node (lf 133603213631667) (lf 954849988058529816) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 123158187999296) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485263) (lf 8781478916191355863048) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 1144026463994478616) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 9298059835337991585850) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 114359947870222) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014166282383) (lf 878304193193394216) (lf 105014166282383) (lf 105014166282383)) (node (lf 17248559265) (lf 8855337962174994251806) (lf 17248559265) (lf 17248559265)) (node (lf 876645) (lf 122609506304014) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 1062950677867495480) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101716168335497) (lf 927848737836482614) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 13691617356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145191) (lf 140753864646772) (lf 16175145191) (lf 16175145191)) (node (lf 3424537) (lf 1153019372282200102) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899151881) (lf 3424599) (lf 1153052359107919932) (lf 4899151881)) (node (lf 135802102669491) (lf 109962706092056) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 139651667968076) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 1071971069651173384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 89620801110040) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 6862945487022662680606) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 8855337980866691924032) (lf 2056403) (lf 2056403)) (node (lf 17248755897) (lf 1153024868229808142) (lf 17248755897) (lf 17248755897))) (node (node (lf 1368227) (lf 102266125443130) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 864785697729937448) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 116012436733990) (lf 1925315) (lf 1925315)) (node (lf 9445881518900173848766) (lf 1071964474192019524) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1342130965958639626) (lf 1135014320964337722) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8634004080183119200394) (lf 900822191598796858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 6789068426640514777096) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 1153049059096592422) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 8707664936990316838954) (lf 90117)) (node (lf 15772000427) (lf 927847087293972544) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1135009372222488634) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 765699906710355976) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 3318163) (lf 1062963874020294718) (lf 110512261111941)) (node (lf 135802102669479) (lf 131952938975256) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 139651802185806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194321) (lf 1153051256106614792) (lf 16175194321) (lf 16175194321))) (node (node (lf 819742003734659206) (lf 13087637528) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576148511) (lf 8855193846986918133790) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 8265069192104676802624) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1108019664322756792) (lf 1153029266276384782) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1315073083908046852) (lf 113262785298510) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125907571875973) (lf 112161460944936) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 950362886877184042) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 134154378543220) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597575) (lf 3227961) (lf 1153051258388316202) (lf 1597575)) (node (lf 1958059) (lf 1135017070347386952) (lf 1958059) (lf 1958059)) (node (lf 1062970472097464516) (lf 1144030865128407124) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 936838891573641224) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167489035) (lf 3228009) (lf 1071986467645800556) (lf 5167489035)) (node (lf 1405154423445192728) (lf 918834384642424856) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1827033) (lf 8855274924974350483510) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 114360349671436) (lf 2007157) (lf 2007157))) (node (node (lf 1532059) (lf 138551552344088) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 113260301500446) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 9372026965513663807564) (lf 1810637) (lf 1810637)) (node (lf 17114816699) (lf 846766900637040676) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120682653817520134) (lf 12482797626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9371783751342576058408) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 140751649865788) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 936842191987621924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8707709980683172020280) (lf 4630683653)) (node (lf 1974441) (lf 1135039060579942512) (lf 1974441) (lf 1974441)) (node (lf 8781650092016033906830) (lf 112162668904506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 1153014972222357512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394254614662) (lf 3457393) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916399648939) (lf 954868679756480536) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 9298167919530025418806) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 129756331606028) (lf 8523800691) (lf 8523800691))) (node (node (lf 120958896783508) (lf 918841536971112478) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953575613) (lf 9297996769550045495326) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818520) (lf 116012436488200) (lf 193520556818520) (lf 193520556818520)) (node (lf 139105067180221) (lf 114360619106346) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31338833158153) (lf 16107724912) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 9298086847040151207976) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 129756533751916) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1044949473765949476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1153029269363392572) (lf 13355786375)) (node (lf 1089973376418857106) (lf 837761893560287256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728595) (lf 113263120072776) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8707709954294892953608) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243006692703223812) (lf 3473789) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953559227) (lf 1144027563506122776) (lf 12953559227) (lf 12953559227)) (node (lf 1007643) (lf 8855364999165921312826) (lf 1007643) (lf 1007643)) (node (lf 17249001705) (lf 7010501416418004992014) (lf 17249001705) (lf 17249001705))) (node (node (lf 8191210140627843072142) (lf 1135014319756378152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 614467) (lf 9371864810638310735902) (lf 614467) (lf 614467)) (node (lf 876611) (lf 14161674400) (lf 876611) (lf 876611)) (node (lf 14093884494345342271550) (lf 1044938478381236284) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101716168319113) (lf 1135014320695902262) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 16912842876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 114358336192520) (lf 15638241449) (lf 15638241449)) (node (lf 3408159) (lf 8560136018197622521894) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 8707709972986590625834) (lf 155655)) (node (lf 8633913990596238000266) (lf 1080971125838446656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285601103884) (lf 954873083708735560) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 882793497022201864) (lf 1941613) (lf 1941613))) (node (node (lf 109962438189190) (lf 3473761) (lf 1153051259730493502) (lf 109962438189190)) (node (lf 7010591510958326464662) (lf 12482723864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 139652204838996) (lf 729159) (lf 729159)) (node (lf 17248952557) (lf 140747420631052) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330573028832560988180) (lf 102265520603160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 819749700785061918) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 9298113881832055013440) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 140751448162318) (lf 8523849851) (lf 8523849851))) (node (node (lf 1315106069256880132) (lf 123158389948512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 131952670539816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1044951123436044330) (lf 7047258149) (lf 7047258149)) (node (lf 141304358904033) (lf 1071986464424575084) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335443) (lf 3277117) (lf 8707709977384637136946) (lf 1335443)) (node (lf 1564815) (lf 1080976073842098252) (lf 1564815) (lf 1564815)) (node (lf 12322848423038629232654) (lf 102266795671606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307497500845) (lf 6272640657369000624136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497675) (lf 3195245) (lf 140753864622196) (lf 2080497675)) (node (lf 105565532897448) (lf 864793387331960856) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728711) (lf 7600923349557583544374) (lf 1728711) (lf 1728711)) (node (lf 1675403390463279188) (lf 855785088431357964) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12550627475) (lf 107213927727134) (lf 12550627475) (lf 12550627475)) (node (lf 12819292319) (lf 138549069316126) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 9298167932724164952142) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 1062939682751217700) (lf 2072701) (lf 2072701))) (node (node (lf 12282290311) (lf 12885450816) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 116012436930622) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 936849888569131044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 1153029269094957112) (lf 13221568645)) (node (lf 131954281644200) (lf 10603446296) (lf 131954281644200) (lf 131954281644200)) (node (lf 123709085573321) (lf 131953878499386) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1153019370268934152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 18253725704) (lf 3391859) (lf 18253725704) (lf 18253725704)) (node (lf 7010609527555859234970) (lf 1144019866924613656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272277) (lf 7600923351756606799930) (lf 15101272277) (lf 15101272277)) (node (lf 2023667) (lf 140753326931980) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613777399830) (lf 1080971123556745246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744801) (lf 7600923336363444011038) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 140746615939080) (lf 141302345441441) (lf 141302345441441)) (node (lf 139104664527037) (lf 855781796473192498) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920724715757726105608) (lf 17047249022) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107668906181) (lf 9298167911833444024360) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454243913) (lf 17181573215) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178773) (lf 8781695104366632828964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 1098992670905106492) (lf 13356032135)) (node (lf 31339772796967) (lf 954855485616750616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 138551887888456) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 8560145008904202862600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 1135030259721961496) (lf 16980091067) (lf 16980091067)) (node (lf 1810635) (lf 8855392020763685584954) (lf 1810635) (lf 1810635)) (node (lf 17248985305) (lf 936839991487938574) (lf 17248985305) (lf 17248985305))) (node (node (lf 15101075617) (lf 1409091) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 950352990869733412) (lf 1990885) (lf 1990885)) (node (lf 141304358985919) (lf 140750106132540) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15637881001) (lf 900827140340645946) (lf 15637881001) (lf 15637881001)) (node (lf 5302214667) (lf 918834391085056054) (lf 5302214667) (lf 5302214667)) (node (lf 8855486620552901755048) (lf 6051171642093026263048) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522847) (lf 8560145025396877279270) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1153025969620500522) (lf 1106053)) (node (lf 130304812884139) (lf 918844288233209928) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510062301381) (lf 954875282731991116) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 1071944681372106760) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885787659) (lf 3162467) (lf 1153049061109858372) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 13825064984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 138554572243056) (lf 974931) (lf 974931)) (node (lf 17248952529) (lf 104464342564876) (lf 17248952529) (lf 17248952529))) (node (node (lf 1269787) (lf 112163272884248) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 954857689606422558) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 9372026958916594040896) (lf 15101305045) (lf 15101305045)) (node (lf 8523833451) (lf 114359947919380) (lf 8523833451) (lf 8523833451))) (node (node (lf 1026915284316102818) (lf 139649520484419) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 7084369471799921393704) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 140751649718314) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 6272640672762163413028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1153025970157371442) (lf 872488965)) (node (lf 16040419471) (lf 1008922877850550356) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967755) (lf 113261912113206) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855504637150434525356) (lf 936839991085285384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794823) (lf 3162479) (lf 1153052362329145452) (lf 43432789794823)) (node (lf 67624193466427) (lf 954865381221548056) (lf 67624193466427) (lf 67624193466427)) (node (lf 2023647) (lf 9371810780636921724982) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 1062952873400696844) (lf 16443662549) (lf 16443662549))) (node (node (lf 12684845205) (lf 878301993499017246) (lf 12684845205) (lf 12684845205)) (node (lf 9371810785588751548574) (lf 7527091324072197799966) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827023) (lf 9372081028500401651824) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347548) (lf 114360350670886) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532526851584983048) (lf 7600959370658021179432) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274535) (lf 140750239719486) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 8560136017098110894116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696851320965) (lf 3539273) (lf 1153049060304551992) (lf 882795696851320965)) (node (lf 11289920813158002606098) (lf 900806791724777496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178579145) (lf 112163071557696) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 936849886690082824) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1144024264971190296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843417) (lf 7527172404258653405242) (lf 1843417) (lf 1843417)) (node (lf 17114783987) (lf 828750301896310798) (lf 17114783987) (lf 17114783987))) (node (node (lf 88521357615255) (lf 11275624488) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728417) (lf 9371810767442782191646) (lf 141300197728417) (lf 141300197728417)) (node (lf 9445746397716005191840) (lf 17181597708) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345000124) (lf 882806692772347960) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416524455) (lf 900827140072210486) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013001) (lf 12483657786) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040680) (lf 140753058463839) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 8560054953404329705510) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795333) (lf 3473749) (lf 8781713131959281877052) (lf 1677795333)) (node (lf 105015777091763) (lf 1409048) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 202317723697256) (lf 1153029265873731592) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1677910023) (lf 3506559) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898730668) (lf 1144052852273938456) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2056415) (lf 9372026955618059157562) (lf 2056415) (lf 2056415)) (node (lf 16443449529) (lf 7010591488410552565774) (lf 16443449529) (lf 16443449529))) (node (node (lf 352291) (lf 100067101401142) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9372026940224896368670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 140751649669156) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106334) (lf 1071961175657136190) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 954870335869190202) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1135007173199233078) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 936826796945555464) (lf 8255299691) (lf 8255299691)) (node (lf 3260709) (lf 1071971071664439334) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1062963872678117418) (lf 1597573)) (node (lf 1062952877763674276) (lf 1008916280780783688) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 1135020367338766414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 6272631650169745866760) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3309923) (lf 1153055658179723332) (lf 11476787339)) (node (lf 35737953558553) (lf 16912449560) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 7379535399074901999670) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 855774093314916364) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959644171) (lf 123158389325848) (lf 3959644171) (lf 3959644171)) (node (lf 17114341567) (lf 102265185058846) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 9372081006510169096264) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 1153024868632461332) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 12214362166) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 7379535391378320605224) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 116012436914236) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 936839992964333604) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1153049059901898802) (lf 1409392645)) (node (lf 1417385) (lf 1144030866671910996) (lf 1417385) (lf 1417385)) (node (lf 8781650092566125297862) (lf 138550679928886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1153012773199069192) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3342703) (lf 13892706443) (lf 13892706443)) (node (lf 67624059232299) (lf 1144016568389681176) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 9298077847537477845046) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 140750239547404) (lf 16443547861) (lf 16443547861))) (node (node (lf 103364831690900) (lf 878307491057238046) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047702584) (lf 7379535385880762466334) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1004392885984198664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 801734202898137130) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112241189) (lf 14228676692) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 9371846801737359360040) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 122609506746436) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8560145024297365651492) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 8707718990081450033212) (lf 2617368583)) (node (lf 133603213598867) (lf 1080950779503951896) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080978823360118984) (lf 131954281152576) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718443) (lf 9002839845076273135624) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173727132655674) (lf 954876376337989656) (lf 173727132655674) (lf 173727132655674)) (node (lf 761883) (lf 9371846811632964010042) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 1044923084010487822) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014031999119) (lf 900827139132686376) (lf 105014031999119) (lf 105014031999119)) (node (lf 9445602264933595545760) (lf 9298059819944828796958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 140751649488910) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 1098979474886524984) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402121) (lf 954870335600754742) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 13825835086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 140753864745076) (lf 15638257865) (lf 15638257865)) (node (lf 3473689) (lf 936849888703348774) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4899282953) (lf 3490135) (lf 1153055657642852412) (lf 4899282953)) (node (lf 105015777091751) (lf 112161729380376) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 116562057658446) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194349) (lf 1098992667415445512) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 107212987154456) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 7084306415907579953182) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 9298059838636526469184) (lf 1728667) (lf 1728667)) (node (lf 15638143161) (lf 936853185627668494) (lf 15638143161) (lf 15638143161))) (node (node (lf 1400995) (lf 102266124656698) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 100066832859176) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1044957720237375526) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 140750643003460) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10994736881380117200906) (lf 1144021520219095098) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 918836590108311610) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 936830095480487944) (lf 15906726091) (lf 15906726091)) (node (lf 3211559) (lf 1153051258119880742) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 1153019372550635562) (lf 155653)) (node (lf 102815948431499) (lf 954870336271843392) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601153092) (lf 1144016571477246010) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250155) (lf 828750301493657608) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368171745412) (lf 3375457) (lf 1071971073275052094) (lf 92368171745412)) (node (lf 100617327796375) (lf 138550008840216) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 123159530176596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1153052355618258952) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759285257) (lf 1335320) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705591) (lf 9297915704756752678942) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 8855365002464456196160) (lf 1810525) (lf 1810525)) (node (lf 1153056760108089528) (lf 1044949472289554446) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1315106069458231330) (lf 116559776604244) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 125908377247941) (lf 113260972589096) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 950363986388828202) (lf 7315726437) (lf 7315726437)) (node (lf 17249067249) (lf 17181573280) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1153052357899960362) (lf 1204363)) (node (lf 1564839) (lf 1144024269602144328) (lf 1564839) (lf 1564839)) (node (lf 1062970472298815684) (lf 1080987067414872160) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057627309) (lf 8560027915313891016712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167489029) (lf 3309929) (lf 1099008065410072684) (lf 5167489029)) (node (lf 12953526455) (lf 927841584031383576) (lf 12953526455) (lf 12953526455)) (node (lf 1777863) (lf 9297996782744185028662) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 140748628738060) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579283) (lf 878294296917508126) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 116558836432926) (lf 12819325087) (lf 12819325087)) (node (lf 2072797) (lf 9372081008709192351820) (lf 2072797) (lf 2072797)) (node (lf 16846315707) (lf 855774099891798052) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192639614982) (lf 13087752250) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 7379562412976084877352) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 140750105600060) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 8560054952304818077732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 1153024871048380472) (lf 4630814725)) (node (lf 1974465) (lf 1144052856904466556) (lf 1974465) (lf 1974465)) (node (lf 114912858317001) (lf 113262180548666) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291535) (lf 6789203534629336137736) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739465) (lf 3482023) (lf 1006739465) (lf 1006739465)) (node (lf 103916399648923) (lf 1008911876090232856) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 9371954895824997842998) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 130855843250188) (lf 8523800679) (lf 8523800679))) (node (node (lf 120958896832660) (lf 954870333990141982) (lf 120958896832660) (lf 120958896832660)) (node (lf 12953575609) (lf 9371783745845017919518) (lf 12953575609) (lf 12953575609)) (node (lf 141302345474257) (lf 122609506254856) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719085) (lf 1062942981286101034) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57728185999397) (lf 16912769148) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013061) (lf 9371873823335123632168) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 130856045379694) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 1062963872275464228) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 1044949475376562236) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 864783491727163416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 116561655005256) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 8781496930589865377800) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243039678052057092) (lf 3506557) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 139101174472891) (lf 1080980466318344216) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584825608356753915930) (lf 9298086856935755857978) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001657) (lf 936838891976294414) (lf 17249001657) (lf 17249001657))) (node (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 7822347315643144585246) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 14966980768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 1062952876890751036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160357) (lf 1144021519950659638) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 17047060606) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 1071931485486940168) (lf 16175145161) (lf 16175145161)) (node (lf 3440927) (lf 8707709970787567370278) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548875) (lf 3260715) (lf 1153024870108856362) (lf 548875)) (node (lf 11611234469) (lf 1135012670153392192) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 1080973873275338824) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930667) (lf 114359947821064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109962438189188) (lf 3490145) (lf 1153052359242137662) (lf 109962438189188)) (node (lf 9076653869361651925158) (lf 12885426200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 131956428636256) (lf 974937) (lf 974937)) (node (lf 16175177937) (lf 90170691190796) (lf 16175177937) (lf 16175177937))) (node (node (lf 84628054252196339615170568) (lf 107214866432024) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575611) (lf 837764099294576670) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 9298167925027583557696) (lf 6241820749) (lf 6241820749)) (node (lf 8389615731) (lf 1153049057485979662) (lf 8389615731) (lf 8389615731))) (node (node (lf 95119098552453) (lf 131954482970736) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 138549740404776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1062965521945559082) (lf 7852630117) (lf 7852630117)) (node (lf 141304358904001) (lf 1099008062188847212) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597587) (lf 3309885) (lf 1153024870645727282) (lf 1597587)) (node (lf 1958079) (lf 1135019269370642508) (lf 1958079) (lf 1958079)) (node (lf 12322920488879339945998) (lf 105565330604086) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497671) (lf 3244397) (lf 1153051262549065832) (lf 2080497671)) (node (lf 1531963) (lf 900822184887795736) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 7822284278442500816950) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 114361557778444) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627467) (lf 10940039198) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 139648580960286) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 9372081009808703979598) (lf 1040479) (lf 1040479)) (node (lf 68727732084797) (lf 140748495519780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15503646887) (lf 13087801408) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1044951124778221630) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 1044949475108126776) (lf 11074183301)) (node (lf 1466419) (lf 819741997224149016) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 138550948364346) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 6936804508817045258248) (lf 16175194347) (lf 16175194347))) (node (node (lf 18253709320) (lf 3178869) (lf 18253709320) (lf 18253709320)) (node (lf 9224227824150620029098) (lf 954873077803057176) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 8855301948771138011194) (lf 14564368585) (lf 14564368585)) (node (lf 2089207) (lf 140753461166092) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399822) (lf 1134996726899245086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559225) (lf 8265006123018195828766) (lf 12953559225) (lf 12953559225)) (node (lf 141302345375905) (lf 116009885581324) (lf 141302345375905) (lf 141302345375905)) (node (lf 139104127525053) (lf 114361155977266) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920940896786378440712) (lf 837769597188259894) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119310502109321) (lf 9372026945722454507560) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 17181696208) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 140751448539196) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 1008898681950502936) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 139651399532616) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171752) (lf 8781505937789120135176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 116558232961156) (lf 3408255) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 1144037459110920216) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 9298167921729048674362) (lf 2056413) (lf 2056413)) (node (lf 17248985273) (lf 936842190511226894) (lf 17248985273) (lf 17248985273))) (node (node (lf 123158188531870) (lf 1597612) (lf 123158188531870) (lf 123158188531870)) (node (lf 46734412161093) (lf 9298113863140357341214) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 116012436717604) (lf 1876163) (lf 1876163)) (node (lf 141304358953151) (lf 114361961283646) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15637749897) (lf 918841538850160698) (lf 15637749897) (lf 15637749897)) (node (lf 99740291179273090748661770) (lf 927841590339813430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6272532570977943535624) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1153025969352065062) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 936856486041649194) (lf 1138821)) (node (lf 12684992677) (lf 927851485340483656) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 1008918478260535372) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749317144652) (lf 1098966279136378888) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033271307) (lf 3195235) (lf 9003074065242245660740) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 14227767320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 139654083887216) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 13959954444) (lf 1990771) (lf 1990771))) (node (node (lf 2080595987) (lf 113260637044760) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 1135001674701570078) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 9372081002112122585152) (lf 15101305037) (lf 15101305037)) (node (lf 8523833403) (lf 140748226986004) (lf 8523833403) (lf 8523833403))) (node (node (lf 8412490009117514285188) (lf 139651064365182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 7379517376979811090472) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 140752455024682) (lf 7852564517) (lf 7852564517)) (node (lf 141304224686305) (lf 6789149506826970382372) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1153029268692303922) (lf 1409359877)) (node (lf 16040386703) (lf 1080980471888609364) (lf 16040386703) (lf 16040386703)) (node (lf 114912858300559) (lf 116560447045686) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368015970476) (lf 8560036922513145774088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593097067773902854) (lf 3211631) (lf 1153055660864077932) (lf 9961593097067773902854)) (node (lf 33539064487979) (lf 1008908577555300376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 9298059833138968330294) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 140750105313292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684894357) (lf 837759151492251678) (lf 12684894357) (lf 12684894357)) (node (lf 1581121) (lf 9297978755151535980574) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 14161674335) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347516) (lf 1044926383753330726) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 13691805772) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123534344) (lf 7822320299542938452008) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449927719) (lf 140751649882174) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 8707709969688055742500) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1153051259327840312) (lf 1105927)) (node (lf 11289920815357025861650) (lf 918821190502694936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353741) (lf 113262583201856) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 8560117987306438590472) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1008918473160097816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777865) (lf 7600959380553625829434) (lf 1777865) (lf 1777865)) (node (lf 16577880247) (lf 846764700405825550) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521357582479) (lf 13087604776) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526433) (lf 7527172388865490616350) (lf 12953526433) (lf 12953526433)) (node (lf 9445746397716005126304) (lf 17181696012) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513899808129212) (lf 114361558630456) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766217) (lf 918841538581725238) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035209) (lf 12886310976) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 140753327775852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375385) (lf 1153014974235623462) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209157) (lf 3490133) (lf 9003074060844199149628) (lf 40133852209157)) (node (lf 101717107957927) (lf 100067101294616) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 131955086458956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 1044949471886901256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 3539327) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 92369580261406) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 9372080998813587701818) (lf 1826971) (lf 1826971)) (node (lf 17248887001) (lf 936852086116024334) (lf 17248887001) (lf 17248887001))) (node (node (lf 417827) (lf 107214598930486) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9372080983420424912926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 140752454975524) (lf 1892547) (lf 1892547)) (node (lf 9445881521099733975230) (lf 140750240350270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1342104577679573002) (lf 1080971125435793466) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15772278987) (lf 1144014372453990454) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 1152999579059339272) (lf 7449960491) (lf 7449960491)) (node (lf 3309861) (lf 140751448358950) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1071971071932874794) (lf 1138823)) (node (lf 1400999) (lf 1080973869248479267) (lf 1400999) (lf 1400999)) (node (lf 990906280989769924) (lf 1144027566593523790) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127639725) (lf 6789140484234552836104) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 3342691) (lf 1062977069367787624) (lf 13624270987)) (node (lf 31339772715033) (lf 17046683672) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 7527109351664846848054) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 114360215437324) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 131952334995480) (lf 1302683) (lf 1302683)) (node (lf 140200686117023) (lf 105563719991326) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353237) (lf 9371873843126332932172) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 1062963871201722388) (lf 16980598971) (lf 16980598971))) (node (node (lf 10846928731713944436742) (lf 13087719478) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893181639) (lf 7600896320263237877800) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1062965523153518652) (lf 15638241477) (lf 15638241477)) (node (lf 9482770506746634698944) (lf 8560036937906308562980) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 1153051258925187122) (lf 2483134469)) (node (lf 1581229) (lf 1080987068958376032) (lf 1581229) (lf 1581229)) (node (lf 8191291231262545068174) (lf 139650191573046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 6789167505832317108232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671480967) (lf 3375473) (lf 10671480967) (lf 10671480967)) (node (lf 34638576115755) (lf 900825483422728216) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 9298086854736732602422) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461525) (lf 114362363183116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120957017735316) (lf 900809546275553310) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223028284) (lf 7527109338470707314718) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 1004393985495842824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088509751603462204) (lf 846770199171924010) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31338833174537) (lf 15033720928) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 7600977385056530694184) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 140751649931332) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 1153025969217847332) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 1153025970828460092) (lf 9597689991)) (node (lf 837769598262853778) (lf 1134993975837704216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670284) (lf 138551351017536) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040943823) (lf 1153022668803866632) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 173731159187514) (lf 1008919572671741976) (lf 173731159187514) (lf 173731159187514)) (node (lf 680011) (lf 7600977394952135344186) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 1062937482520002574) (lf 17249001717) (lf 17249001717))) (node (node (lf 8191075032088930599054) (lf 918841537642201128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 9371846796239801221150) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 140752454795278) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 140749837697080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416524453) (lf 1008913531129298998) (lf 12416524453) (lf 12416524453)) (node (lf 8560226109437932765320) (lf 14228488276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 639585914816921608) (lf 15638257833) (lf 15638257833)) (node (lf 3490073) (lf 8560118003799113007142) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 936856487383826494) (lf 40134926082057)) (node (lf 105015777091735) (lf 113261241024536) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 123159127523406) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 140751448113160) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 92369915805720) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 7379454321087469649950) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 7600977398250670227520) (lf 2056395) (lf 2056395)) (node (lf 1153056760913527000) (lf 8560145012202737745934) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1466531) (lf 107214867365946) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 102265856147496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 140748629205030) (lf 1990851) (lf 1990851)) (node (lf 17249067261) (lf 127557308776552) (lf 17249067261) (lf 17249067261))) (node (node (lf 10994736881380117200906) (lf 900827140743299136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 927843789363068986) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1153002877594271752) (lf 15906726059) (lf 15906726059)) (node (lf 3227943) (lf 1153052357631524902) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 936849888971784234) (lf 548869)) (node (lf 12550758539) (lf 1008913531800387648) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 918844286689706056) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 846764700003172360) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3408225) (lf 140751448555582) (lf 109960357789828)) (node (lf 135801968418983) (lf 139649520484376) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 131955623329876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 1153055654153191432) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330428896601853558792) (lf 1597464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705567) (lf 9371702681051725103134) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 9298086860234290741312) (lf 6510321749) (lf 6510321749)) (node (lf 1153055660596461752) (lf 1062963870799069198) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10773348921001831055364) (lf 116561320181844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 116559507521576) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 950367284923760682) (lf 7852597349) (lf 7852597349)) (node (lf 17249067233) (lf 1062977066146562152) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335435) (lf 3178813) (lf 1153055656434892842) (lf 1335435)) (node (lf 1368207) (lf 954875284275494988) (lf 1368207) (lf 1368207)) (node (lf 1695823) (lf 1135030262943416416) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 8781388844198808289288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1207006482449645572) (lf 3342697) (lf 140753327751276) (lf 1207006482449645572)) (node (lf 12416639145) (lf 1008906378532012056) (lf 12416639145) (lf 12416639145)) (node (lf 2023641) (lf 9371783759039157452854) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 114360618139660) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671579275) (lf 94568603475998) (lf 10671579275) (lf 10671579275)) (node (lf 17114325179) (lf 123155906297886) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 8265096221399022469198) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 114360216453156) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282306727) (lf 12885426211) (lf 12282306727) (lf 12282306727)) (node (lf 15503777927) (lf 7527136365566029725736) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 140752455172156) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 1153014974101405732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 936853188446240824) (lf 10000343173)) (node (lf 12953428137) (lf 756691601501437976) (lf 12953428137) (lf 12953428137)) (node (lf 123709085573325) (lf 116560715481146) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573222) (lf 936846588155150344) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 149534520999944) (lf 3506545) (lf 149534520999944) (lf 149534520999944)) (node (lf 102816351084699) (lf 1080969471201902616) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 9372080996614564446262) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 17181573132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 7379562407478526738462) (lf 12953575585) (lf 12953575585)) (node (lf 141302345441489) (lf 1044957718224109576) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224719037) (lf 140748898172970) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 57727112224777) (lf 16913031292) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9298113868637915480104) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 17181573203) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1071971071530221604) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 1062963873886076988) (lf 13355835527)) (node (lf 1499191) (lf 918826688060915736) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 123158724870216) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 1153024867827154952) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1243039678253408260) (lf 3539325) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685107373) (lf 1135023662652096536) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 9371873833230728282170) (lf 1827037) (lf 1827037)) (node (lf 16577798329) (lf 1153011674090078222) (lf 16577798329) (lf 16577798329))) (node (node (lf 12953329823) (lf 1409059) (lf 12953329823) (lf 12953329823)) (node (lf 1630403) (lf 9298086841542593069086) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 17181696160) (lf 1892581) (lf 1892581)) (node (lf 141304358985975) (lf 1071960076145508412) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 128104447385737) (lf 864793393975787578) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 837769597792239670) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 140746615259144) (lf 16175145129) (lf 16175145129)) (node (lf 3473695) (lf 1153024869840420902) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 936853187506716714) (lf 548883)) (node (lf 12684992683) (lf 1135014321366990912) (lf 12684992683) (lf 12684992683)) (node (lf 130306155323595) (lf 1135017068803883080) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930661) (lf 1044923083607834632) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3514795) (lf 1062963874422947908) (lf 1138699)) (node (lf 9076653869361651925142) (lf 13422362648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 138553498501216) (lf 729111) (lf 729111)) (node (lf 17248952553) (lf 101165807632396) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330573028832560988168) (lf 107215269134360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 900814494077878302) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 9371954901322555981888) (lf 8389369941) (lf 8389369941)) (node (lf 8389615675) (lf 1153051256509267982) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 138551552737404) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 139649252048936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1071972721200316458) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 140753327358060) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 936853188043587634) (lf 7158066364012550996100)) (node (lf 1958031) (lf 1144026468625399884) (lf 1958031) (lf 1958031)) (node (lf 12322920488879339913230) (lf 109963377180726) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 6936723444023752441864) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301854223) (lf 3309933) (lf 1153052362060709992) (lf 5301854223)) (node (lf 34638710399027) (lf 918836583665713176) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 8265006136212335362102) (lf 1728663) (lf 1728663)) (node (lf 1675407238955302996) (lf 140749836845068) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 10805797013) (lf 13087522846) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 6863008537417445982238) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 9298167936022699835476) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 828753601639153702) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15503515783) (lf 13423108168) (lf 15503515783) (lf 15503515783)) (node (lf 12101532535098123534404) (lf 9371810772940340330536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892455) (lf 1062965523287736382) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1153022670682914852) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 1062963873617641528) (lf 13221666949)) (node (lf 11289668611578869858322) (lf 837756396002066456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353743) (lf 139650460008506) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 7010591485112017682440) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 3195253) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1008916274136809496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777877) (lf 9298023806540972556346) (lf 1777877) (lf 1777877)) (node (lf 2023655) (lf 140753863868428) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777367054) (lf 1135014319085289502) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559201) (lf 8855301933377975222302) (lf 12953559201) (lf 12953559201)) (node (lf 9445746397716005191888) (lf 14161674252) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131228) (lf 140749435043890) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920940896786378424328) (lf 878304194132918326) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595131529) (lf 9372080988917983051816) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 140753058463827) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227925) (lf 1153051257985663012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3391829) (lf 8707908141265799938108) (lf 1122313)) (node (lf 34638307680295) (lf 1134999473395925016) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 113263388508236) (lf 1744981) (lf 1744981)) (node (lf 202317723713644) (lf 1153025967338799112) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 1135039055815114776) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 9371954898024021098554) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 1153014972625010702) (lf 16443580633) (lf 16443580633))) (node (node (lf 303139) (lf 100067101294627) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 9371900839435329765406) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 122609506484260) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 1044939577892864062) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128105521160329) (lf 927843788759089210) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893214411) (lf 954863188104085558) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 6789041405042750504968) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1044949473900167206) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1153029268155433002) (lf 1204357)) (node (lf 15906218149) (lf 927851487487967304) (lf 15906218149) (lf 15906218149)) (node (lf 130306960662733) (lf 1144026467081896012) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590604) (lf 140748226887688) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885804043) (lf 3228003) (lf 1153051260133146692) (lf 2885804043)) (node (lf 1515577) (lf 15033171992) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 139654889193596) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 129753110380556) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080595979) (lf 113262784528408) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 1144008873956327454) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980386013) (lf 8855355999663247949896) (lf 16980386013) (lf 16980386013)) (node (lf 17114833147) (lf 1153014973027663892) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026913085091496068) (lf 12214255651) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912811079) (lf 7600878305864728363048) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 140751649783858) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 6936723459416915230756) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 1062963873214988338) (lf 2483101701)) (node (lf 16040583311) (lf 1135023667417153620) (lf 16040583311) (lf 16040583311)) (node (lf 114912858267791) (lf 123157516910646) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 8707610875103090622472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 3244399) (lf 1153055660998295662) (lf 10671480971)) (node (lf 67624059232307) (lf 1080966172666970136) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 9371846809433940754486) (lf 2023623) (lf 2023623)) (node (lf 16980549861) (lf 114361960480780) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378005) (lf 878304192522305566) (lf 14832378005) (lf 14832378005)) (node (lf 35738356260921) (lf 9371765731446508404766) (lf 35738356260921) (lf 35738356260921)) (node (lf 1826975) (lf 17181597791) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675216444) (lf 1062940782262845478) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174565) (lf 13825761358) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123517960) (lf 8265042157312772997160) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 140750239817790) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1153024869706203172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 7231979464182001549372) (lf 1006706695)) (node (lf 102816619585683) (lf 927828389891653656) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 116561118134336) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 8707691939896383438856) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1135019264605519896) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 8855337977568157040698) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 855771899660582926) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282391) (lf 837761900606865448) (lf 105014166282391) (lf 105014166282391)) (node (lf 17248559289) (lf 7600959365160463040542) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 950352989393338382) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 1044936279357980728) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637749927) (lf 927841589735833654) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906121) (lf 13423181896) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 140753327874156) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408153) (lf 6936777503711955402790) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2751668233) (lf 3359063) (lf 1153051259596275772) (lf 2751668233)) (node (lf 101717107957911) (lf 102266124582936) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 138552156323916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1062963870396416008) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3691241495) (lf 107214597963811) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244535) (lf 6715371534432717832222) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 7527172407557188288576) (lf 1728715) (lf 1728715)) (node (lf 17248886969) (lf 8707709957593427836942) (lf 17248886969) (lf 17248886969))) (node (node (lf 1351843) (lf 102266124582947) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 11544100904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 950352991003951142) (lf 1990891) (lf 1990891)) (node (lf 9445881521099197104318) (lf 114362363936836) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1342130966965346338) (lf 1135009371618508858) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13893197963) (lf 864793394579767354) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 720657313366704136) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 8781695105466144456742) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 140751448391722) (lf 1204359)) (node (lf 1564843) (lf 1080973869248479299) (lf 1564843) (lf 1564843)) (node (lf 1062963875027697860) (lf 1008922876307046484) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307900154029) (lf 6936714436824497684488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 3178857) (lf 1071984268622545000) (lf 13624500363)) (node (lf 35737953443865) (lf 864791188308672536) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 7600896327959819272246) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 140748494503948) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269907) (lf 131954482479128) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 109961766567966) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 9298167931624653324364) (lf 1810645) (lf 1810645)) (node (lf 17114816755) (lf 1153051256911921172) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144912192706764834) (lf 12482723875) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503794375) (lf 7822257249148155150376) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1062972120223285308) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 8781397866791225835556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 1153055656971763762) (lf 4630618117)) (node (lf 1974445) (lf 1135030264486920288) (lf 1974445) (lf 1974445)) (node (lf 8781650092566125297806) (lf 105565599039546) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574823) (lf 936842190108573704) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 34638576050203) (lf 918839882200645656) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 9298113876334496874550) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 140750642249740) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 990895282853200020) (lf 900827138461597726) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175926223028280) (lf 7600896314765679738910) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 950352988990685192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224768237) (lf 855777398426681386) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 57728185999399) (lf 15033983072) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 9298077839840896450600) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 127557510496360) (lf 16577847527) (lf 16577847527)) (node (lf 3326221) (lf 936856485638996004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 936856487249608764) (lf 10134560903)) (node (lf 1089973376620322978) (lf 1144001175226662936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670280) (lf 139650862661696) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773452495) (lf 936852085713371144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 173731159212093) (lf 1080977167783411736) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007691) (lf 9298077849736501100602) (lf 1007691) (lf 1007691)) (node (lf 16577896681) (lf 1071944681774759950) (lf 16577896681) (lf 16577896681))) (node (node (lf 8191210140627843104918) (lf 954870334661230632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 7600977379558972555294) (lf 565315) (lf 565315)) (node (lf 942183) (lf 950352989795991572) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 855787294031331388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11342749833) (lf 1080963977066709046) (lf 11342749833) (lf 11342749833)) (node (lf 8560262138234951729288) (lf 15033794656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 87970057125896) (lf 16175145189) (lf 16175145189)) (node (lf 3522841) (lf 1153022670817132582) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 1153029269497610302) (lf 79791760605869319544422404)) (node (lf 135802505339063) (lf 116559775957016) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 131955220676686) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 8781695088973470040072) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282224791) (lf 107213658325016) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 7527028273677414498334) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 9298077853035035983936) (lf 1663131) (lf 1663131)) (node (lf 1153056760913526968) (lf 1153025967741452302) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1351717) (lf 109964250415176) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 105564391079976) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 950357389318963242) (lf 1597603) (lf 1597603)) (node (lf 141304359002353) (lf 129756332032108) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12550774955) (lf 918839888039215168) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 954865387127341114) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 738678308946083848) (lf 16846282987) (lf 16846282987)) (node (lf 3260711) (lf 936846590436851754) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fa160d1451bf644a489e8e5302ee38cc0b882c11cf616a41a48e6904da304c72f8193033206d40f08015002e014473a8de30b66180c0cf87fb0f46202440a912b1c7e456c8978e46a2b70344127512b812607f42f685f50be239e473b867b0e9618c2301ce711bc60ab48a18e47057a38fc10585fd0c06090c73b841f1cf2100c3358c7498270d2473482c11cf616a4894817718260ab4157912b1c8d304e8948e33069239a46098e3f227a394c19b826d02e2088c1108e791be616d402d81a50ff21e848abc82705b5454e73e85fd0d1618c2609d129227a394c1a48e69066e38cc0b882b11bc6024c16d81f50f9b45544134349858239ec1a487cc919f05dc0cc47cd9cee16a48948177033201442128de287c71a2c73e43499c660b0473d8e7d0b5205c489481770d161d1431885ed0bee17f473c8e3f0b6a08ac6f9809703f220243d187fb224206d40c942c19c6645146fd9129227a394c35183e304da39a41608e7503c244e4738847118261a1c73e834904951abe8aa87b8858344a48a98e4704ce44f4729826d1cd20b0472f81710b6606fc357872b0e5e39dc73e85a50d1618c42f685fd1c7e08ac6f9809722421fec3d1880903f10b060bb82c08d5f44a489e8e530b0e45146fd81bf0b66233c2eb83ab22b61abc46887ab108a1a8c6a187cd22ba455c5ee515d86ca01442d5838c8f9b45146fd83fb0f9a39c41af804306ed1f368a28d4306ca01442d587cd071d456e23784711ce243f61b280510b560e3a467d1290b0e45146fd817711421e8c46786af08e239c402890fc87c738cc0b891451bf6456c0da81e11cea161c2d983e308de11c4738836500a216ac1c783ab0bae457444f43e39c66456c0f08e750b66161c0da86a3228a37ec6a1915f1ce20d9402885ab07c6175c1d5838f071a1f3628d84cf090d0f8e0b8889f11421e843d187f90f9a0f8c0009162a2bf456c0f08e750b66161c0da8171228a37ec021915f0cd2174c44f88a10f421e8c3fc87cd07c6458e00580e4a2bf45146fd804322b6078473a85b3225206d40b8915d06be161c41f889f119a0ddc2e986af07f618443959164a2b745146fd9129227a394c89c8e7106be164c021847122b639d42d981bf22be1abc39591630ff21e8441f889f06ee174c1fd86690c22459631a8e76a2c7394c0df85b322c305c40cf515f837e16cc0b888cd22bb1e843fc819ea2b744a48acc1770b3e064a609cde31ce2350c73b841f0806304c8abc51f0911455646b8806a2a705c48a28dfb225244f472980d10d2e09ac12988130f4223348a991391ce2164c23886aaa2a744a489e8e5304d605c434b91451bf6034412988150f461fec0da81e11cea16cc0cf5145a25205dc02691451cee16940cc51518ff6236440a51459bc6182c026912902ee06642d584259ce2100c5ec841f884a13ac20f512982ee085c10a820d1cee397c6f18e3f228a44a473885ab0476065a8a7d0f90285453630b80a7115e1ef644187bca29713348a4c51f090d449e40387a1224d451e3dd884391a6210a894cde3007e085c73b84030b1e0d7c10a8e5f041a38fc8a280930be205cc0bb823b032e15ac2d48e7b0e5e185c45488ad0f421e9c403884303f60ddc15682b508e2391c8948dfaa28b024c2f8817302ee005c0188051009a39c46fd835f0b1e100c05387b90f761e843d38807108607ec1bb82ad056a11c47238e7b22871a6c131513d83ba05dc89c8e71227a064c89fc04d1bf6378c018801706be05dc2b585830b3e16942d48e751cee39ec201847106ee20fc42187a10f4e1fe444987bb227e38fc8a0c093014d44fe1118221043a39e46f98e330bde16c402d81710aca069434b826704c2391a89ec1dd227705dc0c8513982ee01442d58194a26f22b489ac8d30fe144ce2c88041031544c6303809f041544be34d82c304c544b62d4912b8d36098c00b8198a253035413151278f72029a892c7a7112e1592891c615100e235c45442c18582097412f80170ad6066231cc5130996154231ac6350ad218e2890c17300b6068288fc7c3223b23ac3f0511b82fa047c0918262a16f42dc858511980b216cc0d050b7a16a19ac85b51178242445604f8502a22714c42a585490ee613f421d4851918a2142888c53108ce132c25e510f8a62134c3cb8552a21b14c422383ef0879442e08e815ca21314cc87343cb87960eec25e51078c02199a882c2d322071c9c3928580824f189c0b28127005d0f8e2d981a287bb0f8c25283dca2030d9424085a7072143fe0bb90fd8b560662300c6010bfe140a87dc3f50a0617fc22150f9823e048401750f7910e43d646f886ea1e7049c05050f191be221a877c3f7088543b629a84bd0ece140a24bc49d092e1d7a875c533073a0fbc222843c85d31c740ff82e905a143a6298844b21cf0e7422050e5873a14c4225843ca1c71c8c3bb50e18a62114428a854ea1bf1c743ab50dd87de106a86dc5350db21c8c3bd90d984660b4286bc7230d3e098a86ac52505e20512869c10f21a31f8447587d4a19f1d7c166c7e9111e23ca165c2cd0a020b2a313c0f9024a059230dc61b0c4e1602866c61d0c521602865c12902bd432629484bf0a0e14fa863c11d02bd431607b814aa18714a42638542a183142485fc5290a77131c29d50bd82e60ac40fb50bb81aa098285cc16f030d) (ReplayFast.packedGroup 6 0x388c6fd80410c6d0d5e0c88e231bf6010472f816f233e235c3f691b8858f096c72f80cf04ea38cc1398e6904ce0644711816f07c60b1c1088e3f1bc6467c46b8618858f35146a1835704b60f8c2128e71058e38fc06782751c6609cc7348e5f04ce0644711816f233e235c3f6918b0c6f46243e785951cea0e463788e7a858f013c2d18365058e0b242fe916d0c6e0e4488086330a3a1a2c3a9442584b6397c06782751c6609cc73482670322388c0b78597008a109471f91890fda235c8cfc7f9100e469a8c4c1910f46388a23ec1911c4605bc8cf4425819e09d471982670322388c022859702de088c1108e791be616d402d81a50ff2235c3f6818a87c7096c72f80cf04ea38cc1398e6906ae095c13c827704ce05f40c88e2302de39dc1f187ed11ae1fe440391a71bc638fc16491b1084a099c1b2847d040e462223ece5f1cee120423e8e7b0eae1cbc5f151b18322388c0b780cf04ce096c72f8e7707c61fb446b880704ea38cc1398e690ff2469c71f81ff06ad46462ae81a4a3130644711816f009e00bc02a91b5034a16742d98e7487c7064471191890322388c2c887a285870d7c201837684b70d5c1569191058638fc6f181911c4600f48db40cf8322388c06791851cf616541ab82ad1bc600f412d91bb1cbd096e0c88e231bc600f412d8e77019e461473d859506ae0ab40b7872f07c51f4e8aa87ec84b70d5c3e9812304b5467e85e91b103e946160be869b04c11f4e06787a782fa1a7c130425b8322388c6a18d4504b60fec8b68e711bc6165c02287a70fa5211e44188468fa70644711816f014e467c3dd47a78126024471f82211be5096e1ab82ad04b6086410882d11c7e378c3e981911c4600f440588d30fe21f3c3d35183a2461fb23e9c1911c4605bc116917303ed1f3e0c891791c451e8e0b7818a87c7062c3f888d310520b7212dc0cf02fa09842b5857707c618ca067c1911c4603546fd804106ae096c06c80cf005a005c156817d02de350c6a291bd1cbe1e8c73b91831cf616843e9872b0e3a0b7441488d30fe21f3c0c580e50b2e11bc8c247d38322388c020816f0d7e1bc42378e7501ca162c3e9818b11061fd28c1c1911c4601040b7859503161fc43f988d3117220a43e880e505b611bc2389183066a39c42fc82ab0b460e3c2c084d503d644ce1cf83e08f4703540c891bd1cbe37ec1ab82ad1c4605bc89987f111a620a43d18e7b0e5e0b728dec1911c4603546fd804106ae0ab48c891bb858638fc8dbc1911c4605bc0c587ed11ae201c0fb81f50bea46c604b8e79045e37ca8c1cd431a8a11bc2388e710b46460a8bfc1d303651e862f880930f4218621abd17f06ae39f28bfd1b104ea38cc133817d0322388c0b791b7228639ec2ca917f236746240c5517f8322388c0b787ed11ae1fe48bf91b2a36f46c413a8e3304f209dc1338017005a033c06a8dfb236e1e8c73d51b9a322062a8dbc1911c4601040b7859503161fb43f988d711721fe43e880e508de11c473891b50b3a46ca8dac1911c4605bc6a18d45071e0f2c8d9ce750b6606ec0cf51b182fa0644711816f04be09742b5857d0d36005c06780d51cf637ec2ca804103161fbc3f988d9117222843e880e508de11c473882ab071e06d40f581d3075639d471991af8b66175a8d6cc3f060e2c728d5c2211cf237cc2da91a980b606928d3c2b103ee07d42ae8009034946961d0802ea3470d7c2388374a343202c8cfc8d30fe2062a8cec6fb0979466e0b78184a33305f400f8260a32f202c46987f10309465600f8264a3270be417b8b18a17b17d485e51918322388c2ca8e7b0322388c2c5918f8de239d28c6c1911c4605bc0c1918b8322388c8c4c03d1bc5461e40387f903ee07d42ae8009034146167389183a2da0e423d3d17f1ce9186604981911c4639a40b7861903f207d42f882b11cee086472f46198fda0644711803d02de202c3d388170c3238cc0c581830b2a162c0db8e7b22fa39d28bfc6f71cf945ee26684bc8c331fb40c88e23007a39a48bd8e7522fe186472351818b3617aa36fc6750bd518662de81790322388c0b78d431a8a062c0c185830b2216542cb81b51cee39ec738869b06ca160430c85eb0dbe0f2c1428069036545fe8bd8e750fda0644711803d02de0af40c5855b0b2a094473d826922fb1bc4729517b8fda0644711803d22f305bc2c5818aa2ef01ac0d94707809e440237fc6ff094e1c1a451c8d3114504ae096812b005d45d6405913f224145ce2fa8e788f3f1e7c008517182e209b40cf819d0b6a016c73c82331be545be1af859308e20dda8b6c4190822140a409c8d710251f7e08787b38f661f7a3acc4fd0841065e0bb859f032d1d463a884ed0eb145ae2d2916982ee065a8b3c067097945961b2839091a301ac25e4845917223423d5c8450f56234435551638b52064e0bb8192a24f449c0fc512d82ee44b2458c0d522851e863d0880703f11ec63d888b0a247235c3fc41fb8126100c89181faa2bf05dc02885ab032d456e73a86e91cf945161fd80a68cef19dc73e513f8f4e1ff289ec811113b15943d8889ca25f17c40fb51298c5e304e2fc85fb0a0506c62c0802f0362160401786db02020a4a0ccc1770b521a6c0cc801704c11e8e3768e7c8c071fec160c8d91011064616081d1225244e47388177032644fc0c84349843a)) (q (ReplayFast.packedGroup 6 0x17123f8c5b70ee51f7687888dc8bb31b3429a85d90b021c8432587728f4302bc065474788ce1aec30085808c731ac435b85808c33223c3f445c58a2e1e442a9447d8fc21096475883087231c2c39b43518a6218e21a4c4cf0e01061e02281868687133428f848484a3146c1bc8484849f0fdc87242138b8a170c25e419f8e46062e36c8774831305e42e29176830315dc2bd80d904c501ae44787dc801f204c3f640078b3218ca002c0071cd2033c72381911c4605bc0c48e7b0b2a1a5c00782bd1c7e088410e82231be638cc73c805b04de16d40d287f90ff6235c46c87ed102a0014129400f819e391c0c48e7b0d2e06447118595000e39a40b78d431a8a067c71f81811c6605e41148227031639e46f9809703fa202c4698817112e094412a826704d2003c72985650b5e16c48bf8e7500d601a4373919c8303067c71f80cf1c8e062473d86970322388c0038e6902de09bc128881911721ffc40682131be608bc73c85f50b6a0602109c09700b646440fe419f819e391c0c48e7b0d2e064471180071cd205bc110821d044637cc7198e7904de016c2da825122a206920c4c1911c46067c0c4858b22b5067e0038e69019e391c0c88e2302de15740c58e3304de067c73c8223045e38fc6f982bd00b6025c0d287fb11b220240fa419f819e391c0038e690bda17d42f78e3f1cee08442d0819f055a0abc72f874b0c620914109419f8322388c0b7818b1c6615740678e47000e39a413785f51c7e08846f9805b034a1fec46c88150ac209420c5c21d045245cc71f4189800e39a40678e470312062c13782691c66394c1148e790b62463a0c5c0071cd2033c72381911c4605bc0c58e79044608a41178e3f1c6637cc15e85b300b6025c73a81fd1016234c3fe819d036e45f20c5c55f000e39a40678e470322388c0b785b51c6608741138e3f1be60af404b81fd1016234c40b82508313062473b819f031639e20cfc0071cd2033c72381911c4605bc1118229045e38fc7198df3068609bc02d880b227e06920c5c1891cee001c73480cf1c8e0644711819f11b21fbc4048815068638fc73e818b055a0abc72f874706a2083c179418b819e391c0038e69043a38cc13781911c4605bc1278005800a062a1a1c16f057a44ba0cfce7d033e1ba473a419f9142062473b866b0322388c37685d3038a394a0c4c0071cd2033c72381911c4605bc8c585a1068639d41a48e5f04321d2c8a98e3f057a062471982271be6025c0fe880b11a61fc473e819f038a1bb4729419f832242e47114189800e39a40678e47068639d48c581911c4605bc13781bb033e460c0c44343a3160d0c72f8349819e391c0c88e23000e39a4157816f03161fb446b87f9100e07dc1a48e3f1c66088413791a91be50d0e34385a12316001c73480cf1c8e0644711816f04321d2c31885fd1c7e0af46f191a1225506060d2800903f9001e10f8e3f000e234c4058618800f10940678e470322388c3f88897030208941168e331cf206dc0dd85f50b6a394c73a839102de1a5c003818a8303205c0678e470322388c0b7855b0b22165473b8e7b030237ec0688255055a0ad472f874b04320d0c17941818322388c2ca8e7b0b2e39c421281810ab205bc027910107f6378c0499126884b11f410f8e3f032246e47114007800e1592109c2130e960bca0c2c26d0b6a1092067c185019e38fa0c2c21f0309033e0c280cf0322388c112822b236e38ca30cc22d22e60644711816f04561e82067c185019e394c0c88e23036e11f61128e328693087423e8e3e830b0d240c28619019e394c5ea8b7996ee0f8e14f8a72830b061415681911c4605bc0da83e31c7e2de471991b1230d2de60da83e31c7e061415681911c4605bc0eb8e750b1608a473c85f5232e07da3a4c17d0d3a0a1c8ca81b2830b06141a4ce0d06b239f20c2c1851cbe033c7298e69066e18645fb82b11c7e0d240da83e3a31a1fb446b87f907c50d260678e530c320cdc0c88e2316f22fdc0db82b1069238ca0c2c619030a39dc73e863786a21d241794185830a06447118591019e394c0b781b71c66089c6f9821d1c7e17c404b81f91016234c3f891b2830b064471185911cd2033c729816f030a1fb446b87f9100e0f8c71f85f10c6e09b471982270f43469c6f946378322388c0b781f90012025c0ce8df3044e38ca1f1c0cf07c6394a30cc7a1019e394c0c88e2302de186431b8e3e916305f44584619819e394c0c88e230c32467c71946198322388c72f816f044e08946f98e69012e0ac40fa880711ae18646f147cf8bea469a3d0d1bb1c661f3c71f82250f4146ee3e78e3f019e394c0c88e23233f06dc8cf91b9845646de6f991b580b605bc8da81a10aae15740c287d3234d46d60b787f90ff6235c46c87ed101206142ac91a6a33f064471181b702de39a413687a11cbe467c8d8c8d70fda46323d0c1911c4605bc10c8e770f42378a8d5c0650979444e25284a7222520ae45c882a90431fbc46c8820a34f025c0fc51898da245c626a85e90e051f3e0678e530322388c0b78637842239dc6f18591007a062c3f688d70ff20f8a212c16f036e067a1f1c1911c46087410f8e331cd206dc8b8435781da0b1e28f814084b714943a940cf84b6033c13a8e3304e639a413382c706ae38fc0c88e2302de0f8c3f688d70ff2088c8d543e38322) (q (ReplayFast.packedGroup 6 0x6560bb8194836705e40d945558a6215522a9c5310aa5154629885508a9f14c42a7448988ce1222242c46709090fe61b483f887170d941c5438d86ca0e3221ec53308790ea61b383a8841705ec105443f8a6610fa21dc533087511062998440888714cc221477b8a6a1dea3b9c5350ee51dde29a87769c8f033c723426382fa098a132c17d04c909860be826084bb05f412e425f82fa097a85dc17d2175058e29b8162a18f14dc863415d8a6e05720afc53702bd058629b81608eeb14d43ba47798a6a1de291bc4d1246d483e190920e862b059c18a521b8e2e486a905c3172415449e3699126a26305ec89850e189a24382313c5370c4d4a06025841ca4ff172437f527d81ba04f293dc11d24f303fc19581658a6e059293bc1231c4549d61cf84bca4e70db41d852718c22429a937c14909c210aa936c01f01d949ae07a853b898e14a408791d90a75499e2639267219149a61f78420a4cf1f7c448521d88ce1af490e47f18dae1fc2932c533073a12f23fcc5350d9a1fe2931c3c30979498607f828ea46f14c428a84510aa1213e3389237109d21864478860907b20f447251e38a62478a92fc59f0bd54976366878524b714d43fcc7230ff114fe294853ea4b314bc078814aa4af0f040455255a3ae043a929c425067d494638d87190b01493e277924d8a021d5a925c8d5109d49268ec8106a48f0aac82252458b0218e436586fc8fb31f6446a88350675489e28b92268eff1dfc38b918691d323ac29688e90ebd461e29a9186902f234c40b52438e2a14b418286c70ebd454e8a99241891e1234867418b8a6e0cbc0c550e78a6e0304873447588ca11d2241c48323760dfc31952078a5e481a91fc4f7097948f645e8670a47717dc8dc5239872a0ed291bc8d51181121e2678486800f001c3a8523585320cfa919c6b917b948c638285bb097948be3be922d8d9a1c023d6c01111061eb28efc52f23bd48ae078810aa18b14bc18490c4833f14d40cf5229839238a243ac8510fb520f644788748f9320f43e44e39a3ae1f12713ce7f1c4e06ec71c486391d6218a088c07700f629e2083c111091e041a913c7951a89489686588bca447475c41a448788ce121a8ddc467237509462338250a443224441d834091872314461521f895212ec380521d86fe120a90dc5350efa1b343ba44878d72121a40dc81b11d64866418833e846308c4149521785f203c423ec33b08fa206290ac86f1065484e191812921b6483a908c307219f14b48674df38a5a37ca907c53701fe04a40b2520d87de140a8f9c3c109790a36294850b0e1647ca145c28b09760a32867d0cf0295482e36c91f78a6a1e0c8fb4dfb8a6e37ea904c2d90675067e191819ea40f052c23e833ea40b109419e514b88ce452a901c46506da11ca900c65b237121de4758877093d46e636986d70b011f8617e87e1237147fe1268270a3fb44ac19f514988ce45228fdc4e31c653516298845709a2153a3f0c7e105b2351241dc83d107547e64788869918a21a28fbc7170ee947d603c810e859b14bc18482cca3e71d7c872853ea3e31e0428b8552a3d714c40b491ea9c47440c7114315823a0c528f7c46b0a05388e18f82cf05a2096471151ed80f200128f5c0ff0656431a8f4c0b7005d479e3688700a3cb1c2c71951e38a2a11542a751cf85ca473a8f0c49b0211465e03c8108859b1c2c16690c48a7b131429e44878a3a121a446c831107223ac44787e1111a465c0a551df8a7603c4448814b0fd720f43f551dd84e2207646a881ca3b7042c8ecc88923af23543ec51d58d9e1b2c2c051d38a3246fa3fec8eb0ff90b361668e32a3a3149438e82eb0ea5237646f88dd0e71473e38e8752a39b20c441c88eb111e1f84446814b09b614fa8e5c8eb103609c28e4c2ff1bc7378c73d4425884a23a28e3c535063a431a8add15b0fc14716390871f0b01449e235871f0d411fa63f491270679470e29a872306521dea8e0c4670a36121a8dfc467090d46f62918142a3770de424151b981ee20628dbc831067946ce2338482a363223c44646758a4a1d3a003c5210bee19d400351a981aa0972868d0d1021546860788818811b14d419886550ef1022e04580130119467e391871705e5467629a83310ee9177e28b87528bb3177c2ec46df8b6e166436f5197891e14fa8cac5c923230a5c382518f8d661aec8c6c65b0cc216028c5c0790761461e32a8772a2ef1e1436685350d621adc38b9176a2ff1c3c16c8736a2fb14943aa51778ee645ce325864f0b01454e2969152a2b723ac44247fd8a5a1ff218ac537062a03fc0af51538a7e221447587fd8fc223a43fe47ff8a5a1ffa8a8d0c9067644ae4469127911e20e2880c4d50bca1c1240ac53109a62052878c70b219238cc872c885219723ac4744e7b8a5a1b1c17f875e9cf322148644e338a5a1b1c184875e9c4708242c04dfb864203fc865481582d620526f9c75f1bc723a46a2c8eb10620cea6a1c3010a5e1ffe28583910ffe237424688df110e14fa2e2c5310b892fde29885190aa5225e1ce83e090e31f7439b486f91be237240cc52f05f204640a548158a321e6c2a9480d876e21bc46f884c90132354438480788ca12fc23b90f721911ffe296870b07221d7c46e88df11d91ff60a5849d0ebd1fe6193877486231c8c36685350f120c443ba45c589a6) (ReplayFast.packedGroup 6 0x29ca542cbf3150a309c07a807724cd4e2e5ef938980ee237a9c3c3730f464e1642487f6984329fc6108bef183e01dc28588de8cbf179c37f46598cbe19642c053838b460e329c0c3a909794a8e07b92a2a6ff02bc967537d8e1e20ba9bdc6c7093e23ba99ed33d02914de61d280bf22194dde88e814ca24b449441453758b4e0e229b9c78724594dc61f98422a6df46c429f536d8f92239a9b5c0af1db11886311862107194da6391877aa6cf12dc1f05365873a10ea30dc61b24a21d3a9b1d1b10a814d8636586a0a6bf13fc210535d815e05329adc395250d4d6628384bf06da4aea9abc38f0b4610829aac165017b02dc05e802e91570e5445550dd889243729a9c78526a31b34382534f8efa1c5c9a6c6cd0ee54a6e292929aa697096435053498d8e4ada3d7c7af00214d1e2f18580a68b0fbc22153438b5645929a0cf7d1e6606ec793533f90d2222a99ec49b08554cee181811925054ce6305932ea66f190499ac42f085a126c999c4e102914cc61ce845ca65f1724339532da196218c38586410eba1264217532b8cc2196c31c53298bee18ca993c89f1102191a992c4b70885057e197815ea64713f43ab532190d223c43b1480d86da14344068474a63f18ec3ae531d860e496298dc69f217520f6239883d0e65215629680f50d8e2154479875ca63310a48fc875ca62f03c40578109262b475c43353138f66239a988c51902814c3e25d815ea61b115c28c84d10aa14c2e08e930981fe0cac0af5307872a02bc433924b07694c1692583b0a3c30edc1da847123c11e7e05580ad0f3d4c0e20484df0e651ea641587a8a603126c08752ff89fa108a97ec04b010d4bee26686bb06fe46ca97cc6d9065e1dea97bc0a902c9467638b919ca5eb17a42f1838ca5cf048c175871d25cd4a8e08c92a2a5e7017404348ab815e22aa978c33125df1c8c3ba52bd82461c8c95e52ed8e464bae3ba877305ea18ec0a7842d25d321a43f352e78eaa1d4c28185a10bf618ca972c70b0eb94b8e25b8704a5230cac94852e189be1d7296fc4e30ebd47ee88e90cb218b47ec86252dd8f021c5c36c832d0ee922ee26588ba90f317bc2c285d50c2a21e445052db82520592963c047010d219e3f28867115538ce18492c71c654b663c784870d7204d43a852d7899e121c35c80dd236604241b592d589360ec2969c60b0cdd4b461f9841ca59f0e5421552cd8ba621ec45052cb80960e2a964c3f10a0522e608088b8a58f23cc30c814ea58b134c3cb854ea587134c3c8854e8e871d0c28152c1a1ca14fa95fc36d08ea21ce202885f10e54af63b984330a054aee23a90f5110e14fa95cc0f9005d4ade385875ea56b184433752b38662486a958c4a9221549be26a85e924de0f7a957c30302954ab62e48702a557169c1c652a987de10ea953c0a9254b0e5421752a38e2a0c0c86752a187ce10aa94fc4e108554a762c590b8a537048c175813ea53303e406d52978e2e1dda94ac7ad10f94a4e2ce838ca523069c149528da51a043a87fc05121fd4a368eb928ca51f1c5c3ba528d9112094a945d11d110a094a944c7170ee54a1e1f38428a4df12dc381526b809e0e328e6c3e5234f182c210479f8f3e207a897c40f0a0543ee3208428873302441cc90faa23316741c450fb8f4a1eea86dc6d10e0523ae1ce83d891bf0a7493548d98d461cca46bc0470096121246ac10111a7018c25e48cb870a46ca462c6110ce522ee289854e917303ec01748b3880a10a443188588e8f1acc3a348ab8a5649ba241c467090507ee2c781fa914f14a48e6488d8a522232093c537024d17663c285d8900f141c403489b8a6643ea44cc31f21b5061e2cb8186912b05c48d342c38b1e0b0a31bc2190c6d223e0e091188a8705cc897414d8a5e05320cec1710339094e294854282eb05d4129425582ea09520d0c171034106960b881a483f305cc0fc41f582e607d20fbc17303ed07f60b981fc86e70d7c1b9437586be0dd21bbc35f06ed10ae295842a88ef119423b447388ca11ca2a0c5290a811d7e296875e82a314bc0a841498a5e05220a7c52f029d1d8629687608ebb14b43ae47658a5a1d92218c52b086110be295842e885314ac214442d8a5610b20c1c16f0305139644784e490ab223c42a47a591a61e92411c8d3104521ee46c887a9083236442047ef91b21fba43cc8d91155217e462885e8f8f23143e3449f91aa127a402c8d510091a6646f869890af237c42b485b91be216a417c8eb10f11ebe41787ae912720bc45d4883905e229a424c82f10911ede44187b6904b22e441247d191721f4243fc8d710fd1e7e46b879e9103235c45947c191ae1f0234cc8cb0d31159644c856490ff224c2b2487d9136159243dc8950ac9139644084e490f321f4272485790fe139224fc879093d215643d849e87db21541f647af90ae0fb2008c7af00211ea63d480108f4b1e9400852118e2a046490852858b66068e0b881a28a7b14a429e528381ee052e297814aa43b1a6c06b827704c146ee266851b23751d8e2968762a3e3147490e47f18a6a1fc28e3c167238d46a60be91a88687119c1a147498a6a47c22e1c5c30e9145be021916e8f9f05cc3e75189854e4622885c5372215450e0be9142a1c714d487150ef8a6643ba86bc17d21ad0e261b28388871f0d941c746a188d61a8206dc46d01b5)))) (q (q (ReplayFast.packedGroup 6 0xb6c1cb82a50f260bbc133872b15024324444889124961f245eb807904822ddc04585cf1cba399c1db82df06e20db441143998246050a1cbca81072e24044818a7f14ea141c0b3853f1492221488e90cb267629dc18691f7218a2a1a1cbc16706de2c248618885223a432c0788565150a43145e8436f8636486a16dcbdf05b629ca1b0c5c90ce10b6e5ea878306c22a0416d8bdd054a059c25484a70cd24324444888b2496230c1b78397161e01e41898293051e069c1268b770116173c72383b70ce611849d4845e872f432444588c311221f2444491d72496221488e850708ca12a425384a501e2231449380790212038406f831305260e5c6018c2118510e5e88e8927073230844bd8977034e0e5a1ccc86301e2447449388ab0a5219a44c98991180a307408c870f029220bc05483e5034e10f45bb846107f60e62493cc1118422fe2462c0f10952129c185829317ae2f8c4b3896b00f204240d380e101be0e5e5bb85cf11890dbe58483170f121dd438490c91112475c925888710de221488e8507054a03c460f8bd700f2042406e8c1705ae1cdc351927f23c10b6e5ea816705b62c4c5f790c3110a4474865898926760c445ff42db97aa059c3c18361094e14a454084650a0e432444288871112432c437924b23ae25bc4b88079181e2c544938929272a4e4c07a92430e161b1c9338877051a1d741cb82690c7a0dbc35286a723c221fc335882705b61ce2607d0c9110a44748658bd50f060d84253896f181e4e845f94c0f97aa1e0c1b084a712de303c5e848c5918a0e62607d0f117c925c65878be9181e43c4608496fa1922214431911d02ce1e24188896f12e22c2260bc775130f13b4280814292e303c4455898717ce2fb408c925905ea25c24c3d33b17fa25ce18d89718cca1de24b7cb0f17d24cec5fc48df8b6e4712416c4bb02c90d863c18a8106c229ca3d7c2a50d331dd43bc8c2708131c14390871f0b6e166c2c0436192e20d845ee8bd502ce1024584439980f2173c9cd83b501960e640664409a192221c44491d701e222443e4924b10de216c442911d0a0e099c2948bd5054a1b4434c840918422fe4601897b12ee20b2204c0f110c644742328c111852264c4c88c0500f222ac08c870f02124e8c0a4882f0e66038406f8409015602b430687ae8d331b445ea82a52192221c44491d7249621bc42d8885223a141c60b8bd5055a1b4415280f1219222443e4888923ae492c443886f21ea141c1338bd700f2499c08493a301c211cc1b6882305b60e445f1436197aa059c8618885223a432c4c4836116110dbe232886f21ea11cc39b869906de449416d4361a186221488e80f106c215964c390cb223a43146028119255d0d860788bd52186221428388df08ca22248eb924b110e21bc87a885b2196218c88e852912e61b0443b8361274a2fcc4b78bf517d21c2c03c88ab072e1d74933810917da18f407080df0aca1024239873317d64ea61b5860b274f148c1f784228acb1a9435391e10aca173c41282a0a74b43145f24973855a03c428390c311221f2444491d72496221c437885b110a432c88e8c17218a2fcc4b7897317d220b6385807924ce04249d180e101be102439b82db104720a441688230f7a4e9260bc12317aa0b8c0788c111852264c4c880790212037407080df274610248de8c16a7471a8c95691e092e32f549d18970a74b4e6c15053a3862e1b643c482a50e0a1c043ba859b0e3e1afa4b8cbd502ce0c448618885223a25c45898bef26762ffa4b8c6cd0f12141c46f87010e0a2c242cd86cd0f1203c49d1811902960bd418187750ef225c44ba866123894e8e1888bd28f0713543c153a1a18a30a2542c31117c91e0e3c18bde930b23bc862478397aa2a143c1835513094d460d38b76930b2614539533982320c1c38a9152930b2f544c290c31116230c442911d02ce4d4438e82ef0a4a1e4c368875526721c129a8cbe5161230845e9532f82ce2c224c4cc2317de4314589498797ea30845f34985a186059c5e88885219644745f290c516111e0e1aa8783131626249a847838f06261c4c293508f070bbc38b87830a4a1d5430590c91116230c9975351863647de9cf82ef0e2e1e0c29287550b4247dc91d8776a65f4cbc9a8539f8f061c5c29282ef0ea5237e14b88df05522dda542ca8517b94c7603b8b76984f1e249164a85950a2f8a60fc0f1062e1b640cf8779180604640a480af0cca306a542cbd515022a145398bdf17aa43244428887223a059c5848c1f17a2309c35186d106b21c02613c0f121ea259c4b5850f07564c7423984770292010c06f80a9015e4e7c5ed90eb17b1307e2878c2721e22ddc5f285e9183d21f643e884706e54e7e42d886f08114e7607f8165046a0a4a9cdc0770196033404880a6a66702bc999842ca73317a4382531d89c6046498e539782921ea608981428813184439e873309c6137c387814908120b6c04880ad0f51237e03b853b11be03c49cac16716154e4e0b38b16a7230824168538f815e05229c5c5230a054c7643790f50a1e11cc23b87370e66010c16d86110c1e20a442183729843046498e4c1f8d9a1e243824a81950229fc2638c1e9503130c25f8a8097e318445ec4a8585522ddc152829718422a14287829702ce4e2c53a8b0b17e201dc9c6c0f10a754e2e2878c27a716) (ReplayFast.packedGroup 6 0x52f6292836908d2048c38e8502a6bb0c1c9ae54bb86ca512c4dd4c0f86ca0da460754b98e2e14d41b484690a4a0474281462386ca0da429086230845300e1b28367180552de26784858a3e1212a5ac4cf09090b7e16f814aa96703fc14954b1842218caa57c103097952b6500836d140952ae5178a2506da28eaa54c785269923aea27862f0bf21dca226c44d11d5529e2898484a68f069c18f82929af712041c74d718d72474239ec5dd268d17fe2db85ff0b01102626987870d9a4dcc3bc84090ee91cd639a84d90e7935a626c84e323bd2e4e3f588f50ec119465d78afb06122e4a326c6510c9a16026a3c21d0b8d34f60be817b05a518263048580911f05c4447400f801e095269dcd3d1ad235c40e08d3a9a7b35ec69e81bb1a8d35ee0dc81c71af5529691090c883ef17d40fb54a38a6214dc0b654a1a3060672a4fc11924b1522e2f3879c83b7076ca45549d85f62cf2259c4b30a6a14c4251879d0d1e1c0aa4dc6870495526627a84f323b951fe1018201292a51fc0d9549787ce1c2c99054958aea06bc0175493a8ea2d4aa48c3071931523e40585b5291b016c89f81a4a91716f403081b2a91317c40fc4c278bea309a30ac5ef0c29375e6eb8da6a5471b1c9515487a30651b2a42c50b2671520e2ca86970d51520618082ff05f62cbaa3fc0230b0151f62839338a8f70c1c5d7547986120c1459c547780b2519aa3ac30319a151ce04b81f8a8e301640d1546f8bea07e2a36c05b28cd51ae1808ba2a8d3016c0d054678b6a0682a32c669289d518e30f8580a8c3448430187cea8bf150412984d7091610aaa2ec03d0305516e3e981f8a8b300dc85c51378b22515c89b8614a7e716c42c593f328af00f485c545587924572a29c2eb281d5146060920ea89f17dc317544d80be50eaa25c4cf0a3a1ae48d940b9817243caa24c3930c76110aa23c3cf0b3a012c1c754458b32168437e5443898a504aa20c4c504a5456e245849b0a7e456c0a553218c823f743ae848d093214fc99f84289fbb23c44798869236210a4245853e9f3b190487d86c7264138d6025859d079e0e32712ce351f5a3e740de8e249c6b3f740db81c31c693f7672a81b91fb950fe461888aa87b147429091649e6b168c2d387509e53383c79a81b91e5150ee0238088a873035413254378376466a8bec71722f950d60108023237150ce15a9012a8631f24448542f888e153aa16c2bd1e8d50ae0ef913aa85316940c954278a26132c2a9542582520b2c1108160a847059c9fe5421885a507e26b853ea83b1ddc3bc86d72389506e284853ea83301340288484a82f147c8d94927924e14faa0ac50b0a1231da5f8cbf117c54ef628f93bca827142c29f541182fa05ec16589a0893f1f9c43487e50a5e02bc1ca849f09ba10aaa07c1230281503626f8428a817058c27f84b9088550268668754a7f3097c34f869d0ee947a69ef93f9218e04740b080eb01fa47a2a03c4ed09de0b42a02c1a90b8d500e22f825108b950061fb802ea7ff110421f84b909fe0592128c4cd04a1051628f80eb02894ff608e8140a6370b4498d82ca858f43e416353fba3721de29fcc51f023a04f209dc13b09de05129fbc70f0e6d4fd68e292018eea48043bb53f38baa4fc644187f6a7df1c5460b53ed825205829f5c2df25054fa62c590b927cf460c0d053e580f2033a9f1c6c7051909c63638270a7bb059c9ee53e1a70a0dca94cc12525314f7629293dca7bf03e486353dd85de4f6e08e813ea7b314849ebc62d0ea91ede3db88a4a7ab10e422e53d387ce10b29e8c1ff05954f3e27e8776a79b19043b153cb81ea03c458c52b981fa4ae287dc3e7072a43ea987c4ef09da0c7498791f7863a1dd2170c2e123ed4f26308870f0e714f1e0608160a78b047c1fc850292df25bc0a853c38c764f0618d8778a77f047c09f53bd82460b8c09f44e589ca239298bc395262d4eee105823327731c843bd53b7a26a1eea9d7d3b7275e30f29dbd3b7189e0c0c59653b7860a0c2458d53afa75e30aa9dac0d3020549b6009926ca76701342d488cea763005401280eca75f0c1c58c50d181e2434492c53ad809e45929d5c0790a754c5e03c9316a753136429f53a587a20efc25e53a38b7616e425e4237846e10f29d0c50708ed08de11b843a9323166c4c8539b888a10729cac6c7182f305c29f50c1a3b643029c9c0f502154afe5958c3b0612325a6ebcdd70e5e376a957c36d08e949fe34d90baa477025c0fa4555889e15528fbc30d23bb07fc168512583fe0b4a878c0af1df1438e268855291df1b1c8ee88eea1bb0e040758342984f45540fc4c238c46437260fc2a50da20e6260bc8e91109303e29086230835300e26a85e507b12ffe2d0923a97df21bc3f14b1384b21afa587c015010d2a0615291e694ff130495f499380ee032a4c8c5990ea1262618e921a92f718ec1f789778182110a008c89d00e200424b8c6d9118925be974842e92534324493d1fb1109240e85d814292030da428148c58caa1de2411c65521c51e661228a828f0701ec06542db97aa0b6c1228be08acb22443e480ca87331e64880439781ba050a1b8c65308750b7e8ad90c885b72f540b58bdf14e60b6c5ea82ef0a4a059c3c1839724162a0416f8b131816308c078807904a62214444911d23ae30840848bff01ba0e6216fcbd50f06)) (q (ReplayFast.packedGroup 6 0x21b64368472abc70c0c8ef52818a4613fc94090f8abc313fc0a055dfa2be108aaeec379083946ae03391aaa3bf142c8ef551f8a16547aaedc60303f92aa607880f715514d5e9ab841cabb321fc46655d7a23e032aac1d583029957562b6802eab771c8cadd55d390760cf2ae8d5170ce5156e12a855b0f45573e08c935cab9b165c3d147e9870e1fa246ec8dd106555fe202957f0e65572e1c087e991ae5064029414b8fd2052a2aac5550ca6113c27584ed087612dc3b955c9834e1b641968292ab8f2adc56fd59515bd57162558502a2ff143c8bf55c3815e5382ae0c4470aa156fe9828888ab7b0bcc3128420ab771954ac45377a6ee20c2adcc863266556de3329588ab6b03c40a455b385f20bf461555b1a062092aad7c0f72b5b0e54a84549186125242ad5c36d18a104fe173813ea22b445428152758db649d2a84c0af07ce5422ad4c2e70285569e36c832326d156962d18388ab431494ad055a3863e40aaad0c12305d6050aacfc51122fd437e17590deab3b1344225854eaa1354240a755858db20cb4ac2559ba2fe566690a833aa22b1c8c88a82d10c0f181c1fc559795760b9c5435595815e0f9c288852f02320be4387814d09221f8c24a8856ab2718ec9b4537f87ce4dfaac8c2770979208e3c583271045474e26591d2ab1f13441ce844b07b546961b391a4a607216c4379302ab1b1f0c0655573a4a255caac5c835067d562636c832d0ef5231636c832d1189561e3e380caab0b1e2c4625583a23e0322889c23b17a915563c58653089e1554889854e892314bc2485173a2e61e2c3b9449187ce02bca8581490922560642b87e2aaff0dac3518e7eaafb1b641968778aaf71c2c3878cd0aaf30f9ca7551cb849a472aabbc0af02924ba49e9557589fe050aab9c7550ea61ad486655718242140aab7c4f7088555162b39544a99315f42bc8369299155b62218681087955ae1088634aad301ec535534380a24d0aab3c38b009e04eaab2c6790ee5558e1b68ab2aac301e470b555f9e6a0e22aaec0df252938e671c80caaab70ff42395559823e099270ac1051c29555e2b4856b0e51555606a8262aaa71b6c36a90ccaaa30e9422d554f8996474c95594a688170e848bd420b8bfa082a203c40709ae102aaa6d54d060e0c0c662554d99de0c246505535aa6a312236bc6d711c5552eaa385a30a061c9c3175293878e4a4aaa4c1230e460b42aa3c5a30bf618baaa2c5710c5d550e02680ecaa831cbc856553f815e10aaa9ec05d010954ee10b863481f70a2c14980fb04c54e3e078938eaa731b643bc44a38946140aa9bc56b0aee18ba9bec52f26f954d61838c90a29716a48b444898a3e452c24449858fca2612a99c3a5088554c638b8754aa5f147c281552d8a660e748bd552b817e00baa94c07919691b4e36988c492e30c6c462478d862e1e344b850c181ea43024f0c3151871277e4ef89e1005d4cc61ef933107b9549e2d193acaa4b0db4848552389fa548621f8443073a11829dcd44f277218ba88ac5350e4644541684489a2ba12229cbc0f101ba4e5a241c4cd0905547e915951da3b242faa8dc4a709524d1aa8cc12305ce0502a8bc8c3106d52060789210994f0bf417c8ca6966f520459b8b44aa2b0b6490b55138a220b64a6b9511a42a0cf244bc4d10896225aa87cf5f0a9a4162823cf510a9a411aa86c87b1169542e1f380af02925426974842aaa0f48541a0512585e2048c38e9124aa0b046417c92069eb3429478e8471211d307660e8f58aa0703a4075802eaa03048c18f82e8a9ff184439a505585b22f8a60ed0550a9a413a58bcb17015e3072947c781251d40c619387232057048c17391dca02304840a05003a006404481882b520b5400e815900b055e400a815c2bd056240aaa7ec36708d212f29e2c02508da4f12825c229044a1dea757d04b20aa100c75754fb843e087414954f9a92a06caa7bc4ed0a0204f2a7ac12107ee0282a79c4ad08d6098c14854f186020bec58d4b3785f22cdaa77c59d22c953b680f9039056a41b2a75c4650a1a215a9bec11926f953a605d90ee926724c4499802ea9cf25344a7802ea7db0c949f653c989a2112c2a852af8a1a4aba59bc2f705f62cda9ddc5112791026e04d93ba9c6703dc719480d89822032a58c5fd296152560bc9494a8f30bfca3c54e5808e0212a1bc58b286d0fb61b183ec9af7169c6bd54e38e1639eaa51c355294550be28a942ea76b017c9da40b987ee02e2a29c52528a550ae024942aa5a3148c968537389a64dca0afc0ff02bd061e0b78186858700fc16152bb897e141c95d54a78996529a961c517258547c626691f0a81b1904a068760a2a71c2c1809152a9c31fa40a65401888210fc1d294008eef14f444586d7918619ca369c6d70da647148b98776a2f7119c8bd54dfa23a14bc38788190232125441748b387ce22caa6ec1290a6e1c742908502a59f0f9c96754db8d9a12f2a6cc7152641535e16c93c8a9ab131c2618a32a9a7148c0a0498fa996263aa68c7530a020502a67c525028153362679416a9972604308898c9f3f148c7fb4e7f8996144c8d9498393062654320898c9c4f39fc71381c1038e3e7aa64c7290a053fde1b2836908453f2e29994bc832b077c0ca4e7f9cfe3fdc0dc8fcaa98f1b8425e54c5860e530e3af94c1893a052aa5fc0770a75) (q (ReplayFast.packedGroup 6 0x4c7c221479f80f2148c6758b9f0b9e0edcb42867286970824b258c4f04122a2c104968d110a47ec0a3853902da5a3c1a58c2a870f1e4c35c8a8086971b4415284c701e222248eb924b099e0824291834b0e0a17246208079076e04241b580dd29690d2e36882a50a66131c078888923ae492c26784670412148c1a58353188201e408480dd0f3e52d4359836506d60e1c07d83b102f20e4c25e8101229d5a3e0788c451947218c88e93371156335a64fc863223a328c99b8c9ea5c71294971568da882094c2638aaca98b0464865911d0e2a5312b45c3010c8259aab44d085210619ac8405675864e486a8e0c0f7238154fe057967504a6136c26b848b029a4ba4a9f486b891e21aab43c4db0a8121ae057886b08595a161b5860b2c715a0e3329368ad0302bcb3a854105ea22143bd911d10c64cd631d9334ac371dd417a80af2c36123c24592eb09c225bab3fc23b171d574eae98890acfb47ecb2d567b872a507ab3cc2d706791ff618087fcacef05340a784e3092d59d62a0929f110959ce09182e7237959c63318442a6d30c9c9b4566f852e4ab2b36c5e70e0923a64748830acd7447486587610ec6138ca6056698d36599e2d486beaccb0c044188839114e432c8d893a9092d598e14b870292ab0a9c4aa47778b9e1ddab30c6cf0e09597e03d965d8b9e3a02b2dc8850a815966016801b01d9595e06a9542a3b7476c8614bb580f22ed2b2ac7931ae1594e2ed8704a3b3476408456518b421afab1dc70b0e7153ee236846b04c151263b1849928194f963c286cd245a1bf42f382aaa6c746c4a0942098412051c8e7c539066a05b287bc70b0ec134f63ea810e98cb0b442818221044612ac221447787de54ca104c2090a72051c188816c861b01dcb28430ba362186485f84db24b1095e26380f106121b1c4938d6909b6433a104c30b0a72051c0b682090f2635c454a84bf219243dcb1d42098616051c29c816d0e3a0bac0918d3d0a460c3416782d10412081c3c98d71239e1d543519363054a1b4412b94fb095212bc25a81010e0a52f4281802f0c72103cad080470bb6037423b850727ca319223bc4c701e242fc443888921ea475c23b810900f231929b1c71d05d6048c167869b217656828e0c6c7219d255636885e72a361c0a3cfc4cf23810c2eb25879f028e14e40b6852306162a6c54e8a990a16150444288891122222c88e886324961f24461933715260fbc1208a612c422a3c26294488617430c44491d7110a218c88e84c701e20b8c18595ed02464d8c120839700ee255499b8b8e872f148c1cb495580de01e403b8955170a2e0426a961f073a111433183db06f6388a9b1c2e30246148c120965317151e7e3cf8a9b153a2a2428591e5218b4d8c479479f828e14e40b6964b21861e7c64b8c3d0a164e241208b8e8f3f131c07881470a7205b417181230a462214444911d10c6432c8eb90c518724cdc619879f16f6594e03b83968f3f0fbc299899d1336265c44491d701e20c3417181230a4606d4b2a9657186a594c0878109272e0a8407080df0f3d594e0378079185e1354b2956578a4657746178079072f0e5c084407580ea03840845655abda17742f19103272247bab29c39d088a0f82a24c07b0b9e032c33883b501525122b28c29d021d4e5e078888923ae221488e9396ac9f02bcb26c4c701e222248eb8885223a01dc9cb564b828e14e4122816cac9302bc719529f90c64474057814f029a126c94f564781e2053ab22c4c7282502c605886452529590e0628e6eac8340ac5ea563f8a4618ac210842306f6117ab1ec62d043524062348900ac7756848e880dd0d464e82b02c2f12c0958e6211841f07de117aab2c6892ac958de2858390ac6b0fbc21f56338c5a1d5a991c41f0842120499155a9824656a2b18c70f0a16504c3ee8738ab8b0fbcae28442a41b14cc9064ba184822e82aeec3ef088a5772b17c07925194cde0579336ac5b41b439790a6aa5702eca95562b8a4658aa926c5230c5a49348de4bc98c7619ba5cfcb9f18422f22b15c4ff084558a625b806cac4f037495d48a190822282b12c0af2669588e45c8292ac430fbc222961f084218ec9695397a72e0422940d2810285587e1f7844526c958161f785250c5a1d543a88421088a5812b0ec0790195507e3f3911d10d22214a0f842aac0b140427e96050285586e3b987750c760bd4a10814d09b6138429f933f08595856284853f110a44744319614a3df160488191eeac33136c29f56178db20c5c3bc561587ce4cf6057933cabbb148caee533382924ccc26d8863110a42faa10c7e7223a21a4442942086e30fbc224837088ef148c239847706d60374abad575083956feadf853c9ceb39d47e181b91fdd584e196904b0525584638b9588ac1f1724336560d8232279ab05c5a322c958260918d3ca8eb5244a3a8cb2ac0f00dc2c890b8a8fb51f46435605884635ee0278d7aac070e9c0365601911a0cf2449c893100551ae17c946aabff0e54a20888510c64a1aafed36f107157ee17c95f98602313a89dc04d2275558eab18aaeabef03dc17e814eabeb05f40bc8294abe708bcac44ca78602329aaf8d43f0ce157be17c830119b557b60be817b059557ae026914aabd313b43ba55e7872a0ec243ac5a30b4246ca086c10d10ea48e2435c86b0fd60522af2c5a30c61) (ReplayFast.packedGroup 6 0x4c7c3bd4acd959a01dc5da4acdaad22b32b4dc59d071d5a662f894729e7b0f1c1c447ab88e21eac8d148179e7e3d7c15782bd1e79156e4059135102e156a0c9c21503253cfe15782b51e7d5a5e2f881fcad2716f4b495695855e313ca788c3ead2706240d980690979521ea4390b8ad23110c22d549b8432526ab27c26b2c9d5a3e0db90b8a10b068400481f89ee742147b9854d2119482614d9208a7270a6c9c953c789a2153a8fac4c923e9057618c93c6824b04940ae568d81fe0304ab3c11d02c950b61fd846f06da559c7054f758232052a7a7cf75285a3d3a071c0d101c55a1eb3d933108c15a1673383ad20c559ee26a84d308c159de1fa8442a26f100c89b4b038c82579257fcb051606184457f565ba8620322b27d123102651c42af8174abab07d430191608e9b05dcaea91688e871d343a1564d8d36097ab25c11d0a4a059c177814090831624447837310821feab1fc1e901094366094872321b2470aae5c4cd2b9558966b18d650a05588e29b811d1201586624e88e8ac0b1b441539346abcb218c865849a8f5f0c5c36c8789099e1ebaaeec6530e2e52a2adcc4d30a32153aaa3c5fd0bf20b42a9fd4b50d7d547e0248196a9af04740b0538184264e02a3fc7170a2e1e043a954218a4a1c741758754a5c3261c3aa44d78a121502214c8bd118e218c8d8854104a6135c245842890d7119c23586be86470c8c20447658db21dea24dc42f085a1264970443192422214b43886a829b053c0a6849b093a1384271843123f21d92a0fd29f257a4abe44292aea74305a486347738e461dca9cbc0330b0a100c1d68372a6bb0bfc90294e2a4130bdc904534b89a61e1c2a95221a442150299bc11905f20532973c30125cd4cd638b877d0cca4d32996c5230c5a0bc43ab53258f121b344b9531f8bc2176c8e2524182321c549208252a5cf432c88e967699cf339c18382f91a11339e665830119cd4b5e668864119994abe0a7814d091e5862490c863223a589248bc2ed12420d2c29c814702da245c48a86cd0f1214e418d89710eea1de427e871f231a58fc53e492186961b3429c814702da1e244908717269a18ecb0d4921869614e40a3816d0f121b348f08885015e0bb410485232a7e432436682f50eea1de438f863b255e046495e8149091e14fc2858ae71242248c465918ca57b1f9ca108869091610ba435c54104a6135c43552af95724a2e2858540a3c302bc88e8863253e0bd499a8778a2b70c048a9d29f110a54fa176c539028e05b41a5836f069614e40a3816d0f121b344b982ec91971aec26788ca994f4a2ca4f4b37994e2cda675c4bf27411b5636a934a99c71044aa34ca389824aba64fc51d25ad2e7e0bc947e9207446c4814a15899247824f8c533257927be29292e693b3142c8a942c7828a0b1a0fdc17303f5275e28894d685db0bb488e888506961b340a3853902da1e2426389d70a7e142c64049d7815e4f0ca1042ed828e14e40b6834b0f121b346518209142a1354176949f05ea1de40788119029202bc3ba871f09fa275c15286cd0f121de43ba871f045203ea4ebd33b0696051c29c816d066a148c4ec89d7231a4becb1f82da85db1b343c48c9f19ca0c6c4f889ef0d9a1e2426385390ef21dd427e85010e3e2ff4176963f237a17fc06e8705052e547a50acca306961b340a3853902da1e24078820919c60464a4f814905ea02bc3bc87750cc214e422f8a1500f22e7a50bd5e50839285627e8539142a285c8e2963f1811338e29c8c9f063627bc4f887790eea198427e91c52c7e2ff2651c1470a7205b41a589718d9a1e244b84c9f81e202bc0a4814f09b60bd485f8779110a18ecadc4ba1a64a1de25cfc241173b022c0024ab3860e04640578ab29723176c37e4ab3a6ba456ca0f4397898a0e5a550c4990ec90e5e057967a86970d2c1cb8aa1153a0d2c1cb8aa1023203c48618885223a052405780a921d6320a550d339060e53142858507110a54fc8618a952bba0de4a258ae095031ae48dd4397828e14e40b6834b072e08f45f24397a5464ce4a62850b0a0e2214a208397159a2a845688387899e0e1a1cbd4c506a72214861434bac9608241a58c4f0412148c1cb835315662adc86488851116447443188c3266e588455849578d361afa1a9c257098e03c40a3853902da08241298885223a432c1a990eb2c3e02a431d814909c61d74360834f110a447407890eb0152053c17a8445073a587c26384d50a464e5cb26806f07b60f841b2837d0bd22e444ab82a5017608d4b114353898e094c443886f110a218c88e825709aa082464f8b9d05ae0d4c1778a810d4658dc678933719c92e762638253110a218c88e8523173a4cdc6224b9d99c6593c5d04397828e14e40b682092bba0de4128944b01ba0e5c55b8ab1157202bc285932d2cb50e5e26380f104a62214444911d10c6475c084807717424cdc1208b9c86970824627820915160824b25968d110a0d2c0a3853902da0cd40788ca3188a0e5c3c9960505b51e7e03b8b9a872f0824626834b028e14e40b68335072e0bb416d43978e1603c426382092c965a3444491d70696221c62080790a46051c29c816d110a44746518c4507de222c461924b10de432c9cb80a9173e0ec412080f1098e01e4084836b0e16142c10485390f3e11c4399860b2c560e5a5cfc3930932))))) (q (q (q (ReplayFast.packedGroup 6 0x1b442f382a70e095d8e2b28252840f147c09181432a06081c05d94f4aec30c5c36c82a50f125d5c3ba409b81363d3a3c5c06f266115563c585549cf3433c73c56138db2584ab87c7d523e923163c288c4a3170db48c5568b85fe47ec14d9218acdb134c3cb966ca8c353148db5449aec651da9f6d0cb10c61904a244bf789a62fda871c4cf22913d1640a8bd498530c040a64c1b8c221c2cb1d864109cb5b4446d449b89ca4eea0a6c641093602bc0a64bf38e160b6417d9764962b03049f6473597ae29ccbb088150b8a19a491b86350a324f245ec8735162a18447b8824b045a087c112822b036a5c3c7c58f451e6e3b747c385b128c12c565ea85191836438c5f9930b162a03c4057814f2696126c61450e38a320a6c19f883121964d2c61486410d8e1d8a39ac51921c62f5439a968b0f0e30a2b45c2ff06022fcc9858b148e6b48dc28c93c917b22f5433486350c22092c9a587352d160bfc5f2568b97da5b4c5fa47358a324d2c9e4930b23120a9c3518c1d066e1cd446d8be516125a2c5ed5765a40a1d82bb1d18328b15d869868be0a7030c64a6b529181fe1b449484151815e0542436c6a310d9465e2649196a62b0e54b805307815e0e54078931523e94abe2648079260d23464689380984714846114397815e0e5c94f92aeaebf037409d575d804600b408194fcaeb7133c382575985361f663ec91f4aeaf1b3426a931f0e09237e366956911be1dd2baac4fb028138e6196831b055534f602380ec981703d48fa4c0996ee044471c8a791812302c078929f098634f271cce3914fa02bc94f87c30f0538e60788e39015e2f6aba9c4c7061b03d418656f982ce0c648f4416382c6058425d850123ed292653a80f714914dde9bb8338924302bc490958ca0ab41545e952d9a8964b642d196f89c7301e471c91f4aea303749c9467b8bee19ec319574f89a61542b9fc1051c1517562d885d52e7e227a440c8810c915d3615682649e5f070479745d1908e1742452c26704c1174645285d0a347010c8d1564f81a2593aba5c05f01095d26a358af4ae8f11c47bd419580920652ba2c04b27055d0e25b86fcae8315dc35f47b78bae1edc03f542983ba50a2b9fd123111d5cf61d58086ae771a7c131550faa1e4172aaec0bd024d433e180966a892b125424990ce80eb130c078807900ea032c1da8109015602b42e6955c89371fac47a87e710d202bc320849aae7323b43f18715092e2062b9bc4d50da20a9c9cc57358b2e0dd4b99d385030d5cc6180966b24315cbe246810e802301cc008572da58e04f2b95d503090d5ca695c84bcae4f0c04a6282d9236d5c9608c82d9029548be366922f0e2e4d3c3be86b10e0a1d542fb873c82a303dc363830902a15796af290c8a86350c43c157238d9a1e14b5a86fcae43141c2858c88ae3f1b44148571d8252140ab8dc6fd0e021cf41555719a446041ab8bc36b07614f3e36692f097434f3c5d05715810e0012b81c5e92e055c4e3669170a6574cac9a7571186da579ab87c4d30aa217a422d558ba3ae562ab86c0f12e170a7c86957098232477ab83c59d0df95c1626a9264ae0713541f055198a465462af4c5232bc2108a970c52525c14486a03940ea10b1b34af4934a851705f40bc828a912b16d42fa90848abb448c8aa91210aba225273ad7031f36070473a570382fe071c73a5701860203c4a8450af9d0a42bc1d690989c7f40541d68e3eadff0ca490d56fd8b3218baae2c5330a465712b7dc33101821dec27e8501088612e40b243498692522c38156f9890e512c075838ca493492429f56f78be25b5c049945aadeb3dc43358f72a9c30464a7056f396560b6458d56f18be245d2b77d3b7014d5bb601e96eb8be2024c05396e98d5e07e2b73cb1f06da2c92b72c46b04c55b8e115844282bf04740af43af880a19ac1d756e180c250ea0a8c49f02a104fe091813ea28f451c05345b981ba13249c943cb8b724e8c1e596df899e0e3a834d06920ca19ac83350d380ee130c869949eaa8355048585387808a4e1ab6ec1e122b125be1ca80af12dd5b6e33e96b4914300d42c383ad08e20dd445085d6a8e300dca3891832171064e0ee8192adb3011c0f4953cadaf1644a2b56d5adaa3f142c78fbeadab165c2c8908eada7190438592b5117a5b4643190cb250e12643ae55c18a2a57029b1d36311c95b3e3ee941a8d331e2434c56cd81820fe2b60c1292d815b2eafe833ca6df12349b755d9abb21aaa8bbc2a72b911d3e38b934d0a2e4b0c8bb86cd09a64cac32d947f0e9e0bc4a228632ad930a5cb5956c7889e4b12b62c6cd2d871e1c92d56c1864a0ba2b5fc4472c695af60b48dfaad77134c3c89564ad731e5cab256b789a6559628c81690aa54676366919ca2ef1c5c366956522ee1d3a7bac0f11ee95ad62ec871f2951482628584c72bfa4822b59c32d08115ac62b986beaccb0cb490d55e5abca2212446c8312cca223486592df891a4b7ab57c0ff27415ab619282cead1b0cacb4656ab898a5aa633988c72d4f46c412956a58ea61bfc38085b924a1472614d91c8a4834904a628884ad47034c076482d905a1deab50c3012cd646daa88d51113ad56fe26283952b7d5a7e28988d72a9d5a762cc86fe90fb0d7c43e5175a2ea2252ab4c6cd0ef1003e2ac8561001e1e8a304c46908d613dc27c8608976b) (ReplayFast.packedGroup 6 0x4649c749658a221434a5d49338d9a1e249e04917a18a490a47bc7892ad11ece1b2801b005a00a401189452896539a357c22d0ee914160c58815135912460788490892f1fac47a87e710d219041838aa1085d062e0c58906892b1abca44442b8c823dca1cbc2fb181d0d7622b8c0285bf0d94a25835d05be289a1aec365289626e40148023015e0e5c48b80c321923b6450c84531469062e0c5835d092e272c17d82d90e1e47243d98495085604648ef89be88570b6417d8947098e10aa24ac46906ba1cac156818b0a6226e428c94c90226125c4e582d90e1e14ac00d80230a0a0f9c2888c1b092a252c3cb9767221e2494042813100ee399a24ac2fb2e72125442b450586ba062c4dc84970a0a272a3d9c01b005a00a401192a712661b04a4045058a0a5c9c4a145058a0a1916269879723c51416b93894b0c822fca24bc57d03160ab42bc835d0e561ca416c89b92c46141428c851f0a46535424b8a41147628bc904941313ca2244bbe87c909aa259451294ab22a24d6408295be892f062c2be82ad0af20d7439587292c46147c28c852305b21c3c1b282fb092e28cc51491c913ba5df426a8a1b06da0cac985813920ad125e17d857d055a15e439587292c46147c28c94d505b210aeae9941286bb26e40c582ad0af215f44dd970b0e2a0bec1ae894f0e520474b1185050a32147c29194d5147e28dc51690c907ce22149ca8c1710c6278c24c832b085603fc97b435d937624bc1b2944b2e160becb5d94d506ba23d44489243092e094c4ee8a1b09aa5df224bc36528965aeca6a825307565aecb5389dc86bb1ecc4dc96bb06ca512cb8582fb22024dec1ae8a19219222148659243181e274c510832b0f1e421c311845886bb26e417d96a705f61c541b2944b2d765354129888521961d7c36187610c86191424b8c0f24862224925839506ba23dc03c9777021e0ec42c4829f25995a9eb5d801b00460cac04380792f114deeb85910106ca512c4dc96bb29aa0bec295801b004652ec50d8465072a4dec4ee96a70656021cbc4ce6f1cd21e3c22f56a7ad7601f49488960a6f703d49bd9242a2031ecc1b2944b2d76535426a977d137e0bec38a89b922025e24b5388f2af13490c6078c38a20313541b283670f1e179412983df110a01bc865875f092e1b04087829722015c2e4dd818b12a22914bc696bb14824324448883b0f925c2a4b2c11d05ea0bdc4f280ff2efa059426a80a9144a1e0c4b29291854e4a42b85c18b023a5c2c17a82f713ca03fcbbe816509aa02a4b0e8a24ae17062c19f829705360a7c4f2929112c9303e38a86410ec126ee8d0911d110a5e3c4dd94d504a626fa4ddc9b90316272c26985312f1e46843f588f502320be407881470e2a520495187612f121264320975d13765c2c4e1950b2e1a5d9c607895cae170be40788a432ece5c2c4b1578f86ca512c4e3578d86ca28eca258a44a9770d94a5d57898d821b444f282fb0ebd52ee51f944b146526eea5d8a36831726ec0c5977b81e24fae17c97248317062c49752a7803600b4014802302065dfc95389332412251a953c2d905f2046490b91df053627724ddc18b0d9a14d40168023254e040cbae977f099e267417b89bb129e28fc51b811927d526ee17b853506d211a438b85250a0626fc089892f27d626ea953d665138d062e366801b0046257c953818b2972278cbbd84d5010e023451180792f0f117c0025261865e486a0c5d2a712be0ab44df926105b226e40c5850f2441106e1b283690a46106a046c6cd0119498614b86cd066215f4016826324c22672953c95f2f0e4a9a046c78501194a9ea5c89c692bf134c3c395648317257cb5b895f2f12062ca5c8a36831728cca6a86cd2412504c4ed888501fe5dec0c5832f10c6135428095391432059431d92a692bf5e24366877d0f0e28dc51994d505b24824a0989db11225dec41d86f92522257cbc5c29f06815e26bc587870d9a133cbbd836528965e22bc5c6cd099e5dec267836528965594bc4c9c7133a5e1e90489be920314c428c812312015e16368977e981f1154607578382460ccabc0c53129795dfe29884d329f9547e0f3951ea84b0c3c0b39424aefb1b44bbdc53701fe53f2bbcc4f909e612f2bbbc4c524715dd617c8cf2aee714748d957718a2a153a957c0f1255d5dbe26987870df95db61068194aed3078c8a5570fa3624a2ab61d413091a4ada9f1c4c727c522760b885b51139579632096d0ab171904af2407597c65aec03a522781ea503258bc5b32ba901d6913816b161201d458b8be2a4471ae43a94b1797aa2c5c5e84c11867e488c8fa4b1781ee0bf4539829b281a541419f8831223a47ecafb80af25862c5c9a786cd0cca5b0c5fe4b179822112c58b540d80f2132414d92d9ab16043a90cc2ff27da4862913c5c517c5302607891fb05365c3a03acbe300ea4b745f2407580ea2f8a4b5c8d511ae021203aca730b8a5da40b58bd5060201d4913816b17aa4b0cbb38455089e2ddc96c83e3181101d6bb4816b17aa0c0407887912586134c368976d17a61c546108119290253143f387eb09321b0c3628be112ce25ac42587c30faa21a447a940d0ec22f6c903863d08960a5c5eb870100ea48cabb6c5170a621c74091831f284236d489789eeaed35da4bb5c16916115da69858b08aecf1b44153966c8bcf)) (q (ReplayFast.packedGroup 6 0x62c17082e506220c3c0578943129625444c1894e861f15b42bc862f1e0e08f44c742e58ada15e431789ed13f224dc4fa80af0c223c1a170c53908ba008c01480c31372062c3c982e1073224da170c7930a7211740118029018626e41888f0b015e252c4878950846318c44dc8981131a04a42628955048a0b8438e8129061e0b9416882cf0afa00b413086d101fe483c152823085c329145168a4307ce1424990870905c22f8a4aac631131a260429b8955297a283a4aac631131a14dca5e8631098a26344c08539148a28b42848541110a2244431883b133a25544f182ff246a090c4b1499d948a1e744878a42898b26344c089b90a720d941b386cd14825bfc8e1845d148628b4491863b098e131421486711446172426a83d8931b26340468981031627e41b2944b003600b44ce89e901da4f724cec18b13da142448690bf110a432c4fd898113f226343c78365289627cc29c899d139e5df426a89eb08b254924cece7b0e121494b11498d8a72062c1b2801b06ce008c22e898c930314e40c5836500360d9c011899d08ba26044c6cf5f13d613541ed83d90bd202124c0c72b0ada15e44ce862f0a7211744c08dfb1efe532c11e898d0f3a3e124c6c129146926060b38981133a26e45008a0b1306284439183312c8126063958579133a14e422e89b90aea0cd4945888b118626044c686670f3a2884854498d8d9a470c818863b256a26324c0c72b147e40c44c04a3f94561e744878a2e933b09144d6872b1372062c122899d0a161504442886312aa432c51f4aa189aa0f7a51fca41132a538c11f8974932b08fc4ca4955937214e400d857d0ada008cbbe920f099e135435f80a908b2021c4aa80051236244c9678910933b27b44f48c17110a2224865924b23ae26744f984bf147e273cbbe84d5121a27ac03c9710947f538c04689fa933b0d94267851f2efa2434a5a89cf098e5d424c1c509292d18c64838bf306ca00b426389830c62148c51f96230e1237a426791b315425df48c280dd1e7e094c442899d219628944e98e7b13f93cfe1719424933b22248eb919701ea26726f4c98317e6131c4d88de9241e02a412988910f9258726f4c9b9072a2fcc4c1852b288228fc29184c7147a267444491d7110a03d48fa8de9053611945024de981ea0a6c43b86c7142128f609482e302ce0502318cbf31306135479f977d147a0da423494dd098e26e42bc856d0a4628fc0b382531112222c8eb88c31bd259cc3184de98a460d941b480dd0846182c6f48ff70c8219ba7fbcc392726282a6f4c9e52726284251ec9831e7e0da42348bf329ba15e42b685232a3218c63188ff69307008c01480c313722fcc29c801b1306021c51e95191bd2117c9b5892a9bd3415c0578de90486246a82bc93f00f238343498e16947b2fcc104892e93072fcc29c898302da082411e892a93072fcc51f8f3f13725464495898314793dce32086c70eb93d7e29c818b0756117c48683ab0036008c03c9714982f0d949458c169e7f114c6014c17a19227e4a2589f297e7062c4d24ab38b9e48e2550c51b296928d60ff83270e4615f40168a3494831b343c292f0947f1c8c29a836908d2048c9c54a3d81e202bc95e9332946b098416a4a298e121242513c0f121a528864e186411395262617c8119015e4dda4b8c71505f625863209764898b506c99f935a875f4324444924b110e216c28384c5072a0f9c1b683af2bfd126e387852b07ce126a4adc29b23e9251e054910a91ff01ec002450581fe559a1ccc0af1e150b7e08c80f12a15062e0c589ad120e23fc00d80230732021c16f87890a0a0ab42be802d128e0aa44b8831b2b92289c22f826500f2274c843905104d240e24a3c01b0046021c513891b80f201dc4ad48ff85be0e64366878911fe12a438282410aea15b44b885ea91ff03bc00d80230732021c48d898905be141414b82a912c2251c48888ff00f6289a4b0c01b0046021c2858919144d251ea5f93ab12b50e6616f87891372246c366853506ca006c1b3802309aa53f41cc8947010a0f7c2e489610c76270c214867092c300b401196170ef20c74081494789aa28d248dc2df0d9a14140c582ad1372006c2be802d0046281c48d8789128e0c748fb95690a0228841328a2909aa25840428a3585524e624b0c4d513ba0d941b3857500460f7c2f48961036601dc71d8e6f04de392a1ccc4d506ca006c1b383990bca0aa4ba583de9453141416f818b140e246c00d8023010e286c03c8a2792e25e1a510c2a52739251e3c486cd0a6a4f0c4a3891b01e2046405781490fce230c4348a21054a4a9450d84d5183e1c141b08a3c9443246c4a380f102322774bae8303144d262616f86cd0a6a14140c589b924364d3c17a863b1442281c48d920b131227744a3975d01ea0464513c4d512de286a510c2df031626e49a7863b0efa1c5c366836f2c36467449d4919924601e4511490f937215e42ba86690c82199c22e90a891f73d7c79f8f4a892f02bc38a849685bf062c28289cb05be26fc2859339122e24bc4d6831513390b7e28289bf1396271c4dc818b06ca006c016944b01da0b7c4878919097e141c55993dd11f50b7e263802d00360d94a2580ed13721c540c58a21140a4f744a28119060e573c07880af2c2a4a7c24b888505bd28862638507156626b49ee892e9377) (q (ReplayFast.packedGroup 6 0x35dc14b8229069e363c0ed8d8b0b16071494e85b10fee220c435819b1b1a19ac2e941db83aa08a40bc84fb09f2119c25785bd288e076c113949b2c26361c30482250b3636140b28d9108e2315c5928301191521ae14b84ad09421c0a3a5cd4d018a355c0ba855f844e35da0cdc74b10d505d60ba84670336165c2c58d871b16511c2af8d4c833705d411581b7033628d46c380451aae521c6c7822d02e9067627b846709d2067251acd4d0fee220c0ba81b708ce362451a8d3f288e0f249658d8b082a16cc6c685d30cd608b46c74a358aae05d2516c1351ac1157e69f8557818a08ac6ab419da6ae0e2a0cdc19d033505d60ba819d8b2a162c6c88d8b0dd2364a0bac1750ff61fbc0cdd68f007a35320bacd8504da06dc233817510261fb40cd92850346362c2ab968f008a00dc6c394471a7d066e0db846700020164b47929d1a7e165c6c594471b0d05d66c2826d036e45846c2826d036e157c0cd8d7f02ea002c0ce419b895a0a5c257819b052653ea515c3591b25128e25084a29443148c21048938b6a51b4449864894231a4c2304a0b880636e2435c5a110d5281e233952e93f7130490149f5a5ce22124f6d091214e100c7634425867e10943b049e58b6a51c24f1c55903f9180e0ce86030a85277e2fa94770c0607e24eec79d0dd21d5a4eac38926ea5c1a4e7c0791ce526e60549566933b1a0c9ea488d86022232420c32921b100e601c8840932b0be4920498d899258ba162c0450589262e2649316930314249c44163863a058a4bfc0452e6925d6265969e925f11b449743778b2e0dda4b2c50912c92566366976e92ab1e1c84248cb8b26468a303c0492ed1027e04f86068c87146c46540b18c8602c24a8c4c9193d06c614581b0821b1324086494f8a3a4c8a49bc4c7218111a623494c8925f12bca79492b8a1a29fa0fdc5f103f5248e263922a92270bc49264911860252421bbc04506ed243e3ae91f9254924362b385730d9e1774bad86be921350c429e49018232142c16c9600918b06b414946d58e4a1b5203fc10500fd208e291851f22c91fa60499146858b165c9f08186801342b47e781c71d05000e0048003294242e206cc2c501b2450a3d9cfad03823e523d5c51b0fd11e4e2c987aa8ee739740dc8fae8ecf15a4ba04631895e140a262c221270110ae1d583a888531994b7d4361866219940608ba12df61d9c416435d9e0e153478742e1863e2772118c0791361062e0c582e1125d062e0c589ad102a08c20c5c231031626e41b0835d085227ec3c3890d0da202bc8f087c3019601dc03c89592e6e27aa214c35d0856272a1aec2310a62062c4dc8429098a26941ae94bd14850d761ae86452f02248c5169315144513162148231031626e4262890d13ea19141ae89ed262a27aa262c70b06021d6c11883612f0a03bc17089b90052008c06180af029e1fac47a8761063e3bfc3cb8a20885330a44dc43618462062c4dc801b005a00a40118361139e10a44ef842b18522792215d6c5046110a6214882313c910a632289d506ba274c1ca970112110d8619a823105c2062c4dc80f705fa0d842148333085619141ae89ed2b5a27aa215c18b13f626e42bc857513ea199c215442989a614c4366975c86c308c4b6282310a6226e41b084292f02248c14d8399260e290c1ae8a22885352f452243619396538c479861905fa03dc4dc80af029d08c611889be85c308c44df816905c20d844e58787066242121b0c75b0b8a134cbbe89b90af215d41b086690cce10a44f18399124510a600d80232da610a491b80870c820d947bc8e13098a242448882ff075a4fb491e44c580f20e644e94429922627541ccc29b24310d8628c910f13850b86170881505ca062c4dc85790aea15b44f48a0b02d2171450789010e462844333864117aa5464500862f0c223e2a172c4d32d710b861188a07046208f44c542318c62062c4dc823105c20b941cc83610c7610a42188936885318ec4dc84290d9a1e1497782f5283e250c4a793d3267e4a2a214c63b137210c44a1894f12a21c2c187436186c2253c4fc84c5148a09148ad8a0e86c30d84214893712a2131636687850ee510a68a9824508520bf426289cf118a27ea262d25d132910a64f48bd5206228421b0c3990e160d848a9928b1c660c044428863085208fc9bf897f12ea307c5ea4429a2a60c041228a00873302bc1b0c23f12550c3e28483e71fba5b443ae8885091a14fa172c2e1004600a40618539031626e41b283670f1e0b9422c84d50bca0f7c037830f015e24dc3469420861f0d94a25830f0f1e3574a5e430f93e6159486442e586ca512c60182e5015e3c046ac94bd13da27cc1b689ea85cb1cac1b28943126e1ecc49f836d1b7652f2170c9b90a72062c1b2836708ba0b8439582e5015e250c49b894b0f6659d41d790c912a224fc445864109aa0f64461836085cb0b8429c845d004600a406189b9031615e42ba8d5905ca3c2c3be86671e121904a5e89fa85cb52f44fa42e185c214e422e80230052030c4dc818b0af215b431782e5061e1b3439183991e0e10a44a58a2b0a125a02214c42922a610c417a95928853250c308894e873302bc4a1894b129e4da431d842925690c3e2b685790c5e14e422e80230052030c4dc8a3f133a1e749388f0b015e252a170c53908ba008c01480c31372) (ReplayFast.packedGroup 6 0x214a862d37f25d2573a860c6cd210b511447543598b6e1c121a3c359068e4172487c641121d415ea62888504a6123c24692108b1b0bec16c858c9fef574c2a04a3b89da13f420e4a39947628e4017428f8b3e0a3a7eec44303153f2eb8788e49f5b1b343bd4f9788863e5625c92da9ef30bfc263833b23921364afe4f5fa3fa094a3ffc0af253e56322c6c70b0a16131c3ff9413051a221444386c30d8a432c43787612c7616342f795d89e9339ec14d92529e7f0cf46f98835093a123492a4855837638b226ed31909ba215279ec6410e16144430883e72da2216446d957e981f0c1c6074ab3899201f45594377ae660dda79dc53704c20974a7d869f2e393c067338fb7038e41c2719c29f151138be26392489c27035c0814e0186ce0da421d818a9bd31294ba149fb8a1a27ea6ddd5631559364e28e87190d6a1d4a326c65703161932295c52b2af136468ea87009b1f2f945e992a316113636368921f0525362e09182d09b1337fc0dd8e0095fb01e457e45658aca430a6c3d65b21853616a1380ec9b07142448b4bcd8a0213bc9eb47a785961e9c1684b1797822f343088bce8007000c58b4a2d8a4258ca47dc04d2aaa15ac8b4481791f6205c51682b11e75360636687749aff13f43b884429aef146c26791b29ad718b429096389ac31c5c3be87549abf0cf441888391abb432c8d896c29ab304d48634d578a4a437a6a6c0ff06564d52300c4ad0c02475269fc4c92496475c98083b08c2b19ac30a4c9f8b1e00fc1b948798cd621e260fc58b038e42e260bc0930372277a601c6b10d412fce290842095cb133c25e4adb8e1638ca566c27d097929fe2cf81e10bd529ae0c593f50ccd290e38f8721231a4fea2d7c5af002128b640b8f48857b417481682bd201928aeb6793ba8ab757ac2ad44a1894238ba50bc8750c5d229626788a50d761bf2505c1192bc51f763ee87328f6b12a43da921e914b16742cd91b29143464cad98b1a8ba716142f793270ba51ede36684d326e61ed62cd8704894312847f146d78b0206b407d460985f20bf4652455ba2be16a4a9f4557942e18d2250c1c71f2d0d5623696e4868b3f2c0c5426b836a092a123c6110dae275a0f2d4c1256d078e38a82fb067637cc9b7883883b7282c6e141a38b3a3cf20cdc679289d06662ca87a2801f003c2ad81fc8327451c8b7407f8092078c042403583ca065a005c00b1ad611ac236819b1a7e00d410a8d4d1b0601fc0ee82471b02064c131855703b5064e0cd8d3f001635ac01a8d4d042a13ec27c855705a101fe0058d6b006a085427d84f908d611b40c9807f04c6098413982d080ff002c6b58035042a360c6bf84f909f60b4c0c982171b1a353427b84e922be361c2118403188601fc1578c53068a361203fc4e909ee457c21184fb09f20b6463b807f0ead064e0058d6b006a085c6c682151b0613e427481931b221d5c3978b8d001635ac01a82171b02066c69f8177037a07246bb8d8b0b7a167c11486088327002c6b58035042a13ec274807fabd6050a01ac00b1ad6064c8b1819b1a7e002c6b581932766357c01a81b503a207740f08d771b02362c02c85b306aa361c1d6807f0f6a448c0d1826704d606646bf4355801643fc6b54193801635ac25684a11b22064c1aa81dd03c21c0a1aac00b227635aa0c9c00b1ad613ec27483551b021edc6c5859f0326050a3dbcd5f001635ac1aa8d8103ba44e46c38471095612840cd85c907be34fc2338acc86ab066c69f8d5f006a002c6b58467020a0d540da81d103c235dc6c580590b66161c4508d8721fa0eac3db4355833634fc082800b1ad605dc27c84f708ce12ac25691391b0e11c453581bd039235dc6c5859f044e16f4114904b145a363c2218ae915ca190456d428f8b521c0a0cdc00b1ad650ac0058d6b033613ec27482150285066e024846708da03b2005c46708da0d540058d3d1abd05d69f394368017002c14740418096582a005c0410336362c2c587a30fda448c1aa81751b02002c6c388a51aee07a40cd8d8b0b6606ec51594691aad28ae1aa804b2a7922961aa804b1455002e020819b1b16162c3d187f5108e1fcc3e887ed22460d540ba8d8108d611b423888cb0756022c0da81d91aee039400580d1250a22946bf4a3f8756022a516c6870cfe18222afc22d08850d560ba8d8114fe28b469f80371b16162c0e38a3f0fee220c1aa83ab1b1235340628a431aae36345f985d30b66157a5f9c6690cd6117c21c8d8e86ab362c69f8037038e28fc3fb88830b160d546c78a358b62175a1aaca2d02ea360427d84af146a35841aa816d045a059251acd8b1a7e00dc0e38a3f0fda448c51a4a7f8dee364a521c46707560eb46c384152b4928b66c98a2d1b1128fe0ba8d81217216542c58d910de2362a51ac22f044e363ca3b8d76945b15346b04a2b82ea3604030963e90d70184042474b875607a4045468f8372521a01cc3ad00710a3e1478d90869f13ec2748142851f05d46c086ed1b25066e6c981750dee36020bac175145635820bac19b1b0605d46bb82251b0a0cdc27d84f905a212bc11381651aae12ac27b82290886363c256904b08d611b40ed8265034e0a3c57d8b4b16a607143208d8b1b261a3c5a7428f815e339a0edcd85066e0a5c25684af1afe0a3c15782691931066e6b0874b1a7e28b46af804102ea)))) (q (q (ReplayFast.packedGroup 6 0x50346524b118232052c1968aa895af0cb461c4a0d9622283456b8f7519bd2c4617a82f905fa3274a9c8665045e43c466e4a0da0ba283455780f104563be40578cdd2b3a0cb4669940d1939283608c8a0d21fa0cb45514a0d81e25c9224dd39d0a3236846d28a0d169e21945a48b511672294483b85110e1e4eec83688db1622044c24d882f1d6a2d2c1ff844b20c62d1c2d1838d00f2012c7334b11969e219483b8da31b4e304c89496fd0b422562506d39d18a628345638ccd1a2203c408c870f0a2256e426984911a0a112c67c84c900f22c44a4f82f50cca55a2588c7e30fca21bc8eb8737021e1a8c14b922c941b283417a8b111592333cab480f1023218ec33295771a0d2c4617a861120ee134c5884b3f88b641b2588c6cd288a4ee2506c51916222cf45068cfb1592333c50786cd2b72134c03c80f1293e116c73387e50116475c8fa8665052e4d34382871f21bd2cf630890770d9a134c8424b11a0ba1344ace8b111a0e02bc1158ef8962318448609076857f4f4c15f93aa92ff1444b1d4865969218445a8442587ce219215fc425167a0afc5b9905c857f41dcab5900d0c6a14646d0823b167a417415f808b1cce01f603e897f16220bec583807725e12c469938b3a92ff2e94528407d92fe51acaf7830100fa4bc24bfcba515960c1c55542bfab3a25fc67a8b1116c6144459f8b69168a0afc24d4b3f98360bec59f4b63a93a2d8a588cb4916a65b4c5a5497f92fe339c1f38ce117822c42670d46b06024bc4bc580af00ee47e25e0c5112af61ce446d937d267a3342212c4251a462dce5b98bc12eea344a588cb5f1a2910962128b3d20ba2c4411d8ce0962301d4308897f162133860458e6719c24bec3088b5b00f2297297dcb5500f22952670c97f0c222d7c64b497fa7aa340417c8ce0884b1464ace842512fe348e59e905c99e75cdc125497f96e6339c4bf8bc11a2633ccaca8d3296e72d3c5b982fb16812f061808307199925fe9ea8d22884b1464ace93d712fe109459e905d178233d65a18b5105f62dd25e0cb5f1a2a33d45798d3125ee2c5a5afc3070602333a59ec333043e08b4115822504ce403483c8ef91fce523c3e744258c2218346388bc1167a2bfc5af8b4916c629543878641053e0bec2124bc197824f5482e8333045a08ac11292fb04ce41e477c8fe7101618fca464bc19a022b6467092f717814bee10f822b201a51cc77c497f8a3213442a790dd25f625fa9ebd7370666417411d8b3717a925fe8b48fb712fe41c43359079045e08a41118ef91fce40342d981bb2de125fe23783ab078e0f5473f90631cce1bc44bf81c320894f56180830719914f4e9d593c382d63daa9d5d39d275608f431a53aba7564e729e0c1192b014eae83b823d182b30545f1539d82da3daa9ccc297242d30962678874982b30943088c14981f39fc20a83508c0b1814394452b8e2a14ac4768c0ea67b332c96b96d0a5ab01e4264924b23ae4b52468c8d10521219629788570fc6219499e538b8b4645b49c548c58db623129cad5ab18a54e2e6098632a70301dc5be51c1861247029bdc61118a52e9603c807717494b5e96b8ccaa5ab4b548cb44dd89921b1c320839509b94dde5f88be0a6eb0c640ae80c128154dbe6168305187d4daea8f8e66a6b7184455f5359917254b29abc40320ed200e44e88028f2b1e543c08c94a67f1534002533380f201ec538532780f201ec531490185f2240260dc51118351e4e0218792a64706e4a384c9f9c02500230ac5850c29307e27497548c9b0d9c32642d58e460b52601c037183d1ede2018c9e8f6b1b2c601465389761ed2327c7870f6d192e10b94288167193c325865303161602058c0b3016131962998c648797159c1e546998d9a1a623a7c7810e9d4c861d5942c8bab07042ea4bb58d9a2ed298bc1bd2c9d39d60378e74a6030c1cb9c52f785f25c3243cc5b110f1234629892372b822342978cabb05f2297a096c12d07e647ba977c33114854ba68b68e7ea59f39d400252cd8db210a2965c43709794806b8788388c9b15b42be864c9fbb0d9c1b48fdc9487290c90052c985f2052a95ec0771c094ab600983a8a54f0ccc59b905ca54b0cb4ac4828b22c1331e17e8cc6a40b45849b44f4985fe3d224b5c46712d53e56902875e996f0c940608f9508792eee03b807917765d9c65b528980ee0a7c08752858ca652a27cec6cf23aa440c9644f319e624f4a7b4c2ff1f390d2636884cf054e0d2243ac46710ea44a2798d33f0a813c8e21e818a8d1f3d9c7038f691e623c8c76a8e91006616543475269860251828eec2ff23b90a6614c8c3692ef0bfc17d8ca08c9b19341b48977031549769488b88a4b713ec0b25255895212ec37e444d8bca135422652538d46598a30dc5210c3517062e09106a49b5b9c5904f7985363de2924c447255149069488b08a47b4ab43395239853e2dda8eec2fb185504a6094832523b948d6110900ca43359fc5f251818e02460438252038b9e0eda8fcd587106d477e3159462a36714548d1c44724d146763138260a3271b6419794b286530ca48e1518da51218748dc4329865212ec96d42d5865204a416a487190e2504a8b0c66503164632880d1c526990a6614c8b88a1fb0bf407b814aa1bf1c8439e50d983524712869c2ff244d214e92d84a72ee11f7e559807d0fbe) (q (ReplayFast.packedGroup 6 0x150e7db8e6708060b140dc8fe708b303141138ef883cf16dc0f3925e86770cec2a1833b0cd2116483b906d0d0641e42f785d11f6e160c831804b2556022c0f4865e8ba3077c04545839d6a44dc0da808a88b33ad419d845920ee150e346906c88b319a4001853920da1a4434190790a86109c22c45438bde41c42d88e670a86418c8ae8fb71e02581c44087ec8a8716c42c283ad0ba24e5a21ac13b042e54ec9d9852529a10afe0498091057d0cee001853913f10afe91a8ef884b7100c836824b8792418a121c2271fcd07ee1139079182e3f9a0b5c1bb20e1000e001816b0486092c0fd868d2b7107ee11f85191a8a022c733866902460ab483b8b7704b63f9c10e900d057e44e40fd42bf9e021a44836425b83723edc89d81428497096c9e1824a84b707fc806851902460ab46d18da704b6085c6098eb502863edc04981f5101644d415f8e670116539426880610a9e3f9c1ea83c920e2418c0dd8186857f0ab40ff900d1d6a024c0fa880b226a085c7db8c03018a41c477c96fd04560ba212dd00d20ee150c405880f226a210c3de825b0756086c75a87b722be418a12dc08b1cce096c7db8591006e1e8a12dd15d1d6a418c04980330806029a121c24304b50a6622780c283f7418c0fd8eb484b7000c0b58241222606d428c82ad04b60a6459f97371b4e368c09182bf167e417411d89ef0c6a41dc0da85e920e20cec83c8223220e0b2c2b98902867719ac2d88c3905fe174a15fc72322290a66af6823b1b46369c4f7863520ee263c0918299034e0afcb028d8d121a194c71142bf84ce1e9a14cc51909a656e414c81d303d607740f48fe720e23edc733888f0ff61fbc6014299abda417411d8da31b4e27bc31a9077131e048c82282991df210d4113822f18ca3f9c83c87250e4e09b439e8c390cd641c214cd5ed024602a414c8c650e4a1c9c39e8705096e110c111890305950a6621381b509fa10cc1689079043a17bc7f3889328da19ac3fd90710fde07b40f08e672c0e3eda12dc22b045a089410f8ef920f23f9c80685f528da025caed400384b60cec0b5812305320c8407f920f2bda193412182bf047e57b413382ad1b46369c11382211fce403436885e509aa1bf4838927522c6388c7db85830376000a14cc29904b70cec0b5825b28a2191a3d3c1e903ba07ac0e98e671f6e41c47f3858b0b664c8a12dc16b0676096c3238123064a03040ff86270f4d0cee49e833a92972a5c14d8c36927b09149ce4931a1ea27ea19dc16b04b608f49ce425b9b46369c4f7897282d705ac19d816b04b624c449e832b20ba09144a58c9105f631224a5c23f17a924f614c825a8627144442b4299847e090c1228bd50532491a15fc2bf0116399c03b8312926305ac046825a857f022c53682bf1ccd247eb429070916f418c9ab8eb484b705ac12d833b82d23daa12dc64702d641b43a7833b1b461184b468c592cf63dac54b88b720ba055c932891f19de328414d935d2392411467687090dc2096a48fc6c119221c547ca48b792ee33bc17b8cc48e9f04741b0464788ba41b219dc1671ed505ae0b5874f273a14646a2833b04ce191c48f88b72b725d9c227808b1cce24f403c807717762ec45d98931173524f60458e67127a4ccc03d932714d24314533493d95a649a45564931a9021264b8048b78a323514bb3808b116e399c55e807b14c9247e28c8d452ece23e60458e67068f0d1c529807b148d191e19d958527390d1e03b8afc86770cec9538b11068d0cee9ce85191a8a19a43ad865520f255a419d864706761954ab482f50aaa23e412188b691f32af455f8a9f2b5e2b0219dc6552ad20bd42698555123e0cec5278b2f167603d4bac433b8316195447c89312d6a0cec9a98b3316aa0a5c07a87d8926324c4913893c86774d3cb5a972326a61a8c14b833b106620d443791d72b3e2d6c6058b3491f34d3c52a88f914ba1444b5a972326a61a8c14b959a923f19549a786cd09a615540c58a5116622d2459c8939168e2d4445b80f50a225c8cb3686a3052e4fdc98991f4916f022c5d28e668c8f0bd4115821f044a0cf477c900d1fce20c402d80970bea16d488e8647116e22d489f82c1034a4cec0fe474f848a05aa189c079176d0afe03d8ace82d705ac15f939d12962ae4189874e923b03c4506474f8e9e348c0788a0d2bf11d3e3a78abb0602348a3a7c2f91a450c4e18984d30a2e1d3c6259217052e0a7c4e08b8b138648ba3a7c91f123a1d3a189d34f0a2e358431d831324352ae661f894b15722b5c62f4b11866651d482e4ad7860e348a55cd2dd0d9a134c6d3975d13521d3a4a5cb1d12962cb458d82fb1a45252e58e851724364d3c6b0863b062625244a5874e86270bd41894a0d82324b221a3cb5306662cc4a3c905c86270cf4a8b92d2857f4f0c15f8313068d126e9518c3886270c4c82e9535164d0d1e7b58b272a9a0d1a1adc313054a0d6a1b7c2291fcd06060c08502857f0dbc0b5c49b057e05ac7b549738c6a305483b416b82d641b4366897308b927e6230906c8c13275c5f791a089370afc9ce849b0c122ca49ce8b21167a2caa304c5190c1227e417c8c4a93f3312c82e8a99242e0a6c56b4609941a2cf455c82f505f218244fb89f90db254e4b598665052e33941a091e110612ae682e8b11157203c419e8831253e3394ace8cd9065a) (ReplayFast.packedGroup 6 0x20d441b91d70f8e2d3c66c807923ea032c0778946969f0d0441a91d71062432c17d8715248637cc24e848d021e47aca944b4999ca1c548e491eb19792d1e1cc8b4910620cf417a82fb168d2d2686593ed072e0bd45a3d6af19492d165978aef0f2e0b5c67887871a662cfe38a8b3da39247ac61c4b2f8f0e2ccc5974b3980f23842599c2e700e92cbe64b8b1185ae2c3e626926916552bbe3c88a9a8aaf297457785190a620b5c61496a115c218ec22383ef249246cc2558c130aad2b3613f8acc956f293c55b8c2915612bf608c83070a5a1c2c16b9259298a1f8c46d8857239a58ea572d1eb19492b5e2888c7095a72d44a408cce959f38147978f56957314640b493a10952154254fc51902d24ac42a84a7f9dca031474e4a6d9e12031476242819d4e031477641fb850207ea533c0d704b927e631c8d9093df419472f83ad20bd1a8692886a121990496291957481f303e4092498f823a5e0a4bbc36706d23c8a4b9c4b90b8d24f600e8b0e9207005c12e419d879e012c2f5819d289a0f2a467c523250122be2928893912604ea456c5a12d3922a608e94ce871b011c1c648958c524632449c143023a05b2424c8491c0d223e25d962891030eac23048499d22031476a47cb80be234a3dfc6e70df65d2c931808a8f6f1e9c3aa475989da1d62357c6cd0d5e4d323d3c4ed25fd13be277935e8ddf4d3c116921a8dbf013409d469180f22982341c333047119fe2d5805122d20924467467d8126150a250c4a10cfa06ec0e08e1e8cfb3ecc73081b91fc519ee2338ae48cbf1bbc25e449f893e02bcb23465399ce2d2a2eac5372e51174e95c910a85934ae40b2426585921a7c13245a591720a422c1c0510845116636882aa80cb030c0329166871b49b404243738ea257ac970436f825e529a19dc11f01d9019603280c284b705640b6424ba2aa22520cacba514c900e61d5845a80670eac1c640038066000c2e9800307f6096c019824b042e065473396dd20e208a401c8fe68497096c019800307f63edc12581b50676399c1148fe7037641c436f83ab079e418c2d280450b2e0dcc80688490f7e125475a433b9f6e06e41b7424b9f6e00cc12d800307f6092c73385a5201a3ad401e84950f7644d485c81870b16418c83881ed079e1b7a125d06d1f6e00cc00183fb082a418c75a85970b4a403424a93b728b100ce836825b0676399c01981b5000641dc75a83fb045e088c77c900d0122522440787bd228200fc125808a8067096c83b803320e208a47f385b304523f9c1178ef904465bc4806433b9d6a160c117825a807300e48314033a0ee096c001867f0b6e3ad42ea8a7f08b2096c111900d0126000c1fd8033067517560018eb520ee0fec7db85a52dda40322d2c22304b5116673381e7079e107a15fc0450b49096e00183fb04b60afc0ca8e670ca641c422c8fe70072175222cc25b057e065473384591d69194e12d82bf042e5b72325c03d290d191e0f682828c2b12549db9456857f096c7db800307f63ad415f803d014e1eec2d285d5a0c6174e20a906c8b4b44d4ae644358bea5ba424a425ba0f241dc00183fb04b641c430a88a9115a455442184350b4a399c0ef80490ba640343e7953d1df1174e0ef976d041a16a42d5907b20c645bc89d8f1a8b4b41e400183fb0c2a22bc3de88a9224616944478fe68b4b000c1fd821d201a3ad40498033014d10d683c800307f61854454915522463edc21a900d0f9e3be41138fe70376225224ac03d228110d600183fb0c2a22b489a8fb7043a3f9c0dd96d71d69096e83b825b26d63ad400183fb006610d40f0820d22b110d6b75900c86771254053425ba0ee096c73381ed20da0a0e1ea808a84b73edc2c890790506403412d80370b22089c32342838b22087412dcfe703725122121c0010341079e1ea867d03cd082ea1f941a83f70a0c25e40e38d220f54230400381c6418c001820b0675000e071906303f6000c10b90fe83f7000c7db8eb503f6399a001c0e320c60cec001820b879241b2001d07701c6418c75a833b0416399c1d580030a7241b41e390710b0a090c77c899d20f219ac2ea8fe703a2457a121c0c51d69082e7db8e670756000c29c906d078e41c478080c51df2267483c866b27e5038e10580e3048641dc0cac5a5042e0652121c0e306760eac75a825b20da0f5483887b7108e22bc2c780030a72150c30a809120f2267477c420b9d6a0cec071843520ee0afc7db80030a72368c6d3906d0d1a0f041ea845d20e2082c80685d320f2192c32981bb0485194e2fa945b030d192e83c85971d6a00fc323cef90f9e18ce40591350f45174e4ce82291df23f9c0dd85d18aba1fb40c3420b842255ac4f7822329d2082a2a1c03f228e0dca21ac03f0756096c3db88490f7e0afc05340e39cce3ad401f833b000614e46d18da70a86174410b85a50cf6174c346953b0c6610d429289ef0bf217ec609875308ba04bc325912d2a423c6c1139045205a3f9c08293170f96038a2e9c2170ba517467338eb5007e0cec1d5907708061edc42487bf0ba1174e1b596dd07b9174606280a71df2024c91a45439cce3ad419d83ab1f6e150c83b81fb83f641b22c1c0c51df107ee15f80030a7207ec8388c030fda45540628ef9133a088483c946f201907ee34680030a721664a58900d018a117477c843903f5))) (q (ReplayFast.packedGroup 6 0x18c88845b9823a16e4011972c8b730474b96893d0026008402e85d28a574bf420e43f5823214aa148c511194624ac40484df11c21ce210cccd1267a332203ec8650f221e1c10c8135026205a42a5854d102a01f42dc879705ae183c14882e712de146429883f510ea31749bd8a0c87eb25bc62f8289235a317414b957b18a618444bf88db21961d8495b863b0d822834a9b96510e065bf41fa8c13095610ea506ce77020a3c724b7caab159625bc564460f85220b9c40a8797043204d409881690a96153428c85b90a622a3459883ef2346107430791d30d6632d2307cc5d18be30fc58e8a0d18ad0a2662f91ad174e2aca10cc787102a16e43cb8c5b0b722054144821905224c2c16b82f105ce317462f936f18a62fc446d90cb269230b210cc8150b721e5c62d878705220a2440a82f10b7231742dc881518be16e440a937b102a16e410c82e7235a183a4b7c96f14a12ef6abd8d0116a633446848bb78a2204642484b3198be31745d38a8c851320542dc87970f0e1e441488c5b05ce134cae09237051247ac62e8c5f2af62a3462a8c5109ba30b2144c2e718be0a245988ab285130a245d3d57b032a46b43b088f30c322b3c5a58c2119952b3e61f89bb16390a265658c9d05112ace68a8b51029a341a144cacb15561c54144496fa98a2afc46d8bf0921f18fc43f484f8b9e213c559407d8f0e01f4432c5b90f2e036640a8c5a80fb20542dc8b5f102a036403e879105e647ac605407d8f2201f231bd6f51edd06563208c5480fb0a4406c88150b7201f42a68c0b054e2dfc0028077151901f614882190b72205406c86f705220b9c28c8865054e083c10a807d0c1e06547048ddf1bfe380c707827b045a5bdc3358e26832b065403b807b0c6e48dc55e419595f62eb45d78195029a184491b93c91779183e7b88e111d2e08ac307407d96622344487861112de01f403b92370c6d25be6ef8dff2dda380a487cf2b1c22071c7c348d195f651ec5cc486586662444432823b16fd219610a886482a3315c61f8c2d18a23154260811902a121967b78e09038e3c92148c8150b722f5206ccca10522036231bd35b15910a460b4822b1c0a3a3c0628ed281b316e440a8b5f0f2220542dc8c5f102a16e462e8ca1102a03642dc854d05e60a444328637209d219617a861110ca2afc0a6822d04562edc67e910919ed0a462a688150a3216e431b83fb05ea413c8d1821f042a3294528814d1581036640a85b918ba20542dc8ca10a325d3c06c957b0c6e146409e80dd102a16e417982f5183a1844148886519922afc08c80f124221234868429185ea48dc2238cc50513294455e8ac1051202bc24e890e85132aac528811912dd036640a85b905e603645648e0500ee08ec5d640d9902a328419985192e9e18dc40a82f3023e04cc27f84fb02261b4417a88150b72307430888d123a61ba406c8289044a0a42144c2f505123334567823b174d234636884d30a3214c46299237088e108c66688d1097a450c13187030ae64ab4b4d4ccd81de48dc223896f198b08ec5d28e0492df294455e8ac10c8225ba650c8150b722d7c65088150b72317cb57816926de3d4265ac46710ea187c394916c994b394c7568fab200e01dc24a93b72c0d328665088150b72317c8d6904692232444a498cb296632cc468a4ca1902a16e45afc2e717a92cc65af8b50922324445984c9d95560c1c5284c65892e3082598d47916612ede03c8e5297630a7c95e4b5d96ba247466d48dd85f61c2cb938bb082971c2c18080f102960cf426d88dc941b11942878afc928f2edcb938a568c1f031476e45b98c1e14644a3879705ae1e1c64a8a0d02d2047454e8c15189e306c419883510de475c4eb8c79246e47ac636813d0b7230f260dca9d06820cf414d82f52d5e30f2506c60f0f0e0b5c5968a0d1836313a506ca0d01e22a7260dc7870c1e30561738be4981708ec1554bc185ce2aec97895109673184459c460f8c1e0b9c4a382d71782300e0b48dfb26ba2f425f8c61112fd2f0616b8797128e183c1738be1168a2f040f2c2e70e160b5c19e9765106220cc31d911d219621bc58492b7093a1cac0f2814f09b602a4b1d96bf17e12d165a28bc186022c225a2c70b2eca19045ed460f928e183c5a282d717812fbe2b885730e512f060b484d3178257045f789a326ba47aca888c3097df0bd4b5791dc97831c2c5e082fb26ba47ac4b08c3297832a2c622839923d630aa5ddcc31183630ca52bca57183629525dbcab118362aba5d9c99f155d2ec64b08a568c1f2d144a384d305ae183c5b4d4f116b657044d197272a222c825b1d21513ad268e621899f867a1844419886f12fd183ea788b45128e1c2c16b854d16b6183cb938a4b067a5d9441988370c7621bc3e393bb1642587cb5f8b1f0c7b02a4b0e460fa9e21c2c5458b1b1346267c078833d2eca052c41888330c7a18fc26d8115022e432c43792b72c761b0c307801100092d6ea78870b169e2584b938b22969f2c6c6148c44968b251c3cb870b05ae2d1459ecb3d15312d164a38797165f2ca4b938c4a95df4474572ca991652308462549478f222ccc5978aef168a1e1c64b811d02d2146416b8b4716924f244a3829b053e2b9417d8715067a20c441a90cb23ae1d7c24e8b4f24fa465a5a7cbb9252232d24a3c1690a322d1c5a493c90682) (q (ReplayFast.packedGroup 6 0x2d7c5de42df80fa56e433484d32aca305464b8b2d189e565422a4151922201f4adc844f0a3235142698553026a559409882d716be0b7c288815123a61a8c1c888db223a2b3c62a415185be14448d68b1d0b72182c4b085e702a125865d2808b12c224bc19986d113a90b7e5698b511a0e333c24c82de922324444b8c23f05e525860458e6f00ee24f603c8b80925f39cc6f384031d05244603e84d30a325594173807d1a8a0b5c03a870b23922c241808bd12ece0c7c0458b77022239ba485c1bb1c7521a643484d3026201f416b890b2aca0bac55f8ad914aa49a4557490b90d2134c098807d05ae55941758c531642237648e8c4290d304c4548886905ae01f409884d318ee314cadc956511ba113c63c807d2aca04c463a8b212e4e0c040f28c4291bb31e438591c918c22c846378911186121a616b807d0262134c63b8c530a3255946a2959d10d231e45ad8c7490d304c463c84d300fa5594098879b18e9115622a8c9490c33c54ba38f9090a70e549bf950910d2127447892b6909f13248c54455889e320a10cd1e10f861e82098c81504322a3409882898e560bc403a413184320a24098807d2b72111c16b84550aae183c08c82f92b862a4a307c6cd03162ac448591e110620d0419e829705ea10222abc07d09a65594525445584320a24429813180fa134cab295b9088e0b5c0988a9b08aa155c57192691561155e61480af25e2538455d445594be2374527413180fa134cab295b9088e19a417381310f362a72098c07d0a2a154c09895650aae2bca144c2190c8a2a62127c32d1485086610c824f08aa01f487095b909a6111c14482eb18a2183c03c8b1d18aa19a4506428980fa134cadc84470432093c8708c510512183e3668b1d0c031a0c62a428980fa115412782192b72111c5af8288849f086422a86010c1e1b3403e95b9088e0b5c427891d0ca6093c622819f1865213e03e95b9088e062c16b885316462c6c496819516325accabe82a70c76213c57a485380fa1fe2307c07d2b72111c33482d710a60bac430891d0c1e2382430c8e116362c8ca78871512c1214e03e95b9088e134c16b88530ca62184497879b16b524be6418c3d12231b443414861992e30a4640485380fa56e422382d710c2214c5ad8b2c90c301f4adc844716561e6c596485396ea2d9c4b88b428c03115410c860100fa438416b8853123a1fe4620485380fa438458f460180fa56e422390e105ae18041758b5d10a624746148cd490a72d5c4b88b3a8c0301f487082d7163e2474620807d21c256e42238b1f0c0231b43cdc2e705ae2d12300cd1b1852346222ac4550c02086403e95b9088e1b3426990e118d22ca463f8683a60e4654957465381e20bf4bac445580fa180422a91e3094e214c28a877f2b7a13f48c3424f815e478412746018c8a325432282190c022dcc62d82d715de46da300c64505ce2f82272cb371221093e3e1961c843301f4b5b4195853603d417b87d88297345467f8ccf1a22342c68383f516a101f603e814b0f362a3203ec78709ca14643cd892f0f2e134c03e868311ae0654078860102960b5c49e85110c222accabd873911b62394035824f04324f24aa783bd81ba465c6284219aaf6051c5de94c50431093e497893d0a220b5c27286110f36052c559957b0e72239443088db223a065428c872b09a601f434188d701e2051c3008531026204d42348975090a474c1b583bd0dda1b74202867b09c20f9c92c814905ea244432980a90516093c45c493d8c02052c3cd8c528d0706543008797125e052c3cd82d70c0a314c62d861116be16e6abd8c5f0e72236ca628c3e832b1e1c0ca814b0f36139458e879b125e146403e8601029605a42dc93c918be314c79e8c5489cb1e6c3cb814b18b506563c3892f0c0218143cb814b0a321e6c03e82d7163a314c0b485b92792316c3088bd505ce55ec62f8c550e72065427246058a1e2b5a300c92f0e5614643cd807d0a6224f43c384d315fa119c46b86431556021c97980210046018402f91d50dba1b4436583f123a604cc50386011f3a18143414afd8f0e01f449e879702961e6c62b879b029624bc58e851908ca143c62d8c5f15662e9c61f844715f92ace3cd814b16bd2aae1288135246d24be3c8892e941b268c96b8920934726ec88f87a0927b14640b492370b7124be3cd814b18b923563c38c9482971e1c0a5473580be021a0a5c14b05ae1cd446a88e1953a2cb448e8c4e91ab0b9c0a58be48e6b238446a873500fa14640b485b9246e052c16b8c4f18f22d8c60d48e18f2e052c64a47358a3205a403e85b907560b9c39a48d582961e4464b4809a7e2175a0a5c791029514ae10094f482972384404893d02962a2cb938a4a829724f43cb88e110120b5c0a5891d00fa01bc38582d702960bec79f829f052e472426985190a622c645948af50da22d6c5b4833d0a9a5d9441981a70c7621bc4978bf111aa2c84b0f83ef0a55052e269851905ae2c6c1808c4b0c1e2da40a589a307de15348d3493d91c2202458848e191c201f428c81690b724c349e4923705ae24f49ae930b177524f63858b3c91c305a428c807d0b724c349e4880905ae2a6c4708b471691238659f8cf090132ccc3cb880905ce2c2418082e705ae2f840f28b4490cb198ca02480985ce0b5c6018b328c1f2d3c625405f80be) (ReplayFast.packedGroup 6 0x4c3c0a04911898e01dc94648efa3524efc12e48e5a86640ca470c39f0746116a46ececb0e5e3b3a446d51d124503de07b830911de4792104c2092a3121c626380f123b242fa436cfcb17e121a696a888890a71a8c10a484d8bee199a3fccc9523f630e23efd5f10a7d1f6619095ec8f6b01ec901479ba10e0ac480f473b80ee1592369c06f0ac9001e38b877d269e1d4c00386fe8c9b15fc32646998e321ed2329c07d28fd04b6013812c8c6713243ef460f8d9e48c218dc31b0d31180603e950e8bb3142479845b983722792282c1d510d5121639e8702817b03040c580bc88ab1c9c9c84219860208621fed2c124850a260548992849f236c6ae88e4843320c4446911d2196136c26c94c2842b142c438419f8a16067a107c24f0922062a0cfd36327ed0546232850f10ad04c6197850480fb2054144813100fa083c10c84d3033e314c22a81512182317462d86110d9a134c4ea8c57272a425a107c07d026256e422a821908b6134c0a88519269604d436688a5090a474caa783650d66006432c934d2ad2440427e83a32dc5067e1078131033e18141fe81510d9a01f410c84d313aa56e422a845b2182146410a8a990c223b2c6ea909713e20ffc6dd89d729be236a248c6652af9085610781311521083e0cf83fd02a21b3403e821909a604c44ea95b908aa116c8608519269604d424885b90c12184478f8ecb1baa425c01d80a313e20bcc107821520463f3c0fa85970c6516e603e81312b72116c0a88c69190e01e41b696c50cca312cabe91a118721f9414d8d3e89230ff403e813102a20b5c3fc88dc833f2a6c1fe821902a201f416b80f1138a31ac4e386531876067c62682f92d921f621fec13100fa134cab282191656054436689d508aa43045908b290c225b9c84b42198a3205449a5813505ae01f409895b908aa567410c84d318ba0ff424891d30d9a12141e387050a620ee433d80ef0d4622940c586010a22183c30885b914061762307c2d700fa04c40a884d32b7214649a584552b3a086462e86cd07fa124409a848507720f1c38291d3114a062c50485d88c03054436682d700fa04c4adc851926961154ace821909a631741fe8491026a12141dc83c70e0a474c452818b13fe1762248c60518a62a340c586cd01e2316c308860118aa02bc1f392eb0e121c8c98f960d0921180607886cd12b21a8c62a85b9815e47841f388db25d61c2439d43fd80fa134cab28b1d043308641fe85b90a3201f4ace818b0262134c0a8845521820b5cb6282f31522571c308860f2b2a0be4357823b122a422c71c975684330ff42dc851900fa5674098815108aa1b3416b96c505e623743008609188a086411d93808c03312caca8c7e8aab07a438243fd8b72146403e959d031604c4269815108aa559416b96c505e6292c59083fd0d462ca42aa829f04762bd22aad50729fd0ff64ac93730aaa172414b894107fa25222dcc51900fa56740a8934b026a56e426986cd05ae16e4452848523a60f1c1dc86010d9a134c382829703165b142ec8a31131227da300c1510d9a01f426987050a324d2c09a91d3114a062cab2894d0bb31b348c78a43269a440471c90d90b8d16e654d85b90a3201f4ace815102621b34b628c7701e232246408c4d0a1a0f9c057811914524baa2dcc07d09a65594595455592b24dcc2f088df0bd238e222ac51902a201f426995651a8a11542698555163a2a3436685578c02314222ac1510aaa062c03e85191a8a4d2c09a84d30d9a04c422a88a523a6553c35980190bb245cc3698705233e092471c445580fa14646a281512b72134cab2813108aa18142dc855503161b345258a93151e24145488557152916e603e815109a6559428c8d4508aa01f40a886cd2b7214642aa8d450262134cab285b90f3601f40a886cd2b7214642aa8d450262134cab285b901e221340c582d70d0626dc5ed96db05ce1c149cc8c44909b318caca83e7015e4bb4620479b8aaa062c4968b23164a2c7c92680792db6130caf38959109a1a8c49845b998c22c843418c6e88ab155436684d308a9155e1b684c12db64784436895888ab2cac6358c810d062a6a1fec6112ba20d021c8c6111505054640a815085bf483c8ce4151851205420f2c3932a1105460a88869072201f4269956505ae0b7c0f28af315e22f0454341e587220b7c0f28a9a85bf01f4269956502620b5c5638bd505ce25ba0f2c07d09a6559409882d705be0ff418081e515325c9c5d941e58602134c0f243fd94b62fc4308935d11c6239c52688c310761b44339919506810b7e03e84d32aca04c416b83fd05be2adc4a38ade87fb295c52d439180fa56e422784d32aca0e445658af315c6297caca9596872301f4adc844f0a323514269956507220ff455e8a511582214c5af8c9c87fb01f4adc844f0a3235142ab830107fa0b9c54983012b2a214c55643fd94f2214c53e439194ba2b245688ae1060202bc94f83950f8654243c18aa92ece29ba0a8c86902a201f4269956505ae0e445ea82e718ba144458e8c5b0c2216e21c8c4d300fa559416b839117ca0b9c470439182a201f4269956505ae0e4458794f1133e2cba1d8c3fd07610e46173807d09a6559403a8b0906020b7c0f2c2e700fa55940f28be085bf0b9c03e84d32aca1e6c5f0415182a201f4adc844f09a6559409882df1a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a44b48f491a9a2f42058c8692881010e2f180b1008637ec1358bd500ea12fc283853f110a432c08b8a7529c60c6208bc5e30162010c6fd87dc8087010c58440b18162010c5848075097e141c29f88852196490c08e85e326122f42058c0750086178c1358bd5161a047453b879726122f9a021c0750a0e4ce45e98075097e141c1358bd50a7e221c87a8e790bc6010c38587130e222f8c94d80dd100e11d4351835f0b2647443c789670d522f8448788cc808701d425f8507124e2f441358bd5060201d410c967900ea12fc283826b17aa14fc44290cb0602010c35180b112d21d7c3608e790c764b9c0548219067e048c7ee8bd5063e11545bc86d52a361212058c26b17aa01d410c8301054e179a021c26b17aa0c0403a84bf0a0e14fc44290cb0ebe1b0c36284990ffa045408b88892496221c43790f525ce39e42f18ceb08e60374021929b17c61ccc4b385ef0b1e0d7c25f9295016221ec02b88b50c9219ac22783b510f91f9e18f88c51c45178e53985e30fbb01d41358bd517a21e5e25f85070a7e224441d82ff157918d65bb829f00ea5d4c03b833f17ce043c17a80ef0f2e4b6a2f1c0750a0e18d42f193391611178e2f18bd28c6b178c31a479996ee03fc5ea8a77053e0cfc17a95670f2f02a455b463580ea12fc283853f112220ec1358bd517a60bec94885e796ee0f8c19f45e38bc629cc90780a900ea12fc283853f11221f249488ab68bc701d4135852d8a7205b2135c46f066a0b6c1358a72889f12fc28387dc84d701d4283826b26722f4c171824116ee01dcbaf887084d709ac18a8b088633514c5f1426b97a201d425f8507124e09ac5844313957e1cca135c26b062628f45f14313862622148658bd10d8e4b9431d831926ea29f4320879886332f44189888923ae01d4120975316ed0c4e864807484d709ac189824518010c4e1898bd084d701d42278be720ae2c2c08e831904d5113e2278be30e160c4c03a84bf0a0e24a429f8b0d110a0474865815d1ee62ff2227c31300ea1494177892928462c32189c6c700ea12fc283830527dd09aea6b815d0152562c5f6411196ee022c0888e1680eb2f7c03a8f448157146403e940e80eb29cc5ef8ad315ae02ac03a97270a3201f4a078bd2815702ac5ef854d089d02ae5ef8ad300ea1c2c0558ade83cb08b464f40ab97be2b4c56b81e517c22b5c5698c2917b6178c56b8ad317be01d4b93807d015609ac4be897917f247b49bc92c7119d09ae56b80f115a60c045ef826b029e02a4b1a910d0c7612e4b989605247109ae56b8ad306022f7c03a870b223a1fac41888f5067e1d8414f863b16ee4aa425c96048157178c56b8ad317be01d4b9386d103ca0c04385852d0e5601f431a80ab2c8e1f8c3f3911d0fd61f1c41888f5067e1d8495b8297053e18ec31f849316ee09ac18984b9087613f427f85e7063e088416845e7ac3a2fe2189c1a704560a4a135cb770da2110421f84b907ca179c9a3811706262fea055cbdf15a62b5c0f280750e5618d4b938335015202ac3ff863b0c7e110421f84b904d6179e368826716ee0a9c0d3934717f644c4308901b2baa3fc22f1cad715a62f7c03a80f106021c2c2f185e70f2e053c05491090c761ffe86788bd256a2f623cbc39d09a601d4385851900fa44743f5883111ea0cfc3b0829f0c762ddc21d91890bd213fc1ec87070285179e875961f015218ec5c996468bc72b5c5698c2917b5113e56b8bdf15a6079426980750e160cd428c854f089e112c67985e31832592461c45e398523d245f6444f97be2b5c56980750e16113c2f18c0917a1178e7a48be8889f2f7c26985190a9e2b5c56981e5060201d4395844f088e18d42f18c07181a1844304908b063e2fe22f1cbdf15a62b5c36884d301e20c0403a807d2e4e304414b829f0e0a2ddc2ee85e317a625a44b69276889f2b4c56b8bdf09a607943688bdb18521a0c60641e589a60c0428c85310f2e1914962844f1a8a292436885e716ee022c3ff80f1263a0a7c6a48e6f1cba09f425e8bd903ca2f6a3ffcb7714fa04443ff4a498602051c5778a4914f629f4ad68a7895df2bbc5f58bed262a2fa2577c07515c71c2c7a44ad797be5dac56b8b0895bf3d245e84ad797be01f428c93fc95a72f945398ad317aa2f7c56b81692d8a01d456f8b092a2a2f4a56fc297053625a44b696b317a12b5e28c934a95a720545ef4a3d8a4a28f2568cf110e5e3c3a567cab306812b1e9008340957f1a8c397923c957b0a6c19f4abba1ba46948bd4ab793262dda559c8311072218c8d8945e955f1c0ca458b7684ff09fc13c82ca95573a040dc8ff8955319ac8504a878a9a2842541c3f10841093e285870b049e1cca52fc4eb2bc1296eaf28641117a19b252bd23f08850dce10b8372927b24f453043598d9e0d62528c497293d293663f959d18d128c628e957294532dec57a92a316f928369289408941313648e04a03abae591a4ffc1b500ee2e724fbd0dd26b11b5e14586d693e3037496a49e581c2037c3d2499f9fbe38ec0e18fa093133f2482881b71fe91f7630887dd283525d629793c1293d25be2ee966092c30d9c1b283d8824f258425c83a5024d2586877844309fe0b224a6c6cf09aa594a4a4c1b71c51251e7e6905303863a024a0d22525c924c6391812b05a1248e30e90cd23aa2e4248ac11d0f12) (ReplayFast.packedGroup 6 0xa3610d8105098e094c44282a5051a26d2152d0cb223a0d9400d802d0052008ca258525068a28144f991a1128a5df4b1194b913b61c2473d8a38851b0a34bc78a36851b259426382531116230c44887c9110e21bc08283650c2209ac339866f0b9218ec7ee80a901961e2c11e426b831614cc1b28369299a1a8c39987090e1e281c09189a4848b062c1b283690a464e6a082c21b135a270c26a84cf0436062c1b3810502da08f41228a1b2192222c461826b1f3e182c4bd866e84d7006c016857f2cf602f44bb4245899e135411e821b020a05b400d8023010e12a4003836500f20914b3d8e7106da26d2122c57f06ca006c01685231f3e35acb11860b048a02f40c583690af215f41b384432ace0bd43b8922705c21ca2122c07903160da41b390c90aca222c05488c31792110a11ec18b06d20d9c50c8a3300f2430c2b2888b0152230c22189770c761184337860b1f3d041600d802309aa021c267800706ca041450c80792ac2382c70686f908c22ec41fd8f9f06ee085c6ff41058036008c26a8087047a1a8c37586f32ac2385c7ae8a1b020a201a11ec4cf2cb2006c01184d5010e0d9443086f9047a08c46fb423d847a11c4b9f8f52847b38547ad421b847a001a0ebc22b0abd058e03e9310826740c4003411785e2001a088c977045e380204dc2f1138d01d60c584490cae3802021c21b000f045c003804317ca29cc03a833505e6486c099829b065a2f4203ac075000e29cc263804317ca1b3408b8bd312da25a416b8bd505de1e241228be305b6067c351809b054a5d8418b86ff0222075c6c6409b800e0bbc5f18bd300862f9403a8bd114162c248e3831d02c6299c04d4245800e0bbc5f180752826221488e82d70d9a1e2412286a3033e08544bc897d09c61c243d7877523ee2f9c17a9283161909163c484cf000e0d3491641338efa149400382d700ea14d438b86cd24364d3c17a915117ba119c35c84872896133c452867501d604cc37e874308224ca42f28620822f010c5f2824500ea001c1758be30a161c8c366811716110916539800705d62f8c1718bd505ae01d42639413112220ec1a0978b05362ddc9488bd0800f001c5394117ad025a0c5ed40b18a3e0c6a003c04317ca001c18880070162048c90980750a7205b41228bdd0282432429285231116230c08b4245800e02c403a8539242605b4146411797c6569c31d8bd92b764ad45f040078162001c5ea8117048a0b6c3c4835a848b02c40038bd5022e147c3c686d9062e1e2426782a511ee4c9445283590516196c535400780862f945e9826b0162001c1228891107649042f3431b8e2e1df49114007816201d426380f1114e5c2440c85e717c6447444282a7219248cc003426b84d60be45e9426b84d62c2408b80b1063601d42638253112220ec1a082d924c22f8a18dc31b016109ae0588043180a2c34135831b852e0a7c9a8919284d702c40218c05048a224441d834124c24152122d0c300e902c60588bd517a20914135831b05fa0bdc586431b81622f445ea829b00ea0bb62638f5e84d7045c19380750a7202c4122816d17aa2f44263921b17c6504c44491d72ebe4e4a122c117048a5bfc5e880f500ea131c0588bd505362f8ca09888923ae043c037939301ba22443e4883b048a045c19882ad023a0d8429c86cd14822104ab384b90286148c22e826b2e0618d2135c075131a2f5a122c11701622f545e892b300ea2f8c9048bd28163045c0588245122a2c22058c04317ca02c45e882ed17ba02c403a826b17a50bb603a90c9110a447499d8043180a01d4992893317fa0aa631d8430848b02c403a84c700864cbc1228bf517ce04641768beb2c2a4c945f6426b94162f8c35c939e848b0cd416d8075098e010c1298885111244748eb933b061a30144be897916ee133c154831a822f010c5f240b1950a010e539826b00ea095c07884c70162045c0218bdd17a20e1c5f1850b28264ce44448bd323ae4ef406e8241263a0422058c26b00862f7403a8bd504320c0453982571ad20c2c479875f0ec225a44b68bd10d8218ec2f382a701621a8c35d92330d662f8c4ec8d4302260b5c82a831f08aa1f9c0d38e230e7a25ca058cbd504d601d410c830114e6179c12b8bd100862f74267851f299a46fc8c4836b01ba02c45eb4117822e2c241228be3022e010c5ee875b00ea14e40b683872caa363c5e8424580ea1d6c395850b0e160d245ea83b50d460d2c1c890bf110e21bc12293770e650e4603a850b0e1629ec26b888710de09141c88732876b010c5ee851f099e46fc06e834917aa01d42858a7310e201dc1208b76869301d408b91ce863306b4b01428d8a3e503a135cb09022f29cc08b804317ba25a40aec167023a05740c596f8822f045c0218bdd04d62f8c5e986b92896047429b851f08ce35c46ab871d0f1e4e2a135cbd500ea131c395870b2826221444890cb0f92538c13586a3042a41545e8920f01fe02a4b028ab684d701d4263941311221f2441d872b00862f742678bd5023a147c3ad8539299a46fc1b2804f01d209ac07f83490f3237ec19081352bda4d52135c075098e504c44290cb29c62f4208bcbd500ea131c0218bdd0eb614e4156871505f6133c08b8be320aa142c146821503c61b04351829707c62abc380411780862f7438a8bd5023a512c2438365009e)) (q (ReplayFast.packedGroup 6 0xa6ca8a8c932656194a11ec0b3191a08f43c88c92847b02cc64688d5153208f462d4241a23a0c7c572423d8eb61c2c11e831f2ef6312a11ecc951e9230e2084c1230a3201f40a140d99532042464a830101b2001c19f829f04762e2a118c629000d042600d80b3191a01f44e0875b02121e54329928f252e2ffc8be41098212324c11e8231189508f600d80d9016632344e082d908120a5c19c42318e46082e8158006821302cc64682f92d8a312a06cc0b3191a01f406c82f50222316c0848c95041605a459482fd05f230e462595a704465522105c0d90222316c0848c9505ea02cc4aa8c8c821302cc64682ff060230e48f58b2881b302cc646851901b201f4418911d02062ca454c87a924b1040e28c807d02d24f6a06cc0b3191a036454c801b0166323406e883523ae20c4865911d1382040c14b829b1872062c59480f1293e4964b238c4b09c60c8c64a966b0ebe18ec2468109015202cc6468079015e31a48748c7e831702cc0148c8c820703740598c8d0206312c0c596c51929062e62580b3191a082c59496bd0315082e41a91d71062432c88e925925be48aa0c5c75b1062432c0598c8d18721fe49a48b292d76324a081c0b3191a20c488e91a100522ca2059c0b3192a082c594818b18b62a640818c4b05f61c547a48c3901fe5a3419592912ace31fc5c580a9053e2acc19f41038316316c0598c9504162ca408e8a99098e0c940818c3905fe3de407a8f490d8e0a6c16b84d90e1214fc16791cb1109040e0598c9504162ca454c84c72522483c5c580a900ee5d8a059ca9901662ca419892b319264a2c44887c9020630e407f92912ace0a245c5410381662ca49598c930316316c54c92090266312a059c18b18b62a644e0810301e2312c40c82f9223a5c244428c932192486c643832d090e133c059418b84622ca40c5964b1925062e1188b2913c22a64263941303162222118ca990462040c6258c3926761f940c5d1d72ea6062a118ca990206312c263820b192a482c6499413110a44744dd932518fd082e0818c4b0416265462d420b8206312c24d820b0206312c1c3947c8417040c62594851925040e0818111866a0442081cc5b0416324c285823102063252118c50b0a72456c63f8007041231d426b967d110a30e497390cf063e02a431d95232055040e39186cd0205082e0a3853902da514a0c5c2411715044610d8c5a82075a0cb408c7e818f435400340b380364d3c366877d0e2e46a499586990cea51148b0409b85ce001a043c01b0ea222b428b84d32d4901d610592b480530474011c16902c5006e00d89bf005200b40c5401b805219340148231043601d44fe890700f2040c28585390036008c043818b06ca05b449d8e0b1c1a21c422480dd296e52b203ac0b3043614e400d8023005208c40438907013601d4326816d2ac224fa03ac907098e040c0599413013622443e480290462086c326818b06d20d9cab680a90a72006c011808706ca05b449f807900ea47b40638e0b12861a242018e108167040c05980290462241c0c5836906ce2894a2188910f92044431e956c8223086c05980290462289448385390036008c04382452ac102ce081850b0a72006c01180290462021c483821b031615f42bf856d0f0a4a1405987231fba55a405482f504b642fc442911d2c8e0444ab0893f13d6057c90489d28207040c29c8029047a006c0118231010e241c0c5836504a6512caee878f2956273c51242538036008c0148231010e241c10d857d0afe15b45228a230f0a02ccab08fdd04b655a211ec18b06ca0d9c61183711489040e00d8023005208c4043818b06ca040c61184491232380433b841a82075e3c4da8103005208f43268944847b241c29c801b004600a4118808704360d9411e807906da382c122c64d02d908f601489b10463062c1b2844c8223193449d4103920e131c014821b0136283c3118a012836221488e8c21068a27a204dc4c706020c2c6b488f30ec218ec7ee80a913ea094a016c5192d8d00a6483818b005a008c04d85190206026c28c818b0a6600a408e81692d762c542344029843600a44d640cd8a9a3a0a014c9c3013603340148006820b1c2c5c9402982220d940c5958f0af215b422381050f2215343178029047a38441188301145e1844522423d8476246a118c18b06d20d9c5018e090152157a014c01b005a00a4011893f12862ce4a7341058aea15b4082893f00f208ec2f5965d124904160828fdd0152272c1808231140504164d8807913960c041168e6e82071b349a587872efe05a42488102819b134c0c5801b00460214043844b0bd2258204dc9c3047a130c4df82531122222c3e488c3019a182c04d866f048a18ec7ee80a92c3a26c2066cf9f013726fc11e84c304a622443e4800704d6041406689b50436184420192bb01ba026c45789c6820b26fc11e84c30a0e0a3431d87df0b9209ac12988910f920414003821b06ca01bc03c93312d0e284c4bb86110152288c064852505e2100cb138892851b09ac4df823d0986094c44887c9020a001c10d83651c023f7423080a90aca1cec064806f266217a44ae86110806258c95d82f101ba22ba135c9bf047a130c129888b11860d94339866f0b9218ec7008fdd2d0e02a4369423d937e131c129888710de0a347cf82450c1608f4bc7850b04d5) (q (ReplayFast.packedGroup 6 0x1ea65c6829f15351e5610d8b1d00fa2c9c3ca8b2b05ae292cb22889110765e2c3ccc23b15e91e5617787948f2f141cb65479594961e543cb966516591e5e58e82d70f2e224441d82eb29e20cf23cbc07d164e131c864853f164a14245908a8128822c7a3cacb1900fa2c9c10d8b1d022e026c5958b1b2412292a3c6c71d05d6362a0c1c03703051e2e2b6867a8eeb01f44a58c588ee70474a6947718d961b3c1b283110ead14ae108823884831e4412040078a56001a310c621000d0dce1b980068e8f4f4400345e78bce001a2bcc579000d04a609480068aeb15d40034743a7b2001a09fc13f000d1cf6a8c80068e2f4cb40034713ace6001a36bd5a9000d1b56489800687c70f8c00346d3a24a001a35fcb9f000d18b6a4c800685d30ba400343118622001a30fc61f000d187630e8006842f085c003418d831a001a106c20d000d084610880068407080c00342018402001a124c249000d08fe11f80068c4b1894003462b8c56001a0c7c18f000d081610280068bff28b400344838c5a001a120c8bb0a26132c03e84870d72512c6c986bf04821d44027871b082a4e0c2ff84828c37186c00346bf80fa3cd435e8e7e8d431c544ba4677aa02001a33ac3b52291174e05e85d28cb3568c0034657ad82001a138c81b05fe09c223ec2f908f91936b1e800687f3140c60983f88c7315b4381463594c601ec55646298a4a1d5a125d1230495006e00d87e68c47006c4fb4621803628c230dc01b1419186600d86d68bff006c49145eb803654aa093c01b024d179e00d86a08bcb006c92245e3803627e22efc01b2839169600d85a48bab006c2ea45d38036174a164c01b0591160600d91008aff006c977457d803655722bcc01b23bd15d600d88948adb006c8ea455f80364d5224fc01b1485126e00d9756840f006c10344938036237a242c01b231d11a600d92b8889b006cb95444980362ed2218c01b2d49106e00d931e8813006c8f743e38036554a1dac01b2a050ec600d88b88723006c2ff438780361cf21bbc01b081104ae00d812a858f006c1634371803647a21b4c01b26550d9e00d865886cb006c928435b803618e21a6c01b0e8d0d2e00d91b88693006c8e241b1803606c21a2c01b229d0c8e00d90f88637006c881431780364412188c01b21990c2e00d8580805f006c0174305803624c2179c94705e607140e38e5c85e748a47d741ff83fe001a178c22300850b9e61c8cb10c2232a2096c01b0a4604b2171c3ab0bd50b8600d84bd0baa055487942db8b42255a16acecf1d7e11c474542a5a04e3c5c238901683030d540c0428d933e1dcc0de8948851715dca5b86be848b35b46b78502848301f42ef423d8056356494c80bc8413006c015971a8223006ca2586b9099e00ac25d80ff243e299c45286fd05561a642ee861b25e900ae10d89a9000e08fc01540d985ae357a015c02b01b209144d0828b05ae57b412082f51392044449687d9120a4f8c4cc411181b2268414582d7000e00ac088857b02f605dc2b7820904790a2e05980d913420914015828b125a09ac4e4886d13660824003428b81b22684122802b02f605f416a89c9120a131c7bc94131332224418f828b10760a5c1a0426b8136090206cc111138a09ac015890524120362135c02b125a0be412282538a160b647fb4245938a044601681110dde00ac4e490571259044601686ef1392044406cc0d91331044648287151e91036607f86d1065657d2016c9a105d60362015c9bd005a1bbc0168787005a01f41208111120a2714015892d2ef62682120c7232c1100ae0158019020605a46c2418b979a001a016c21b005a26a2088c21b135100b64de81111392062c496807d0482241401692c3138a5dec4d0831f282100b6482802d016603c461489b7089626bc608829f0476254a016c5190c8a00b49628457136626dc4829315135d09064cc818b125a5a2c482423d8c5e010a11dc23b000d062e48291eb13323d2438596bb138904464e4817b02fa26f403e82f50596086c08889e7060a0c1c4e891eb127104460bd817d00fa0bd4165830105fe0bec49a91eb1399036638e9608816702cc0c58b2881672a64059811118b608f406c40b38222316c06c80f10166323428c8245192a0c040a38253192609041468c692b3a09ac63f848b015e4a7cb2380070faa1f94944881d17165cdc61c8333224a0a6c8ff428d848202cc64684d30222316c0788245192a0c04264828d18ea50bc24f8c7e851b01e41298c9301663234078807d13820a343f187e521ea492c8eb895123ea321c14b89fb0d46021a146c2531926044462d8245192a0c040a38ae524b247446b8942109b613843518c870c160db443989fa8483094c649811118b602cc64684d301b2051c1228c950d82123424c86c704d630e4634868318fe50bc63a824100f2212c3ea918b12a2321a129c11118b602cc64684d301b2091464a83010e16094c360848d0932124c3638c3904d631a403c868318fe50bc18f8c751896144498082d9298a25d4437897f10960ec2135c11118b603c40598c8d0a32091464a83012b3a438463f950918e9094e1228c950222316c06c80b3191a146418092b7290223cc6258619063e591c61c80af18122932122c0b3191a1e1c26988152aca2a6462d8b29003603640598c8d13820c9c1968c4b1872) (ReplayFast.packedGroup 6 0x2a5c03b8b8900f2319c03982f701b2004403e821b18b22a5c03c8c67016603ec0478c7281f701f4008821b18b2275c08b8c8e81b303642f48111018a3ae40ee81d31d3603ec75041119dfa07740e98ee31dd203ee2c5929d0b66202206ccef3018a3aaa04cc07d0022086c62c8a9723ea319c083810f01ba130c642848704a2323c4eb8c72811f43ac63e839906623242008c09b01b2023c10d80990022317c183801102162a3204cc21b011e036400882d701f61e143be80b318ba044462b84bf1456314c2918a8d00220b5c25f8a2b18a6119428589a71356046407890bf2c622214305860d223a4df40a483e50132108c1b592bb271e02b44f283ec8223142c00882d7099e2a3426380f1217e28ac0cf888918a61a8c8eb91bb077a452207dc21b011e051c03e816d0436023c00880fb24364cd417a915318a9042e2638ca681f703ec05986cd0436023c06c801100560b5c62e850b151a131cb8490bf145658c417a888718a6182c6c0849f21ea148c3d394f7114a0dac06e847518ad03ee366821b0efe25c2047c0d900220b5c10d8117151a3174263870f01f602cc515808f2186085462984cf11121a8ca0b91bb22920dac4f88c5081f700443ca811b011d03662248011822e00443ca82d701b2240448e8a9a81b3045c07d8c4d01b200443ca82d7067a086464b86cd2d06454c64040fb81b20b5c900833c81b7036c01740d980221e5417c811705ae026c4508c4d01b20a9c08540d980221e5404d95fb11420bd406c86650eca1c7c08b82f9189a1b4416b80fb034e042e5be8a8b2c8a44acbc540d98022026c45087952bf6045c17c8c4d0da20bd416b928b112220ec08580d90eca1c7c07d81a716fa5e2c545410b822e313416b8297158d036604d80110f2a0be41548c448023051c04784cf00221b3428f84670a6e00ac046833108524acc1b88135237e1aec35984850afe48143bd86e90dda1c2427e872106921864b26929901b2559c25c85c70352042c35f82e08217147c8df86a305ae1eaca0a8541110e2244437883b0e6e1ea41a040d980560dc409a929900fa500c28f84670a6e02dc0aa823d1576084ca0c88d703e20014967893c8023051c047810b153a026c54582fb01b20042085c4cf00225914443886f022211bc04d82d71ef258dc351810b1336265c2c68c2a82230044263809b023a0b5c627819f24121a8c61e8167229100460088117192d00460088117153500460a3808f01360b5c0088509022204e462687af03c64a443d441398056121c09a80e901d60572088c0ff022e1eba008c2d71ef2026c08e8537066a00ac008851f027212a407f80fd0f5e30c4226809507e604443a08a068273133c16b8f79023a04e463b8c31090e059e09a9308827302540158139026a03a40aec0bd221504e628f84c70a6e121ca5a82510f5e0dac63586d1288201e433d888907264c1208dc02b02ba046c0468c5e823700ac0ae811b022e317208dc02b02ba2a3426382d70e16504c44282152196046c6169243013630fa08dc6a30217147c08e9309026a133c8df409581d61eaa047c7950023026c11a801100e3086c5464011846a0474177801101fe0c5462f832f02ca02a439d917716fd00460b382ef046a0a2410d8c5f066208d43ec90c91112475c1868b7f11221f2461f80f5023a0b5c90d8c5d033e1a8c18e8139002212a426a81650c7a3142008d21b18ba0b5c0cf86a70d4a1a8cb18860b219222248eb830d16fe222c461888510c6221c36689a7135603d423285290a6e00ac9f280b314561834629836118a25c4c2f4829724ce042c039807101be023c0b280a9012a046c00887a50d921eec43b80a70726354425e411b8e1e046c0a883e507d610842228c54812b314462989a7135621e4b108c551b0e10bc216839b012a0042047c4af0972055404743618d46432444491d7249601e450a966f1319023e864888923ae14dcb8985e9052e499c085806f01be0f7c1f0837b06fa10341648503011e16bc1a4431da43631743ec811d05ae431c9ef84a927ca02cc5158c530a4604f406e80ed0216465c0278047052e49bc628416785de08d46238c8b18ae0c743c4831502ce13149fc8f4e85df08d42838c4718ae0bbc18a972106c230d2283c2350a0e0a2418a811d065603fc0b280a90e764a445bf45078a0e08d41b08449843630fa1b0c7d907f90a2610d8c2c846b1f6416b823505120d847bc8c2b186a0bec3cb4361851208d43ec811d00fa0b5c224850721922224448924b10761f7461e8c2b0d9a4acc0468361187602cc6199631033e28ac910978b0c161a8c618829716f6148c8b88c2f2c7201e41ca97168fbb141c16b829b244111261448235186a311c645920925663222144c23515122a2c17b8a950a0e0b5c7fb423585121b4407f87d9023a00ac16b87dd152a141c8649291065622445308165107602a4b65834112120bec14b8a8f153a0a4c26a9261046a2a6c224870f0fbd1f7614487d9023a1f7486488910f92141c07f82d72d96529417a82fb053e0594054961d01fe1b4414b829300560b5c9488235171e2e0497c926109aa112438487a90fbf214c86d47dd81fe0b5cb469291065631ec5c38165053e02a456747d9897e131c54a4289823a311c86488910f922a2c07f929106562df414481648f5f0b5c54d8f791875)))) (q (q (ReplayFast.packedGroup 6 0x465c3eb886f23ae01e4629823f0166317430885110162317c38589850e6630b435186d11cfe1cd49c18e10898b00ac24dc23f04811246193954888b309cc13a823884c309841aa44558da2134c3824143931e050a046c32702461154046442583823e4a1bbc179292a10221b4c3691fa606e47204369838e06ec7154235846a3fac0dc8e6a846b071c11a4367838e06ec71b4347868e3eea1acc1c11e410d1e7cc81c11c410ca617f82fd160d083e1929406834f3f347d081c11c51065637e84590dfd04360df81c91c3103862c485870b0a4252058c8150a3200ac3c386cd041e22942ab820f0f0e1b34058836707461de4070822b1afd02c611f8347041e1acc03e80b108ce14643c395b909a6559401586cd0a6a1094382837712de25341ac860f0b921fc42de82f50ab656c414180ef065255f44c3836901ba13640d3810d18c60c340ca8c32884b1e1c11d82ab0cc255f21b4c369051a29bc52393eb14c50da614f829b15ee2e5c3418b94841f0da41a3820f0ace5ac2107c4910f0e134cab286cd041e5b142b482970936134c62e8c57098a2c7461f8c5508ca143c870870f0232109462945698f0e00ac327855786921aba24dc4d30f0e55944508491068e1a8c36684d927960cfc418883310de126c5958b1b22fe2c9224dd1e12a0a3112107c78709a60d1c01586cd00fa55f41078223288a16a402144918f0e56e426986cd285e19943bc822b093612442aac23b05550d9e1a3802b0f0e1b3428988a50d660d9a1dec1dd077914fe0f685548a5323842e3449b81c213f4015823f0f0e1b34269864f0e0a126c2c085bb2d21106e20d8634891f01f42474507806e521a271c2d9188113665458a9b14962a343f08a88898b2c742ab8a8c86d30d1c0158368891f145c6b0441ba64e1e7a1a3c78709a608fc4ac86af09da153c20d84fd068e16742cf86cd288a01f4211845b0cca1de4242c21f00850d1e9b9895903d600ac3c38e390925043608680b5068e01dca8a8bb8821b01e408641a7890a2ab45278ab10c6a069a242c48f090a2cec57c86331681123e6088cd4890b262c94f80af17361f0c4c9441b92b200ac3c3841b0d5d11d603b89a288e700447b5442f89f61f2c1914215844208520edc1db1a9d10b63e682dc885308ecaf5434f80220d3a210c23b22bd105e050802e84c313ec27c846b08da0b44169832104c10fb627484fb07da1036008814287db11b4233954287d700440a043bd83c21c121cdcd731aea140a0aec15d20910dc61d280bf08790d860db9486869b1f2c0424343a08606fc7f24215895e12ac236821486731294254806c865f04eca69804706450ca66288b1d151a4abc62a431d95ea0c1c5c7431389fa082a186cc8105b231120e7c2ff067e20c441c90cb23624ea473d41cd8022224a0e5d011076905be14d91fc827b18442f786132a1a1922079c297062503863c3934c816b5c6419f400d80de0a7c19f8831106a20e486591d72362041c06e813d091e12743af92b709b214fc00680b52b42323a05ac7151891003618a829f067e20c48658835100a01bc8eb810701ba20cc09e848f093a03d4079875f09b21c443b185f3256e20dc3e390f5036a4f3431f830d01c2073423981cb0d5205bc466800d0f8202d406541cb8b2a161c0e7416f8d520c7446681cb02de21fa0e6c5f306be07342c4831d039605bc43f87ed0f4507361af81cf039a165c18ec803034904f6037829f020e03740da810f027a0c5611f80b2827b12343af87150ec64adc26384c3279a0c3418a84c70986022c09e83c906862dac67486571a5d04f6045863b066a4d9487384eb09fe05b409e43159a4e121c695430d8c76022c186851902064b0c0458b6d16ce572ca9e9108861b0f2422594a71a525aec5b242ef81e20c0419f9207106220d427190cb23ae5cbc3af42eb805618e2043c791010d0a2e2b4828a822f045c32642cf808a5732003c0bb000d096618f95ed06360b3c22a825906150b5e1918140855305f434d830a84f7004434742518462179a0f7c1ef0f7d08f60788301053e0cfc9038831106a138c86591d70ebe12349444235837638c210cc68b00850856036802e8427399c743872f1d0507c69c288ca83c7086c8898bac8353120c20f419d8b3a06720d3c7a10f86447443188aa833f406c75384032029064e07f8a6681130eac044416786921dea0aec3ad1ca50526a1d944d11a504e62379650826b45540fe40fb807a03ea08dc03f03250446359857881f7024c24a87bb0f7244d48aa90b90ab207e206cc417225d026e2e38578813309ec155408f8db20a52046c34b26d101ce28f84cf069a4522008c01100fa2a5c008807d00e62c9c10d8c5905ae247404d8c4880e7004403e8a9700e602a404688370f8e032c03b823b17110236008807d0436316454b82d706825e2c92e877480e7004403e821b18b22a5c0398775053e4972039c01100fa01cc93d8c3680e701f4008821b18b2023c62482f7022e323c3878099011a01ca04cc01100fa086c62c82d71bc63242047c073002201f410d8c5905ae0bac9078c8f186e4d746488655065101ce008807d0436316454b80b324f630dc07a877505ae01cc04d8c4905ee0ce4419883510de475c04c4073802201f404d8c4900fa004410d8c5905ae49ec61b82f72b32004403e821b18b2) (ReplayFast.packedGroup 6 0x8747f2426f8b360aa20f7d15d268607bc8bd424180223d9211ac02b0615081e0088f62829f0044314410d821a38940a788551c39053e0e387b281e7395c72884031bc103361d69020812b14dc08e863102c900d6026803480fb15cc2b583650bfd0036006823b029d0036058800d24320a7c0da800d016208d464b831523d62cb43048c4f02460c7c30880f109a6146411f83fb00fa01dc0ff86590e8e1c240669289020e130c06e8c8b012a04fa066c5110c221b443eb87db10de1f1c46187330e72264c95a8abf015218ec22c40958da2134c298896b184a0334002400d846a1b448f58335062a08fc01583fb00fa14c407981b5053e01dc1778b2b2da62c8c0038095001a188c4ff854d0816081cb7988f8801b0cd48f580f3036a01dc14f831505de08d459596d31646025436885190482112c002838d001a1b5ca78424180ee06d426983fb13fe022cb73854d13aa39ca04ac51900fa4f2404a808b163e4c8459240f3a3d61e641378511062a184438586d109a608fc1fd807d06020cec18f81ff0cb21d1c27e823b2da618045c280f3223a433cb23863b0152110c8748459087e495c4708b81230201e4120433b862a09bc304823b16f909be11a823b1719053e11a83351536144418a861101622a7438591eb14960c0453086d109a608fc1fd807d06765c9c545831f03fe19643a3860109fa03cc88e90cb219e4adc31d849d029e02a422190e908b210fc92b88e1151e460403d82418a9a3822079c831117a236c079833e846b02c48f58519066a0c5411f802b046a1e44120831f06e609bc5308a9d06762a2c5258a952b3a5314547884b09820db43da426f80560dcc058823505ea08fc120826f165a2c9458d84c30e2a2bd403b829f072b4b64b0c833e86e71e4403e843084df08fc01582410f221b44269807d01e20dcc1ca8c472a0a0a5c14f870504de2e1a1cac315185202c411a82f5047e00ac120879109a614641fd807d08aa3114ace955f188201e41b683951ce51156261850d08ca03c43c884d300fa4c04a6295050d4243d445e82970e0a021c2e486a32ab619ca1b9c0f1047e00ac1208791016201f46458c4f25ee54145c7829706e510c6153837388aa09be4c882d6846b146418a823f00560044269879125865aec1378235094e0dcc305821704621874241856d047614a421887050bc61ac42de82830c320a345144529805615b419a829705560cfc41b88c30ce619bc2e4863b0bca06b429443738f2208fc01582410c6a08ec0088373008518d6008820d04223ef475d908b25c200f42c887a30fda08ec111821d22460e348468fed1cde06e4a3b4235846a53c2137d6bb165a08fc015824119161e4413744858cee1212137c26f189e129ea1082110f1909be54e92f7243107be253936682eb18d40ba821d0442088c10f820d03fe07bc37b90a883df18e40f786f71e1507be2c886f71d8e421c7fa8dcd1b9200f402d85b5290e1e8c0dc87ed000a448c0d2826704de40e448181ee8c731bdc7e4463582ea1bdc8534175843a088411183150c6a05d410684370b16428c7f88f071d8606ec3254175862a088c110866b1e1208747f9805b0b66083421b81bb02e918d6111821d044208ec84e8fef213e3c1402d85b5043608347e18ec1007a16443d187ed0c67448c0d282670555184e9db87a288ab0a9c22a433b862a2a3454e8a931852292a0a0c13b06760502307ccc716e918368f9808a80cf019c25e43918b320e422f9ce6920fa0eb4840425795922d446588d0d04ae34522f3c6b50d7a0c2a2d7d11b0281163e35990e28b1b14cc96543679e52389c33583671e55043671281c5021916067618ec10cd63b122bfcedb1dbe19ac76e44db898e476a21bcfc50cd63f1a1d4d67d09b62822033c067274a10dc1d4456986961dea2adc03f0b1e100c8a645578a46108a29fc0111d69144e008907689cb1c2c3088a5a89b310a4021408f8762023a262c3b10529121629286d324fe1b5a1cac53f01150d1e3a184830f4d0b5e28b84d300fa25bc04386b10c350ade2fc872884f700ac35986bb0f160e9c18542358e3a082a0e5cdad1b6219ac6d741b1846a0d1a0a4c5eb2a6600ba088c4d323cd0256289910f284e1e44058802b06a201f42988395012a503c09d816301d603a419181110816139412e86011e965bcc0a482d9056e30ec64b8f49153505265458c4f2d1630aa088c07d027603ac32181110c86132cae09427072a01f4289940f02c6048409d80e901d6025405884670a6205240218c0f0c3e1bb436e86b3116206c4032881709ca2c6c0e58c44829301f401585130422190c91b84cb2b8204eca1387910162119c2988203047608842b681490276503caf484810446087413d96f3061a57ec0e5c0af1dad0256289910f016200ac1a8807d0a62503c09d8163066603ac19180950816190c088c23b22d102560088029012a144ca0740958056004419981cb0a26132c04a82d7020214c4368867b074e12140888c0e83970ccc01583510a2608fc29880110816072c09d440b8da2040420595510cf50e561ca802916390e56008839518aa051426c4395951a03c42628c5d0aae314c91b8c51072a262c03c84c9015e219c06e924b2e2e529a2abc23f01663cf40588c5e89b308fc0158241151a0d442258c5101e2132cae0954f01ba)) (q (ReplayFast.packedGroup 6 0x1b0c09e897e9033206c40e82ff10322cec5aa82fb2a25206638582ff2ef63d2440c8c9a903b0bfc556972714a5206e269852d05fe57046318b1f102b30a418a48018052138e63582ff09c6086c11f875b0f3a14b423947ad85b2000a296ca8f0a5a0c5417f87ad1852318a3d6c80105fe14b418087ad102a5cc419f863b10624474b2380a92d7e206617f800d18c1205617f829f04762e02400c21b0a5a051c0b6452d902a1eb42968c67151e2c7c907929101521cec5c047ad951e0bfc2968123185e5a2c7a48271163e1c2412687ac8a5b0bfc40082fb0a5a05a46338819151e0c54861968d110a4fb46314819951e0bfc40087151e9230ba400c2ff0a5a05a4633811d155a131c20d88011935106e5568c6724f24a44054841b0ac9205e17f82d918d514b658f8c4105fe5c9c18092a3298a20c419f852d102e319a043c02b010d205e17f802b151e30bc635829f06e62e02296c21b0a5920560b48b1e846f12ac27b82371b5520262bc87a6820b3084183810485ff086c628427185fe0a6c07a8270900b1464401c1692e9d200614d81ce8fff153428947fd81ea256a3fdc1232ab106ce13a919903651fe610d8ba915f6262c53247f18dbe065a155c21b023a49e41554195843606523f7c11d0591036e19180da816f02dc10090f28fd74f14a57431782460c5a3f3c21b18b11f8610d82aa8fbf03c48fa47dd82ee05ec08b47d98056007400a93b106891f3627f840c8f8f0d9434147c1a092413c2018eac8f7f13b428083ea8bff037409d426d84da09a42ff47b780021564335864280fb3b2c78780c51d050046008807c8f6b00444f74125802204923d9c011116d1ebe00887b68b5f00442d7414180220502130c01104c10516008814489b3004426c41438022050a3d6c0112d59128600884a0841f0044107434780220d1a248c01109210236008808c8f570044a98432f80220cba109c0110425096600882588dbf004436f4219802208620c5c01103151ea600891bc8f4b004448f4129802204a23b8c0110ee11e86008901085e3004417840878022021a182c0110609006e008801a8f3f004452f427f802209fa310c0110c41186e008861a8f330044aa44797802223ba3a3c0110e8d1e5600888ae8f1300444544787802221223c2c011249d1dfe00894ce8efb0044a0742bd80220af23bcc01113b91dd600888168ee70044a6947658022307a3b1c01122411d5e00895e88eab0044834475380224c823a8c0112a8d1d0e00896088e83004497047398022253a39bc011130d1cd6008962c8e530044af647218022400a388c01129d91b260088dd68c5b004431646bf80223cd235ec01126351ad60089406858f004416346a7802226421abc01106ad0d160088344862f004418b468f80222262345c01120d51a0e00887528cf7004483146558022417a327c0110ead193600887508c9700443aa464980223bd2323c0111cc9190e00890788c7f00447b3463d80223eda31cc011205118d60088d9a8c67004482c413b802204ea168c01105a118c600890648c530044730462380223f8230cc0111d6118360088fb08c07004472f45ff80223f5a2f2c0111c0d178e008904085a7004416942cb80220b2a2ebc0112011166e008900c8ac70044726455d802241b22acc01120e114a60088fe68a270044733450d80223be2253c01120b91196582807714b90d0e1f99570867700446c5432d8bb644ca172d74911a10b060088f6085330e8c43240038022000a121c3a7097a01a42e340f981f208ac9ef424180221dca0f3c58b037646ba0e0c0112c5646f20d0c2b104da180a0b8c5b3226a44fc121929c82d70b9414c40e19d0642b40e08ffa81bf00440b58fb6811f0cb4047407f807a4a7201dc89f0bad000610d8011000241cc19d80111d6609047f2800120e6016c06290671cc6119410681df03ce41bc11685b300760d0c045860700fe0eac1e480e1003e418401f80df0c6620fa06fc0110c0e41d446583751e3211bc69e403b8022416c000907303ce41bc2d9900b0092024402d81711b3a367c2ae91750342207c46685590ac615843fd8801058248ec156900311f6452c78c907500761eb406f90432e96022c1e982ab0da2183206fc26d0d56037c1514465802200041789072867708bc77b43358ff61fbc0c14241802200041149072800300448338335041a004419a900b0002077c0e88e6308ca3f92000c0110bea3acc04981f91016203c89f87bd094e398c00091450022090428984a71cc617d419a8eb3012607e440588a30a9a0ceca2a8a1101c641841d5906f0b1228d2000c0110676000401d803f28ce3c648308fe507925b82253c0111d6611947f28227018a3bda232c0110676277c0498eb2867700448338011036a119410d833b1dee0cd4106900b0f9e202c89f8049010a01540308fe50b6a0694133828320de0aac1a1446580220cec77b8e63018a3aca19dc011094e398c23282271fca06f419d44658022129c731906f03821192253c335036a0124a9e4465844e3f9219ac33508b30884021c011008510c636884bc88170ab48a1433580223bdc759840b066a031473143358c8e00440218fb520de10c40dd833488630044021821d00223ed4837858b1d6600f42184455875635ea218d4871fc9102e00890668677410c37b8512866b) (q (ReplayFast.packedGroup 6 0x62e0c587ae87c3120c5f943ab8756117a1c4c3ab07110e3e1d5838e87170eac1c540ab87c202aa1ecc3d901550f6e1ed80aa87030e040554445888a02aa1e3c3c701550f261e480aa86f30de4055437d86fa02aa1e0c3c101550eee1dd80aa87730ee40554083810602aa1bfc37f01550dee1bd80aa87070e0c05545db8bb602aa1e1c3c301550f5e1eb80aa8bc3178405543d187a202aa1dfc3bf01550f3e1e780aa87ab0f5405543c5878a02aa1e9c3d301550f361e680aa899b133405543a1874202aa1cfc39f0155135626a80aa8d430c1c350490b859a044c20647af8a4a120c3d790e10f5235ec32647ab874659c22bac5750f550afe15f880a91ab07fc1694795925239f20d3c1a71556071c48546bf895655ba2f4c5e901550dce015837288af115c055445187264a82196c4510155073675d96431dfd06c625d84a90362073419685170f221afc37e84f38d6200ac30d432d8362022c19684b59df63adc0628e68865b07343ca870724aa05b407f80d3026e2a1c19691f10056097434c8364865b013cb5141cd8b3a07340d193ad25861e520e6c59d0976022c35c8487009e49ac94992c302da03fc1968a67005609420d8c5670362176c88c926b090d06c625c84b5095e12a4045838d047613cc02185ab039a06c4466c1fb0fc107360e692550f220aac0b641cd8a4a1c1c0e687e10e37235443245ab897612a438187450e0913ce25d84b911990d961b284f2871b0e3428ec1dd22bd13ce188864e871b0e3402892f522bd0e360bb85ab26860144a1e915d099a1ae43b88702846313d4206408b811608c411d838c846308c4025808b22ca169c39b814e811708ec118804b0a3a1ae4327873708f21c6c27984670056022c1a691f10ad910de21b81bb1fe219ac7f9427984f256421f1c2571f8508c6ba283c9009608c4a1e80411c6a24fc015894307c6133449e81e912d5250e0f487e0927f08c4266861d0d720baa49ec4f109e613d4b12893b8a6e14c40b64939a58605b249ac11d111f05b409d45a5824214ac44785a51155233e4678e0892671054b054931812a05b2496c16d07d524a685083ad2121249e74183ad212d2496257925a9247248c7cd8fc9037a1bdc7d54923838606e47fa86f71fb523361118d4687bb0f7446643398672223c381444b889602aa48fcaeb05b22ad248ec1230636281c58948399072210443f886114a2214a48dc5bb0b6e110248cc12305a517ce2f98628922b2a84055491385b22e32181c2f706062182487cb0505b22be2484c449120f1f9c038810b1001241629a84f30f3a1ae438b4903899e46ac1da48f98a46577a3ffc7870ffe23da39cc51f09de1ce4206432d8056133435c814f065a0d9247bc60311eb1924062861887bf0f7c055445388a602aa479d1832c0d23be366870c91c313a41f546898d121e7246fcfad0f3923560068b8291a70164468c5b303764fa20f7c1ef0f6b0f743da80aa919f3b5c0628e92919b0eb405548c583fe136245cc46725d122de0058dab056218d2416c3310442088c4164897912e02aa040c081015522d606e840c9163085c20f470d847e1e72227c70d0d4a113a457c79d00050e761ce80aa906f5c1405544d189a202aa323d3c701550d4e581835284d339647248e6d0c8e09a41578337106d05760ae904c84af41340db8fee8437086c12b4651843619420a1c21b0285026610d80988413086c10442e784360b9a0e6c21b0399052e10d814a85cb086c17248ab8436263a3cac21b0f29096e10d825a8ef3086c3bc48a984365a52259c21b0965229e10d8baa82db086c0b648a5843632ca451c21b1961228610d89d0913f086c62948998436315244ac21b1a11224e10d8ac090ff086c5d4487d84362d2a43dc21b195521e610d8d0290ef086c5614873843632b2436c21b1a0d21a610d8d0c90cf086c685486584362dfa430c21b15f5215610d8bac90a7086c5d7484b84362b12424c21b1595210610d8a649073086c5cc483784363262419c21b18b9207e10d8c568f3b086c3ce481d8436345240dc21b1699206610d8b50902f086c5a9480184362c72199c21b06651cd610d8c5e8d8b086c68746c3843632ba1accf29038e0d62347c7352155194e26a96de8c97088c10f8fac8aab086c2aa462987ba02aa296c4eb09fa192a247c653091e1e042d0849e89c71534740446187de116e9b280aa85ff180c73482af1c8d094e73586290562390209ec5cd0c2902ae0558133188202ac22d813d12be319a0b7c16f218504f622d80ab256631ac17f813d05ee094a22dcb1f0156116c0588c6688b702ac36682ff027a0bf48a98c6308b61184b418c4088c30bfc4808c6a88b70bfc09e82fd22a6318c99a80aa827b30bc09e80ab815631b220dc611000104f620d80b10279106e058841b05fe319c48081331881109e17c810a88375994635413d827a2c7a1a0c60b008504f609880a905fe319c9668c6315660474347813d2566205c20d413d86820a5c1139192815702ac296813d0b8a319a09eca8f218604f46208885015614b4a628789163d0e5e1cb90e5218504f6055852d28a502ae213852d015604f2213c21b047e1d6c3ce813d0a5a1cf42308f84827b08fc29684e30a325d3c17f8c6b1002206c40e845b084e206450e8a1f19ae2d6468b94c505b20414a4088db0d8a) (ReplayFast.packedGroup 6 0x5dc40b640d789024b4401580eb0ae2146c20e84f1033a0ed413d83b101ae119c367847b074e175403487cb1476090c11d916b0fc204345bd8223045a24642f9830305dd05d60ba8042833b08ec11f841f22be010c3ac84ef0ae600ac51087a909ee13c41f9804f043e0884111821d03fe0b24aaa804f0ace1b3c3298fad098a0d0c9d7819d09690d0e02785670b8e090c1cf83b5071d06a67848f050cd63c1a063c011090600ac51081a909de0d0c27b84f107e214b43cc87a906b61bac36e804f08aa0e7cb5184bc8023004429084830056031c3d3855703824dc41a3875709fe0fbc349854d0756088410f816d059205944168047095212e40c6c77907bd031e241818d018e1ea43a0854d129906360c680110a4200ac2408455009e0cb41008221043e1fbc0a0c16d02810636008848300561e643c2818d0daa1dcc2ab804f0402088410f87ef02d9063624187850c9a15343b940118a42120c08b801106ca06343cc85830852063c1c785568853120c08b818d0f3223e20c6c11709060634af5915f0381063608b85a906ca00440c6838f09060d1c3c8878f274e0eaa1b2c4cf022e1ae421097728023255426a8965022e10a408b8521090600ac00887170f3223e4026802b031e0d943b8839f2d465de24b2c6d5022e120c4b280510381259608b86818476452a06bc02b01ae0ec48c244398d0210e41d549638a9a1e7a46ac2e911aa0c7c93f495f873a112c4ab822f249122ce1f384051166216c1c988bf2c1e02aa193c32705dd2566268839d121d225609982ee90572254921887a901f0c943a347f183fe0bba36cc6d9065603fc25e97792be62492342c2212a7a012402145bd8d0a16f4171479989d613f432746ad8e8a13622c8c65705dd0d4609d83510a3b013c0a043dd8d9a1c0cb9e84d486c30e7c05543358e6a190444c4249866a51da0e1c4a909720f620d0c5b705c5039e7c2836103423d0c12481c301ce1fb48aa83dd1eaa14749a082291f0204ec3e796d91db1147628e83dd81ce1fb48aa824906c206847938f43036e3ccc1148f81044e1f3c76c40e783423c9c07382cf1eed070e12481a11e4e039c70683dd0386147637b8f54849308fc1b08f430582092417a82b103920bbc3c686b5060b5d3c3ce42499eda09241168f808493068479380e71eee0d840c387ed1e86092c1128f3283930bd4158879905dd039e0e4880f0f7a039c1fd81a11e4e0d847a184951d2907261b08f4305823a5404981f903ea17d415885911f01039e0738e351c1a0d840d08f271e863a540628ed9044e3ccc60b822f1f01039e0d08f271efa162c1b08f43058208fc05980e700863a542d18093007a07243d187ed0fe64554415824905623db418280411c1a03141158ed8860b0d841608f430342010c74a80931e4e3df42c5803d0f461fb48aa87f3105609244af817d108a0c14a9b851f0b5d0c167c284cd08de06847938f7d0b161cac30e874512b63e0c1cf86ad0d2a0c2a124c1fd05ba17b4395862e839306841b080431efa08fc05980e71ac6359408b841906fa25647c2879d09aa1b340e482490ed645b4193836105820bbc4af817d064509261b08f4305823db418281e185620bba0e4c3a10f9602aa073c1a11e4e162c2e7836103423c9c7a180431d2a168ca2b87f30fa2039c1fd861481cf0684793803d00660e24027804b08de3c4c706807901cd06860d081df06c23d0c10b8f7f0be23a5404982c1027657ac7c1872f0ab6457c7bb41a1842e3dfc1b08f430582383428e8f5503c23df41ee81c922be09240e880b31e6619ac02c8f81034216461168f6c83c307843f8451d8a3a0f7401a813a87bb3df470683dd1eed0d861068e951e4e00f411082110446087411f8ed91efe3e0479980b30b223e143358f7d0dee0d847aa49618cd60c522a8c51909a215424afcf43056a3d32448c7cb011115ae3978f90836715ac2b381b28eeb1f4c0fb45398eea139e16582ee8463139c11844498bb614e2177ca8b05de08ec9c042ef84762df45458449053e0bbc62490c311120bb48eb816d0bfe041a177ca8b08920a7c01480b116360bbc62742ed898e0a7c86182ed1112224417a91d70f924a244c980ef13712576054873a8f9b13ac3e6495b87b2022c055435386a60c52323c32d0c8d2566268832d0aa1255e1f788dc907b012ca2383cf11765cf4371805e8a1f143c41e44e380f6138c002495586f2512a4a9c23f05c5253e26a9778926b24d43d4494d823a05b24a4c669115d247e2e4891e928f0eb41ef48e98c4a02ca45ac39324e60e72308c611062920d641a91d7116a041a1cac395067e12344744911873a0f6229cc39f07b1136e2e483d8839f0e74220416f81ea0a6c26d80dd0a72223c0b782f7053603d426d80dd023a1ea448884c7039e251c17a8737081a14940598fad0c76313403a8c42928f08ec5d14945823a250e292840c927f119c481493d8bd224a626a839d0155248e0609278923f0dac314490f815653bc1ed45b98b2a16e205bc3f3016d23761ce843c91731c3c5db45c18a224c0a27ac9231ce905760ae8628896312c42e0442f89ea10ba40ec90f10c11ebe48f884a8e7314c445c435980de0d62307c60f10390c36186889888bf237429f434389061ce20b8c1bb02e109ae2918342811b09ac04640a182420282182c7290609))))) (q (q (q (ReplayFast.packedGroup 6 0x17c42ad8e51018e0e32149c29300850bfe1168e4e8527395c72e82930d26394a149c2931caa02cc33582231cb10b861158e4e85b70b3c72842c5862e0bba15ec29322f23952149c6e91cb909be2b18e1d1c7a16dc149826f1cb608bc6f7822d1c9e0ac491d880b226a066401e8de0852738f42b18e45056a0bbc11682ca851f0ad4722427b8e8a3972132cdef1c7a1f3c72c4251867607820cbc42f06ad02e6023842e816f02e40cb816105de02dc11183131f2d065e06080b682c302dc06080b9044605820c6c63d0cf61ecc162416182c202dc0cb80b902f603fc0938ba1009a011c10e85550476000c0e6828d055e2dec4328a6104e22e3a0b0c0b70172063434980b7017205ec0c6825102c2011c093418d84464ffa0b0c11d02c204dc10280b902f600a405b8197097212a41288127268a110c027888109fa1d3c0c64251844602e2102c211017308141778029017108160cb80ff023a1af205cc2ad040a02dc0cb80ff0056299c05c8469009a0864021823b005603fc25d84af095214dc3f080c10e9e1e743a285ab04a25a4c2db8238840b065c07f811d0d7a299c0c9c0fd05dd02de11f80b681fb07bc15e40b7816e00a422e8193032e03f407f811d017a094c10288f7096a0a0415886bd05dd0816014811d02aa08bc3bf87bf11be3e120c9c221032e12bc08e80b7013e14dc0b081370a06034c07f8265005203f411f845d017a094c407820505dd02f6023823b010902de0cb80ff023a02dc0c981ff0d7902de05e819701fe0c641208155000607bc10e80b708d2013402381cd0476203c2aa82ef051a2dec17b886483df0b8427340bd823a07bc0b08169032e03f407f80d3097612e425784a9047608fc05b827b051e006402680eb008e031c3f0879d017a1e9c38f8a3b2ca215e41d585db0e0502f611f879d101e0bbc29b88df105a1984021857901b2449c37480bc851f00ac2ea427b809e14dc2ea94f902ee05ec3ee823900861e743b4916c84d30bfc47b84b504c30ac414041ef832e055412041978036559c023823b2a7902f631485f30f6a0ac41578e3f2001006e11f95670182006a033c07105b22a6a00dc1ef04f64ec400d90c7026e4e84ab3811d0a6e088403380c70cae1ab411d845d05de22dc05e83f90c9d02f617787190e7e5554021804d22be065c2f982af05623ffa033d56704f608bc11080670056006c86381372742047429b879d0d9a470c7d6871f2aaa08ec05e826108ba09a413fc07b0d2109a627e84f90f3a1b3413684d5073e0d242f0828f0c52549c021426189fa13e43ce871f04d20eac130826c84d313e451d8759009e168c2bc838f0ca60f2c1b0406780364e84ab380c1047e08bc12980c70f3a019c7d6425388ba0012033c4fd09f208fc0599567045e089c11080c10056006c86381372742047429b879d0d9a470c38f82ef2aaa001405e829508ba0eac033826904da094c335839f0af21c82136c79d09aa43b2121c4c50fc1019e37a86e32746019a0f7c01b2742559c08e8243005614dc0608221044e08fc11d822f04da12dc36686e30d9e1b2c3ce80c7062211740f7804284db0a4c35e91a904fe18cc2f1826d16f638cc144427f805611741d580c709aa22bc7d697790e3e09861dc839f1011090e13d801b2742559c08e85370dee1b9412186930182088405e845d01aa595c13080c7008622bc86b80d8848709ec3da804f01da035405ed567044e0a542aa401b823a559c8638137017a005400b801b04fe07fc00d90c7026e0474ab393a1017a005400b804d008e09fc13d80430f1a0b2c35e82db04ce030411f822f044e117412143438f2a18a213fc537068e000c13f83430a06098c2bb96cc868f0bbcb9d834304420af21a1c2ef04420b861a188e4803702f4023804d009e4e84ab3811d0442006a13fc2ef06aa0b8200dc0430c5618941fd83190182089c1a381290d7a28ec18d801b04fe0eac1cf894e868f000c177879b07560d1c1588ebb1f7a39bc7f681b901f50d1e80b8fa71c863f540dc82c4817b559c1a382ef0632088405e82ca868f0d1c1108319017a0af21a3c319068e088480982b5017a40ca1a3c221055e0ac418c9005017b035405e431982fa05ec39482ef057a0c641a1c2b1055e401218cc17d02f61ca417788e505790b866cb82af1b690b2640782ee84f7047407480eb0056157a102c06f11ea12d415780d79de2031475440a184f608fc06380a10f3a241423c86cf01d603a428d84670056240c8d587a104d605b43b581550af902860ce82c9042e08ec0ce827b047e02c406380d70a360d44097873917de00a4298856708f215c417586cf06f2104407580dd08ce00ac3f0889101420ed449f83b1063102860598205014202ec0d68005259e01e499987f914d230a452342c9833a09ec11f86cf0ae202cc23c837908220dac06b80eb01ba146c233860b0ae6031c01585c90b7616dc1c392a9059214c41a880b12222224409787390e122fbc17083b1040a02840548673000a22f403c933300f62c0c53442e1816619cc45e88c121964b5454e8a891cf601c2164c19d04f608fc367846708f203ac01589050b76104416487bf02da084417042c9940e04bc073427b81ae35da121d0ab1fea39f485485b91f91035e075851b08ce00ac23d84810d9e1074968879f076a0e9c2ea80d70dd2) (ReplayFast.packedGroup 6 0x89416884eb00ae0e04093816d0a720b1c0d5879680af13fc27593ad081900de17a8057006e1084131823f08ba000c04a88df115e13b4280874f1259025611f823b021a0bd402b84210f1a0bbc04a826f05ca0c0cb088b7a812b0bd402b842104c608e40bc828e80af00dc17a842104c6043411d823f045e117400184330cca015a01bc29304f60bd42108263021a03a41e383c9047608fc117822908ba10cc332803700af1e743c6852505ca02dc39b8094806f3e9c72190211dde3f5401b805711a10a4e015842104c60a3e1478042824f08fc1378126851f03a41dc823f08ba53a417a85a3051e013c05b95270292208c00f816d06ad0a3e2d1823f08ba08ec17a810d01d20ee4210873704160a3c3178525081a04747d682e4851f168c11f82f50c3a59dc46f826f093e0b9213dc2b105de0bd419d84f90f1a048c35a862d0842098c11f954b0085099e5bd8251865219420cdc5a3033508661b48e1b084a3e920a9c737081a149446f410d821a03a41e383c9084209440b6820e821b03a41e383c908420944107842101d20f1c1e48251034e1a4c1378d3b021a08641dc83c504ce088c116892504c611743a7879d0dca12f40a9894284df0884060826308b9099e07483c70792108412881a70d2634ec08683b9078a099c10f833102ae1e743728117097a1afc22e426781d20f1c1e4842104a2069c349810d077208e4313817b04220804133845d06fa00bc234806c84cf110c3a7879d0dda1e62132c44308b9094607483b9043a08a4113823f0432099422e87cd0885086611f8251043203a41dc822704520874132845d0f3e110a132c42104c710540214251843203a41e384210792083a10cc1b501d20f1c1e48421043204340b680b706561f8210cc22502d5083e79483591b11082610e804283e7244c43241a388ce4eb41a7417d8c4e3cea0a4c4ff023e05220b5c0b702d903a611f80e908420eac44084150826010c0bd821f0442088c23b93450972559c4968323009e12e4ab3888e828b354c6a480c51ab503a607485a3082a0e240198019028a153428c804f081a13fc0b5822f0cf2513c01c87ab0c4105ae28c80e90b461054019804f081a13fc1c484cb028a153436b91490096006400a8013005210840f9816b034608ec113817d0411068e05980330712051428c804f0dae012c01481a304760826019838900320054009844d05de00cc02580190456177c0e882e51cdd07ce177854d09961a34108823b016600e43d5844305c6188425b8a1711d617b40d182e5039a08940d285cb03a2390c6fa91751c75074603c933314de291cb938840834b3b2478680c51d01068e2e784e281d3146421080e90b4e11540818043027605ec2a686d70476087410f8221044628fc2ef81cd05ca069c0bec6f1051903a6058823b047e03a428c84210052010c10f81ff0442068c2a6817c8347147409d417d89a628fc0ca859d05c60e3c2b9801704c60734172807b0ffe22a472540e98a62108423384cb229200ac11f80e9070a00a4021817d0476087c0ff82210406080451f82e30ada0ed40588573274604049d782090a9a233a0bec043005200ac0be873d0f7e088c02180b30476087410f8221040628fc2b688cf0ef60d9c172417d8996153411d819481d308fc265914901d2013c0158467084200cc94980390936010c11181ff016200ac28c85312aae445c11d814912c606520aac66b0c7d007e00f80e90689006e0aa801a81e70cc43ce401b82b2006a068c20f05dd029e2b5847280a30ecc24583b6801f01446f082171cae083471e85f1001e396c2b1872f0126156c2108e5080a308fc2b1800f1cb638742ca80b300a2395c39780a71cb217bc3358e551ca6378401e87a30fee1ec430b83fb01e6068c94983c7009e474c44040a785fe014472b800f1cb6158c3978223045e38f46f782b1085a5a62028c563001e396c70e8595042238f46f0803d0f461fb48aa80511bde0994116923b0562393a028c2111c7a38740078e5b0b2a378401e87a30fda4554049822f03f217d472c400f801e014471e827b02761cdc7298e5d0d26153402dc64b0f39003e0288e3d1bc2083470e803d00b61fd43de800f0e0e0fec053400f80b61fd43de80511c7a083470e8de1007a003c07980a7814e02441108dee80b7014471e820d1c3a378401e82bc80a3003c0f98043001e014472880f300b50146068800f1cae16a40288033229619fc2f481b503a202cc72a8e2d0b6619acb788e59045e37ba068c3fb00b63944028868080b7003c72b85631bc2024c13d803f0fd2450416187b908de4554b34828f2d2d003e10b800f042238f2007ce1d0b4209ec2b18de1007a024c02d8e45056a003c0688df902fa069424a83fb0c5e1c1c2f68e51057e07f20d2c7bb0f7244d48aa89e30f4505f63468e5280b738746f080930b42086472a826f0ae2187c2fb85f90bf639640be82251c5a51bc3e9805a82fb07cc2b182511c9d016e34d80931a8216d4a37880b227e394c02d87fb140e068c16d405b82fa09ec6a0856304ce24740d282ef00b60ac41708dee84df1a1c70e8de1012607cc2d0827b04de18bc72c83fb0869086670e8de1007a168413d858b0f4638746f0809303e61fb43fa91550f7a12541fd8e5d043218bc2f681f884f709ec3958e57052608346f08e3d0126)) (q (ReplayFast.packedGroup 6 0x2c458341af85ea0cf419f829b16f64b0c18f881c82f34a7c05787c301923bac7728f091dda305c501414f960229a405892c3178a2f0cb93968b05de0c7c5bd412b8eaa5a24158901b203219ac80e40e98f36000a02dc421043a010c2d18225044e05e4009823f0476002402d812b01d2053c177886b04d1053e0fd814e81d30874112822702f201840d784b5002a03a4177412b8842010c2d1817900121064208861f10d612d400a82ef0c5a0b2c06a812b003a048c1bb412b8256105a02dc22700120874112805b0026108410e80430b4605e4030819a829f168c8b284670c5a1ad4095954a80b7016c25a410982120bba009c04b0012004c1138225096a0874027805b8e6e082c1778015800a098447b4013809e04ec009804b047e0024210800509ea0944004804b000a10847e48ff5049242a2009c00925861084004823b047e016c009804b09ea0012009c04f0096005400980b301621f34084802905ca0bbc0a783bb0876030c41c891311ed016e027804b0476002421081cb0f9a016c1be87a90e260f8408e82ef000a083c004804b047e016c002804f047610840e5871305de1f341f0873704f6078202dc04f0476108400481cb04621f3439b804b00b60e045038123023a0014177826703c2121c11f827b91be08ac0f988f684cf121c107c0b103a1016e027823b0842002411f81cb00960054009805b2586042401480b105de02cc172814f1252030c41c88f705b220745e78bbf17860fd45e3414f83a2001202dc04f0842002411f87370096083c1c485a30b4e0014021814f00b60782107c04f047e04ec025820f073a094c0f0825182da086611887cd0e6e0d3c08e85030a4a03cc0a941e18062002421081e0841f002402584d5015507867e48ff511a642820e5c04b259d06c6241808a8337208c1a24167847e54da0aac56d097904fe2b6842e81f308fc31740e98636082a034c34b02cd00260f081b1006e00242a6819b01d2115c0598531078e0ee41e2823b01f2089410e8029039618dc29c8069097a0a1c2e18b7b0266094207cc23b03c200dc004854d0a8a06c43d0819b01d2115c05983c7078a108409f82ef01f2083c0aa82e50e9207ca07cc10301f2013c01585d2841f18dc0a6c21f008504fe11d81e1006e00242a6854503621e840cd80e908ae02cc225832d0a620f1c1dc83c9078a10840998029027e1c1c6ab820f0c6e08ac18f857f16f605347c58f871c223cac7c68f370b0e141a0a6c0b3162e2bfc0a68a6910fe2b8c5e1420f826607fc17a82390416030c27c810104cd06c60d880e9006e00242a683c707921084114820e836303a401b8457016600242a6819b078e0f2421081b106cd07ee09582e8836310840cd82088013066c074803708ae02cc1e383b907920f1421081b104320a140d38227044a08740d387b7036a14c400482f3021a07bc0fd80b104f6193437e9255216e170c96d872f257d0a1611481a6843308ec01b80e9078a55940cd845701660f1c21081e1008607fc10f80b105ca043210acb7b14c20a6c43241e18336108417841938596064a0d8c1e101d20f1401b9565033603a401b845701660f1c11d81b1039713e4256904b044a087411481cb06760b920f0c19b09f203a401b845701660f1c10a8225043a08a40e5833b001607843db421581d210841e483c7034d06c60cd80e9079210841a78043009e05ec1008214833700dc05882851266005401b802901d2112c00980c3065a549c09d854d0032042439b81a30a32168c29883c707720f241e28421042208ec10c87e1159a07ec295819b0bee06c210cc6ff0e0a15b430e876683630bbc2b684bd0e0a1fac0fd8acd03620b9410c82b109410a1601b80e9065a168c22b828502f6080c24d862e850b03a41e283c907720f1c01b832d08ae068c1c08285047600a40d185190a6202c40ca802b0e0e1ae400f8345081a04240cd914305de0a3c11280fc851f00ac0c9822b06662b342d2428580521464298854d0f42058c09d877d023e00ac017821101621714a9b810121760ccc29c41a38b46068a034c069050a384a13dd21d298d09be28680c50a7d04060808430840f0b6420d4155840e055400042659dce38a40628e9e84c7084c22f80c515a105062fb9676824f3a6470b80c51dc1025628f811d07d6006c2064057847e237a01bc095006e03a41dc823f0442088c093838306fa015c1324127806e088c110821f047e0254100817b01d20ee43f7806d08ba104c0a04095806e05ec07483b908420e041bc8223047e117410f8221024e01b6221816d0f3d00de036842104c608fc4ce803701d20f1c1dc83c9078a02541bf822d08ba00ac299865d0cc619940e6830b08ce1e741ad858f0d320bac3c6827923510256210806d006e08fc11680430842098c22e8433133a03a41e4819b2a4e1cdc4678525126101b621081ab012a108411f806d04de098c9d6888e812b1084131823f08ba01b405f826f01d20e0428f802b064624b2036c02b01d20ee42108263047e117422184ff09d653a411d83c707920f1404a827b00ae01b4383840c80db46fc1da806d02021f8419c427b884206ae2d18042812b03a41dc842104c608fc22e844309fa02cc01b83c7044a02542d185a70f32237c086d089211a19ac845409581d20ee42108263047e117422184fd09fe) (q (ReplayFast.packedGroup 6 0x45e6ff8ed1018a3a32085c22f0456237c7964061801205c449a817902d9017608b816d033a002408b816d0eae187c3158773126a00ac050844508a6042c09683d3065e017403080b9047216fca1a884c825b042c004811702da0284291877d05de0fec096810b0012045c0b687570f7e031c050845307f61a2446f822f0f0e233c0e4813d1e81042e004811702da1d5c30f862b018e042a08bc17f126a02840d48117008506ae1988688835305e449a419d801205c61088756825b04f4093d07f0cf60ac480b410b82da1dcc49a81270056028411582f502da15b426a80b902161e1a08bc12702fe045c1fd8537023a02dc198812d027b165c9c3412d8d120bbc0048dbd0cf6405c06c82b5056e1a7c81a4127825a1cf207ec217038102862918009047e0eac1f784230c56049c0b6811d0f5202dc07e80472e7a055c30f83a5004214cc050412781fa148c004823f07560fbc21184830276011cb9e83a500ba110c09386650d11049e07e823f07560fbc2918a3f036a002421180b307f6085c10881ed1f123cb47a3813d1d3103f60b881a9024e08fc0d480030a4605c43be82ef048200241d583ef084618ac241819d042e084407e823b044e16bc0f9857305c6069a0cec77d033906a60b885230f7e002411f83ab07de108c24181a9087208ac46f41a9847e148c00483ab07de108c241868902e21efc0d4866511bd06a62918009047e0eac1f7842302e21e1c241877d0482067617a810a82e3148c004823f07560fbc211848302da04743d480b702b205c4344876b0ede57120b8c16d023a1ea405b81590a46002411f83ab07de108c241860b01660fec00182170422099409985c90ce65aac464883b02e2379c7218e73030b00fc24a85970c2505c605b82f500f2212c3d7833f0642252a099c3fb034a03342e685cf0c2a3afc1d68de6825b05b419280b6819b405c0668e428257069c0f9410b85de242416c80691536042c64740df81be14a2090c4211161033e7e88ffd03723a12064c4e909ee107205fc6fb0dee5dc205dc4f5019d02863c5926c811715b42ee83870bd24d84215865e80d30ab4b79880080b71354224405188d6176c11a40278a46187c541401f8f965cf200ec2ef0e520c6c19d40138012108411d823f0026016c00e822b04420104298808b003e13441bd895f157254f4021861f00a20d8405584b9096e12ac1d080c3004e09ac09680690af21a7c1778295275e40bc31982b5201d014611d823f0026007411582210082022c00f84210086145432384d10a62014204ecd2915ce11d45b6405187760dec1bc86e30bb600ac2bc846b017612f4b51819a803f108400f81ab071d007e05984210a2a14c4054800906d6119c1c288bb0996010c30f8051157228fc002807911fa291c420856d003e46ac2f5802f033629a413580a118520d2453840518f061f1403d85cf24960142045c01d0442004c210808b035600ca045c0410a620074110822b002608fc11d80090842134404585191572153ca9e80bf0156243c23380bb0186027402140bb8dc646aa04ec4670242027405d40bf89560e840618121013a010c2818c130e7e285cb0540bb8a061cfc43a408b803a00241ce843b008202fc05d8013047602144ac87cd00560ed2020c01d0456022c020813305de023c11f816d012b058410c408b8012039c11f808f0f3a007411582210842002408b808b0f1a0bbc00980b3019204acb05809502d9032637494ef02d6438a047c01d044208ac02d800908423f242ae8ff52152421c80f90bd101644d489f8171030a428482886f12156066401e8ec680830024073401d8012010400e805f82da039a00ec23b0026017c04284210012004c02d804100be08fc00e80210fde087c198808f019206c43ce8fc91fea3c2c8da901e81931084021408f80be08ec2108009047e016c0208013011e007401087ef06620aac05983e3086e06c43ce898880bf108406480430012032402f859d0082004c11f817b0406080410f87ef104605b43df8f850ad21de20bcc21f016d032602d8211001210840028a6d0502053c27a808880bf016c004842100be084400292cf012f29b4140814f0113277c04b80931d11017e004823f016600140d480c50b01010600980090082110421f81cf2c6a12941d283f7071600cc2b785a70ce901060048a9f00b6004c11f80b30476002421080410472084402f80c9011200140a781b914fd053e77580c51d45032621b8531259e427c7e18257213a2aa4073854b029e58fa044c59d079e38d40ce82e280bf016c020823903fe0bbc1088201002608fc059823b0012017c0449689096a023e51f83ce81130bbc0bd82f705ca2dec04795890e3e555439b405f80b608ec004842110fe218442080af13463bac7728f091e0e23cca3b404180b608ec004842105ea087c02f804110fe21840bc884080bf0324020c421001208ec009805b0a6208fc05984d309ea0014020805f010a02240a7c1af04ae36fc0a741af838a06ec6bc8fdb029f1b943e540899f8635b47cd81bf0f961b947d5405f879e511c371805f0111010645d8fc91fea42a4bb8944703762aa4020909c819308ec10f82f500b60024210814f035e291c94f80af0f8603247758ee51e123bb460b80ca835f08ec10f82f500b608fc0598009084205e40d7883127da) (ReplayFast.packedGroup 6 0x1e7c20e4015818e0c5407e86cd05c6018c008808b02da148c49a88950f3e1dcc510841d09f608bc07684b504220052076c04f047605fa045c011002628ec3bd406380c6004c1208029045a03b2031c063018e004420f88e9005203f419882050249018e120802901da24d40d08047045a01440088041047628fc0428063011506860288011045a01041a1417f947e0f341a6416b83f605fa076c16b126902fe3b780fc812308bc009408b89aa0f62028c0510022024402182e1083d014618a8051002202fc04580510022009c2cc81eb01da004c2db813d034207fa076c52300a2004420e879f02da0b94155409180a2004421080350249022e02886f700a2022c2cc822d00c9022e2918011269a13f4009841c80cb1bdc18c8492801f0a7c03b800e80a30c54063801101220b8c013805103da019404583cf0192107c0928599012f011c0108084811707b451f4065947e0f5a028c091062a004402886f511ee004401380c705c6083c291822f05ca1164009859925a203240768a3b241a0192028c011004e031c18a809105c6022c37a85e100a2025c11782e508c2004c9688064812f08ec1078097018e004400282e709ea07ca173c011043a0894134408b8476025c063801101160012172c11d04820b943d44091841e025c008855d20a23f241738f0b012206dc7fa821d044a1e6a048c01107f63b1c01e809128b90b9e008820f1f920fec1138ff5036e3b1ca2e87f50f7a1254110901e85c714c429a80fc841f004409041ff845e255a076c01109fe107204bc2e305ce0b8c2918123042e083c0ff8211025a0804099822b044a0044142927f299a08b406a80ed008e001405d809683ff166430f856d042204b4063841109460ba42b9869b03fe12cc38042e98af216dc00942e7802228ec0aa802b0722004a172c159016d0b8e008841f08421fc402142e18446004a0d3c4d107b1062617981a707be08940c4827503dd0b7e2f482db87420f7a169c6691099068633481a0812b19a404a41538cd2054a168c669110100e633480388597231417742ad8cd211720b7c2ad0cd205ba163c66906090b0e46a82ee84a719a412942bd92320bba0c0c2ad03010ade24282ee855319a4258429589220bba046c08d05dd0a4e156830c84b30964177428f8cd23092146c2df05dd04a609482ee850f0cec17742858cb20bba13ec78d05dd09ee58a82ee84df19a4173426d855a1e5a135c74705dd052e33482ad0295099e1568a6684cb19a48604261a79e0bba12fccb705dd0976334887484b70ab447d42578efa0bba128c2ad06a909263349128847f1d8c17742358cd25bf2118c73d05dd08663a882ee841f1d0c177420bac0a0bba100c6d705dd07fe20482ee83f71ca417741e18cd255120e8d5a105dd073633493b8839719a467141c185de19a4aa541bf8cd254ea0d8c6d305dd06be3349106835b19dc17741ab84160bba0d4d45305dd067615694388317483c1774185a3a20bba0bfc31b05dd05e617482ee82e31c9c17741558e4a0bba0a2c71d05dd04fe39182ee827b19a4333413385a20bba096c2d305dd048e09182ee822f0ab412e410b855a097a07ec6690f3903ee18f82ee819f0c9417740b3855a0cca04dc53529b50176aa08558804300842b687ca80230174196801100c308ec51f401180ba19140598029088e0cb4030823b0216004404d80cf00f2291c4208a69185202c453840cf87f638a46f380fb0442390a04dc0a90166173c3c187c9119219cc110834081230244b77401180ba03f42a4810b0476018432280b3088e0cb42988523001202c40088265028a1c4c06e81ff008604cc305862b0b9216f4171809b0ce604b407788c70fc201ac146919714c10046008823b00ba19141968447005202cc08582ef01fa15240308531022e01ec2e780cf008618ac0a280a1034a390c04d813d0562073209ec225066609f414640cf85de087410f82230142033c0e680692bf60cd2096c6db024607fc32c831f035a13e43a38239034212c413c8704822f00a40f981d10ffd042e02e8029088e14c429180090a9a151c3b987570f4213ec315861f00ca03f611d805d00121d5c10885230efa0bbc030832d07f609fc07e8e031c16045c16787f50f7a1fb48aa878707f60ac424a87cf119e08b46f240fd9bda37c46f581851bb901960618065004215b2050c26f0ffd0186004806101f9022e03d81f280c30174030854d0316152422385310012085c2ab87a707e2022c05095eb032902860bb818f0ada0ef2045c3ed0b3e00d402681770ada1c04af5890d070e0aa435996a324da022a04dd3a305c50186004809a80bb002402e80610137085c3ab4061814200ac030805d126a01340b6893b025e02dc0ab825b0a46026c1e9800903be57ac042941724d9026e004809b042e1e9a04dc00908a602cc1fd809b028a085c281807d07e203cc0d2822d01b103ce1df83d10b3e055206cc66b0b0a409484c867d1d99026e063845301e50176030805d126a00ac0508523018e010c085816d127604bc05b815704b6026c0d582648137010c207845300120fec1e083d5008e026c27c826d1f823a7c7d38fcd012616242a1409b881e03641cd84ad08d61414344876f0135042e03080430c3e18ac49a802b01421dcc08583d3008e04fa085c0a108a6017406387bf0216)))) (q (q (ReplayFast.packedGroup 6 0x1a600185c901b21cb406f82d9060a01a43f3810389ae222c46181ec80d30c1406f82350bf617e42fe85c90a621464033818100d203740818293070a04360588734820714c418287110012112c1258079101a207a034c2350bfa037c2fd85f90a6214640c0819305ea019c00b82970206474c034881f144e1bec13281f3054e02ca06fc1e10056166411a85fd058a17e4143827303d61f8206cc2350bf217f42cc81e10056005c6ec8ddb1f22409c0f586fb04ca031c06c851901be0b1414382730fc1037e16c82b10fce093c39a40d9802e376c6ec81670492080488d82b5207d031e0978137049102861ce844b034d014e2d183290025005e05080170b420ca407c80130515005e37680030dda0284063801705e259a4111822d03dd005e05086ed0de2005c063802b0dc21bcc02985a9077a59a4b3383510ae6083416281ef03e60bd411582d3074e06944b080d92132100c76640538026010c37686f1018e1b8402982030056042428c87d9081a047c11d821f043a102c12140c7a96e00242108174802f028401586e10de6005ca5b851f009610bc206401781420d3c3b383b3027607a430386e10de21bb437994a3069a1f84342801705561cdc021816d0d5e0a1410f821d0446102c08683a9055e0c747d4903b03763f62050c6f10dda1bcc18f80df014211b42338d3d018d037ea518d66814308ec06f86bb24da539437986ed0dc20ed437880df0b420c7c021820308b20b2c10e812b0141080e186834281bf1bcc37686f10dc20ed4101832904760c7c1118229045e082431e80df0cf6166c29485d10a19080e11d86ed0de2080c07c838d04131bcc37686e1076a1bc4104804706990826104812b0595080e18f86e10de21bb4379876708fe08ec10180eb069a0d0c1868bf7025e0dbc26c430d85a20c321dac3bd2bd50ece2d080f886df09740b396508497509c1b78a06807716242d8824b007507660ec88cc875f0e740d343ab8a621f2c042804702110ea61a2854d07190e9e845822b00f90dceb9380c881f70dcc07d85e10bb61f1a1b9c37307bd072e2d181cb0652116a1cfc29f00ee0e521b9cde9073e1adc27943158e9e1c32186c2ad00120e7448a429b873a0ab2120c63b05cd06b61988161823a058420641a1828a06aa064c1a1019206b412086ef02420ea418b42418b2205bc17f41ad83fe090418a80290359090617f80b101920bf414d92272d160cfc120883125864a7c225830c85df0ab407340c981920bfa0bfc5c9070d0326064817f03420ab41778373028e05b40ff842703510dceb46812082ff0324177817f03420dcc004944b06060c5497b8230862b5aec09040bf817e0c52171c2e30629036606c831485a7597c18a41a385a60c5204ac0950629004600881a2840f081c18a410d821a0c520a9c15306290e9645983148067004401942d180220b4418a4039862a004401c42ad862a0044156416f82de0c521c4c01107110e6e008895a858f0b1c18a4253862a00441294399889e0c521cbc0110e350e464a48314871f0e5c18a438d8f6e0c521c5c4e506290aa61548314870f5aa418a428f862a0044147426f862a0044137407580ea0c521c2ca5b06290e0e3bb83148703319418a437fabca0c520a5c3150022052a1bec0110c090dee581831486f32fc418a42658022099418a40e38022038a1bbc60906290da626e831486cf3da418a425d862a004412e4365a9fe0c52123c24706290d864c1831484930c54008824886b30e6418a4357892e0c521aac3af06290d46008934286974fb418a4235802208d418a4347ada60c521a2c7550629027e008809e83c30c5400881e0839b0c5400881cc8397072c18a41c18022070418a41bf862a00440df41678022059a1a0c011091106be0d78314867700449e24339a9b20c5219ad2b506290cce4eb8314865f004471a432da4e20c52194c31500225192192d0fb06290c8685b8314863f0044383431b8c820c5207cc01101f10c5e0088c788627004456a430d80223472185c0111a410c16008889e8607004463842ff80222a42179c01115450bbe0088c3085d7004465c413d827a0c52174c66d06290b9e337831485cb172c18a42df8b9e0c5213fc5cd062909060088d24846300445c1420f80222b62102c01114a907fe0088c7283f719c418a41ed8ce60c520d6c01116c106860088c7682ff00440d68c768243004459040c981ce0484961816d019200449488c3081930044961816b019232e20b5c32b024b02dc4a241218022048465d8b61100a347c1769291177d048600880e7028e05b49618c7681fb01bc03c893c81f71a9c35885db0c3503b651f800481d301e431440c985da2dea063c4ab1a9236f44a38dd0812f011c936973c806f135404083a105be00dc055408b816e1cda031c0dd02110146921827a804f13e427d8132804303ec1354015947e02141d083d88023004409080150022088c0098211083d005611d80430c56004400a80270a62014451f84d10042032404b81248043005451f84d10022009c29880c70096021401084f9116e06aa028c0430c560054028801100c618a426880c701220d84134816b0355018e0088005047609fa00ac06300220054291816d01161e7c118841d018e088c07440c7845a004a00ac315018e005405f808b8026018c008816d0a46) (q (ReplayFast.packedGroup 6 0x216c461840505d20dac26d405180a200a40534051814e4c2c02880a701161f9c03e8511098e0ff4144408b819e02dc09d405180fa022c0538869098e506c066888501ce228c86580510559033698580a7814e033428c80d901bf22641a3807c81b3022c40c886d0702095a066c0a705dd032603e870b0a22184426a83e707160dfc2e4885911b61014399836b0d4637a41ef40a7900201f4045875b01e20324053839d0e1a039c26a80cd00de0f5406c86110e163e3c06f801b0eb61c34027870501521b4456d86c281bf01f42888611098e506c29d8887052e21bc46c805c81b301f438688690436142429d86d12321033603e870d1c2e01dc073830d0b9217a442a88a70c22131c1c340c981920b4407340c981e2146409d80dd232e1f54a628256814f112c2a8408b8f1206a404583071001022e2e28789120e06a203ec305019201f40458031024101f6053807d028e05b2053c2ff014e02c41828317047a08ec11840a7819a01f2045c08b00fa029c066c1690241029e03e8305019a0b64395816d01b2037c05382f705d65a3493d82ad045e02542ae40a7894e18cc053870c81bf0c14195833105d62b8c18540d980fa0c1406682d90a163fdc17a816d02c213b417d816f05da0c5c17a8fad045e04c411d8b7a819b022c18282d900fa08140b483130a163fdc17a82f705f60584179820f09da4be411781308117022c1828901062602c41b9820e81175dec182407d819a0484182808b00fa240412b408b811607fa03ec08b03fe1cac04580d90e1a033403e889481b30c14045847305b2039c27684eb055a0b441ce81d70355033604583050e56039c15680cd0e1a11cc16c827a819b039c053c74f0559022e058808b062e00a418283730241022e28c825680fb0c14480812080bb1c0c47786fe809f050445680f8806304a4067808a80431cac00dc2970062006c010837d00ba1c34027889505b2541c199404f852e07fc027922080bb00a4058801b0aaa0a9c006839705fe0c5c11e8120809f0b6444a402180621be400b80310036505c00484210a3e0b8c01082d9024609740ba40218062005c37b94170012147c8df802101620b0428f82e3025e05b414780b70ede0d12010c017282e0024210851f237e0b8c163812f051e05d200dc031002e008438686f70df20a5c18287e70a22006c40f8399097e432444288871112218c8eb807d100201c402e804f271901f618285110fce0a5c038805d009e043c07a8289054e04c44ae8864809f0c14037807900ee013c43280c5061a03f405584511131017618282971c5e24dc03b8289054e219200dc30521c601c406e8937111a38bc144880100de057c00d8130809f216c30885c10f26101a010c03105c6005c010403f869a00540088dc28077013c0238628804300840148800804302c439a870b060a1444308829700420a2407b8309269223b4437963b0e661a5c95191c1022a0954409915680431b9437c82a70076207c03884c3054e2194078830501621cd414b8077068e043c44c87d50fb653144288285004222d413b9778807721940388467299a438c027834d00ee00240024031802e00c401d8009007e08ec04c403b802e42ac01d855c807f005c11d803d05a228fc1a1403d89a6065201dc017006200fc01d805d042201f42c3803d1f4e3a7c7e48093001201a47e0823b0132029c16f836d170d026606f8195094a245201ec017006200fc01d805d042201f42c3803d1aaa3b1c6a98e9900123afc02282cf0fea1fdc4238883019a0dd416a81e7018e026475240cd85a20eb42a48de703d2065201ec017007600c401f805d042200f40cc87f50fee211c44180d9203e0024070874b0199038600b8031007e00ec02e8211203e002480b8f470016365403e858706ea0a940f380c71faa02660e981b30132064a06cc03d03321fd43de87f3108a1fb48aa872d002e00c401f803b00ba084403e8587012612540fa82b9047607e40f9856107d217d416f81c703760b9c35588bf02a237a426a85271afa34dc0ec8d4a80fb42c42ac8fcd1b9e374c7649021214207b43968731007a024c00488bd0332424c3f687f522aa1ef424a83ff105e0ae40fa405d80ba42d47e7868f001201a484b82cf0fea1fdc423888300fa3c7c02180d903ce08747fd40d9812e249a03ed09708e2232c16f892703d22e1a01dc03f0062005c210821703ba083402e909720461a3c06c80df00fa089c11780e11ff600ec85940df87a6065206cca3f124d029e2a182df046100fe00b860b0c221a3c00480a7041a117c06c803f2dd6166c397902681b3426c397867a814f005c01880a701b2065430580430d1e00240da81e9031a1cbc131823306410366305805d0d1e00244b0819503d21e94857822f04c5029e26a860b0d1e0b442a480a680d3505c73f82d1099900c603486110c16005c0f580d90b3e00d48af9169041a0d04018845f06065bac15240d980d2182c308804303d611643f8821f05560c1409082d905f2129a034c01700d2000406c81eb041a1164347828304c503660348dd50002005c364802b03d603643f083970df656e4141821300f601dc2ed85e1077e019c13c82c481b301a400b80d905a21a3a06cc069002e408c85a85c90086117c21080350682024c84b8f1f08e21e4c465811b103e158441f82470269) (ReplayFast.packedGroup 6 0x3440be403f80fa004c308872b0aba429c16c81e104c2015c85481a3007e097a02bc01300fa18448538ec70146085c7e48211203e157416c863b0bea07f44059135059e023c848403f89fa04a2009c07d0026040c11d803f0dde1b1442488530a1201dc9c4873b114a02a493d881702da17fc438403f80fa040c11d80df002620cc308851100ae212442588410706135401f805b00e6017c08e8331016e1cdc0a9864b045e09a202dc07d007e040c02b884b10661844070830c807f040c02b8013109200fc05382ad0e9e05b4086403f80fa040c41980570c22212c288823b10820e0c26a805b00262124366853501be01cc01f8047009604ec0e1891102da224c19880950c76033202dc07d1096004c42486110b92038c19781ed00e6231c37491b1299a432443b405780fa20cc30881030476037c009805b055a01d436288a710f214d43668077015622e412984d510360cc402b83c30bc2019436c80c9053a1b0a02bc07d020601d441980df00b621e445c881b00261b1419880b7055a08ec45380770156135412986cd0a6a184401f804b0e6e070c3578057045e559a03ac07d0206016c15680df10661c3c28886110476430c26380f7110e01d41c3886f0c76172439980410d4603a41298565147e02a426a81c32ace0f64198870d1bd103a603780e880b701f44198611020608ec082806f00ee01e445384d5073a131c0bf805a820b040c00981050d8a1d3c0b680e7014e043633287bf0f3e1abcb718056820b01f406f88330e1e144430881032186131c2b2888700ea0e1c054886f0c76172439986bf0d460414386801b0dfd041608186cd0e9e05b407387bf02760c3403495b72769040e009810c81ef05b417740f580fa1864201865481db0b442f4830c81c3172408140df912a037a045c12301161c3206fc0130e69033603e84d7110a218c2ec928701520e4c49284bc819314d48278d99039a12f42d185990385029e168829a811704fc3f88327026501ce03e8265065901c603e850907ce0ce2009c01300e101a616888370559014603e89410669004e009805102da01cc034807905a200149488a3e80e701f4009806905a201e42648051127605b4064871501be0334045850928360ff4444924b23da0304039863b0d7e110421f84a5096e22d4275801f11ae21ca039c07d002601440b680690992032438a80df019a022c28483fd0182506c444924b110a432c450807905a202ac5bd811d12761d843ae82f5093202dc9ff884f014e01cc43940df80fa004c18d830f06d21b0a066c07d002621e443d850907f903260098051006205b2055c1b501d901a603e801300a205b411d8069011614240558b7b122e1644067885506c206ac164887f02aa030414640ab80fa004c04584c72836222c4618885219601a4028893b02da1d6c4c0873b01521354018871506fe20ac1ce8025016e04943e6826f0482110a012c2f502ae0092045c0130fcd01a611d801300a205b408e927b124602a403488a710f201dc1bd958c80d31cec1a9887e80b702ac00483de804b1d7c3b086c10c76295a010c02508da03542ea889b0d321b3c2b6831106b6063c2d6401380d2018411d80130896037c034806f019a01440b4881910da0c6c490401381ee01f4066875b0042004c02d85e1065208d42fd845b0b920e2c44c401383c2072c0d1801280b701f426980210116016c034805102d20f6448884b70756032408d408b895600441ec405b80a205a406688190042134c03485190a621d6c02d84b70d820f64a4081230381016e28c8531069a0eac46b804b1222052a010c0f700fa014407a854d09a601a429886111b8600842f486e30dd220f41a68e7f008e3d6440f402180fa014407a854d0c22370c269806901c2008402d863b002608ec1ec80c9096e0eaa02dc07d00420384078805101ea15343088dc309a601a403785190a621d6c08290a3024606bc154805b06d6022c1f38898804301f407080f100a2184407a854d213a134c034806f073a24441b5804b023e18ec04584e107ca0b3421e953d036a0084210904f1f8a0a842c588212335022e03e870b0a221844202808b10ba217c3ae91d711c61b04246810f24a61cca08fc07d073a18446e085110876073c1f284fd04561a840d540f580fa033402881692b72112c07a881902370d1c43e40f580d256e41ea844b007a03261c08898807b048c28c840d059608ec01e406980a2032403c933f00fa134c02880c900f2033428c85310a9e0024739806906da1844741881f296e04bc12e406980fa3524739836d10ce52dc03486bb018e24ba064c07d01ea01442a680f70012184422584d101c2033428c8531019203f42e485e90bc221fc03b81ed1a923a0c45e8249298a048a07ec3df1bd2005c97140f7819a20ca07ac0f5019a001403b81e281eb01f4066851909a2038430885110e1603d407b800500ee21fc2f480210c5202ac25c84b70e061a8c18f87331216236c43d94c5041503de268839d112e0f6c2f481cb1cee01dc43240e181c2014207ac07d0a220c6c1d2891f071503860b48800819b14643c880cd024605140c282c308190366037807901f50336028816910024b0c004944b103e30843f187e506ae43d48eb80cd08962262066c07d0fbe27ec14b86a3010d029e36785dd0531022e03e88ed11e2))) (q (ReplayFast.packedGroup 6 0x64073801b08420fb4026820d033e007c01182f9050e09ac003823b09fa03541b8874c803f013409781770456009c27e801f025a03540f2401f809a05dc299822d039e110464f84a5096e035400f819111ee0ad406b401b802600640088421041a1f3400d82f9004608ac013c22d087d008e03e802320f9006e03e87cd0e6e04240e88287045627b405f843e8033085c008c0e7028e14cc00d80270022168c00c8939018d006600d80270b461f3401c843f11ba10f42fb832900660e2425283a30032179c8a440398122006a013c04305c2006e009807d003608dc17a82f9004e08440ed401b807e006c01c82110476013c002828100a208b411281cf14da053c03d808880a3004c00a814704d212d4091889504fa139c1808337043208d43078bcf02ba09d4967404f802608ec01c8211009e08b4114805105f20a1c27e873706e202f2028c5f701ce051c77d8fb920fa3fa4056804511a2420449c8234809f28fc0e7403f8026006c01c82110caa183432485d7008a02b401f82f90c66089431185d111a206dc0da86310bc611f448d86e70b3203bc4a98836807f175c32a82bf247500e601c800181ea000201cc0132daa00e47df803f05f2053483e403f802a01f416e8829226a1e8c0528ebc807300fc00a82dd1052209c89a9155059e00e201fc01305f2053403e8023a106100c75b401b802601f411580a90a5e006c17c8119266e41f46d486332b061f8c20083ff0806215c84182bb0422403a00dc0130456006c32a860d0c660bf40118603044e188c0dc80592942061a011c01301ce08ac31982fd0c1a1954054814700de008c06585e30f861f143e4911d23ae232401f8631038a01f40228147059e1fcc3e88825054603c4ada816d022a02841b680e5232d00fe2e480f503d9006e00a801301ce08ac0a382dd1052209c89a915500720b3c83e830100360cdc011904880370b3c7388183036a089c00d40399f7e3a7403e80a3080607d47e282111f45008eb6c810902d9006e00a8123112a05e413580bb179d005603e8013002a081c02786110fe2146408482570596010c00d84211cfe595c273822d044a08ac1ae923b1022008c03e804f0c220d7c01f854d216a42cc81e80391ff500fe1af90a5214640dc7f880398b2617d434b889c8047423c2a69096803701f402786112046153480d4015802601f401182d900a6006c39581e1009e225400a863b0652068c19a8599075e22fc0318050802b004c01182d90036013c28c8257021208ec029872b007e152c01c8235002a001431488ff01d2298200ac047002900e6009802305b2048c0278519042e1fc4029801b0a6217e42fd8c13048a371400580651b71008e03e801b0c32014c32a82110146008c00d80390bad014e39580528073004c03e81f503f20ccc2fa88e311860cd2011c80b226a085c167860c8037013c004806b0072008c2a6801b0cf6084410b859b0c7a0afc039401b802600e402782d90212013c011854d00fa004c16c87f1009e1cac0b381e10056006c00690bb115a0b12011c04f0a32095c03e8013009e1344225806b00120b6412385c900ea0f040b1804f0a32154c298802309f604ec0238211047621ac1a680852a7a08e43b68101016501d602785190f42134401182db01861e1a01cc039002601f40358009009e184403a807f06da022c16c82910cf603742a6813a811701f4035804f001201d403f84c106da146430887f100c622fc0f6827f05ca022c06e892b04ae137c1b183e90a9a143c80b86a502e644f4039408b8212013a031c07d009e43d40318ca280ff2a5403e801300fe013c1bb889519160034b458c3480ff008c5924075800e013c28c85310e56132ca5380eb0056052412e405180fa004c02785190a621cac19a88bf10de0ccc091805109960972028c07d00260cd445f886f066622540288c8a80d701f400980090e56078402780230c760ca42fb85a10b3239fc03f807501160cd4463806b09a601445748b6f0fbe1ff414b90db1981014603e8013066a231c03588bf10de22f4865802321ee0de40288301066e12748fa8a588117199401c407f80fa004c31d804f08960cd409e8895117e21bc199407580fa004c31d804f066a22fc87a886f19460ccc0314073802601f403982d90a7e190c051946e80e701f40fb81f501463b32032c775059d013e009807d0e56006c0328611009e0004039855d0bc618c43868211042e0a542eb86190c1a0ccc04981c500fe238c3f688c322aa51bc19a4073802601f43958611009e00042cc83290b92019401f824701150196009807d0c22013c000872b00ca0ca403985c9048e02341c8407380fa1cac00d8611009e000403280f90bf60ca405382ad088602a416884d5061a017403786a301964db41b2406580fa184402780010b32168439582d109aa006c02e404f80fa004c01186110e560b6400d88950e1a019402788ad00ad019603e80130e560b6444a870d004618440f08056809f004c39582d9112a1c343f8801d045a00fc03e8013055a029c39582d9112a1c3400d80230c2208ac027805782da3e3a01fc0572151008e014807d0026008c395870d0c2200fc16c833311c6239c461883b05ce0cf431d82f51f5a13b40b0403f8e56022c011c11d0046004c3d6803f055a016e09480c109fa062c3f880cf0592) (q (ReplayFast.packedGroup 6 0xc2a88009004600d403b80e30132095c1f5813b1bbe17947058d39002e044c06e80ab1cfe02d40838015056603143eb40358016000c03d8047019e02c403140238016000c02b8059019e02c4039401f8052002a00cc04503e20662000c4210016000400c86f702ee134431482db0a9a058c36f8322803300041f684210016134428c85310a9e006405880fd006a0efc56681428033002c2108001002e39fc11d820d037e002c014842101ca00740c9807d2cae024c0844001837e1084000801f003203da00fc01b0016146400f800d0285007e00584d10a3200042a7801b07da06fc106823b084205dc29895eb1cfe595c00f82bd02e200f490f80f2803f002c01481110165000600d800b037e083411d842102ee1464000801f0a9a058c09d86df04ae1e8401b88ab04b60ec4112971e803f001407580f9004608b4112822b003d000617a80370a9a000404b80f8806f04ec11f825b0a71006e058800a803303d404b801c8017000c156801b0e1a002c10681bf0842000407581c9004602fc00c81910c521bdc112822b01f2007e0a78a6d037a022200cc00b00361c341f686cd09aa0b8c0ef80490699002e00d870d0d9a13541718003055a002c00c804b003e01040478895045a22dc1a6401f865e012c01b81e907ba0c7c2d3802b03350066005801b0e1a000c15680910082023c44a822d04d1002e00182ad0016017c00d870d0662225439b80950c96006432d8043046a070a00cc05f023a0cc40b2822f02a5002e00d870d0032007c0058894803f135400182ad0bc218a41ec83a10179002e0978137003e006c00182ad09aa112438682e3001605ec108809f069203bc281400b826e04bc02182490c16118c6b68d351b72353c00580a3014a02ac013401f81ba006c00182ad09aa1124386860d0caa007c2cb8045059e0a5c3f987f50fee2114423888306ea00ec37485e100561a2c1a480850196225434a8639254a067201dc29709aa000c156862900ba18c435181c503ce201c31181d500cd007e00d870d0d9a13541718003055a18d42f186f70f6a00ec0f4834c8037022c00f8003055a006c021808f84460102045c01f0b460ca4047401f80060ab400d8fc90aba372c6e39091003e182c1088ec7203e028c05280ab013620a4013808a8137007c0b38003055a006c7e49091008a165c89a884303320dd409c90aa804f0aec15c882f059e22f43f68c2705cd007e00182ad01a5006e0df842101a5006617780038022112c00d8003004e1d3c344400380220024225801b0006006400f80f680330044225801b073a1c3405f86cd09aa006422186bf0f3e055c04d4019823a00440ac815b11c21632001c01b0182006c05b87370252000c1ce801b023a059425480ff097602dc3e684430c4e0044225809d2e9a1a6c00c86fc813b0e7400d80b70f9a110c008844b0032088c0c94013873e004a00ac0150139003e0078012821b05bc0094105872a004a081c38f00250406138801280fb0054232400d8026003403e40f98f8201f207bc7b300f903d6757807c81e3005430740ef83b601f2075c19f00f902d605a801281d35a2c00940e5925e01f2071cbb10025038603e83670025037e869801281af252c00940d59e92004a069c9ed00f903461ac8012819f205400940cd86aa01f2065c015290503263a9807c818b53ac03e40c3864a01f205dc40300f9028e051807c815b0db403e40ab87fe01f2054c3e700f90296200807c8143142403e4099853e004a04bc3370025024e17c8012811b0bdc009408b802a0b72042c0150d5101fe00a8cbc80f700545e14075802a32fa039c01515e501b600a8d2c80d700546984067802a2f2a032c0151719018e00a8bce80b700545734059802a2b8202bc01514b9015600a8a9a80a700545754051802a3202027c2fb0025013619f8012808f0054582403f802a2d9a01cc015166900ce00a8b74804f006c060839d02820ecc11d80110012000c04c401d80fa422c75d840320fd006e03e801d0022112c00d870d0006085c11d816d1d3204ec7c48f2d014a0c34023808510d601544688f38803b0044225801b0e1a015c03e80390012100c0b68f7a80370044225816d0eca0044001844b061a14cc1ce816d0276011c36684d501360d349da82a721b6006c0bb817b0af60ecc021401b80061b34008844b061a0e740b6813b008e135404d80d3032d000e008844b003a000c00f801a803b006c008844b0629006e008844b004e01f4008844b07aa0f1c01985c9073a176c2f0801d125e006c11a80a902810076008844b0bc2176c1e380330b92031400dc07d0026005400e840303da22f4463911d2362135c5b893372bee006a00ecf03044208ac093801c806700442258033007305b474c40338022112c013c39d0e1a1b8c2ed85e100560d24332877b045601b200dccc302460962008c0110036009c0e788dd0f9a08b405b40278182004602f92c3002a0044595401b804e14940198803004e00cc01c8591152e5a34544801b266a2a7201cc02700665a34013803300720bd40924039802601f4013803300f204742929227186e14242a088892496475c20691ed12a2025a019d2c300bd009e00a8011165603043a78a9f0e1a157400fc05b002600540338c8f04760bb45c6401b9b0601f200cc6650e19004603e80130022) (ReplayFast.packedGroup 5 0x100520012000c001001a00b4005800500060004003800d005a048c00482f5009a20d403c84d125861e44008400d80020014004800f001200ac009800d0009004e0008007016608b42ba400f8f02005a005c297001500260028013001e005430090871b6636dc004907f003a3aec05d80a50156084410b80a32026009c7de4015800200140078319091e004c02780931659004e0d080008023002406c400f800a1e44000400b8002001400180990f22021c35b82d7072e0852003c0050a2e0002002c003000a0064003800b021a3242005c00b000a30f2003c0030032002c007804f0e2a004c5bd801101da01bc08280d7000e415c58c40078006000400c800f0016013c38a801316f6004416880ed010200ac1568007010600bc2f484d5014e002400a8525023a0304234802101b50046001800b002230dc0818c32802b0004292800b04da0944085811704ce24ec2bb869d0d3e005419d4019800216440b681a8801f000c00080d502021c5412681b08017002c007401580d20042007c00102da06a4000800300be0b44004852502da001436884d500560fac09d80b901da0c3407d86f7001e2e3c57a90571711000e00180151495005e00680b2802b0004b5d80150022029c1688a9709aa00040508541110a432c060874f0b2214dc29281610f122a7438a8024802b000408e8525055a103405b8331002a00042c8800b0142150444290cb153a01c49218aa4802b2b74000859100162a9c04680a925662bb4070871506360d2c36384d5263222f41c981fb0b920e6a005c16b0001000e001814702da000400580e700060ab499a81a920ae2a72005c003152d00163778000800702c4001800d15124a8c54e40038002145c0a28791056e1a0a000c055000201e4001800900c20012001c015000201e40018017047628fc002854d1ce602b40054017802a000403c823b0006132c28c8531294e04bc12e8001147e00142a680e4802b000403c80030a325d3c00480150016132ca0b8017047628fc0078064802b000403080c88017000c00080b100d6037c00680748007000c00082d100c247b2001c05300020b4400880510142000429e888510c6030c06682d101ce05b402d80730062147c0d64001801600a400580b1000200cc000800b000600fc01180d1001a00e2000c0230016000c00d800100da03a4006807e8003008c00d800b000201bc06780af1406003407840018476007c0118035002a002c03b80050a9a002400780170476000426885310a2603946a48e731c523a1c1088019031237f42cc80c6802b002c00f823b0a32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37754 : (runProg 6 (evenMask 217) (s37754,get4 s37754 0) p37754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [40, 46] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  intro h8 h16 h22 h26 h40 h64 h70 h76 h78 h87 h88 h90 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7583,(R u1 Z3 1)⟩,⟨(R u87 Z1071 87),Z4560,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1961,(R Z5460 u22 22),Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R Z6765 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,Z3739,(R Z7803 u40 40),Z177⟩,⟨Z1394,(R (R Z4961 u22 22) u76 76),Z1394,Z1394⟩,⟨Z2201,(R (R Z5636 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2874,(R Z6877 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4062 u22 22) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,Z5201,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z5767,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3101 124),(R Z7152 u40 40),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z899,(R Z4340 u22 22),Z899,Z899⟩,⟨Z1772,(R (R Z5343 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3293,(R (R Z7385 u16 16) u40 40),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3582,(R Z7626 u64 64),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4608,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z1993 u70 70),(R Z5497 u22 22),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2771,Z6785,Z2771,Z2771⟩⟩,⟨⟨(R Z244 u70 70),Z3794,(R (R Z7836 u40 40) u64 64),(R Z244 u70 70)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4993 u76 76),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2226 107),Z5658,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z6951 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4114 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,(R (R Z5239 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u109 Z2363 109),Z5831,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3145 109),(R Z7293 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4426 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1819 107),Z5369,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6597 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7410 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7735 u40 40),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4708,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2047,(R (R Z5599 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2795,Z6813,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z3828,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1493,(R Z5014 u76 76),Z1493,Z1493⟩,⟨(R u43 Z2244 43),Z5697,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R (R Z7022 u40 40) u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4222,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5264,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5992,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3188,(R Z7325 u16 16),Z3188,Z3188⟩⟩,⟨⟨Z999,(R (R Z4454 u26 26) u90 90),Z999,Z999⟩,⟨Z1870,Z5396,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z6657 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3382,(R Z7473 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z7778,(R u65 Z117 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z4939 u26 26) u76 76) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2101 u72 72),(R (R Z5617 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2831 87),Z6851,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,⟨Z1547,(R Z5040 u76 76),Z1547,Z1547⟩,⟨(R u45 Z2310 45),Z5731,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3082 124),(R (R Z7067 u16 16) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5290,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6242 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3235 u64 64),(R (R Z7364 u16 16) u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1028 88),Z4500,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1888,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1888,Z1888⟩,⟨(R u124 Z2668 124),(R Z6721 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3460,(R Z7533 u40 40),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R Z7599 u40 40),(R u1 Z8 1)⟩,⟨(R u87 Z1083 87),Z4574,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1967 u40 40),(R Z5474 u22 22),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2731,(R Z6771 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z191 u76 76),Z3760,(R Z7811 u64 64),(R Z191 u76 76)⟩,⟨Z1403,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1403,Z1403⟩,⟨Z2206,(R (R Z5641 u26 26) u90 90),Z2206,Z2206⟩,⟨Z2880,(R (R Z6895 u40 40) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R Z587 u16 16),(R Z4076 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1591,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z5773,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7160 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R Z907 u26 26),(R Z4350 u22 22),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,(R (R Z5347 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R Z6426 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3297 124),(R (R Z7391 u16 16) u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z7699 u40 40),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4632,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R Z2017 u40 40),(R Z5508 u22 22),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2778,(R Z6792 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z300,Z3810,(R (R Z7841 u40 40) u64 64),Z300⟩,⟨(R u124 Z1457 124),(R Z5000 u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2230 107),Z5664,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R (R Z6986 u40 40) u70 70),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4195 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,(R (R Z5243 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5841,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3153,(R Z7302 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4430 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1833,Z5375,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6605 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3323,(R Z7443 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7748 u40 40),(R u65 Z64 65)⟩,⟨(R u88 Z1240 88),(R (R Z4922 u22 22) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2078,(R (R Z5603 u26 26) u90 90),Z2078,Z2078⟩,⟨(R Z2810 u23 23),Z6836,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3832,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1510,(R Z5019 u76 76),Z1510,Z1510⟩,⟨(R u43 Z2251 43),Z5709,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3019 43),(R (R Z7030 u64 64) u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4238,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u88 Z1660 88),Z5269,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2479,(R Z6026 u64 64),Z2479,Z2479⟩,⟨Z3199,(R Z7344 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z1009,(R (R Z4466 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1876,Z5407,Z1876,Z1876⟩,⟨Z2628,(R (R Z6670 u40 40) u64 64),Z2628,Z2628⟩,⟨Z3399,(R (R Z7478 u40 40) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R Z7784 u40 40),(R u65 Z128 65)⟩,⟨Z1361,(R Z4945 u76 76),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5621 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z6857 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z492 78),Z3880,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1554,(R Z5046 u76 76),Z1554,Z1554⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),Z7087,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5297,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6296,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3239,(R Z7368 u16 16),Z3239,Z3239⟩⟩,⟨⟨(R u88 Z1032 88),Z4516,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u45 Z1898 45),(R Z5445 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2674 124),(R Z6732 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3465,(R Z7540 u40 40),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z7608,(R u1 Z18 1)⟩,⟨(R u88 Z1125 88),Z4588,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1975,(R Z5480 u22 22),Z1975,Z1975⟩,⟨Z2748,(R Z6775 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R (R Z7822 u40 40) u64 64),(R u1 Z195 1)⟩,⟨Z1410,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2216 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u88 Z2885 88),(R (R Z6923 u16 16) u70 70),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4088 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1602,(R Z5214 u22 22),Z1602,Z1602⟩,⟨(R u45 Z2337 45),Z5784,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3117 45),(R Z7172 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4365 u22 22),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1782,Z5352,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u124 Z3302 124),(R (R Z7397 u16 16) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7708,Z35⟩,⟨(R u87 Z1186 87),Z4666,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,(R (R Z5590 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2782,Z6798,Z2782,Z2782⟩⟩,⟨⟨Z315,Z3817,(R Z7848 u64 64),Z315⟩,⟨Z1468,(R Z5005 u76 76),Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z5670,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),(R (R Z7003 u40 40) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4206,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1618 87),Z5248,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5862,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3177,(R Z7311 u16 16),Z3177,Z3177⟩⟩,⟨⟨Z982,(R (R Z4436 u26 26) u90 90),Z982,Z982⟩,⟨(R Z1859 u40 40),Z5382,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2576 49),Z6618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R Z7455 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R Z7758 u40 40) u64 64),(R u65 Z71 65)⟩,⟨(R Z1276 u26 26),(R Z4927 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2086,(R (R Z5608 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u87 Z2820 87),Z6841,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,(R Z5027 u76 76),Z1516,Z1516⟩,⟨(R u107 Z2273 107),Z5716,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7053 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z750,Z4252,Z750,Z750⟩,⟨(R u88 Z1666 88),Z5275,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨Z2483,(R Z6082 u70 70),Z2483,Z2483⟩,⟨Z3206,(R Z7354 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u88 Z1016 88),Z4474,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1880,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1880,Z1880⟩,⟨(R Z2649 u60 60),(R Z6686 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3417,(R Z7487 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3710,(R Z7790 u64 64),(R u8 Z146 8)⟩,⟨Z1383,(R Z4951 u76 76),Z1383,Z1383⟩,⟨Z2175,(R (R Z5626 u26 26) u90 90),Z2175,Z2175⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6863 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z3884,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u78 Z1565 78),(R Z5053 u76 76),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2319 109),Z5748,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3093 124),(R Z7122 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4322 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z6332,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3252,(R Z7373 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z1039,Z4528,Z1039,Z1039⟩,⟨(R u109 Z1924 109),(R Z5449 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),Z6741,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3491,(R Z7553 u40 40),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R Z7618 u40 40),(R u65 Z22 65)⟩,⟨(R u88 Z1136 88),Z4600,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1986,(R Z5490 u22 22),Z1986,Z1986⟩,⟨Z2764,Z6779,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3771,(R Z7831 u64 64),(R u1 Z207 1)⟩,⟨Z1418,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z5653,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2916,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u45 Z634 45),(R Z4100 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),(R (R Z5235 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5800,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3137 109),Z7261,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4422 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1793 43),Z5363,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),(R Z6546 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3308 124),Z7403,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7722 u40 40) u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1200 87),Z4690,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2032,(R (R Z5594 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2786,Z6803,Z2786,Z2786⟩⟩,⟨⟨Z341,Z3823,Z341,Z341⟩,⟨Z1474,(R Z5010 u76 76),Z1474,Z1474⟩,⟨(R u107 Z2239 107),Z5682,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2984 124),(R Z7011 u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 Z713 78),Z4214,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5258,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨Z2435,(R Z5967 u16 16),Z2435,Z2435⟩,⟨(R Z3182 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z992,(R (R Z4444 u26 26) u90 90),Z992,Z992⟩,⟨Z1864,Z5388,Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R Z6630 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,(R Z7462 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R Z7770 u40 40),(R u1 Z91 1)⟩,⟨Z1293,(R Z4931 u76 76),Z1293,Z1293⟩,⟨(R Z2097 u72 72),(R (R Z5612 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2827,Z6845,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1523,(R Z5035 u76 76),Z1523,Z1523⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3044 107),(R (R Z7062 u16 16) u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z758,Z4272,Z758,Z758⟩,⟨(R u88 Z1671 88),Z5281,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u49 Z2491 49),(R Z6148 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3210,(R Z7358 u16 16),Z3210,Z3210⟩⟩,⟨⟨Z1023,Z4488,Z1023,Z1023⟩,⟨Z1884,(R (R (R Z5435 u22 22) u26 26) u90 90),Z1884,Z1884⟩,⟨(R u124 Z2659 124),(R Z6710 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3434,(R Z7521 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3719,(R Z7795 u64 64),(R u8 Z159 8)⟩,⟨Z1390,(R (R Z4957 u22 22) u76 76),Z1390,Z1390⟩,⟨Z2196,(R (R Z5631 u26 26) u90 90),Z2196,Z2196⟩,⟨Z2869,(R Z6871 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),(R Z4054 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,Z5197,Z1575,Z1575⟩,⟨(R u109 Z2323 109),Z5757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3097 124),(R Z7144 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4326 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R Z5317 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6378 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3262,(R Z7380 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4548,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1939,(R Z5455 u22 22),Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z6754,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3498,(R Z7560 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7584,(R u1 Z4 1)⟩,⟨(R u87 Z1072 87),Z4562,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R Z5462 u22 22),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6766 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,Z3756,(R Z7804 u40 40),Z183⟩,⟨Z1395,(R (R Z4962 u22 22) u76 76),Z1395,Z1395⟩,⟨Z2202,(R (R Z5637 u26 26) u90 90),Z2202,Z2202⟩,⟨(R u88 Z2876 88),(R Z6880 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4064 u22 22) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1584,Z5204,Z1584,Z1584⟩,⟨(R u109 Z2328 109),Z5769,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3102 124),(R Z7157 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4344 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1773,(R (R Z5344 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2522,Z6414,Z2522,Z2522⟩,⟨Z3294,(R (R Z7386 u16 16) u40 40),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3583,(R Z7629 u64 64),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4616,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z1994 u70 70),(R Z5498 u22 22),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2774,(R Z6787 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z251 8),Z3795,(R Z7837 u40 40),(R u8 Z251 8)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4994 u76 76),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2227 107),Z5659,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R (R Z6953 u40 40) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4116 u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,(R (R Z5240 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5834,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3147 109),(R Z7298 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z960,(R (R Z4427 u26 26) u90 90),Z960,Z960⟩,⟨(R u107 Z1827 107),Z5372,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6598 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R Z7417 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7737,(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4716,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2048,(R (R Z5600 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2801,(R Z6817 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R Z348 u72 72),Z3829,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1497,(R Z5015 u76 76),Z1497,Z1497⟩,⟨(R u43 Z2246 43),Z5700,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),(R (R Z7023 u40 40) u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4224,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u88 Z1653 88),Z5266,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6006 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3193,(R (R Z7326 u16 16) u40 40),Z3193,Z3193⟩⟩,⟨⟨Z1003,(R (R Z4456 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1873,Z5401,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z6658 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R Z7474 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7781 u64 64),(R u65 Z118 65)⟩,⟨(R Z1305 u90 90),(R Z4941 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2102,(R (R Z5618 u26 26) u90 90),Z2102,Z2102⟩,⟨(R u87 Z2832 87),Z6852,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3877,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u78 Z1548 78),(R Z5041 u76 76),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2311 45),Z5734,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3083 124),Z7074,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z775,Z4308,Z775,Z775⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5291,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z6270 u16 16) u40 40),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3236 u64 64),(R Z7365 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1029,Z4508,Z1029,Z1029⟩,⟨Z1889,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1889,Z1889⟩,⟨(R u124 Z2669 124),(R (R Z6725 u40 40) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3462,Z7534,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7601,(R u1 Z9 1)⟩,⟨Z1093,Z4576,Z1093,Z1093⟩,⟨(R Z1969 u40 40),(R Z5475 u22 22),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2734,(R Z6772 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3761,(R Z7814 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1407,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2881 88),(R (R Z6916 u64 64) u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4078 u76 76),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,(R Z5210 u22 22),Z1599,Z1599⟩,⟨(R u45 Z2332 45),Z5777,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R (R Z7162 u40 40) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4352 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1779,(R (R Z5348 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z6430,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3298,(R Z7392 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7701,(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4636,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R Z2018 u40 40),(R (R Z5587 u26 26) u90 90),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2779,Z6793,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z302 8),Z3811,(R (R Z7842 u40 40) u64 64),(R u8 Z302 8)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5002 u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2232 107),Z5665,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6993 u70 70),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4196 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1615 87),(R (R Z5245 u26 26) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5845,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3158,(R Z7303 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4431 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z6606 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3324,(R Z7447 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R Z7753 u64 64),(R u65 Z65 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R (R Z4924 u26 26) u76 76) u90 90),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z2080,(R (R Z5604 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2815,(R Z6838 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3835,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1513,(R Z5020 u76 76),Z1513,Z1513⟩,⟨(R u107 Z2269 107),Z5710,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7033 u64 64) u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4240,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1661,Z5270,Z1661,Z1661⟩,⟨Z2480,(R Z6027 u64 64),Z2480,Z2480⟩,⟨Z3202,(R Z7345 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4468 u26 26) u90 90),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1877,Z5410,Z1877,Z1877⟩,⟨Z2634,(R (R Z6671 u40 40) u64 64),Z2634,Z2634⟩,⟨Z3412,Z7480,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7785 u40 40),(R u65 Z130 65)⟩,⟨Z1362,(R Z4946 u76 76),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5623 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,Z6858,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),Z3881,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1555 78),(R Z5049 u76 76),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2315 109),Z5739,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3090 124),(R Z7089 u40 40),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4319 u22 22) u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1731,Z5298,Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6298,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3241,(R (R Z7369 u16 16) u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u88 Z1033 88),Z4520,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u45 Z1905 45),(R Z5446 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2677,Z6733,Z2677,Z2677⟩,⟨Z3467,Z7541,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R Z7611 u64 64),(R u65 Z19 65)⟩,⟨Z1130,Z4592,Z1130,Z1130⟩,⟨Z1980,(R Z5482 u22 22),Z1980,Z1980⟩,⟨Z2751,(R Z6776 u16 16),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R Z7826 u64 64),(R u1 Z200 1)⟩,⟨Z1411,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z5648 u26 26) u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u88 Z2886 88),(R (R Z6924 u16 16) u70 70),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z618,(R Z4092 u76 76),Z618,Z618⟩,⟨(R u87 Z1603 87),(R Z5216 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2356 109),Z5785,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3119 45),(R (R Z7182 u16 16) u40 40),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4367 u22 22),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,Z5353,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z6446 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u124 Z3303 124),Z7398,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7711 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z1190 87),Z4676,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2025,(R (R Z5591 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2783,(R Z6800 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z318,Z3818,(R Z7850 u64 64),Z318⟩,⟨Z1470,(R Z5006 u76 76),Z1470,Z1470⟩,⟨(R u107 Z2236 107),Z5671,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2975 124),(R Z7005 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4208,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1621,Z5250,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5871,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7314 u16 16) u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z986,(R (R Z4438 u26 26) u90 90),Z986,Z986⟩,⟨(R Z1860 u40 40),Z5383,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6625 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,Z7456,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3660,(R Z7762 u64 64),(R Z87 u70 70)⟩,⟨(R Z1278 u26 26),(R Z4928 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2087,(R (R Z5609 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2821,(R Z6842 u40 40),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,(R Z5028 u76 76),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5717,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u107 Z3037 107),(R Z7058 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z751,(R (R Z4262 u26 26) u90 90),Z751,Z751⟩,⟨Z1667,Z5276,Z1667,Z1667⟩,⟨Z2484,(R (R Z6098 u64 64) u70 70),Z2484,Z2484⟩,⟨Z3207,(R Z7355 u16 16),Z3207,Z3207⟩⟩,⟨⟨(R u88 Z1020 88),Z4480,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1881,(R (R (R Z5432 u22 22) u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2650 u60 60),(R Z6687 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3418,Z7496,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3712,Z7791,(R u8 Z152 8)⟩,⟨Z1387,(R (R (R (R Z4953 u22 22) u26 26) u76 76) u90 90),Z1387,Z1387⟩,⟨Z2176,(R (R Z5627 u26 26) u90 90),Z2176,Z2176⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6868 u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z3885,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1567 u90 90),(R Z5056 u76 76),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u109 Z2320 109),Z5749,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3094 124),Z7129,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4323 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5309,Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6346 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3258,(R Z7374 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z1042,Z4532,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R Z5452 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),(R Z6742 u40 40),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3493,(R Z7554 u40 40),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7619 u40 40),(R u65 Z23 65)⟩,⟨(R Z1146 u70 70),Z4604,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1990,(R Z5492 u22 22),Z1990,Z1990⟩,⟨Z2768,Z6780,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7832 u64 64),(R u65 Z232 65)⟩,⟨Z1419,(R (R (R Z4989 u26 26) u76 76) u90 90),Z1419,Z1419⟩,⟨(R u43 Z2223 43),Z5654,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z6938 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4104 u76 76),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1607 87),(R (R Z5236 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2360 109),Z5816,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R Z7264 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z936,(R (R Z4423 u26 26) u90 90),Z936,Z936⟩,⟨(R u43 Z1801 43),Z5364,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R Z6578 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3309 124),(R Z7405 u40 40),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7726 u64 64),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4692,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2043,(R (R Z5596 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2787,(R Z6805 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z342 87),Z3825,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1475,(R Z5011 u76 76),Z1475,Z1475⟩,⟨(R u107 Z2240 107),Z5685,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2986 124),(R (R Z7015 u64 64) u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4216,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5259,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5972,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3183,(R Z7321 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z993,(R (R Z4448 u26 26) u90 90),Z993,Z993⟩,⟨Z1866,Z5389,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6632 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3375,Z7463,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7772,(R u1 Z100 1)⟩,⟨Z1299,(R Z4933 u76 76),Z1299,Z1299⟩,⟨(R Z2098 u72 72),(R (R Z5613 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2828 87),Z6846,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5036 u76 76),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2301 45),Z5724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),(R Z7063 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z767,Z4280,Z767,Z767⟩,⟨Z1674,Z5283,Z1674,Z1674⟩,⟨(R u49 Z2492 49),(R Z6166 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,(R Z7360 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z1025,Z4492,Z1025,Z1025⟩,⟨Z1885,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1885,Z1885⟩,⟨(R u124 Z2662 124),(R Z6712 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3436,(R Z7525 u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3722,(R Z7796 u64 64),(R u8 Z160 8)⟩,⟨Z1391,(R (R Z4958 u22 22) u76 76),Z1391,Z1391⟩,⟨Z2197,(R (R Z5632 u26 26) u90 90),Z2197,Z2197⟩,⟨(R u88 Z2870 88),(R Z6872 u40 40),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4056 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,Z5198,Z1576,Z1576⟩,⟨(R u109 Z2324 109),Z5759,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3098 124),(R Z7146 u40 40),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4327 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R (R Z5340 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R (R Z7382 u16 16) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z1067 u22 22),Z4552,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1943,(R Z5456 u22 22),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6758 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3500,(R Z7563 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R Z7587 u64 64),(R u1 Z5 1)⟩,⟨Z1076,Z4568,Z1076,Z1076⟩,⟨(R Z1964 u40 40),(R Z5463 u22 22),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2725 113),(R Z6769 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3758,(R Z7805 u40 40),(R (R Z188 u72 72) u76 76)⟩,⟨Z1400,(R (R Z4964 u22 22) u76 76),Z1400,Z1400⟩,⟨Z2203,(R (R Z5638 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2878,(R Z6882 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z579,(R (R (R Z4070 u26 26) u76 76) u90 90),Z579,Z579⟩,⟨Z1585,Z5206,Z1585,Z1585⟩,⟨Z2329,Z5770,Z2329,Z2329⟩,⟨(R u124 Z3103 124),(R Z7158 u40 40),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4346 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1774,(R (R Z5345 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3295 124),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7631 u64 64),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4620,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R Z1995 u70 70),(R Z5499 u22 22),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2776,Z6788,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z260 8),Z3799,(R Z7838 u40 40),(R u8 Z260 8)⟩,⟨(R u124 Z1446 124),(R Z4995 u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2228 107),Z5661,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,(R (R Z6958 u64 64) u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z657 109),Z4192,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),(R (R Z5241 u26 26) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5837,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u109 Z3150 109),(R Z7299 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4428 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),Z5373,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6599 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,Z7418,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7740 u64 64),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4732,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2076,(R (R Z5601 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2804,Z6829,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z354 8),Z3830,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1498,(R Z5016 u76 76),Z1498,Z1498⟩,⟨(R u43 Z2247 43),Z5701,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R (R Z7024 u40 40) u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4232,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u88 Z1656 88),Z5267,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2475,(R Z6008 u40 40),Z2475,Z2475⟩,⟨Z3195,(R Z7328 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z1004,(R (R Z4462 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1874,Z5402,Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R Z6662 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3394,(R Z7475 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7782 u40 40),(R u65 Z125 65)⟩,⟨Z1306,(R Z4942 u76 76),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5619 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),Z6853,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3878,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1549,(R Z5043 u76 76),Z1549,Z1549⟩,⟨(R u45 Z2312 45),Z5736,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3085 124),(R Z7076 u40 40),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z776,Z4312,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5292,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6272 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R Z7366 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z1030,Z4512,Z1030,Z1030⟩,⟨Z1890,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1890,Z1890⟩,⟨(R u124 Z2671 124),(R Z6728 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3463,Z7535,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3522,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R u88 Z1122 88),Z4582,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1970,(R Z5477 u22 22),Z1970,Z1970⟩,⟨Z2736,(R (R Z6773 u16 16) u40 40),Z2736,Z2736⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3762,(R Z7816 u64 64),(R (R Z193 u72 72) u76 76)⟩,⟨Z1408,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2882 88),(R (R Z6917 u16 16) u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z589,(R Z4080 u76 76),Z589,Z589⟩,⟨(R u87 Z1600 87),(R Z5211 u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),Z5781,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3111 45),(R Z7166 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z921,(R Z4356 u22 22),Z921,Z921⟩,⟨Z1780,(R (R Z5350 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3299,(R Z7393 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R Z7704 u64 64),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4644,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R Z2020 u40 40),(R (R Z5588 u26 26) u90 90),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2780,Z6796,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z305 8),Z3813,(R Z7845 u64 64),(R u8 Z305 8)⟩,⟨Z1466,(R Z5003 u76 76),Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z5666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),(R (R Z6995 u40 40) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4202 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1616 87),(R (R Z5246 u26 26) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5852,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3165,(R (R Z7306 u16 16) u64 64),Z3165,Z3165⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4432 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1853,Z5380,Z1853,Z1853⟩,⟨Z2574,Z6610,Z2574,Z2574⟩,⟨Z3325,Z7448,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7754 u40 40),(R u65 Z69 65)⟩,⟨Z1254,(R Z4925 u76 76),Z1254,Z1254⟩,⟨Z2081,(R (R Z5606 u26 26) u90 90),Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z6839,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3842,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1514,(R Z5023 u76 76),Z1514,Z1514⟩,⟨(R u107 Z2270 107),Z5713,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7035 u64 64) u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1662 88),Z5272,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨Z2481,(R Z6050 u70 70),Z2481,Z2481⟩,⟨Z3204,(R (R Z7347 u16 16) u40 40),Z3204,Z3204⟩⟩,⟨⟨(R Z1014 u24 24),Z4470,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1878,Z5414,Z1878,Z1878⟩,⟨Z2640,(R (R Z6672 u40 40) u64 64),Z2640,Z2640⟩,⟨Z3413,(R Z7482 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R (R Z7786 u40 40) u64 64),Z139⟩,⟨Z1365,(R Z4947 u76 76),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5624 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6860,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3882,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u78 Z1559 78),(R Z5050 u76 76),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2316 109),Z5745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3091 124),(R Z7101 u40 40),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z4320 u22 22) u26 26) u90 90),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1742,Z5301,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z6326 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3244,(R (R Z7371 u16 16) u40 40),Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1034 88),Z4524,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1913,(R Z5447 u22 22),Z1913,Z1913⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,⟨Z3488,(R Z7545 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R Z7612 u40 40),(R u65 Z20 65)⟩,⟨(R u88 Z1132 88),Z4594,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1981,(R Z5483 u22 22),Z1981,Z1981⟩,⟨(R Z2757 u22 22),(R Z6777 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,Z7828,(R u1 Z201 1)⟩,⟨Z1412,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,(R (R (R Z6926 u16 16) u40 40) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z631 45),(R Z4094 u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R Z5220 u22 22),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z5788,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3121 45),(R (R Z7187 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z932,(R Z4368 u22 22),Z932,Z932⟩,⟨(R u43 Z1789 43),Z5354,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3304,Z7401,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7717 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z1193 87),Z4680,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2026,(R (R Z5592 u26 26) u90 90),Z2026,Z2026⟩,⟨Z2784,Z6801,Z2784,Z2784⟩⟩,⟨⟨(R Z326 u23 23),Z3820,(R Z7851 u64 64),(R Z326 u23 23)⟩,⟨Z1471,(R Z5007 u76 76),Z1471,Z1471⟩,⟨(R u107 Z2237 107),Z5678,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R (R Z7008 u64 64) u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z709 78),Z4210,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1625,Z5256,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5931 u40 40),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3180 u64 64),(R Z7315 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z989,(R (R Z4440 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1862 u40 40),Z5384,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2588 49),(R Z6626 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7765 u64 64),Z88⟩,⟨(R Z1279 u26 26),(R Z4929 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2089,(R (R Z5610 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u87 Z2822 87),Z6843,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,(R Z5031 u76 76),Z1518,Z1518⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5718,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u107 Z3041 107),(R Z7059 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z755,(R (R Z4264 u26 26) u90 90),Z755,Z755⟩,⟨(R u88 Z1668 88),Z5277,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨Z2485,(R (R Z6100 u64 64) u70 70),Z2485,Z2485⟩,⟨Z3208,(R (R Z7356 u16 16) u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u88 Z1021 88),Z4484,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1882,(R (R (R Z5433 u22 22) u26 26) u90 90),Z1882,Z1882⟩,⟨Z2651,(R Z6698 u64 64),Z2651,Z2651⟩,⟨Z3432,(R Z7500 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,Z3713,Z7792,Z156⟩,⟨Z1388,(R (R Z4954 u22 22) u76 76),Z1388,Z1388⟩,⟨Z2177,(R (R Z5628 u26 26) u90 90),Z2177,Z2177⟩,⟨Z2867,(R Z6869 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z522 43),Z3886,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1572,(R (R Z5195 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z5752,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3095 124),(R Z7139 u40 40),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4324 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5312,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z6348 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3260,(R (R Z7376 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z4540,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),(R Z5453 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z6747 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3495,(R (R Z7556 u40 40) u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7620 u40 40),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4605,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R Z1991 u70 70),(R Z5493 u22 22),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2769,Z6783,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7833 u40 40),(R u65 Z233 65)⟩,⟨Z1421,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1421,Z1421⟩,⟨(R u43 Z2224 43),Z5655,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z6940 u40 40) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4106 u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1608,(R (R Z5237 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 Z2361 109),Z5822,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3141 109),(R Z7279 u40 40),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4424 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1815 107),Z5366,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3314,Z7406,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4696,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2044,(R (R Z5597 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2789,Z6808,Z2789,Z2789⟩⟩,⟨⟨(R u87 Z343 87),Z3826,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1477,(R Z5012 u76 76),Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z5691,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2989,(R (R Z7016 u40 40) u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4218,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5260,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5976,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3184 u64 64),(R Z7323 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z997,(R (R Z4450 u26 26) u90 90),Z997,Z997⟩,⟨Z1867,Z5390,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z6650 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3378,(R Z7467 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨(R Z1301 u90 90),(R Z4935 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2099 u72 72),(R (R Z5615 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2829 87),(R Z6847 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5037 u76 76),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z5725,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),(R Z7064 u16 16),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z772,Z4284,Z772,Z772⟩,⟨Z1678,Z5284,Z1678,Z1678⟩,⟨(R u49 Z2495 49),(R Z6168 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R (R Z7361 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 Z1026 88),Z4496,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1886,(R (R (R Z5437 u22 22) u26 26) u90 90),Z1886,Z1886⟩,⟨(R u124 Z2663 124),(R Z6713 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3437,Z7526,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3733,(R Z7797 u40 40),Z161⟩,⟨Z1392,(R (R Z4959 u22 22) u76 76),Z1392,Z1392⟩,⟨Z2199,(R (R Z5633 u26 26) u90 90),Z2199,Z2199⟩,⟨Z2872,(R (R Z6873 u40 40) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R Z4058 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,Z5199,Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z5761,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3099 124),Z7147,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4328 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R Z5341 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6399 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3291 124),(R (R Z7383 u16 16) u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z1068 u23 23),Z4556,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,(R Z5457 u22 22),Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R Z6763 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3501,(R Z7565 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7591 u40 40),(R u1 Z7 1)⟩,⟨(R u87 Z1082 87),Z4572,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1966 u40 40),(R Z5473 u22 22),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2726 113),(R Z6770 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3759,(R (R Z7807 u40 40) u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1401,(R (R Z4965 u22 22) u76 76),Z1401,Z1401⟩,⟨Z2204,(R (R Z5639 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u88 Z2879 88),(R Z6883 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4072 u26 26) u76 76) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1588,Z5207,Z1588,Z1588⟩,⟨(R u45 Z2330 45),Z5772,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3104 124),(R Z7159 u40 40),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4348 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1775,(R (R Z5346 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3296 124),(R Z7388 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R Z7632 u64 64),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4628,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1996,(R Z5501 u22 22),Z1996,Z1996⟩,⟨Z2777,Z6790,Z2777,Z2777⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3800,(R (R Z7839 u40 40) u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R u124 Z1448 124),(R Z4997 u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2229 107),Z5662,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R (R Z6965 u40 40) u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z659 109),(R Z4193 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),(R (R Z5242 u26 26) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2382,Z5838,Z2382,Z2382⟩,⟨(R u109 Z3151 109),(R (R Z7301 u16 16) u40 40),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4429 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1830 107),Z5374,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z6600 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,(R Z7422 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7742 u40 40),(R u65 Z63 65)⟩,⟨(R u88 Z1238 88),(R Z4921 u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2077,(R (R Z5602 u26 26) u90 90),Z2077,Z2077⟩,⟨(R Z2809 u23 23),(R Z6833 u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3831,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1509,(R Z5017 u76 76),Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z5707,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨(R u88 Z1659 88),Z5268,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2478,Z6012,Z2478,Z2478⟩,⟨Z3197,(R (R Z7331 u16 16) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z1005,(R (R Z4464 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1875,Z5406,Z1875,Z1875⟩,⟨Z2626,(R (R Z6669 u40 40) u64 64),Z2626,Z2626⟩,⟨Z3395,(R Z7476 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R Z7783 u40 40),(R u65 Z127 65)⟩,⟨Z1360,(R Z4944 u76 76),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R Z6855 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3879,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u78 Z1553 78),(R Z5045 u76 76),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2313 109),Z5737,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3087 124),(R Z7081 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5296,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3238,(R Z7367 u16 16),Z3238,Z3238⟩⟩,⟨⟨Z1031,Z4514,Z1031,Z1031⟩,⟨(R u45 Z1892 45),(R Z5443 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),(R (R Z6730 u64 64) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3464,(R Z7538 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R Z7606 u40 40),(R u1 Z16 1)⟩,⟨(R u88 Z1123 88),Z4584,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1972,(R Z5479 u22 22),Z1972,Z1972⟩,⟨Z2745,(R Z6774 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z194,Z3763,(R Z7819 u40 40),Z194⟩,⟨Z1409,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R (R Z5645 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2884 88),(R (R Z6922 u16 16) u70 70),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4084 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,(R Z5213 u22 22),Z1601,Z1601⟩,⟨(R u45 Z2335 45),Z5782,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3115 45),(R Z7169 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z922,(R Z4364 u22 22),Z922,Z922⟩,⟨Z1781,(R (R Z5351 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6438,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3301 124),(R (R Z7394 u16 16) u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7706 u40 40),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4648,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2021 u40 40),(R (R Z5589 u26 26) u90 90),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2781,Z6797,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z309 8),Z3816,(R Z7847 u64 64),(R u8 Z309 8)⟩,⟨Z1467,(R Z5004 u76 76),Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z5667,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z7000 u64 64) u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4204 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1617,Z5247,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5855,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,(R Z7310 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4434 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1858 u40 40),Z5381,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2575,Z6614,Z2575,Z2575⟩,⟨Z3327,(R Z7452 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7755 u40 40),(R u65 Z70 65)⟩,⟨(R Z1275 u26 26),(R Z4926 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2083,(R (R Z5607 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2818,Z6840,Z2818,Z2818⟩⟩,⟨⟨Z406,Z3843,Z406,Z406⟩,⟨Z1515,(R Z5024 u76 76),Z1515,Z1515⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5715,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7036 u64 64) u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4248,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 Z1665 88),Z5273,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨Z2482,(R (R Z6078 u40 40) u70 70),Z2482,Z2482⟩,⟨Z3205,(R (R Z7352 u16 16) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z1015 u24 24),Z4472,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1879,Z5417,Z1879,Z1879⟩,⟨Z2647,(R Z6685 u64 64),Z2647,Z2647⟩,⟨Z3415,(R Z7485 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z7787,Z141⟩,⟨Z1371,(R Z4950 u76 76),Z1371,Z1371⟩,⟨Z2155,(R (R Z5625 u26 26) u90 90),Z2155,Z2155⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6862 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u78 Z1561 78),(R Z5052 u76 76),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2317 109),Z5746,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),(R Z7106 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4321 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,Z5302,Z1745,Z1745⟩,⟨(R u113 Z2510 113),(R Z6328 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,(R Z7372 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z1035,Z4526,Z1035,Z1035⟩,⟨(R u109 Z1918 109),(R Z5448 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z6738,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,(R Z7552 u40 40),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨(R u88 Z1134 88),Z4596,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1983,(R Z5487 u22 22),Z1983,Z1983⟩,⟨(R Z2759 u22 22),(R (R Z6778 u16 16) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R Z7829 u64 64),(R u1 Z206 1)⟩,⟨Z1413,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1413,Z1413⟩,⟨(R u43 Z2221 43),(R (R Z5652 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4096 u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R Z5221 u22 22),Z1605,Z1605⟩,⟨(R u109 Z2358 109),Z5792,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3134 109),(R Z7226 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4421 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1792 43),Z5356,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R Z6530 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3307 124),Z7402,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R Z7719 u40 40),(R u1 Z38 1)⟩,⟨(R u87 Z1194 87),Z4688,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2029,(R (R Z5593 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2785,Z6802,Z2785,Z2785⟩⟩,⟨⟨(R u87 Z340 87),Z3821,(R Z7852 u64 64),(R u87 Z340 87)⟩,⟨Z1473,(R Z5008 u76 76),Z1473,Z1473⟩,⟨(R u107 Z2238 107),Z5679,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2983 124),(R (R Z7010 u40 40) u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z710 78),Z4212,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1626,Z5257,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5951 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3181 u64 64),(R Z7316 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4442 u26 26) u90 90),Z991,Z991⟩,⟨(R Z1863 u40 40),Z5385,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2602 113),(R Z6627 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R Z7460 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,Z7769,(R u1 Z89 1)⟩,⟨Z1292,(R Z4930 u76 76),Z1292,Z1292⟩,⟨Z2092,(R (R Z5611 u26 26) u90 90),Z2092,Z2092⟩,⟨(R u87 Z2823 87),Z6844,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R Z5034 u76 76),Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z5721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),(R Z7060 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z756,Z4270,Z756,Z756⟩,⟨(R u88 Z1669 88),Z5278,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,(R Z7357 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1022 88),Z4486,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1883,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1883,Z1883⟩,⟨(R Z2652 u60 60),(R Z6700 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3433,Z7513,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3716,(R Z7793 u64 64),(R u8 Z158 8)⟩,⟨Z1389,(R (R Z4955 u22 22) u76 76),Z1389,Z1389⟩,⟨Z2178,(R (R Z5630 u26 26) u90 90),Z2178,Z2178⟩,⟨Z2868,(R Z6870 u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u43 Z531 43),Z3926,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1573,Z5196,Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z5753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3096 124),Z7141,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4325 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3261,(R (R Z7377 u16 16) u40 40),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z4546,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),(R Z5454 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z6748 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3496,Z7558,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R (R Z7622 u40 40) u64 64),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4607,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z1992 u70 70),(R Z5494 u22 22),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,Z6784,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7834 u40 40),(R u65 Z239 65)⟩,⟨Z1430,(R Z4992 u76 76),Z1430,Z1430⟩,⟨(R u43 Z2225 43),Z5656,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4108 u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1609 87),(R (R Z5238 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5830,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7289 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4425 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1818 107),Z5367,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,Z7408,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7732 u64 64),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4704,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2046,(R (R Z5598 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2792,(R Z6812 u40 40),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z345 87),Z3827,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1480,(R Z5013 u76 76),Z1480,Z1480⟩,⟨(R u43 Z2243 43),Z5696,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2997 u90 90),(R (R Z7021 u64 64) u70 70),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u78 Z720 78),Z4220,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5261,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5978,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3186,(R Z7324 u16 16),Z3186,Z3186⟩⟩,⟨⟨Z998,(R (R Z4452 u26 26) u90 90),Z998,Z998⟩,⟨Z1869,Z5395,Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R Z6654 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3380,(R Z7468 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7776 u40 40),(R u65 Z116 65)⟩,⟨(R Z1302 u90 90),(R Z4936 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),(R (R Z5616 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2830,(R Z6850 u40 40),Z2830,Z2830⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5038 u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z5730,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3080 124),(R Z7065 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z773,Z4292,Z773,Z773⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5285,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R Z7362 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1027 88),Z4498,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1887,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1887,Z1887⟩,⟨(R u124 Z2665 124),(R (R Z6715 u16 16) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3439,(R Z7530 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z165,Z3735,(R Z7802 u64 64),Z165⟩,⟨Z1393,(R (R Z4960 u22 22) u76 76),Z1393,Z1393⟩,⟨Z2200,(R (R Z5634 u26 26) u90 90),Z2200,Z2200⟩,⟨(R u88 Z2873 88),Z6875,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4060 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,Z5200,Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z5766,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3100 124),(R Z7151 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z883,(R Z4336 u22 22),Z883,Z883⟩,⟨Z1771,(R (R Z5342 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2520 113),Z6406,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3292,(R (R Z7384 u16 16) u40 40),Z3292,Z3292⟩⟩,⟨⟨(R u87 Z1070 87),Z4558,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1950,(R Z5458 u22 22),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z6764 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3503,(R Z7582 u40 40),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37754 ok37754)
