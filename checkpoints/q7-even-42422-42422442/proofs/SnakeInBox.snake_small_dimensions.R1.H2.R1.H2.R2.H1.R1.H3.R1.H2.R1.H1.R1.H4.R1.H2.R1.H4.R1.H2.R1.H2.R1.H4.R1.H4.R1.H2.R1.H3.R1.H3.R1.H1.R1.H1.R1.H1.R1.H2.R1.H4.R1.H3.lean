import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s18499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967589650456) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 9002812823478508863496) (lf 35737416622121) (lf 35737416622121)) (lf 761933) (lf 1157563659344281792)) (node (node (lf 9887797105876965343236) (lf 954873077803057176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023605) (lf 6124985643284297842702) (lf 66524816023605) (lf 66524816023605)) (lf 136904835915977) (lf 3211577)) (node (node (lf 1564815) (lf 112161729380410) (lf 1564815) (lf 1564815)) (node (lf 5302181895) (lf 7674593222366639472676) (lf 5302181895) (lf 5302181895)) (lf 132507192058031) (lf 3457393)) (node (node (lf 89464347826477860678582280) (lf 1144019866924875840) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 53331750363153) (lf 129749620293680) (lf 53331750363153) (lf 53331750363153)) (lf 9298276040562678857908) (lf 112163273048140))) (node (node (node (lf 2483200005) (lf 864786790262095896) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 639588116121894924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 106994141370981130044981282) (lf 3244303)) (node (node (lf 113809185431691) (lf 1135020364117164056) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980123821) (lf 738671706507608084) (lf 16980123821) (lf 16980123821)) (lf 9150666052579047833768) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 810743594331045934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996939) (lf 1062939679261130788) (lf 5167996939) (lf 5167996939)) (lf 62129856946281) (lf 3391869)) (node (node (lf 95669055742090) (lf 1144050653250650208) (lf 95669055742090) (lf 95669055742090)) (node (lf 1744981) (lf 9003074055346641010738) (lf 1744981) (lf 1744981)) (lf 16712106216) (lf 954842291477086224))) (node (node (node (lf 1122313) (lf 1135006070465789976) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 6567779557548658819084) (lf 64325255864341) (lf 64325255864341)) (lf 7315693637) (lf 3309861)) (node (node (lf 114908697043081) (lf 1144052852273938456) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823216672815) (lf 9002776801278559600660) (lf 69823216672815) (lf 69823216672815)) (lf 1941613) (lf 3539279)) (node (node (lf 30239724216359) (lf 864790090944610356) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 140748628820006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085498367919587536) (lf 11543273496)) (node (node (lf 26941189349415) (lf 6124985639985762959368) (lf 26941189349415) (lf 26941189349415)) (lf 974943) (lf 17249050869) (lf 94567664451600))) (node (node (node (lf 109962438246537) (lf 113254932627480) (lf 109962438246537) (lf 109962438246537)) (node (lf 34638441930791) (lf 1062926485121531916) (lf 34638441930791) (lf 34638441930791)) (lf 7047274535) (lf 3244337)) (node (node (lf 117110136283269) (lf 1144006672785342504) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663171) (lf 1062930883168108564) (lf 1663171) (lf 1663171)) (lf 9298240007368016167084) (lf 3473761)) (node (node (lf 31339370061863) (lf 136347495694390) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523156041) (lf 1153052357631524902) (lf 44535523156041) (lf 44535523156041)) (lf 68727329300565) (lf 136352529055768)) (node (node (lf 91277957943849737030778894) (lf 7231871349203642138632) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 104576584825608356753915930) (lf 140754603163838) (lf 7600977371862391160848)))) (node (node (node (node (lf 548875) (lf 109962706092056) (lf 548875) (lf 548875)) (node (lf 62125695639569) (lf 1062924286098341896) (lf 62125695639569) (lf 62125695639569)) (lf 16980353229) (lf 3227907)) (node (node (lf 95117487743109) (lf 1144024264971190296) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953443865) (lf 1153011674090078222) (lf 35737953443865) (lf 35737953443865)) (lf 132506789388457) (lf 3440955)) (node (node (lf 794649) (lf 105564659777600) (lf 794649) (lf 794649)) (node (lf 99135164195684672269221896) (lf 90163711967268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203773485263) (lf 3228021)) (node (node (lf 92919873962120) (lf 1144024264971386952) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858316945) (lf 140753461166128) (lf 114912858316945) (lf 114912858316945)) (lf 7986798647) (lf 136352529055840))) (node (node (node (lf 11074084997) (lf 1135002771930857496) (lf 11074084997) (lf 11074084997)) (node (lf 16241819827) (lf 1152999579327774732) (lf 16241819827) (lf 16241819827)) (lf 1876163) (lf 3277077)) (node (node (lf 11745222795) (lf 1117009263874179096) (lf 11745222795) (lf 11745222795)) (node (lf 16913006764) (lf 9002749779680795328532) (lf 16913006764) (lf 16913006764)) (lf 7315742763) (lf 3342661)) (node (node (lf 125905692598437) (lf 864786792409727022) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 1153052357497307172) (lf 13758980235) (lf 13758980235)) (lf 62129722695729) (lf 3506557)) (node (node (lf 128654538793098) (lf 78070896001038) (lf 128654538793098) (lf 128654538793098)) (node (lf 102762974726248130400632852) (lf 1098986069003108408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675) (lf 1134986279256260624))) (node (node (node (lf 22541666164741) (lf 109955995058200) (lf 22541666164741) (lf 22541666164741)) (node (lf 11363716797751741415444) (lf 8781388846397831544844) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6778560549) (lf 3227943)) (node (node (lf 114358941237388) (lf 6641611585233067819048) (lf 114358941237388) (lf 114358941237388)) (node (lf 17114341567) (lf 1062930883168043028) (lf 17114341567) (lf 17114341567)) (lf 13429788193594314408036) (lf 3490133)) (node (node (lf 88859811120685952352403462) (lf 954862083492184116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 855775192826708006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1990771) (lf 13086670872)) (node (node (lf 34637904994343) (lf 7674512142180183867400) (lf 34637904994343) (lf 34637904994343)) (lf 5973385289) (lf 16980549853) (lf 783705506442493968))) (node (node (node (lf 5033271307) (lf 136347495383064) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544570728486) (lf 8707664920497642422284) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 15638257831) (lf 3227955)) (node (node (lf 116560313360516) (lf 95669055127598) (lf 116560313360516) (lf 116560313360516)) (node (lf 97926681115941660810297348) (lf 8781505944386189901844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9298240007367613317292) (lf 3228003)) (node (node (lf 57728185999399) (lf 116554675683386) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412361) (lf 1153019372550635562) (lf 53331750412361) (lf 53331750412361)) (lf 136905641320661) (lf 11543511075)) (node (node (lf 105015105904783) (lf 1153012773199069192) (lf 105015105904783) (lf 105015105904783)) (lf 2056395) (lf 141304359002361) (lf 954842292282884112)))) (node (node (node (node (lf 1597579) (lf 11543511064) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 7674728314962298044424) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 774698310208405636) (lf 1080976068271767576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 94298575369917379513745432) (lf 140747018207246) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 136905372803273) (lf 3277119)) (node (node (lf 303139) (lf 1080976072298594380) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 1071946878650023972) (lf 128106595131529) (lf 128106595131529)) (lf 140203773255855) (lf 3375481)) (node (node (lf 1400875) (lf 1080977167783559246) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 1062947375842525234) (lf 114912724066449) (lf 114912724066449)) (lf 13872496543863466164280) (lf 139651063988320))) (node (node (node (lf 13221601413) (lf 864790088797028376) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 6567707499954620760076) (lf 31339638579237) (lf 31339638579237)) (lf 1990891) (lf 3473689)) (node (node (lf 1140973581) (lf 136347495694360) (lf 1140973581) (lf 1140973581)) (node (lf 35738356244527) (lf 747678905762365460) (lf 35738356244527) (lf 35738356244527)) (lf 15906726091) (lf 3490121)) (node (node (lf 125906229502117) (lf 1144009971320225838) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162635) (lf 91263223595046) (lf 59928820162635) (lf 59928820162635)) (lf 13577312604388730732592) (lf 3408255)) (node (node (lf 15906218155) (lf 5570494512) (lf 15906218155) (lf 15906218155)) (node (lf 134155184283796) (lf 140753863868472) (lf 134155184283796) (lf 134155184283796)) (lf 16980599019) (lf 756683908678221840))) (node (node (node (lf 40134926082057) (lf 6442893336) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322573477) (lf 7010510422517748121612) (lf 134702322573477) (lf 134702322573477)) (lf 15638241445) (lf 3162411)) (node (node (lf 10109185075051814354963) (lf 92365419626536) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 35738356228145) (lf 801722101290909716) (lf 35738356228145) (lf 35738356228145)) (lf 130307900154029) (lf 3359067)) (node (node (lf 126455515512999) (lf 1144013269855109172) (lf 126455515512999) (lf 126455515512999)) (node (lf 100949364644900102929465358) (lf 1062940778772758566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157) (lf 107215269134360)) (node (node (lf 61027123601455) (lf 738665108900970504) (lf 61027123601455) (lf 61027123601455)) (lf 8120967257) (lf 14093884496544902398014) (lf 1080943082922754064))) (node (node (node (lf 11476787339) (lf 918839882200645656) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136309) (lf 1071933684510556172) (lf 66524279136309) (lf 66524279136309)) (lf 66527500754985) (lf 3506485)) (node (node (lf 31337759285257) (lf 98967589699636) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111478853765) (lf 9002893894868871446548) (lf 117111478853765) (lf 117111478853765)) (lf 69826572574767) (lf 3178857)) (node (node (lf 57727649128485) (lf 139646433230906) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 97860293378096) (lf 62127843434513) (lf 62127843434513)) (lf 136905641205973) (lf 107214463746100)) (node (node (lf 131404458746023) (lf 882780298319101960) (lf 131404458746023) (lf 131404458746023)) (lf 6510321749) (lf 141304358969537) (lf 94569274605592)))) (node (node (node (node (lf 2483101701) (lf 139649520484376) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 9002947931467330224136) (lf 32439284441139) (lf 32439284441139)) (lf 876647) (lf 3227913)) (node (node (lf 1171471) (lf 954876376337989656) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 1153052356020912142) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9150666052579048063176) (lf 3440961)) (node (node (lf 1351717) (lf 136350985551968) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 9002812838871671652388) (lf 127556839309448) (lf 127556839309448)) (lf 9372026984762365821102) (lf 3506553)) (node (node (lf 10994736881380318601250) (lf 1144030862041153620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1080978823360118928) (lf 1153025970157371442) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141303956283625) (lf 79168461275152))) (node (node (node (lf 7231862348606289805445) (lf 954862082686615576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 8781316788803793485836) (lf 64324987412517) (lf 64324987412517)) (lf 1876069) (lf 3178789)) (node (node (lf 26939175837705) (lf 1135039055815114776) (lf 26939175837705) (lf 26939175837705)) (node (lf 69823350956079) (lf 8781397857995132813332) (lf 69823350956079) (lf 69823350956079)) (lf 16040943787) (lf 3359055)) (node (node (lf 1026915284316102788) (lf 98962489393204) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 59928551661581) (lf 1044926379994775590) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 3539327)) (node (node (lf 130303739076749) (lf 630578718380752904) (lf 130303739076749) (lf 130303739076749)) (lf 729159) (lf 14020088513050675347548) (lf 94567664140304))) (node (node (node (lf 110512261111941) (lf 139646432886808) (lf 110512261111941) (lf 110512261111941)) (node (lf 16443154581) (lf 801717702841729036) (lf 16443154581) (lf 16443154581)) (lf 16443547813) (lf 3326251)) (node (node (lf 46732801155093) (lf 7822320299542938452008) (lf 46732801155093) (lf 46732801155093)) (node (lf 17181450430) (lf 9002812830075578630164) (lf 17181450430) (lf 17181450430)) (lf 132507057627309) (lf 3318163)) (node (node (lf 26940786663461) (lf 1116998268757737526) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071971074416656526) (lf 8781505954281794551846) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 68727597867109) (lf 6442737688)) (node (node (lf 61026049810447) (lf 1153011673687425032) (lf 61026049810447) (lf 61026049810447)) (lf 8120901657) (lf 141304358985967) (lf 7527172381168909221904))) (node (node (node (lf 1155085) (lf 1080969471201902616) (lf 1155085) (lf 1155085)) (node (lf 31339772715033) (lf 8781505939988143390732) (lf 31339772715033) (lf 31339772715033)) (lf 62129453998121) (lf 3424567)) (node (node (lf 1269899) (lf 1080962878159061044) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 1153052356423565332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110621361578709332567834670) (lf 3342701)) (node (node (lf 31339370061833) (lf 954868680561950784) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192781) (lf 104457765847088) (lf 62128917192781) (lf 62128917192781)) (lf 9298276040563618513108) (lf 105559559241763)) (node (node (lf 1071961176664260774) (lf 1098953083654111240) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6241820749) (lf 141304224686273) (lf 92365419511832))))) (node (node (node (node (node (lf 90117) (lf 11543167000) (lf 90117) (lf 90117)) (node (lf 62125695688745) (lf 1153019370268934152) (lf 62125695688745) (lf 62125695688745)) (lf 1024093) (lf 3187075)) (node (node (lf 95117487743115) (lf 109957605818392) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638497305) (lf 666610813397794830) (lf 31339638497305) (lf 31339638497305)) (lf 136904835915945) (lf 3277113)) (node (node (lf 12751945870) (lf 11543511098) (lf 12751945870) (lf 12751945870)) (node (lf 6912794631) (lf 8560036937906308562980) (lf 6912794631) (lf 6912794631)) (lf 140203907735759) (lf 3482023)) (node (node (lf 128104447402149) (lf 7600977402648716738632) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 130849266139184) (lf 62127843385361) (lf 62127843385361)) (lf 8523817079) (lf 113262784675918))) (node (node (node (lf 4630814725) (lf 954858784151683096) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 6567680478356856487948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1892581) (lf 3260687)) (node (node (lf 11745239183) (lf 1144027563506122776) (lf 11745239183) (lf 11745239183)) (node (lf 16980025517) (lf 7010501419716539875348) (lf 16980025517) (lf 16980025517)) (lf 9150666052578913616040) (lf 3227973)) (node (node (lf 10773348927598900822020) (lf 810743596881182766) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 1098968476816965668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856946257) (lf 3416479)) (node (node (lf 128654538801323) (lf 1144052852273938528) (lf 128654538801323) (lf 128654538801323)) (node (lf 64327403610133) (lf 1153051258925187122) (lf 64327403610133) (lf 64327403610133)) (lf 17181909224) (lf 79171279847440))) (node (node (node (lf 22541666164743) (lf 1144013269854748696) (lf 22541666164743) (lf 22541666164743)) (node (lf 64324987297813) (lf 738667308461096972) (lf 64324987297813) (lf 64324987297813)) (lf 7315693605) (lf 3326245)) (node (node (lf 79724123619464) (lf 783720904437121064) (lf 79724123619464) (lf 79724123619464)) (node (lf 11732417495893935570990) (lf 801722100888240148) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 68727060930667) (lf 3375445)) (node (node (lf 88858040197222780681601030) (lf 9150449850652492824628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 801731996895559718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153054011731837136) (lf 13087637528)) (node (node (lf 34637904994347) (lf 666607514862911496) (lf 34637904994347) (lf 34637904994347)) (lf 974919) (lf 17249050861) (lf 1080958478233501712))) (node (node (node (lf 1138699) (lf 116553870163992) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 1071933684510490636) (lf 34638307680295) (lf 34638307680295)) (lf 7449927719) (lf 3260721)) (node (node (lf 12080816260) (lf 810743601981456430) (lf 12080816260) (lf 12080816260)) (node (lf 1613893) (lf 1098959680723943444) (lf 1613893) (lf 1613893)) (lf 8855504637150434525356) (lf 3490145)) (node (node (lf 26940786663433) (lf 138546787385398) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 801734195918815274) (lf 53331750412365) (lf 53331750412365)) (lf 68727329300533) (lf 138551552344088)) (node (node (lf 105015105904807) (lf 7674593206973476683784) (lf 105015105904807) (lf 105015105904807)) (lf 1810635) (lf 1153061709118554302) (lf 8855355968876922372112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161729380376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 1098953083654176776) (lf 62126769446929) (lf 62126769446929)) (lf 794719) (lf 3252619)) (node (node (lf 112709673787525) (lf 927853678659469336) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023593) (lf 747675607227482126) (lf 66524816023593) (lf 66524816023593)) (lf 136904835899593) (lf 3506491)) (node (node (lf 532497) (lf 918844286689706056) (lf 532497) (lf 532497)) (node (lf 99135754527523827993837576) (lf 936838887815643172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 140203773485231) (lf 3277173)) (node (node (lf 127554691580068) (lf 8855365009061525962828) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858284177) (lf 855781789896474674) (lf 114912858284177) (lf 114912858284177)) (lf 2039929) (lf 138551552344160))) (node (node (node (lf 13221568645) (lf 1144009971319816216) (lf 13221568645) (lf 13221568645)) (node (lf 16241819827) (lf 6051198665889813790732) (lf 16241819827) (lf 16241819827)) (lf 1925351) (lf 3293461)) (node (node (lf 13892706443) (lf 1135023662652096536) (lf 13892706443) (lf 13892706443)) (node (lf 16912908460) (lf 1153011674492731412) (lf 16912908460) (lf 16912908460)) (lf 7449960523) (lf 3408201)) (node (node (lf 99517145063557) (lf 954858784957300782) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 1153055656032239652) (lf 15772278987) (lf 15772278987)) (lf 62129722499121) (lf 3539325)) (node (node (lf 11611234469) (lf 738671708319547412) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 1098992666072973368) (lf 134704470204565) (lf 134704470204565)) (lf 8523833403) (lf 1143993478645219344))) (node (node (node (lf 22541666230281) (lf 112155286749208) (lf 22541666230281) (lf 22541666230281)) (node (lf 12148170917) (lf 747674507178983436) (lf 12148170917) (lf 12148170917)) (lf 15906709733) (lf 3326247)) (node (node (lf 114358941237384) (lf 7084333443002902364200) (lf 114358941237384) (lf 114358941237384)) (node (lf 17114325167) (lf 1071938082557001748) (lf 17114325167) (lf 17114325167)) (lf 13429734148749317144652) (lf 3539285)) (node (node (lf 127005338443943) (lf 1080962874132398132) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898083468) (lf 882796790993584166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219) (lf 13086703640)) (node (node (lf 26941189316623) (lf 8707529810309797806088) (lf 26941189316623) (lf 26941189316623)) (lf 8120901717) (lf 9445872513900345131228) (lf 810727104206766096))) (node (node (node (lf 2885804043) (lf 138546787074072) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558581) (lf 8781451896792614846476) (lf 35737953558581) (lf 35737953558581)) (lf 16040911015) (lf 3375413)) (node (node (lf 116560313360516) (lf 1080959579624177710) (lf 116560313360516) (lf 116560313360516)) (node (lf 97926681115943859833552900) (lf 9002866873271107174420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1957999) (lf 3309923)) (node (node (lf 57727112241161) (lf 131948912312378) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434569) (lf 1071950177184972842) (lf 62127843434569) (lf 62127843434569)) (lf 136905641320629) (lf 11543511107)) (node (node (lf 131404458746027) (lf 7674611221371986198536) (lf 131404458746027) (lf 131404458746027)) (lf 1663131) (lf 141304359002353) (lf 1116971880478933008)))) (node (node (node (node (lf 13020250244) (lf 131952938975256) (lf 13020250244) (lf 13020250244)) (node (lf 11216124835161333678096) (lf 8560226073697495678984) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 843877) (lf 3350935)) (node (node (lf 918828891648401546) (lf 1117004865827602456) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 94300641436780481776877608) (lf 8781451897892126474254) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 136905372803241) (lf 3350935)) (node (node (lf 319523) (lf 113261241172046) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 1098968476816900132) (lf 128107132035209) (lf 128107132035209)) (lf 9372026984762366017742) (lf 3408249)) (node (node (lf 32438747488267) (lf 1080980466318442580) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178579089) (lf 1098976173398360114) (lf 132505178579089) (lf 132505178579089)) (lf 13872496543863466033208) (lf 756683904919994384))) (node (node (node (lf 11074183301) (lf 900818886352863256) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 666609714423037964) (lf 31339638579221) (lf 31339638579221)) (lf 1925315) (lf 3490073)) (node (node (lf 26939175854093) (lf 138546787385368) (lf 26939175854093) (lf 26939175854093)) (node (lf 69823350956091) (lf 7010510426915794632724) (lf 69823350956091) (lf 69823350956091)) (lf 15906726059) (lf 3293515)) (node (node (lf 125906229436549) (lf 98959939256372) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 855775192826642470) (lf 59928551710733) (lf 59928551710733)) (lf 141303419363565) (lf 3441023)) (node (node (lf 130303739125901) (lf 107757710114872) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154714382484) (lf 1153052360450097232) (lf 134154714382484) (lf 134154714382484)) (lf 17114816755) (lf 783720902826508304))) (node (node (node (lf 79790579942186610048679940) (lf 131948911968280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134702322573461) (lf 8707610877302113878028) (lf 134702322573461) (lf 134702322573461)) (lf 16443613413) (lf 3195179)) (node (node (lf 1220629) (lf 92365419659304) (lf 1220629) (lf 1220629)) (node (lf 4362543153) (lf 7010564470111323176980) (lf 4362543153) (lf 4362543153)) (lf 139104396091621) (lf 3391835)) (node (node (lf 15436415143) (lf 6442926134) (lf 15436415143) (lf 15436415143)) (node (lf 131405666967695) (lf 1071947978161717286) (lf 131405666967695) (lf 131405666967695)) (lf 68727597867123) (lf 112163272884248)) (node (node (lf 61026184060943) (lf 738665109437841416) (lf 61026184060943) (lf 61026184060943)) (lf 6510288921) (lf 14093884496544365527102) (lf 79171280125968))) (node (node (node (lf 11476885643) (lf 927847081589604376) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 1098955282677432332) (lf 35737953558569) (lf 35737953558569)) (lf 57731273269289) (lf 3522869)) (node (node (lf 3825410057) (lf 864790096044884020) (lf 3825410057) (lf 3825410057)) (node (lf 125908377247941) (lf 9002947938064399990804) (lf 125908377247941) (lf 125908377247941)) (lf 62129856700463) (lf 3178861)) (node (node (lf 31338833158153) (lf 900825485033406528) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 1071954575231434800) (lf 53331750395977) (lf 53331750395977)) (lf 136905641205941) (lf 107214464090164)) (node (node (lf 131403384938639) (lf 936823494652854280) (lf 131403384938639) (lf 131403384938639)) (lf 6510321741) (lf 141304358904001) (lf 810740295393411096)))) (node (node (node (node (lf 1409392645) (lf 810743593928343576) (lf 1409392645) (lf 1409392645)) (node (lf 32439150206995) (lf 1153035862943596552) (lf 32439150206995) (lf 32439150206995)) (lf 942183) (lf 3178765)) (node (node (lf 43433863536647) (lf 113256140750872) (lf 43433863536647) (lf 43433863536647)) (node (lf 11585104749883086422042) (lf 6125057704176870785044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9150666052579048063144) (lf 3473729)) (node (node (lf 10773132748219717271556) (lf 138550008840288) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127557309112456) (lf 1153019372147982372) (lf 127557309112456) (lf 127557309112456)) (lf 9372026984762097385646) (lf 3187075)) (node (node (lf 10994736874783047434250) (lf 9372081013107238862932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080978823360086160) (lf 9002893911361545863218) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 140754200461544) (lf 79168729710608))) (node (node (node (lf 2617319431) (lf 98962489376792) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 9002677717688710758412) (lf 64324987412501) (lf 64324987412501)) (lf 7315726437) (lf 3195173)) (node (node (lf 3288473613) (lf 1144046255204073496) (lf 3288473613) (lf 3288473613)) (node (lf 34638576148527) (lf 1153012774004375572) (lf 34638576148527) (lf 34638576148527)) (lf 16846250155) (lf 3408207)) (node (node (lf 1026919682362613892) (lf 1116991671687888948) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100344237589254090412032012) (lf 1062940778772693030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419347177) (lf 107212047581200)) (node (node (lf 15906218125) (lf 7674476113383164837896) (lf 15906218125) (lf 15906218125)) (lf 974937) (lf 1711436586065756252) (lf 864785696119324688))) (node (node (node (lf 110512261177481) (lf 105557411708952) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098977826827436180) (lf 76969572433932) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369543845) (lf 3457327)) (node (node (lf 5704425477) (lf 954855486422417448) (lf 5704425477) (lf 5704425477)) (node (lf 565315) (lf 1153019371074240532) (lf 565315) (lf 565315)) (lf 130307497500845) (lf 3375457)) (node (node (lf 31338833174565) (lf 109957605818422) (lf 31338833174565) (lf 31338833174565)) (node (lf 130855844044942) (lf 1153025969352065062) (lf 130855844044942) (lf 130855844044942)) (lf 68727597867093) (lf 6442999832)) (node (node (lf 61027123585063) (lf 747672308155727880) (lf 61027123585063) (lf 61027123585063)) (lf 761883) (lf 141304358887615) (lf 7600959357463881646096))) (node (node (node (lf 5167489035) (lf 1116998268757737496) (lf 5167489035) (lf 5167489035)) (node (lf 66524279136297) (lf 8707800028486463782924) (lf 66524279136297) (lf 66524279136297)) (lf 66527500509225) (lf 3506487)) (node (node (lf 172045) (lf 1116991675178090548) (lf 172045) (lf 172045)) (node (lf 8412670172895966150788) (lf 1153055654958497812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735787) (lf 3162479)) (node (node (lf 57728186064937) (lf 1080969471202164800) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750395921) (lf 107756703383600) (lf 53331750395921) (lf 53331750395921)) (lf 9298276040563618513076) (lf 105559559266368)) (node (node (lf 1071952929991475342) (lf 140746615554056) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8389369941) (lf 141303956250817) (lf 1116985074618007576))))) (node (node (node (node (node (lf 90119) (lf 11543199768) (lf 90119) (lf 90119)) (node (lf 62126769446959) (lf 936823494652919816) (lf 62126769446959) (lf 62126769446959)) (lf 14832804045) (lf 3195139)) (node (node (lf 112709673787531) (lf 1117002666804314136) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279119913) (lf 1153002877996924942) (lf 66524279119913) (lf 66524279119913)) (lf 128108608430249) (lf 3359035)) (node (node (lf 204817) (lf 131952938975290) (lf 204817) (lf 204817)) (node (lf 1646665) (lf 1153012775078117412) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 3506545)) (node (node (lf 128104447402121) (lf 8855355999663247949896) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 134148203675696) (lf 62128917192721) (lf 62128917192721)) (lf 8121147447) (lf 116561319559252))) (node (node (node (lf 9463472261) (lf 95663954444312) (lf 9463472261) (lf 9463472261)) (node (lf 92487031319406406267060242) (lf 639588116658765836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1925349) (lf 3424531)) (node (node (lf 13892722831) (lf 116554675683352) (lf 13892722831) (lf 13892722831)) (node (lf 12886376620) (lf 8707601874500905631764) (lf 12886376620) (lf 12886376620)) (lf 1925227) (lf 3260741)) (node (node (lf 99517413531813) (lf 95663954509870) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 140748494667812) (lf 13893214411) (lf 13893214411)) (lf 62129856946225) (lf 3441021)) (node (node (lf 1053937981860438154) (lf 738665111249780744) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327135043605) (lf 1153055656971763762) (lf 64327135043605) (lf 64327135043605)) (lf 2056315) (lf 1080943082922508304))) (node (node (node (lf 40133852209159) (lf 3892756504) (lf 40133852209159) (lf 40133852209159)) (node (lf 11363446580124630417428) (lf 7010501415318493364236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7852564549) (lf 3162407)) (node (node (lf 936828446616682632) (lf 954857690277511208) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575599) (lf 81367618945044) (lf 12953575599) (lf 12953575599)) (lf 68727060930661) (lf 3391829)) (node (node (lf 88859811120685952419553314) (lf 7822338320538517733428) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8707800064226900869260) (lf 8781451911086266007590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1153054011731804368) (lf 107214061027352)) (node (node (lf 26941189349391) (lf 6567707497755597504520) (lf 26941189349391) (lf 26941189349391)) (lf 12618104422856315781190) (lf 17249050845) (lf 1144008873016803344))) (node (node (node (lf 1006739467) (lf 6442926104) (lf 1006739467) (lf 1006739467)) (node (lf 11437260579666835947558) (lf 140746883989516) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 108203214782563847118569510) (lf 3162419)) (node (node (lf 14228299908) (lf 95669054816302) (lf 14228299908) (lf 14228299908)) (node (lf 46734412161093) (lf 140747420925972) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007368015970476) (lf 3514795)) (node (node (lf 57727649128487) (lf 139646433230902) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434573) (lf 8781451913285289263146) (lf 62127843434573) (lf 62127843434573)) (lf 68727329169461) (lf 139651063988248)) (node (node (lf 96218744414351) (lf 8560036922513145774088) (lf 96218744414351) (lf 96218744414351)) (lf 2056413) (lf 140754603065534) (lf 927820694518611984)))) (node (node (node (node (lf 1138821) (lf 113261241024536) (lf 1138821) (lf 1138821)) (node (lf 11215908654132681310224) (lf 140746615619592) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 778319) (lf 3285391)) (node (node (lf 112711552868493) (lf 954875276826345496) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524816023577) (lf 8781397854696597929998) (lf 66524816023577) (lf 66524816023577)) (lf 136904835899561) (lf 3522875)) (node (node (lf 794641) (lf 109962706288712) (lf 794641) (lf 794641)) (node (lf 99135754527527676485877768) (lf 1044925280483147812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203773452495) (lf 3309941)) (node (node (lf 127554691580040) (lf 954875277631717452) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178595473) (lf 882803388063350834) (lf 132505178595473) (lf 132505178595473)) (lf 66528306077753) (lf 139646433230883))) (node (node (node (lf 10000375941) (lf 98959670804504) (lf 10000375941) (lf 10000375941)) (node (lf 1982643) (lf 6124985642184786214924) (lf 1982643) (lf 1982643)) (lf 1990887) (lf 3408153)) (node (node (lf 13892968591) (lf 1144030862041055256) (lf 13892968591) (lf 13892968591)) (node (lf 1564735) (lf 747678905225494548) (lf 1564735) (lf 1564735)) (lf 7449960491) (lf 3424585)) (node (node (lf 125906229469349) (lf 1080959575597514798) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 8781415882289246978086) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510992464) (lf 3359103)) (node (node (lf 95119232770189) (lf 81369430884372) (lf 95119232770189) (lf 95119232770189)) (node (lf 134155184283844) (lf 1099008059235991608) (lf 134155184283844) (lf 134155184283844)) (lf 8255266875) (lf 7084306408210998558736))) (node (node (node (lf 40133852274697) (lf 113254932594712) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170901) (lf 6567788564747913576460) (lf 12148170901) (lf 12148170901)) (lf 16443580645) (lf 3375401)) (node (node (lf 114358941221000) (lf 783718700582027304) (lf 114358941221000) (lf 114358941221000)) (node (lf 139650863194286) (lf 1098959680723877908) (lf 139650863194286) (lf 139650863194286)) (lf 13429788191944845590604) (lf 3424599)) (node (node (lf 11678318759) (lf 1116991671688233012) (lf 11678318759) (lf 11678318759)) (node (lf 100949364644900102929465414) (lf 936839987327336486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515) (lf 105557411520536)) (node (node (lf 61026184060967) (lf 9002677715489687502856) (lf 61026184060967) (lf 61026184060967)) (lf 5973385241) (lf 2089087) (lf 8855247882485865283600))) (node (node (node (lf 5033517067) (lf 139646432919576) (lf 5033517067) (lf 5033517067)) (node (lf 31339772813353) (lf 9002812825677532119052) (lf 31339772813353) (lf 31339772813353)) (lf 1908841) (lf 3391797)) (node (node (lf 1677893641) (lf 1116988376643207214) (lf 1677893641) (lf 1677893641)) (node (lf 117111747322053) (lf 1153025968144105492) (lf 117111747322053) (lf 117111747322053)) (lf 62129856897071) (lf 3342691)) (node (node (lf 31339370061861) (lf 136347495694394) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523123217) (lf 1098971775351849002) (lf 44535523123217) (lf 44535523123217)) (lf 139104933028053) (lf 13087637600)) (node (node (lf 131403384971407) (lf 801715503818473480) (lf 131403384971407) (lf 131403384971407)) (lf 2056347) (lf 141304359002305) (lf 1134986279256850448)))) (node (node (node (node (lf 1089541) (lf 136350985551896) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333628944) (lf 8707800026287440527368) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 876645) (lf 3514795)) (node (node (lf 918828891447050372) (lf 1135019264605519896) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576115755) (lf 1071934784022183950) (lf 34638576115755) (lf 34638576115755)) (lf 132506789159081) (lf 3375425)) (node (node (lf 352291) (lf 116559776055380) (lf 352291) (lf 352291)) (node (lf 127557309112516) (lf 140748494602276) (lf 127557309112516) (lf 127557309112516)) (lf 9372026984762366017710) (lf 3424633)) (node (node (lf 58827831894059) (lf 1117009263874277460) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178546321) (lf 140749434191922) (lf 132505178546321) (lf 132505178546321)) (lf 13872496543862660726840) (lf 94567663861776))) (node (node (node (lf 13221666949) (lf 918833285130780696) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 7010429357724455305228) (lf 64325255864371) (lf 64325255864371)) (lf 1990851) (lf 3391773)) (node (node (lf 3288473615) (lf 139646433230872) (lf 3288473615) (lf 3288473615)) (node (lf 35738356211759) (lf 8560036929110215540756) (lf 35738356211759) (lf 35738356211759)) (lf 16846282987) (lf 3391821)) (node (node (lf 810742502202318980) (lf 864790088797044788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388872717) (lf 882796790993518630) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107217) (lf 3473791)) (node (node (lf 11611185293) (lf 17180549176) (lf 11611185293) (lf 11611185293)) (lf 1098999269653250196) (lf 17114816747) (lf 810742500590780432))) (node (node (node (lf 92918464454789) (lf 136347495350296) (lf 92918464454789) (lf 92918464454789)) (node (lf 12148056213) (lf 8781397853597086302220) (lf 12148056213) (lf 12148056213)) (lf 15906676901) (lf 3244331)) (node (node (lf 3556974613) (lf 7379562412976084877352) (lf 3556974613) (lf 3556974613)) (node (lf 1441187619047669808) (lf 7231925398996240449556) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 139104396091597) (lf 3440987)) (node (node (lf 15436464295) (lf 138546787074102) (lf 15436464295) (lf 15436464295)) (node (lf 130855844045002) (lf 1098969576328593446) (lf 130855844045002) (lf 130855844045002)) (lf 68727329415253) (lf 113262784528408)) (node (node (lf 25841409253391) (lf 7674584199774221926408) (lf 25841409253391) (lf 25841409253391)) (lf 8120901705) (lf 14093884494345342271550) (lf 7379562399781945344016))) (node (node (node (lf 13624500363) (lf 954868679756480536) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 140746884055052) (lf 35737953558553) (lf 35737953558553)) (lf 66528037642313) (lf 3359031)) (node (node (lf 10330573028832560971784) (lf 918833291573428276) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 117111747289221) (lf 8781713109969049321492) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291535) (lf 3195245)) (node (node (lf 57728185999397) (lf 918839883542921280) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418185) (lf 1098976173398310960) (lf 62127843418185) (lf 62127843418185)) (lf 136905641074869) (lf 13087014966)) (node (node (lf 131404458745999) (lf 1044909887320358920) (lf 131404458745999) (lf 131404458745999)) (lf 8389402717) (lf 141304224751857) (lf 864783491727163416)))) (node (node (node (node (lf 2483134469) (lf 95661135872024) (lf 2483134469) (lf 2483134469)) (node (lf 32439284424723) (lf 5460875833932270125068) (lf 32439284424723) (lf 32439284424723)) (lf 843843) (lf 3244301)) (node (node (lf 9961448974183116652550) (lf 1080977167783411736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953493677) (lf 738671705970737172) (lf 12953493677) (lf 12953493677)) (lf 8855486620552901755048) (lf 3522881)) (node (node (lf 10773348927599102173218) (lf 139649520484448) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663051) (lf 936838887815708708) (lf 1663051) (lf 1663051)) (lf 9372022478413690945710) (lf 3219847)) (node (node (lf 10994736881380117200906) (lf 1144046255204073568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 696403) (lf 1153029268692303922) (lf 696403) (lf 696403)) (lf 140754200461544) (lf 864770297587499024))) (node (node (node (lf 2617368583) (lf 1080962874132037656) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 6125057699778824273932) (lf 31339638464533) (lf 31339638464533)) (lf 7852597349) (lf 3227941)) (node (node (lf 3288473609) (lf 1135043453861691416) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705591) (lf 6567806583544469602324) (lf 69823216705591) (lf 69823216705591)) (lf 15772246187) (lf 3457359)) (node (node (lf 1026919682631049348) (lf 98962489425972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100344827939109294114897932) (lf 1071947978161651750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 141303419314385) (lf 107212048171024)) (node (node (lf 1062944631225090188) (lf 7674485120582419595272) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 680007) (lf 1711436586065690716) (lf 900814493138354192))) (node (node (node (lf 92368641532036) (lf 109955995090968) (lf 92368641532036) (lf 92368641532036)) (node (lf 34638441930803) (lf 855760899175481356) (lf 34638441930803) (lf 34638441930803)) (lf 1892455) (lf 3178801)) (node (node (lf 5704687637) (lf 1080956277062631464) (lf 5704687637) (lf 5704687637)) (node (lf 614467) (lf 882786895388934164) (lf 614467) (lf 614467)) (lf 139104127393965) (lf 3408225)) (node (node (lf 22542605918217) (lf 116554675683382) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855776895118) (lf 1153035864956862502) (lf 130855776895118) (lf 130855776895118)) (lf 68727597867061) (lf 13087014936)) (node (node (lf 61026049777679) (lf 6567788562548890320904) (lf 61026049777679) (lf 61026049777679)) (lf 680011) (lf 140204578824383) (lf 7822320286348798918672))) (node (node (node (lf 5167521805) (lf 1135012667535654936) (lf 5167521805) (lf 5167521805)) (node (lf 66524279136281) (lf 8781713105571002810380) (lf 66524279136281) (lf 66524279136281)) (lf 108807751456828358694338600) (lf 3522871)) (node (node (lf 1279072873453092876) (lf 11543511094) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5302198343) (lf 747687701318516772) (lf 5302198343) (lf 5302198343)) (lf 132507192090799) (lf 3285391)) (node (node (lf 57727649128457) (lf 1116998268757999680) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418129) (lf 114354578456624) (lf 62127843418129) (lf 62127843418129)) (lf 9298276040563618382004) (lf 107215269396544)) (node (node (lf 1071961176664260750) (lf 801715504221143048) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 761941) (lf 1157564759124410608) (lf 1144006672784883736))))) (node (node (node (node (node (lf 155655) (lf 105564659515416) (lf 155655) (lf 155655)) (node (lf 62126769446953) (lf 1044909887320424456) (lf 62126769446953) (lf 62126769446953)) (lf 16980353237) (lf 3219847)) (node (node (lf 112711552835723) (lf 1135017065582231576) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279119897) (lf 738668407435853838) (lf 66524279119897) (lf 66524279119897)) (lf 136905372803301) (lf 3391803)) (node (node (lf 532505) (lf 139649520484410) (lf 532505) (lf 532505)) (node (lf 99135754527527676485877828) (lf 801730896981262372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507191861423) (lf 3178869)) (node (node (lf 128104447385737) (lf 8855365006862502707272) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858317001) (lf 17180327984) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631) (lf 131954482479200))) (node (node (node (lf 10000343173) (lf 1116988373152940056) (lf 10000343173) (lf 10000343173)) (node (lf 1474739) (lf 7010402336126691033100) (lf 1474739) (lf 1474739)) (lf 1990885) (lf 3178773)) (node (node (lf 113811198713999) (lf 1080980466318344216) (lf 113811198713999) (lf 113811198713999)) (node (lf 16913006772) (lf 8781388850795878055956) (lf 16913006772) (lf 16913006772)) (lf 7449976939) (lf 3293509)) (node (node (lf 95119098552453) (lf 95663954542638) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 8781505953182282924068) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 3473789)) (node (node (lf 128654404575370) (lf 74772361117704) (lf 128654404575370) (lf 128654404575370)) (node (lf 102762089264516544363790356) (lf 1071961172301299768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523849851) (lf 1116971880478343184))) (node (node (node (lf 40134925950983) (lf 105557411676184) (lf 40134925950983) (lf 40134925950983)) (node (lf 11363716797751741530132) (lf 8707601870102859120652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7852564517) (lf 3211559)) (node (node (lf 936828446616682632) (lf 94569275064360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140200686117039) (lf 855765297221992468) (lf 140200686117039) (lf 140200686117039)) (lf 68727060930637) (lf 3424597)) (node (node (lf 88859811084653856798556166) (lf 918833286473154612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 9002812839971183280166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153054011597586640) (lf 107214463729688)) (node (node (lf 61026184060971) (lf 666607515399782408) (lf 61026184060971) (lf 61026184060971)) (lf 6510288981) (lf 16980549869) (lf 783705503623921680))) (node (node (node (lf 2885787659) (lf 131948912001048) (lf 2885787659) (lf 2885787659)) (node (lf 11437512784544570728498) (lf 801717703244398604) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 16040927463) (lf 3195187)) (node (node (lf 14228553877) (lf 864786797510000686) (lf 14228553877) (lf 14228553877)) (node (lf 97926681079912863791333380) (lf 8707718968091217477652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298226494919463764140) (lf 3162467)) (node (node (lf 31338833174537) (lf 105559559241786) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 9002812842170206535722) (lf 44535523155985) (lf 44535523155985)) (lf 112434528969722038816768052) (lf 107213658783784)) (node (node (lf 131403384971431) (lf 9002758780282980319240) (lf 131403384971431) (lf 131403384971431)) (lf 1810587) (lf 140204511707326) (lf 8855364976076177129488)))) (node (node (node (node (lf 1597573) (lf 116559775957016) (lf 1597573) (lf 1597573)) (node (lf 11216124835161333678120) (lf 7674701293364533772296) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 1040479) (lf 3293443)) (node (node (lf 112711552835717) (lf 112156629106712) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524279021593) (lf 1153012773601722382) (lf 66524279021593) (lf 66524279021593)) (lf 128108474212521) (lf 3162431)) (node (node (lf 794689) (lf 112161729544268) (lf 794689) (lf 794689)) (node (lf 128107132035269) (lf 1062939679261065252) (lf 128107132035269) (lf 128107132035269)) (lf 140203773452463) (lf 3252619)) (node (node (lf 127554691563656) (lf 9372026965513663807564) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178579145) (lf 1044932977064607794) (lf 132505178579145) (lf 132505178579145)) (lf 13872496543863466164312) (lf 139646433230915))) (node (node (node (lf 11074117765) (lf 98959939239960) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 666609713886167052) (lf 1482805) (lf 1482805)) (lf 1892547) (lf 3424537)) (node (node (lf 1187857) (lf 131948912312344) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 6567788569145960087572) (lf 35738356244535) (lf 35738356244535)) (lf 16040960235) (lf 3457353)) (node (node (lf 99517413499013) (lf 1135002771931267118) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 801731996492890150) (lf 1679437) (lf 1679437)) (lf 13577312605488242360368) (lf 3383707)) (node (node (lf 11611234445) (lf 90165523972132) (lf 11611234445) (lf 11611234445)) (node (lf 120960574849172) (lf 140753461166136) (lf 120960574849172) (lf 120960574849172)) (lf 17114833147) (lf 7822176171160722800656))) (node (node (node (lf 40134926016521) (lf 116553870131224) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154611) (lf 747674507715854348) (lf 16443154611) (lf 16443154611)) (lf 15638241477) (lf 3506473)) (node (node (lf 3422724115) (lf 810740298346299432) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 140747420860436) (lf 1581121) (lf 1581121)) (lf 139104396091627) (lf 3490135)) (node (node (lf 126455515512999) (lf 1135006070466150452) (lf 126455515512999) (lf 126455515512999)) (node (lf 100948774286038799349235726) (lf 1044926379994841126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 137455330025650) (lf 105557613084696)) (node (node (lf 34637904994319) (lf 6125057697579801018376) (lf 34637904994319) (lf 34637904994319)) (lf 6510288969) (lf 14093884496544902529118) (lf 79171280093200))) (node (node (node (lf 11476770955) (lf 900825483422728216) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813337) (lf 1062926485121597452) (lf 31339772813337) (lf 31339772813337)) (lf 66527500755017) (lf 3424565)) (node (node (lf 3825410069) (lf 98967589666868) (lf 3825410069) (lf 3825410069)) (node (lf 112713432342661) (lf 7674728321559367811092) (lf 112713432342661) (lf 112713432342661)) (lf 69826572574799) (lf 3424615)) (node (node (lf 26940786647049) (lf 138546787385402) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 140748897321002) (lf 62128917192783) (lf 62128917192783)) (lf 139104933028021) (lf 107214061436974)) (node (node (lf 105015105872015) (lf 74770549178376) (lf 105015105872015) (lf 105015105872015)) (lf 137453719077018) (lf 141304358969585) (lf 1143993478645809168)))) (node (node (node (node (lf 872488965) (lf 138550008840216) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8781587002582412951560) (lf 1466419) (lf 1466419)) (lf 827459) (lf 3358983)) (node (node (lf 918828891648401540) (lf 1144026463994478616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104751532957909018) (lf 140747018272782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136904835670185) (lf 3408193)) (node (node (lf 417827) (lf 131952938975328) (lf 417827) (lf 417827)) (node (lf 114362699776136) (lf 801730897383931940) (lf 114362699776136) (lf 114362699776136)) (lf 8855513644349823500462) (lf 3449251)) (node (node (lf 10994520702000933650442) (lf 1135023662652194900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080978823360118984) (lf 8781505960878864318514) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 13872496542763149099064) (lf 810727101253746704))) (node (node (node (lf 13221798021) (lf 927840484519739416) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 8707529812508821061644) (lf 29140480991253) (lf 29140480991253)) (lf 1089999768121016514) (lf 3490077)) (node (node (lf 1140957193) (lf 1117024657037197336) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956087) (lf 8707610881700160389140) (lf 69823350956087) (lf 69823350956087)) (lf 16040943819) (lf 3490125)) (node (node (lf 1026919682631073957) (lf 954862082686631988) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 59928820162573) (lf 936839987327270950) (lf 59928820162573) (lf 59928820162573)) (lf 141303419363561) (lf 3506559)) (node (node (lf 15906218149) (lf 630578717843881992) (lf 15906218149) (lf 15906218149)) (lf 729171) (lf 2072701) (lf 94567664107536))) (node (node (node (lf 110510650499205) (lf 138546787041304) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443154597) (lf 1153012773467504652) (lf 16443154597) (lf 16443154597)) (lf 16443547845) (lf 3309867)) (node (node (lf 5704458261) (lf 864783493874843688) (lf 5704458261) (lf 5704458261)) (node (lf 17248559295) (lf 8707664924895688933396) (lf 17248559295) (lf 17248559295)) (lf 139104396091565) (lf 3490139)) (node (node (lf 1384489) (lf 105559559241782) (lf 1384489) (lf 1384489)) (node (lf 114363102478478) (lf 140748628885542) (lf 114363102478478) (lf 114363102478478)) (lf 68727329415221) (lf 116561319460888)) (node (node (lf 61026049810471) (lf 8560027915313891016712) (lf 61026049810471) (lf 61026049810471)) (lf 5973286937) (lf 115457101795695841518534718) (lf 864770299735310352))) (node (node (node (lf 7453250302387237781643) (lf 105559559241752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 8707718963693170966540) (lf 66524816023607) (lf 66524816023607)) (lf 66528037642281) (lf 3408183)) (node (node (lf 483355) (lf 98967590010932) (lf 483355) (lf 483355)) (node (lf 8412634141899923931268) (lf 9003074038853966594068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438094895) (lf 3244397)) (node (node (lf 57727112224777) (lf 927847082797678656) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388905489) (lf 140749434142768) (lf 44535388905489) (lf 44535388905489)) (lf 139104664330421) (lf 13087014970)) (node (node (lf 855780147877691534) (lf 1062924286098276360) (lf 855780147877691534) (lf 855780147877691534)) (lf 794717) (lf 141304224751809) (lf 954855485616750616)))) (node (node (node (node (lf 4630618117) (lf 95661404307480) (lf 4630618117) (lf 4630618117)) (node (lf 63225878470707) (lf 6051171644292049518604) (lf 63225878470707) (lf 63225878470707)) (lf 942187) (lf 3293453)) (node (node (lf 9731956875) (lf 1117005965339246616) (lf 9731956875) (lf 9731956875)) (node (lf 16980123829) (lf 6567779561946705330196) (lf 16980123829) (lf 16980123829)) (lf 9150634525732254580904) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 810743594062610478) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 1044925280483213348) (lf 5302231115) (lf 5302231115)) (lf 1974385) (lf 3375485)) (node (node (lf 129204227498123) (lf 1135043453861691488) (lf 129204227498123) (lf 129204227498123)) (node (lf 679955) (lf 9002947954557074407474) (lf 679955) (lf 679955)) (lf 17181909236) (lf 918813493921251344))) (node (node (node (lf 9666409167489381498887) (lf 1116991671687872536) (lf 9666409167489381498887) (lf 9666409167489381498887)) (node (lf 64325255864357) (lf 738667307924226060) (lf 64325255864357) (lf 64325255864357)) (lf 7852630117) (lf 3260709)) (node (node (lf 5436219409) (lf 1144050653250650136) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705583) (lf 765693304271880212) (lf 69823216705583) (lf 69823216705583)) (lf 9224444023324234301610) (lf 3490127)) (node (node (lf 1368103) (lf 7822284277342989189172) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1098969576328527910) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731837160) (lf 11543011352)) (node (node (lf 1433647) (lf 1152999579059339272) (lf 1433647) (lf 1433647)) (lf 974931) (lf 1711436585663037532) (lf 918828891647868944))) (node (node (node (lf 109962438189188) (lf 112155286781976) (lf 109962438189188) (lf 109962438189188)) (node (lf 31339772796967) (lf 936825693676109836) (lf 31339772796967) (lf 31339772796967)) (lf 7449944167) (lf 3211569)) (node (node (lf 83418980840614172431630340) (lf 1116985074618466344) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1614019) (lf 936830091722686484) (lf 1614019) (lf 1614019)) (lf 9298240007368016167116) (lf 3440993)) (node (node (lf 57727112241189) (lf 131948912312374) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 1153049059096592422) (lf 1712209) (lf 1712209)) (lf 66528305913909) (lf 131954482479128)) (node (node (lf 91277957943850287122137102) (lf 747672308692598792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1007691) (lf 140754603163886) (lf 8855337954478412857360))) (node (node (node (lf 5167489029) (lf 1144019866924613656) (lf 5167489029) (lf 5167489029)) (node (lf 35737953542169) (lf 6051198666989325418510) (lf 35737953542169) (lf 35737953542169)) (lf 136905372803303) (lf 3178809)) (node (node (lf 1269903) (lf 131952938975286) (lf 1269903) (lf 1269903)) (node (lf 6912811079) (lf 747687701855387684) (lf 6912811079) (lf 6912811079)) (lf 140203907735783) (lf 3408241)) (node (node (lf 57728185999369) (lf 1135012667535917120) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 127550328602672) (lf 62128917192777) (lf 62128917192777)) (lf 9150688575524852891828) (lf 109964249792584)) (node (node (lf 1071961176664227982) (lf 7674647250169005228040) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389369933) (lf 1157564759124410560) (lf 95669054717976))))))
set_option maxRecDepth 524288 in
private def p18499 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb6c1d28007049627fc502820b05d6033c2a589f313d6071c0cb86030c4e197438380df0ace01f4147828d0419065e033822504aa272412589ff019e0e0c50c854b022e281400386510cca065c0cd822117c612b412f8a0f142e278c23581f102a1082e067854b022e1a8435286030c1a1994314870b0d460882098c22504aa272400d824b13fe033c1c18a190a96045c5028007035606dc0978131053a27ac0e38a150952019c21f819b0ca21954301860b0c36189c37987070cd2088c1108be304be283c4f1820b065e0ce450882df05f60e84351c56704fa037a105ca1513e6132c0408bb7041608240f888ca844b0e0c50c800713e6116c50884450d46114422a8a13142a14a437c89bb068a0ce447a81ab13d6071c11246f9805e06d409a422589520454033833904491a8e1c18a1908b6284422282db026e04ec0d581b5036e005401989eb038e26ec50a89c9022a019c2548339074a066c17586510e361a821c1c4590706095c0d581368a931c7432f44e5837e27cc0e681cb094f285c4de843b80e2146a1c1c4590706095c09b438393d606dc50a84a908b21a8c0e3811504ae06d422d89bb1422019c19c8441044b13940cd41c793d627cc0df84a3038e05442358a16800f001c21d8383143206dc1124383845e001c1c1813b0066272411d8439844e27fa1c1c43b0fb6001c22a854913d627cc2288a13142a14a41c18439084608bc22d8a110fc6019c19c84cb0de6180c328819b037e0544251443b800e08bc09b8455094d001e1178007140a2fec4ff854d143209045f34129836e2852003c00717e227fa003ca05046a286411989c90fc606ac003821913d606d44dd8067036e28542548295141e049c094822f13e6300437c8183142610ec29484cb0de6180c328819b177f07140e389bd142e11ac5df46f993d612a40ab89e30946066c32886530c06181c379864717d205140a1842d0862104c231803d0996285c4de851f03ea2fd2309c6130df12fae38d86448fc704544f581ab022e27fc11787e317cf27240198bf88a9306ac2534007845e001c2a48455036e04da2a4c22f000e116c50882db142a089450c843f0706129c0d589eb0a9204ec00a802f006626ec4e4806706721f7c5ea819c8a93001c1128a19094e06ac4f58383142a10fc117845b142227cc2288a130a5215243edc1b513751526033833909ca067222dc03708b604ea266c43f05b6007c19c82eb0aca1332253c225143208bc09a803317da27221c1ca15045e27cc25284a70952285c4f581ab130e04d4508800d005e06944dd834503da0ce41c14225942a08bc22c8137027600540178037006626ec50889c90d46152425482248d4728544f9851f0a522edc5098a1b08ce166424d4549942a110419c82db09961bdc30586a30fb508960d589ea800f08bc4f9815717e227fc5ff8a05046608d45fe8bfb139228644f58129024e06d40db8beb1376285432886530caa12a430186070c16197437986470cd23004003820f099609ac209843b028a284c0c189e2800f055c4f985291426286c0c18be713c6152412f8225000e050a602c6f30995192630586488fc304f422d8a1108aa28544f989bb068a0ce43f083828ddb108430986ec980700bc09e4bfb845e08cc11a89c917f628625ffcbf113fe08bc4f98bff13d6128c0c18a05142608cc11a89c9143200cc22c813d036a06dc4dd8a1500ce10ec29484a9033a194430186f3099630061978339179228425ffca0517fb08bc1198235139228640d58bfb8066116409e4bf9827a109c1154bf78a3e2fd628a85db14352fce1748a1097e308bc1134bef8c8a1c6c32e47e3845e1f8a5f6c24114092fae0cb8199137612a40dc8a1497d3063450d8be78b8216642bd419780ce065a5f2c71d0ca52f8e14a8be1849627fa5efc71b0cfd2f76125822697b70b7c01b845b05ed2f661d083a514222f5e16f803708b60be2315c4b3034d1846308862a97ab1c6c3284bd38c8e1c74333434b800e08821a2c34b07c60d1230fc6d90c3d262e38786a2930f00dc22d8138930b097c50249838e1e18f2488c4430042048a3f3c4bd00ea069a3f1ca05046609044ff8a190a9b153411547e180e211b409e842508aa069450a81ed0a52150448847df8d421f6e06e82ea8dd3182c37484208fb311542a0457f83960734274c9bd142e01c425c81a489cb132c328871b0de50e0e4dd89bd018e02cc3df43718376139421284e884a31534128857e86db0dc41b687d906ea0d843f3437186e21f643ef83650fb50dc61b8898506ce261a1b8c37d06e2260a1bbc27b051e211a1b6c38306ee0db44c547d98fc21f8c1b587d897a306340c4845109312f3e03884b303512f3638a87170d311abe38186ae8947278c4f981c113d5128625184230941145e25c8516979703e40094bc985be0eac22b82fa896b12dc25a83ee978f1c8c362407781f201da5e2c7230db90cee18f833a8d7f0cb41ae46158c2a1afa1c3c325070e0d5a5e1c9db13de05a44fa451b897206a228cc51b085614625e0c0f7052d01ce03981a6899312a42644bbf83e605525dec44d09312eee13582af12b3086413349438432091a49dc3d904fa164a13fc93b04fe25641378942927721ec42a826b107d09fe13f827512752ee64e480ef14092ede50b8a150a4a27ca5dac111023d) (q (ReplayFast.packedGroup 6 0x1974294820e84a30664502809113d627cc0e1834b141d0666074813100c628140c18a1304ae28642c6824b13fe088422f8a1713e6066450781f111da167416b82d311cd06660988a05012227ac08a8157000e27cc1688be304ba06641498bdf0ca1088604889eb13e6094450781c30706092c11089fe870728141288a0f000e23bc12e843884a303a4128434b85a60d2a094c09113d60454003825504ae272450c80cf0a961834094434b800e23cc16b8a1a84a3018c5ee89ff0262060c509800713e6088447181ef03e21a9450b802f0a4e04f43ec88f8844304c40318183142602444f5811504aa095c4e48a190a9610f409486030ca21b9c0cd8009084104a60988063140a060c509858d087a055c00386f10e0e11f42b3830517b103a6031809113d62efc4f940638122128c4f189eb022a04c40ab8a05031a11440318bdd13fe097c0a286470c0e194c33380e9012227ac08a80070c3627240678221083e152c0cd8a1900ce095c60189ba81d302444f580e90251069608a86450ca2051c096c0050335045e1c18a1a80c728144f1811700c6097c0d289fe80c7045c04889eb00c603a603387da80c704c408b8125024e278c2318a1708ba107420c8413140a018c04884a313d604540ab800713e6066c32886530c06181c32e867f0d42191c0a18001007a26f41288a0f05a204b410782931392147c2c580e917a2004c1d0830505be2fca128c0910946001c0fa891e825b034c04884a313d6045409881570832066c32886030cfe281400389f305a204b208bc9e308c6285c22e841d0832104c098818d08a2281404884a313d604540ab800713e6045c00a802f006e00cc09589bb0d4a28444e488e300ce07d41a5819b141e27fc32882d104c2180c32e867f0d42083c149851f0b162f4418282e907420e941288a18822f106c098818d08a2024425189e313d604540ab8007027a13a4125861b13fe27241a580cf000a045a274c131031a114409e89e30afe2812031c06313fe00342748131031a1144125813c89cb285c0fa89bc80c713a403180910946278c4f58115000e139432386070ca6199c0cd841f0952285422a861b13922814067825f04411396031834b0122128c272434b8122128c4f189eb022a04c40ab80070832106c0cd86530caa181c3058a050c8e19a41a544e980c6024425189e313d604540988157000e06944ff81290ca61954303860b0c8e19a4274841b140a0d2e12f834b028513a604884a300c606944ff81290ca6181c32384e593c627ac08a813102ae26140a24129812227ac08a819b095204a20d2c131024a089a096cbb90521045e1108bd3028502460988157000e27cc50281ab0a6e04b404882d1141e186c12b824b139228644ff80cf0a96045c0d289e309ca097c11086670c0e191c0a2814308c600f450b89bd03d610ea0d2ca0513e602441688a0f035604c40c181e30342068c0378071096612e44dd80c7137a2edc2a080b30f8502460d589f30122283c27489e303c6069403780711376031c4de80b30f66074c50b862b8972068a0d2c091141e13a44f181e3034913a629b8a0509d215fe12f8be089d306ac4f984e900de01c44dd80c7137a02cc3db44e9822602445078a050262055c4f981a5037e07ac0f489bd0c521914301865d041e15fc5db41a583560682048c1ab140a04c40ab89f30122180c32281a513c6044c0e482610c4e05140a18463007a13a20d2c62b0de6069403780710d4506960d588ff0262060c50981ab13e614a42938a15142e12cc0f381a48de714dc502825d17c11a8e4dd81310306284c0d589f3137a031c0e780b30f661f0c0f38527142d18ae04886030c8a06ac502813102ae27cc315806f00e226ec06389bd0166073c3d987bb0c4e1ee44f1818303ce15143db85f3057a1f12315c0910c06191431581ab034d18ae502813102ae27cc25984b9142e15040e8818313c6044c13084630289024632e80910262055c4f9806f00e226ec4de81cf01660832048c65d0262055c4f9857f012212e450b8bb703a2083a048c65d026214dc09581ab02ae27cc0d281bf041e08345db80af03da02444de80b3137515fe0d5862a8a6f06ac29b857f08a204f401786a503da07a450786a3176e12cc0e346a59376001c4f989bd018e02cc3da46a3826215fc0c189e30a6e06fc502815713e60b44379457f8a6e06ac5028131000e27cc509818d03c6079c50788ef142e0b4412e852711e627fc47c854d0a8a28642fd858d11f514de0d58131000e15fc4f18183142614dc0d284b309722edc351453783561a921c1c4670a6e0e0a379c20f17de189a314c1bf0c4e00f45078629028d1a96006806f0fc115fe00389f30afe238a351c54111f1199608981bf028a051c131803d141e07a44de462988c607ac50b4627837e044c13081450286118c01e8a1703da26f217dc33f05f50bae16d8445074a0baa30dc03304aa04f2306c6030cca08821c1c5db0a290896233849c8447119c24d420b8d4a065e37e870a82630e0c50c89f3044a09544e48a05026200bc0da8139130e11445088a13074a05ec1d988c482630894502824b13fe09544e483831432001c4dd801b0262261c50882db088a0e9410582eb032e0ce450a8455096604e40e3c00d034d065e4dd8131130e28441c18a19088a089412a89c90036) (ReplayFast.packedGroup 6 0x1c8c35541f38e2e1b1a0f8c40f0b4e04a42e881ef8e42079e391873083c71b14391862c83b30b242f041d78fe2042446341bb978a1c820d9c47f086e16d427d85de833315c425a843682631c8c31a412d8dc61b9438c41298b4e16ea08fc5750b3d03ae011811e81d3101417683ae816712e428a40918dca18ca004c0e9016627cc0488a0f037e00244ff800713aa281412e816d05a203ac31c871b0d1e0b0a074c00901d227fa08bc44b093502ce4f9800713aa04a400489ff000e275408b89f30122283c00489ff052a27ac0cc81e5137a04b44dd80b300ca001c4ea801d03ce285c0df863b0c7a1c74387865f0c3a0844040851f176e149c19784b30362284c22584e2825b0244507800913fe0a544f5819903ca079c00389d50366069450a8bb7094a110c096863d0e1e1bdc265832f035e032c049412d826227cc00389d50122283c00489ff052a27ac0d98a1508860694252819903ce2edc0d781bf022204b408e86f5045e1c7432f820f059e0a920ccc091141e00244ff829513d627cc0df800713aa04444f1826302b206ec4de81ed142e118c0a286450e3618e40cc41bb93e6001c4ea89e302b200244ff8091141e098c14a89eb037e044404c803d03fe050c25c86450c8e1c6c38e86390c0a03ac10d81a513760074032811f082e002a0d2c06f035e069a0ccca05001227fc00389d50462056c0754091812204c6003813113a9024600489ff000e2754088809113c6078c0f881ef13d6285c4de81d90caa1c3c31e8116825b00244ff800713aa03ac11c8a19046e2724088811f002a008c0cc8a11142a2edc5e4832f0995024600489ff000e2754048812d13d6001c4ea80eb03ae18e44de871b03ea069450b412d801227fc0f58a1708c61994322871b0c7200244ff800713aa045e04880eb800e2754088811b023a00540118021003a110c2238a11139226ec50a8a19067e2f22004c00713aa044450289f302da11f407586390e36191400489e3022e04b450781bb13d607a431489bc837704b450781170012278c23e80eb0c721c6c502800713aa27cc0b681a503ae1392096c117037e00244f1847d01d618e438d86510c8a281400389d513e605b408882610c4e05140a189eb083204b208bc00908fa281400389d513e605b408b818909460b4c2534117822e26f400489e308fa03ac31c871b0df627cc1288071179e283c0d4851b176e129450b81cd08c613a427c82cf0525045e00489e308fa03ac31c871b0c8a281400389d513e605b408881cb03ae00f44f5814704a2118c2308a0f142e284c25c81168013001c0dd8009141e11f407586390e36194400389d50222078c0f881ef069627aa004c47d01d618ec38e865f0c721c6c3288a05000e27544f9816d02220b44110820d001226ec05989bd037607cc0f28a1713d612b4033819a83770bac0c7814c8013281400389d513e605b411082d108fa0024253809785d6063a004c9f304422814168847d000e27540b6811101d618e431d86410e361c7436c86510cbe1a9c107820d0a3e14dc4f58541137a07cc50b8bb7001212b4293819b1426286c00181bb089616642e18a1906e2094c197833f012e27222a0c0b513e514de0f38bb7036712cc03781b3034d002628f89f3000e27540888a17176e12b4293819b1426286c001800900ce11a422585c3137612641b88305065e0cfc508844905cd129e46188c9053a232a128ca0513e60b4423e800713aa05b425384e9137a094403789bb016603ac299c4e70419094623e8a05000e27544f9816d0a3606a4259825089d311f4502800713aa27cc0b68071179e146c128cbb704a203aa273c5490c75129e4f981d1039e129a1c1c26108c60e0a175c46902a904862e3845309cd03ae502800713aa27cc0b6812101d5025e1758a108127024c006809681d7001c4ea8111023a046c22380eb1431094e1268253045610c427085c30b3d048600389d50222093c1268a191392111c01081208003044433f86830e361bf4322863f028a050c2098001024111f6502800713aa08f411f89c904a6286220ac4570af5069625681a48697285c4de81d9895a0764035819a83af00f40ea8111082a051c2098419023a0d2c0eb441582221914323871b0e3a18e4329811d082a075a22fc79d021a21da21ec793087304343fc441f82121ec2129c2530a99106e31d871d0d01075e03581d5033506960eb846303490eae24b85a0870704440ad81db02890d2e5ea863885f71b6435342e985b60e9417442938b9a0b32128c63b0a92083a110c1bf02aa10b411640eb800e275400a8023004228444e483ab01d50666229800713aa00540118021003a28444e489bb05be0eac17d413193e604a60b68a0481d3001c4ea809184622812031c1f102a9001e0748131000e018c0c18a13140a02444f5811502ae27cc0db81b5142a26ec254852900ce066c32886030cba0b4c107400780c602444f58007033212a42568a15142e1154094813d005e1a940f988e3032a23c2094c0e900c602444f58199095a285c23584a9142a129420c81310306284c502824b04ae27fc50c81290b1a097450781f117ee23ac47685330b39066609880630306284c110845f142e281404889eb022a055c00389f30332094447181f103e6283c4de86a505a201ac017819b027a194422a8603142a))) (q (q (ReplayFast.packedGroup 6 0xdd419d49858b52131c2de495987ea18d2338c6b30e51091e1d48671048d24ee0f681a0922319c44a146358aba18d2485c55d0ab6252247fc3d111fd24262c3885485d71754175841091ff0f2c1ec88a491f70f4c08a83d107b20f5444143d3878e0f341e48882822b22a41e9899481d7045407546fb8df610420dcc455037204f2172c2e50d8923e6184812891eb12b420848f38b2623c6096841091df160c2c2885891db160c2c2896486970d2c39c46718d7a19c2475c55f0aba22aa33cc6b50c5b18b434346358cf21972133c219057a161c37b863504cd239e5f2865e8df71bec36d48e3881213541a048cb8ab6164a35bc0ad06b913b6261860e895712ac27686b69193169c12845d18b560afc2e848c78d521ad21c0c37b0702242a396c55d0e5923162b284189187168c2da85b308ce113421b471d857e1c72247c04103111216242848f086d12be22984af086d201e2f8859e85f71adc17d82e68d27125c2d1464382de2e1a286c6930c8514262868509086d1fc62c383c50e6510b6216857a8fc70a5c346872a89a7135426982f68fc309c42c947df863e18923edc4d50726151a3ecc2fd0da91b9e1f883c706e60b9437347c5892616723e1c5f50b3d02a605480128f7711ec37947b5884230123d9c07901f91ec62c3857c8e5f123421b472d850e164a328c6510751182620785870c121cdc2e74627869a189c2e7472387f603642b283a88e430fa41a4471b8b061c6a38ec4f10ba51c6e27785ce8e2f0f7c2e7471587b20a1c385470f8b06173a382c5830ba11bc613e86f0869f0bf41a746fd80b6125c1d346f58c4e0d32377c0ed14111bae317860a8d3b0b2c34e46e78d8a2f1c36e84108c2b0d3429686150e0916062c1857d8b4e1742232c2ff08c9115e22b82f6884f1604213857c89cf2ed427382148dcb0bf418f834e8c1f183c35b46d98806106236bc4b9034d1b5618f834c8da71684171846d060d1b4619283568d9f13c416085d48d9b009c01583ae85e70bcc1d644b5881a12d20ccc56903311a7e16d87de836717bc0d9467f8b0e19fa224c26b128503ae22480ea86ef100c094428b85160dda088c1111221050e0898142828f044c0a34149822605220a2c1130289066e08a819a833b04540ce42e785b60b9a08ec1110239048e0888122869f10341a743a9873a0ea2208c40b0821174620785d08ba7103c2e945cf881e173a2ebc40f0bad0d36206834c86a310341a8411b8222046a346c69f0d1919ce34f86728d671b9435946098dca182231bc6e50c6d1ac637286b080171c3c00546198e1e186231dc71d0c751b2638e86f488cb1c5c23243c58e2e0f12068c71701a11aa638b87148cdf1c5c33746178e46185a336c7230cd918963978624807f1cbc01f46858e5e1a12349c6930d510c8e36c83228d231bf434846838dfa1a0a210c71b08411196377846488431b9c21046b78dd610821f0c6d507c11ace36b83e08c4b1b441f046178da60f821e2c6cd0789182636783c486471acc19140d18c4a034201fc617007d002e304800a8b1b102c2c644cb880a132a2eac40f0ba91ad62c2893a85f30b7c17c42f785be0bda34ec5af0d390e9e1c5831a867b15442d042518aca094219dc3c9073a100c26382e506760e9c36486e50e5216f219dc40301f616f419e87290dca1ada128c39d08060942184c6bd0e5107d617e833b061207d435a42518b76037412841b38b3e168c2b581b28e33027c009470b8b06169c201855d0cf216ea384c6810cf91c0e1b4830c8d5b1c5c35647018b2a1c4437dc72f081e1cb42e846878b56103c15e85870ba1079e0f386868def16ac15e86028cfb19f448444b58a5a0d3426084b489cb0e2c27246f384f61bc62c285948dc7140c2ef46c78116004a362c39d074d0c3617e830c8d5f17a42cf460f80161b6430746318d5e18c235ec6e50d911ae639786b88d57012c02788088d4f1ef402887948cff0b0433f46a5877609a2351c39d079603742af83fd07511a0608786808bc714142f146a18e061c0234ec5e90bc115062b685408d1f08040a08b328d03041c408417f967205fc5e1467f828209a232dc7030cb519f608488068cf3164c332c6650e41194632885928ceb03840094669864a0fba333c5050c0114861fd85208ccb1c8c38945218b4e160c1ce83cb0ab6148232ec5a90ca715742dd45b9873a156c1d4452187521b1436487230dca1c4c39887290b1e173c29085b88ca32f1c38946458b0607c2320c2670c7b0a5c31ac6770c671c8c343462f8e5e19d2316c2d30e2118a634f869c8c4f1cd430dc7030d79183626a8393068d182e2c2827112b1181e20186058ab616ea301c219178116c61ea84750b2916361e7837f08210e1e05283868aff0e341ad4549899e16c42e54541880e0ec229bc7170cf1149e38b862e89ff1c8c39085bc89f71c3c38443558a060d5227cc5b50b6610da274c5b30a9d1396052835689c710141d844cb85da0eb225ac31d069112b637286e2894f0b2c251c5050bc906ce24381b288ff142c287843688fb15ac2b98436883316a42dd441789f613fc21b437184de099a1a5c69f0cf90cfe24885a285d71b6c169c72f0e590b462488546854b103c2c382b70ba10a5615d8b988527161c15b81f084a71c8c39042518e4a07cc1d442218d8e16ec38b872483eb) (ReplayFast.packedGroup 6 0x2ec411e8b2a897f0b040a08b588883110419c84be8ecf0eec0f846f587a225622f1c48b090213e2179c57105e512f616385e285cb0f241724075897a01d234fcc1d0ecd12fe00f869e89570d8437a42dd85ba12aa0fac36103e90c9e19384be8a7714f429d8344862b120418a48d9892216723d7c7af009a236262bc2e105be0d2262ac5a70b7931262888c4898a717bc2cf467f84f219fa628c72f031d178e2f985e2925b24b44188271108d313e1c580a0989b0fd432e4c4b87ea04a2624c0a706b30e2419283588fc31ad43f08830988f0bd41d7460d8812183225ac4f309693116151867c8797157c1e587e10e262f1c35141fb89d607ea60ac3f31829310e2d5870088ef11dc3794c2981ae0ea249fc0d7127d1b8e2d786e2851b016c614427784ee0a344284c418fca030a61fc5850b6130f60c68189091204f2372c6b90dc930b65f7814288af0ebc22b83b08e03160c38044dd8812023426e8c2c98530e446144c3b8aba1f82318c0f50c620c3261cc04106191b461c486d0986f042442d422187f6088261ac055018530ce39484ad0b19256e23a895a91970f2c46547bb87aa1eea618c3930199303610b8c0c985f0e4c0644c2d864a0e241a347d986c21f622dcc3fb0b7130ae1b5852e9853023406648f387a223ca20ac3af082a0ec2613c3950a8d309613b8281051a20b2485cc251216253a371c5eb0dc53096117890b0abe265a183c6ad060d24d623a839e925b0a1c13e8934877b0ef430b422181b208822c9c58504ee164a46ec2070ff1233646e892d040e233246ec201040a2372333c5e10cce179a1adc38b06b5308e18f86b90c4a0ef436a4c21819a0d4c061442d884610b23f1c7e30831307e21484350af53076214842f0935137e21184de812f025c0c44c01885e10cc1708c00983712640c546518796194260cc7f7009e1e8260bc3c507c12ef60d484250856126a4e5c203166101d603a81a8890b063c24287268ddf272c3774727831e06242348bbc86d30da439345b9879616e226fc42b09bd30363428296939703bc07989ca850b303441d82850ff11bbe3778ae0982b0c7c1b184f7077217525aec14116b9304e1b18b989823115409e4c0f8be60b62606c287051e233a463c8c70e49302e15f86fa98130b2405281028fc316143f0445988b215ea5f0c059025606222c8c6650b211f96041808900250cd652d833516f9127e212842b093d0df61be837906ca1f922cbc7310c660a5a2c8c5910776165a4c2c5830b5613bc31343f9872a27ca172c3f905c9230e1ff89848d9f161c36746f182de2f8208ac8ff02290e7e1ec86f081a30e7c068432385ba0c8a1f8c3f111850a962d382a4812b01bc04a4723879a1c8a290c40f0a411c162d582b30e0914c62c6837f0dc20da63508530869b0da417e834c8443159411048f591ea1ca2110c2210751301e2f88c05858e0b62554c7a515c608c45544c018a2a0d72480c58504e20fcc480477f8efe1e1a5ffc1050e79238e1c988e293a304143ae48e385be0b844714355871a0b841aa493b82121d42196cba7164e08c45cb40a181420cb41ab45df8bde177a461c3c7082105de0bb89d08e5f120c397462d8bca230c2f0450180e224ea27ec3d90c5a1bc221bc50109fa10da09cc1a10346003409c4bfd8e8604243b64bfb834e10cc0094139884a04e25fcc06f03412fde228802f02712fd6189805e97e711440c38029027106160c28bec97e30cdc3df4bed88d2054a5f4c4a903352f9e084887c82a311a40a84be580f22f8e0c881bc89a3134421b48e791ce08325f0c01917692f7e00e8bb491cf239c0cd4bdd84de099a4ddc2c513752f6627b85d2902f040416c43118212205a17cc311089e00ac17c4bd3879e0da42084b1990de132c438471d8b561c721dcc7350e6e186c256834d077210424edc3cf06fe1bea0d6c48d0b4102560d6802f01291d9e3c387890eea1d9c3b7847704f605045a749d782121e224e8c9d1163e2c0c0b389d693a327440ad817313c92746503815d169d273e35086e082ef05dc0b8816502fa273a0bbc9d102ee057c4ed49d1963227425e8c8fd0212200a5e7c02700bd2f2e4818bc982122012480c3d106f223ca3dcc7b900fa24023bfc78908ea1dfa3e6c7cd021a252a5e2c459026d09262af8248978701bc36b47c789720692365c23b156119ce08687c684931a8c06e86cb0ce609225dfc9c910a12ee63f384b900e60fba478c8f10b292c660b58afc962f042440e490991d21ffe08487fe8f931f24082882491df17b416c47a58f4a23bc58c8241153d23be11f823d15b11e965c98ad104862c5a3cfc5cd11de24221c2c8690aba21aa1bdc79f06f60e14448479f8f4a0de43cf450d8a1a10425dbc05501992e661f9841096670b2438c4a1b87e60de42084a198aa2132a50bc033076928560198037075d114e229857a806b0ec41d6803501c5284e1ca8495063528461ab832d0025283e0e08298806300b401883ae8deb13dc17e831f0dea175a38cc71914132f2c0814a0580aa004a0dcc02f037127fe27c85e093e7016c065450d8b1a0de41c2836f106620d43cb8387106d0b9e28682e68b7f164c33285be93d71a8c06e891093c7215c10c886a93ab1bdc0f3868686a30c7c1a849c9820a04243e749bd8212213a3f4c1090fd126ee05181028677)) (q (ReplayFast.packedGroup 6 0x160c37d82bd0e9124461e881090ec624443a98c130dba094c626874712770a745fe491185be037c3a148cb821a042439d4577880e0b7c00783af0aee0eb23d2c58307a216ac60545778aee038a338c5a9081a0c7c338476f8eda037e1c9808d01bd19962ad88cb0cca1b62184c0d7061107160e289d1021a07160e2876f0eca04243c8476f83c21d162f88910885f2b0c55e81c1155d0dc655487a5046a08e462d41e1969207820e2cb49038a078649d877c838b078408481e1038a17342198011085e1cf43b7834b01461dd45ee8773053a0b640d385fb18cd07860e285cd086610bc39d874503c2144c0fec5fb190507863a2843300221d241a580a303fa069c14e89d50e8d07162e68755086610bc0df84f70a3a0dc40e2809909ee0afc0df8435085e08b43a481550b0e2e6439a865b03c21d0c5468b4504320a743a34a8d83822dcc12f8b8283c310cc00881bf035207845498b64838b10cc00881bf035210d4217822d0e92055454681c516ca2cb4549c25f16d507160ea81c516790dc63aa82bf1526161c5cc87330a6e0dc454a81090ee52a560848b5a952704243ba4a8d95262a5412f8a8c96b32d6412f8ba6978b17c42f24b5b853a1db25a4c10f020e1d72591c273040e0b523f8c7f10d0d129e2f784a6963b15d40714b178aea0eca554c7a5155208cc11b8b22830f061c6314783878e09423aac78302121d52381c3cf0e0526e6045805701992426019825502690f2605d8a4e85cb0fd463288c483c70f240f182e4920f249448389308b2f09545f98bf7138e03ec4dc434b8b2e0b144938925059224c448482ad0696248c14e88e89213165c16288248b2f2c5c48482c505920ab4084881f1056165c40d4b17858a0a743ff49cb821220a2484c2c5162d241e4128bdd124519b633682448e130f1c37d405f80be1c2416289088e13017c48486d7814626ec25f80f902a610ac23581a703f912fe05189bb03ee07fc07c86d680bf075c0df814100be053425f8b490e120aec08489028e13075c02f81bf029a050438481d700be06fc0a684bf0282241c16088190be6272c409490780be075c0df814d097e24160a08b48897f05040df827904f6205438485fb0bee17c44088813062220641fa84f10b4e161c16089db097e202428c80a509ca0fac081470996b60aec402405f83ae0ab41648709163a09e440c86870e62094c13d881504da20040a0829f06220b5c0df81d70db215442ce81511682080c0bc816d102627a458284910052017a384c805120e19fc29b87330d9e1ec43848904963b0b2458e82ad03ae05042c386870e6614dc1344b3782da2d02472c63311bd1c261888709163a2f144728b37021220142cb829f10012cde4728311053e2cda5e2c3110bf2320a5a6c10910012cde48188f70b2f03dc2cb4b1d98fe24722cbc5ab0b2d261624985468697161c1a5868692370b0460a47b78f6e041440147bf81ce2b92328c0d507fa1942387c15b16fd0d2e1a5837086230c4448d437184320dc21dec4ef077a1c3a338c67111850ef64c283bd0e61148606b85208957161c16084aa8f7b04343d0438187021efc1b987bc8def1a240f982e483cf161c2d586f703ce175a585caff046e2d0a580c257178915162a28b7d169a056458e45458a8a2c2c0b08b008a8b056c0b68b36800f2fcc00344af8a8e12bc2a249d393de277c0ac89d299070b1416c466d8cda19da5ddc62f177527ae2b6859e91cb0b0415e88e48f8715b43e1455f8abe09c44f5462d859218b42cf491185920b6206cc56501b21c8c137891082e32d3c0b88b308c7b18f413246ab820a1f020f1c1e301e91a9e35586a699030d7c2a24c7f8212206263ec109102931ee19c83a5111931e64c383b298ef17ec16c4c758b7a0a645f1c4c117c5285e01b8a168e2f041441d434d97a613dc36d86b905a61c5c1a6495f81ae1b12429c95f10a531ce051871900621b34061495f8212257a614c3fd185131c62ba84e28fa3214c08287d0876319d41d84c43845a096a60cc3eb07ce0e44177808b06852e6615f84f70b56175a1a9c3530a311bae16580ad0bce0fa41ae465387f6156c32241e583ca0532328c55f050e19421edc5a9050208642dc83db0ca61bac38f45b98b0a1902184c55b0db20c242dc4b7988862f7a36ac6b905a61b541e185ce83df07bc46141bb83762e623f4c5ab057a165a3d0c7e90f41165e10c85970d0d237e2d48bc08fc72e1c16b8b788fbb085c2a8825a8deb161437a47af8b521f8a325c5a904321f8a17dc2bf18850b6e16d82fa85d3178c2f3420b84161ebc028804b0fb9082e60c8880833b0e94174820b0acd051e254819c81bf13641a2405d801a0172067c0cf01bd00163258659028e00140cd47fb91be04243fd4c6f859223ba636c1b517ed31ae63587a3021621da635c10d021e1e72634cc69047a08dc5ca4c6995ca08c456d416f82ba05bc5a044df81fa18dc33d411789be045a234c15308d20c62633c51303f923c61e888f08d8301c40d4468d8d1a1b02607c1550315163e1648c0e825b0f4423a858d025a163a632c729095a0fc2631c0290277114409d4c6180e2068225dc4bb034d317e0dd86d883bf05040ef4c5d807a072c0a34b1f96122c7c0b28afe98b72a8411d8b22984b0b3c612827e98b312ec0d145cb880e16bc2e5495995f6) (ReplayFast.packedGroup 6 0x41408489c90fa61fbc27e87ea80fb204402cc10d0f29001e14f88ef04560b642fb85c50b8217e403e8059000e1e5c086883a800f001c3e640598312062c02c8498800f300c0148a17016206343778399016e001c07681ae816f0df40e780d7128901f61b88c03006e00a4058818d073201f405b81b101aa02fc3dc81af039e1f444ea898e839f14ac2918aca835f001c0798ade816f0e641b880b701aa02fc19b833915dd02fe5198a3b046a28c205bc399035e02dc1bd836706fa264205bc0b7000d01f637781af036201f453080bf14f506c6425885f13aa225a0d7c79b03531eac4ea8798829304ac5f08c1a828b152c0ce4143805e14ea05ac0010222318405180b4816f02f405b8a5e82230194000810307ce0fb407c8bb903fe068205ac0b5020a10e205ac41f0f2502c61a3839b013b0bbc1a4406580020d2c16282d718c218ac032809d16c2074c547409d839a072c54c406596822a440ee8b88807b00f455d402180422c140e68b2880432bf458881dd150d00760648bf5018500060d58001023600740328021013a146c006801114120d2c16b8b1503962a2204ec29d035606bc16781bf058a027407d8a3f02c2290a04ec22701f6291451f8a41039e287a010c065003a000414e81af023600841a582d701f628a40e58a648043008408d82cf02060f9c07c851b044e06fc07d809d0162297452c8263046e20b43b880ed01ae28244db86cd126d02c60ac80b5041a19844c18649176a104c62e409d944e288c1318237105a03bc5124065803a0a740d581af03a2019411381a901f6293c5288a4d01de0974416406585ae00f607d8a56803b000414e81b1035606bc00e8aad02222a6a00ec11b003a0d2c16b8acf03962a1200ec11302360b3c08180f90a36089c0df8143145e2a745648a83158e2b0c00e84430162019401e8263013a188431189830c921a4409181490586086c20e800a82870b3c0a28aa3145629fc54f80bb00ca00f4131809d0c4219240a18161154105160ac8145146a28c450e81cf84c602d401e8c2d041905160ac80bb003a08343308983176a2de42098144823707b421d40b388ce12e40f582c90a361474059800d002202ac29c8a10822300040d881af059e28b455b80bb003a110c558816d176a139c31d851f0a52197c55a8abb041a119c16b81bf1566146c28b81cf01562a02000c1b1035606bc16780010236044455c8a9b145a2adc29280bb003a110c273816d156104460d781ab0002046c08881d181f628f2088c1af01f62954088823d149d04460d781b114a6149416781110c76197c0ed8a5103a2084c107816d0791076e0d782d714ad06a611e8b0a8237292c07d8aac80030a740d881af083614cc000834b058a0b5c56782cf1712077408d80fb14c2296c510811102b603bc038863f03521a0c21882910452097c52c411b846e090c11e8b710a9a2e12000c41b035e000453180fb15950006299841b053a06bc16782270236000407d8a5c8003076c07d8a5b047a09840ad80ef00020a4208dcac7158a28bc561838302b6007411886470c76046a299c41b035606bc51f80fb1539106e14e81b1035606bc29981c9039a106c59382d71651106e14e81b1035e0b3c31c82d7044e19440ac84430d4628e45388a6b004208f412f80ef176a106c14846a381f62be231cca7901f62ba2299c2cf06961a8c31c85330ca329f407d8af48a6705641678651017614cc5bc4651888605641678a3914f200845da863f0d0629c411e826101de0a4231cc15908c618e436a81450a4a2de43288a3504c6089c518414582b22b9c51b80bb17be0834223866115ee19242a6814504c62b5a36ac1590042046c5da823d088603ec537463988c618e431d8beb0cbe0514106820f017614941138a6904c629da351c6d50d462a9407d8a468d47118c1a582cf0a4a1a8c5518aa102c2098432846d5954e03ec52446a38d46058407d8a428d47118c328822701f629141318a408ca3083c5f781448b9f14443754433983e038c1da43e185be003c0718c1f076507161f081c50eed0fce083873a87730fcc18f83b90daa173c36d83bb08210f860e281090e950ef616f800f080a0eb458e8405075d0d0646186710e520edc2568a1a838b07141a089d70ec10d063aa81e106820f441fb83bd06de104436d82d307c210cc0848c6f0ec910ce1a083f70eaa0f441de836f08221b7412984330ca21b642ad81090ead10ce3aa8341077a0fdc1e8836f08221b7412984330ca2230c084875288670dbc219865182121d8a219c40507ee0f4420886dd04a616a4084810d0b7a1d0c39d84c1011a315a1f0c5ab0e350ef61f0834102121d7a1a0c1e10eba0d0463787910b0615dc3c2865112750d063aa81e107c20ef43ae81c50f1616a41848785080a2ffc3c582df05c210cc21486a306820d0c04684e08d47100c1c8877f0d4602343b646a385be0b841a484c10b7a1c94354839f0ee90ef63ae83d901ee1e1c3c0831f06ca10041de879118de1e2c46186710e4a0efc354872d11c50ef620685ab07790f860f08755081a232c3ae80f7020a1cf43b78781063e10044888c6f0f2216ac2bb8785073a0f840f986a312770a7c3b949118f161d742c787910e2a238e49d87728edf0b7c3b748cb83c21d54465891111c60fdc1e881090ea631bc1b187650b56)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0de86d903ca1c9400e866f03ba27220edc5af055507462ec819d180a03620ccc0d9180e06720c6c19d01b20fb40e841778b6611fc2f240d9833a069c03285b30b4a05dc0c680d9045204243c189bd10460b240a488a90be2076a06cc18d01ce05dc0ce8065034e066406a85b3045203dc2d282c901b208644ae81c3879a088206ccad3158603644ae89250e46070c36186850535036615d80d9125506662d98229104a214445282c904320aec06e8ad2831b06742d985b50b5e0f94164823d0332063211ec19d059216cc2da85af0be206361f683e50206073c360845308b210540718031037a0aaa0bbc19d07ca0b240bb85f1178a06340ce81770be20b240d380e7047a20ec491894901ae2bb415d8938847b04240ce81770be209841648065034e100c2da83ed07d216941f2874710720f1c0dd850d106a1b7412984190b7a20042a884c104c608f42f1859a84c70234008423d86922f5c0de86c1020505de13081a700ca100c0bb823d021220fc41c83d10ab6317c286423d90762534184894882ef00440ce83e50b5e08f416485b30b6a0fb45998103039e1b04229842d0af61164226803102aa06f40bb4261849e20f4084894a83332f140c6c18d0331095602f8bd0849f163c0ce423d801e0b7c219423784da08b610c822b8576050431e421b8b221b62107cb2504662c6a0ddc3790376230a106c4c712f507b606e80d510e907a600680e283cf04143e941a7833a1d140d3806503ce100c2d2896d0aba16ec39286a910ca1ad44a941e783ce042443441e7880616942ae810907a216ec39286a9187621120eec26f1285076e10c829483a326ec00841cf87ca00d20e3c4f3172d06be10c8271171506762d782a680cb16bc15381af038e067408485af07da16941648bc512de267c07b8287039e26ec0328963057608642dc41cf8b5e01720cec1c7035e06742d783ed10d621f41648bc5116622f442b81cf0cee04343d489bb0c160aec41441cf8b5e21ac45983ed0b4a18cc30182bb105226ec08687a883330fb41f2859f0b46119c0cc41c78bba071c2ec82d8838f071c0ce85af10f9071e08485d90bba06742d782d912fd06be2d788410212253a0d3c82f021224f20d2c8d10432234a0cec5af059e0a9a0c6c00f05be038c1d7417f8212218a0bec4c706d2230a0bdc1e918c105de0c5813703ad018e235806282eb03040de417182d621dc0b7c1050fad05ae0838c6a82d3100c62a4167872226e20b2c2bd03cd05761e6895e829309c437a4145879a30a20a1cc01038904e620282f2826b0d540e2413398a21212091c5930fc1044e1eb86308223103461140ff87f62312059c05b142500ce12a803301c502b629789cf07e102761c785fb05a1024e5808c7880e3093c2a6405d820a0172037c7a1021a2292032c9cb125d017608487ec807b04243e0401d831604dc21e401180221f2c08487968023043438b4007880a311a000c00702ae000404e81370022008401e81a1001a01bc00e403d858a12fa010c0a318c1004604e8007026e0194038800100420b5c00880ff0342069c25984b903fe02b40888545012600f4059811316622ab459d805d1495044e0b68b51149e0f245f840b383a22a6a01ec03d0165044629e8398816702cc0b08b21148602ec5f840b396122a7451f8b0f00bb03bc19b880a807b005409b815702ba05640ad89d3170200ac030844316f60c141898123066a0b9a010c13702ae0b641a582c5016631840d0806f004201740b789bf007a072c4fd409d80ca01c40038157000204e4580898702220b1425f801101fe069c00a8029026612cc25c83b302be0b64252842b0496024c0ab89871602059c2fd853d093e0c1404e81450226277c5a88ab1149e2d2c0768c7b16a9044e13d87b6813b024c1258157130e2c04089816502d205c42a5809d16fa2e0452d8b8316f610fc19b846305b5027612f87b680cb01c40038001013a0f9c2048405026a019400880ff0206069c00a8817084a10ac21884b3045a052401b802902be050c0b3c15f02ae2c0424e849b060a162c0a2816502d205c40b58ac502ce270a0b8cb8502ce27e20b5c54b02e2059c5c0816b16f505c64fb89f102d710fc0ce416996e2059c4f6416582ae05840b18596828b05a40b2817916a22ac45a18b4b16aa10fc0a2416593ce27844ee8165138105a659a8aad165e2cfc0b2c4450289057e0af816502fe05ec0bc89e482cb057c4ef8b3102fa2d3a0afc15f02d2058c0b28a0682d3057c4f7816b16fd057e0b0816902ce27d20a4c25b0af2166409bc149026e2c7c0b08169161905260a4817102da05d459c414995fe2bf40bd8b02826f05640af870e813b00043f3809d01fe0b1462c81a101f20fba07fc01117f5027607f800702ae00043f3800d0342069c1628425085612cc1a48347013a261c01582d902ee14f424e40ff80021f9c03781a5034212ec25c83ef058a03fc0ff40718002001c0ab822f0222089c1b882ab0b8201c209ac409055501c6117822705b20d2c1628c610c5631a40104011801a00440388a08822304dc09a8425038d02de5cf8af304662eaa05aca0b139a08cc5004007800201940888c61015a028c03884bb17f6069c212842b086212cc05a87e70a02001c16c82ab0256062c05b8599188502de155812b031611b40a484bd00fa) (ReplayFast.packedGroup 6 0x52e06e883b0b9e226c16580a310ca1d7409281fd0ae615ac23f85e703fe052c27c41fd81ba20ec06980f707fa0eac12d85a107a6220c10b846d06d60bf446f87af0d120e9418341eb81460abc3ae81030e32306404580c300aa2f3c3fc8207158d073e05286d0837304bc0de41a382821a9423b411186ca230c27981110e3d06860b981b902e625e408388a4830b2394398417f87a206ea0bdc587123505ce0b9817f02f606840b9c8a512d20bbc4b4817b12ba265c0b98993122a06140d182e6830b17ec164820a82e71e140e7817303ca26642f8862c82f707f40bf826103fa07ac0bd818484c307f401b81cf02e609844538a1b0db60b4c13188ad0d0e213a130c10903fb07ac4b48997132a229414f80e71292035414381a30bda2b920f5c1eb006e09840e7817302fe06ec08488a683d722944b4899503d60b442f981fd13310b460f58995114a1e140e7817307fe16dc01b89930bfa131c46187250d5204143d08b3312ba09f41cf847705b211b446d812b00aa063a0f5c5b703d6265416888a485df31bc4ae899917ba0a7c4a442e7853a25220e7c1cf065e01944b442db8712032216cc8ff0b0a242c2df42d181ce2524213890b01aa2bea161c0d30f6507f638a894903d70a7448a41cf865e019448a88a5053a039c4a480d512ba09bc10c822715a1068e452899917ba257206cc4c117c900ae015801280df0e4c26c80df05f2151a032c1090346073c0bf817303fa04243de88a70eae01bc1fb8c4911320dbc03280371152104459980a303d61b7c04588810d5a030c23a8c3880cb1d5c16385f1178a0664285850f01b211f403287f70b3a1144039406f8212229c45683f7109e16ac3ab82bd0b0e276c440806f03d70b140f541fd839e07f42f982c7094507f60fe817f039e05ec1618109006e0fdc3ab884f115a1e7c15e810d058a1bec3d0835f0e32028c06541fd83fa073a161c5ab0b52266a14ac39301be02343ed82f90199073e0bf8173058606e40d081cf0212098e16c88a9109e20e40a482d0839f042401b83f71046213c45688a705761e7c2d589db0df60434440836f039e1e820d0c10904c60b642f881a084c70a5413142d9853a203a168cc6f11550b0e13081b884c7098c16140c7818e06f2130c17f052a098c16185f304c10b0e08488ac852b0a74084880e83430684131c109109e275441c426182120b6416488ac834304240d088ac847f00242ef423986ba0712042c0850d8d03662f88bc50bc2143c28585b301b107ae0b38718839f0e1c44c41b98212068e087887483430b240cc4185821222aa0b9c173111905ee00087bc81b311f406c41738212263208ac493022904ee31383dd0c1100be017813a82db24fc4184161814a05641c680130197032c01280c8827b1b2c5a141218a0603ae052857e818304f45ca8b1b047e2e92010c07303ad000615080010bf20b3c28f80af0b6e0a7c060802102c209540ab822716d22c6c5bb82150cc2197c4c186c9024203ac3788bb509922e7450180151746016c26941218886111c5d18ba509aa133c0904021853e2d340104161979608645e8413d839e2c9411c8bb0818303042fc813d0052205c061413d853e17e409e8c11084610942288547071a31bc2fc853f05b20b1428e40c1853e17e401786f9180606e4228853f0a8e030416c8063187905661708260812b060c5f64073812a01cc0c28161170e05645ab416182b62cda04acb25162a05e40b089d9030a2c12039c073141a05b44fd407382e6190a010c29f11ed000600082a1053e23dc408822711fa240c2fc82c280030a842fc80010042101c2a480731376068a010c29f0542089c08482d10bf2039c01082d902f6068413180950a7e061c06141a1853e0b6a000c2a10bf20004010c62b03d60b62000c5f90b8e14fc00082a1053e172416885f90b8e0a541ca802119060682000c29f01ce000216dc20f10010b462fc839309aa1f9c2a18bc30c190b0e137829b84322e5214ac5430a021f1c0644021801a07a422b4001854217e40108001030a030c6418bf885232d5c0e08b6e84c309840e2426d8a0e071421b40c7818e046c2a142638372304401480c284c30e341ab40a981522822127c6d7014630d2121c243157e2db411d8b628487090c560823316cd090e1208235157908f611e8921057a247a11ec2bf058224ca107cc69041e2aaa118c959046208fc1208aaa84632b941218b248453161409642218be2082e14e8198815702ac35f4199833217820fcc405075907be21f87b483cb07bc34341dd84e21c2a0edc0dd07510316095809680570fac1f3808b071202941a1802b0189074605280c8839f08c411a8b2a834b069446741a7820e22c20c6c18d034e2dd41188b12834f08fc11a8b06831b2e14584823916e104ce10082d4822b17ec2d140d98e5e1672058cc6b021205c2032c1c513fe144a004c0d90b9e002201bc11511fe0f1c1e688b0803b00d40734009801216bc2d9819908a6063412785b50452073c073837108aa06dc270400983a20fb406c819d137607140cc818d058e093c0d380650b6616d42d783e90b4a0f9408180a903b6007422c81ab036a00dc0938a17005207e4058846907320db447d800904a2082a00ec229003a039c2138370803b0fb408181c507ca073c20a86cd006215442bd844d01a6)) (q (ReplayFast.packedGroup 6 0x2cc3f280c91882220c1c9853502ea223c0c887d90d1a0a62075c0db04ee21441578825080603dc100812504c20b542c2875d01d6226c08087e504b2032435d867706be0e4c134888f039607341a84263811a30c212cc5a90eba18cc12c42618b5203dc201875d0d2a1a5c342825984a60a642de819109821f940de4201904a21443fc8141040207f60a68b3082ef22cc432885102ee20ea063c477179a2c8a037c4d900de023406341fb86c60ee20d6c5730359024e484809282fb0b1436b415d87fa0572005c58b001505de15783da82d703a412c84ca80db0b2c036400781c2001a0b4c031142a06f209ac31f04e9036e0058134808f161c2d5862f0d0a0b4c1348299008e175a00fc429086a007a06cc29901b216f2036c1770bc1011e09f819103f5002e023810f020e002c452806d02d2041c0878825059e05f445a82b90b4e05ac06d87390c5204cc201873104a604a42a882b6826707f409987f8847f0e4c1ca838d111e220c255889a82fb1d7462985ef05f215d42b48417047d01b6087810700162294023806d02d31f0c459406d821e041c1678047094e22d443285ab01ee05ac0368851014606fc3ac875b0016100c152829313aa1cc439a81310c66094c30d8299052e05a4254821f087e159c383870d17aa1084308817d019201e407e80cf00062fa20bec393072a0e344478883113613d43ec40478016043c08388a5021e041c428817d116a081c023883a840f043c08389d510c9011e135810f020e05f445a885110ca043c08381ff008e22ca0ffc2cf04c605aa0bec107021e2144167816b04d605f40fe87f9052a0a9c3ae81ff104a0ad40a08575040e22cc59186950d2e1a6c31782530d42099410b84e906261d7409c84cb110611e4179889b014a14241ac41ff81460b2c0d38103001a0f9c133417d820e043c428875d059e05ac1358303104a081415a817d03fe0a54459840305aa1a5c129830704c20c4e44788c310c90c1e459855108322192130c405006905f6083810f059e05ac3ae8303104a08142ba811f0bd216841d588b308da220c130888f06ea05f44324261821e041c3ae8575035a168424184f9059e05ac1818c7102aa1a040928189140a03e4130430381460b2c081830187ce31ca17cc571090e166a13ac361069d07f613a81fc85e713cc61542ef8a5a185437f83df09fd0b9e08382d193aa20ea161c2c312dd0a4e201829284cf15d41d8416190a6252c133896a814302840b042b789261682144c357038909d613a828911a10a562b686ae84db0e4418a4261880a0fbc194867483d70b4c2be408b881a1f7a005c00b026901b615b82b312a5007e13682e10d6e0712005c08b003e002c087806c81cb0ccc07e406d820e21941fe885101ca041c42881eb111e01b443282b30b5617d4130883b11b2037430186f71105098608382a3102107ae08385f507420b3c0b58295102103962a8856f01ca20ea005c01f001601b4083810f116620ec43282b304c1002e045801f0016041c087885081b7174c5ec84eb01d6226a036c10705b5002e1fe839d059e041c0b5810f03d6219445a875d0b4e0a4c15280f70566103c2c387310e66185c098863304a6237c14c8169043a002c16687190d0204bc04482d0801701b425481eb0ac2155443280f70eb21d6c1fe839d037e028c16e80fd01b60e8c00586550335002e00586e906060f1216ec079066603241c9888e85b7043c45a42d98f961f3c4ea87d284d7041c08788ae811709ac00f8107021e219445a885113aa022a03bc0c300ee2812168c2b301ee169c319825305322f8c0b4408f84160c9a043c087011e004a135c2cf04d605aa161c9d5129d09ce0de82c304b509ae00f8107021e22cc45788b510ca0acc130883b10a2098e15980f70b4e043c08382a503ca1cc439c888f0c66094c314829902d22c8c0c884c10d021fe40468125037909861fe85650ece2322123c8f9075108ae24a8c268417136c26841f788461224607401f803e04d20d3c2cb0b9e0714054419d814607da09ac10f034d007e0858135003e0ff4083819d0aa2043c41d885110ca03960ff80dd01c907fe41d826b10a1067608382cf033a177c28283a101ce17bc3e2810f107620943fc81fd01ba08045624135826a007a0fec7f904e6214209ac1b3026a0fca0f5c1071165052e28881c508fd039610c8449048e19ac1dd8bba81370c8c16e401f803e00fe16780b0803f043c08388af003e22cc2f4869d007e0374045c83b008f0a8c340403f904a08141d08681159e0a8c073401f90a22194157808b104a0814408803f111e007c04680fb14ba29942ed8a6309e6226c0528358807f16a415780f707fa0e7446186710e56226c19d862911062c8c37e87f8803f214443282af0116209440882050b5203dc3ad8759015e0ff4447808d029603943fc8273028208ac591821d0d2a1a5c317868502622f1c12986a5053203f436285bd03260b8c00f84c101020d1430e83890722002c44d88830602026c023803e81cb023441283a1051a0f4c128883b024a039444d80a505b5039627981eb012e015407241eb959e176c565414b904a214443282af0eba1c6409387f9029a1a3a093c12700aa025a045c5b710a2219415780f70eba0b3c1fe839d0596173c44d8671111e07ac07d871901160aa40a588dd14b9) (ReplayFast.packedGroup 6 0x1b6c36e868504a6237c3ee86d880b710441af805b13e60324437808d06e621c202dc0a5012e21cc02d8bd310dd00e62c5803d034a19f4084810d0f3a208415d80390fea0a2c0a08101029a2d5c54585db16a6074c59840c384b606d40a68a4f01f62ac201cc75107ea0f4438c800d011204bc0708245140a0334061803906be026405282f505e21044439887110de1b9436d424590421fd40a6828b120908fe005897e834b002c2c582450b1600f411f80a3033b06740d2423f859608fa122c03d059605c4051823f82060fb43334239918e1b62116c39d07f6185a03ec3ff0ce100f614e803d062201f42c7829d102220541e88743100a204c0dd880b166608b40b9816b080a038417a83b504aa095c02a8726845b16a41e8840b08060e74303871f0e52062c256831d0b1a1044404836f09ca203203ec109007a0a74188807d0eda2ccc12a80c580aa031203ec29d02122464481876d06120c0c0b9403d853a01f4082803c831716a407b862481bf034c2a081ec80df0aa406f8bd700dd021e043818a8447174c2ea85a70b56161c4aa42118b560a62106c40f0fe1081e496827e840b216c3438846820f041c43e420190b60af442340bd96e202f44fe41ff90e205ac43741f18596028c0f48089141107ae2c28268821f131c08740ab8156004a0f4c0a30185077e43f887d0ca621d20e6c10910f5072e43b827d12ad07262b4859a83870b8414441a582121e720cec10d02e1062e1f28720830b002c4bd4177801624a20bac43505c2052c11c416188ce146428a84b706ad050e2288222827f062c2358c0e826b0c3c5ed411b92ae24a40a088d6822b233446b897b040624a2087c3ff18a9006600c879c81d703ac18840f3841a25d2075c917098e243a06cc98718da0d12068c25301b203f2034c687057a0612026c56511d622f2025c08d185d003e00781770269006600c87ad00a21f5200cc04d00962352007c143054e003c00c40638bf61f1200cc94f127225442d388f70ee624f407b82bd0d0e1cc439986330a6e0a640c8801900c6233c00880690e32028c02a8c4080c7161c13c867f04d2248c09f819d002100662d38403127a1a1c39882530b7a13041bb855101ee0af431982990322237c39985370262161c1a582d70cfe233c00c827d04be25342ce87c5129607944a3802d01fa03cc03c81bd0306061c4f4402d81a6035c2718172803309a40e087e2801f043c0ba8143054e03ac00c810505b2169c0e1817300c600b403489bb07ce31cc00781c5077a038c37e845680d3042c022c1270e3100b61138c7701aa01140b080d10066038c0168027019a030c051835300d205342788b83065a07245a940d1844e2b1456881a5040601a44dd83e718e60b7c1d740638b4e0ab41a582c505ae03440f4811b00c609bc4a9811510a61c74398863304a62f0411a837680c70b5c15687e3022a05842788baf00c6146c148411b808a05343f18b57039607040e6811a81a30d2c15680d515ca2b3c137804512a603dc08a885309e21c7457c873100c618cc5078aba80d3241c4934045850609bc4684019820a1fbc4b885a9038605cc0ef81eb133a25942d480f70f1e1e3420180d504de086415d822d0f5e180c32088e10aa2155c2b186890d161a141e083bb077e16241d5866f0a4e034431b86b30e3e262412280f501fa01a42de8019008a13b20f5c5fb12e2259413782190329077e3c8834b1262068e18089ba832b089c5ca4175828605d4087c10f134505d60ca871502e9065620189a107b20a1c476863512e104ee1b583d70b0e13bc17e813a831f080c0ef4177854203ae48e890301ee03aa0bac9a112da25344ea896082b316a412840ff919203fc1dd81eb0e3d050e45a885105a2219209ac00b1282255c4c089d512cd04ce2018644820f131c438400b820e002a08dcbaf152e046c5b7410f8586258a085c1c5014a05640a140eb91fa23dc3f4890281b714f40c740c78b5a065414c400b8d02043c063800b10a2081c41d886503fe05d2005c10f10ca031c42882e705460b3c0878171018e036c13588650e0a1ce431480eb014606fc15985ab01ee1cc4319829710a2087c13b82d505321ccc35482530e6e042c2c185cd081e002c2ff88b3080607c462a8559095204cc3ac875b02ae0fe410888830cc20f54374846f0b2904ce26088510ff226d43dd86b311060b746138a75036a01ca075c85110ca0acc2d5875d0b9a0b3c41282cd026608fc38c8089176d031e06d800b059e03ac16d810f02e21d7443281350596028c0d388510206022415783e7018631cc02a8037018e1fe209ac135021e219441282b101d60814167817101b609dc42882d50b0a1a5434b86990c5e094c35481a30b621fe4441828d111e230c0bac2a3116504d60878865104a0ac4075820501b620ec14082d50d2a18bc42880db0562182a075c10f01d622d445784d70bd60a8c432885101b609dc41d82190abe2e540d0854d0b9503ae167810f02e209ac45a88651166036c13b885102ee161433281a101d60b2c0d380a30112040c06183e70d9903ae06d827710ca21442c2866503420abc07b84030eba080409280eb0e320224070805500720334061826305e20e3404c888f1106226c09a82590d7503ae43280f70b52036c13b8851055e0804092875d01d613ac281889b0202))) (q (q (ReplayFast.packedGroup 6 0x79439b89db095a01241e381ff00c901261fa89db008721c4021886e8073042443f4023804600e4020c29d179100e661b80238212008c423829d1005008e0848007004600e414e881280730a742d483f510320af42c3868713b61cc412988c3053a20543028173101605ac4044023821221e408485a9000e0fd443f82bd0b0e1a1c4ed873104a6230c003887b03fe077a00cc29d17a1001e0058075000e259c00388770072008c02085ef00320cfc0b788d712e601442f7895704f225cc4bc806f01ae078c4ba4041800e00e401182a902e201044ab887711ae09e4024811b022a07f2027c099031d01263be82cb0152015c0f8404192f6255c43b88d704f225cc024804102e101264bd88d708f201441eb895704f224a408d811505760604326864f0c5e0244358826901ea0f0c06980d7061625e41718b16808311e4028877d0b9e0b2c051897706d6044c06b8103060225e200cc5ef023d001e61b8007004600e4084887d0e9e1d3442387f507ea16a407b801910f217bc253833f00922084437887502820e74020806d0db6013c045805a80db2f4c02dc10d10e604843ce404f857603dc2d486db0dba1a1412988df018e10642de821f03dd010622e8473029e2d7a00cc10910fa0fd401c88470552001c011804110ea0f1c0dd88710032010c36e8253067a1062021c10d08221e741b7838710e500661e381bb10e20e741fa87f50e9a21bc2c684790dbe1ab400c88210576080c02140198b9e006443940498aea166a020c5750b41001e61b802302121d440d9810901ee00e43fa88470e9a21f4154846d004621e40038875073a0f1c0dd88710082208415d8203008621bc0248873064a139422f404986de13cc056404381ee16a41fa840b06fe163429886db0dba1b8426284c30d0a062c12986a111be0a6420c82f30a5e152c0c9809a80830f1c0dd88710fea1d4423685cf0596010c439859906de0fc436f86e10d5a1a8400c848b0902178c174814b09d6153c2978153049608242a283910f3900663fa886f0e0601040278019011a07a2003c87900721fd443e846d0aea012443985cf1042080c003830502d62c6408388c306f20da2003c87910fa0fd43a8846d10de14c40838139000e0894055404987ea01241a08b1880930dbc1fa83cf0b1a0bf40dd86df10e21ab402d4043859601b42f0844b089e021a011c023007b07344be40398072010c14e803d0622201c2a885f1023e05cc1fd869307a60a740ec85a50b761ca435e83a90be2047c0b980d71021010e01c897f0806008c4be8877008615442ba8979028a07cc392841912cd010e01c807f12f2008c4be804310ee25fc1548125009205c40478423091a303a047c97b075625cc4b385a9067625d44ab896712520aec07b85a9075625cc201877d0b4211b424184f9011e130410585bd0a9e303438f408f811a255c4b38929057603dc1eb81bd03220a6434486ad03e60574171834506be0e244bb8155091e0c32024c77d02e201240d3407f8072008c4be897f0806010c1d58973035a1684236877d090613e403f892912ae259c15485a901ee049415d8171011e1c7c39486850c6e237c14c8217032213a412d872f01a603f403c8155037a06242588a05013e01da047c12512ce16a42018043075625cc0d685a108da1df424184f900fe25ec46185bd12ea1304271808d049a06f40aa84e903121cbc0cf8a0480ff25ec16585cf0bce25dc275814b06d60bf42a782ef049a31c40794039807201d63a2803c807300e4154405b8da607e201cc039053a04243a8810d034e1e74024c05503e1010e2f787c480730a740118be7053a30dc01c810910ea0f1c0218821108e0aec07b85a907ee049402d86db0dba1a140988253052e0a6436c85bd042e06442a884c104e500e614e8c37039a00e40ce4043821a1e7201cc575056e0eac07b85a907ee0a740848821108e21bc43c82bb079e16340dd86db10e21a1414c8191053a15d41d5810910de0f3c2d08483035a1d4427c811f012e0384126871909d2176c047872e8047002c2c5803d0072255c33e89670b0a069449482bb12fe16a40e580f710ee190410f821d042e0f643bc877b047215442ac80230236235c0f580c30cee19ec31780d30c66024438880f5018e0a641cf80490086064c06640238b1600f401c897f0cfa259c4ab8877047215642a8830912f20f640e58171034a24a415d858501ee16a42018125004625ec300807512ea02341468973126a1c44389868504a631d203ac2bb01ee16a446180d10e3e25dc3178685014a07ac14c81d503822a42011c67d024a04844bb80230726023426c8405037a01d41a340238cfa02cc4b982fd081a147c092815712ce03dc082822f12ea0c7c60b807f01c207dc4d789b105ee139c01189b280ff055c082807f01da01040fa82e3076503b608082150cc2260c08e89ab01da2692080c9ad01da269a03fc0fb00fe26b427389aa80df0e4c03740d181ee16a420181108073002c01c858b007a2f9a066c4710c1d00e6005858b007a30dc2c5803d0212211c08681090b1600f43ce85a90cfa0fd41e881a50b0a00e40d086050cca1ca413d84ad0fea049402d40398b1600f40d2810910420aec086879d01ee16a433e83f507a200e4092809701a6016c36d86dd0d0a04c40684097824a208415d83f500b6) (ReplayFast.packedGroup 6 0x20bc03082bd0b561c240b94075858a028c015835f10ae21143a4882d00df0b940308172800f0b5c003406b87ee215c422885310b220b438e80ff0e621cdc0b98253095a230c36c858d109615442658848808b0b0415d886c800f042c0018049000e0114035806d907a22ec4ea886680d7000c034822707ee01ac052810307d613940e780650b1a1b6c36e82d304a61b3c460886d1186225a035c51900d621b442188a3057608640e3406b89e20b045ac8b96808b01140a64069903620ac4ea881e800f042c001804907ee215c422885310b220b440e85a901ee1c6438e87830e6205cc3198253000e230c62a819110961304202816880cb20cc444884913aa2172002c58d0009018e40e884d109613dc0fd4061858a068a021c0431031017e42a82bb104d01361d0804c80b7309410340518006003a024c0030555011e00182a68087201434388028057070c065871880430d8c44e401f8f3e13c4434884507a20b04175836f06f20dfc430885f070e217200ac66901f200aa003c2bf0421000e0058002800b286c021400380060a7c622400380060014003823e800b002c002400780060122002c00306220a745f3400380160014003800313020014003800300a10016001801f005a007c00181710006007c010800b12fa001c2ff801500b6028c0df858300161de43bd80f70806169c43b804b039619e427e82bd0d0e154c2ac846d008e1cc4399871f0c6614dc2de821104d213042548461184e1bb44b9847b0009016e00a801f0552000c010800b12fa160c07b8403000e17fc2d38177057e174409987310aa204c4319825310ee237c10885bd042e0644260805f11ae04940de807900b5017e1ec828f05f611b423d8c2712e5016e07b840301fa034c077825b036a29d200fc01f00060a743558810803f0a740108003002a007c408890311d2246407b82bf0b021cc439986330a6e084447e827d0fc607040f5404b8016255a010c003002a00840b880150016000c010867d015e00b407b88770efa100c2c585a7081e147c003822f12ae0af434380690e621cdc10f863304a608441bb8c55032212a4260843f00ca1c6416681bf0146012c4ba805b0ace1c1c0cb8bd50cc6066c109832100d626a4359405b8262100c2d3840f01ae03941164059871a0742010c29d10221aac2fd829d0806008448a88fd079a035c02f824700831544031403f83ce2192001c00b000630dc001804080470434084879a8007002c00180590045000e001803f00b20674001c00b0212005402d800700b2000c2ff85a907ea21ec2c183d10402211c10286fb0e621ccc39b835f04a61aa42568c5500c213044378547092a11b437987f48007000c01f800300b20672001c00b0b16016c02c8015000e04242d483f5045e1d441008847040a03dc03487310e6e087c098863304a612b41088c4b18aa064425484c1087e019438c82cd037e028c025887100da159c383870d17aa18440cd800300f6033c07e406d881608b419883f080cb04bc04481bc80c32f4c1b9887310e20294025405b80b20aa2010c29d0041016614e800718fe0a7402d810900b1016e00a829d000e007c085829d00b6147c63e83d10b06007c2d483f517a209543ff82bd0d0e1e94398873306be18cc1298c4b18aa154c26080c50e320b5c11585470a8611b4275870109fa1cfc3a0880901ee01a41b980c704be11940f7401f858a007a02dc29d0bf6320c032805b02e615d4031859d012605340eb84910d4e018403689e880b70f1c2fd829d0b520fd402d8bd10b0e1a1c37d873106be094c6258c550aa21304031859d03ae12440a886a7070201844f480d900db27640ad8a0c80cb17ec14e8c77055a01940b980218aea018c2ce8093004101962d483f5078e17ec14e8bd104aa161c03184930df6095c09f8c8080b70af415f8672803f320c051817d003e282406580550256036a00cc2bd057e207200ac019002a08fc0248015800e006400a805b0016260202dc015000e0064028c29d123900b60058966802b006400a800b12ce006400a80070552002c43b818502e200b400585a70146255c0f28975011a03241c4839112ee04ec4b9402d81ee002c3be840312521c7415f87310c66094c108810f18aa06444ba84c1011a0b340dc8718802b005400c829d122d005600a829d0032240a00ac29d0032001c00a85fd12322044290840302e6320c474871d0e621ccc12986a918aa03ac0b5890d126a2f4200ac29d003208bc00a802d190623a2016c811020a1f0407b84030eda169c38e82bf0e6204c4319825304221b6462a81910aa203ac2ce802d01fa01e45e88255092e243409d8913014a0c9403b4015902204143e0876d05ae1c6400a88e9049e2f4404281e5121d00563b687c105ae1c6400a80f708061dac3b4858b0b4e1c7415f8731026218cc12980c704220a5c36c8c551186064c2a5855101d61314016816701fa243404083d70c3a13ec374856705fe0e7410688fc8033014400c800b17cd014600c8049853a0c4201cc00b10f1008e00380388033002c00c8041186e0066011804900a2006414e81091025006614e80190b520fd42c38687057a276c398825302521544084810d10121e541d5805e80a30a740038c7e8093001c024810910f1012601c80490212211a024c5a907ea161c34382bd0212)) (q (ReplayFast.packedGroup 6 0x1c6200ac71905c207143c4875d0eee1dd42728271002900360018009000e0b240a6801100021a7c5998025001a008c014815e804b1fec3fc88d1119e00bc46940238286179a006c007026e307408b8b33001a02245de81bc8023001c00181cf038a00045998167094200443fd87f9119e234c14280148023009c0af40078542004400080068023000c000801100460004164800e8047088402840118006007c000803f0592089c5df8011043200c408288b1004609c415d8b71017a1f2405d81a7004a299a018c7a30fd600be2ae8238804f00a409b40238006089c0d7801080430004028401f8002003a00ac55d0472086c4ad8852802725bc49782bb12c5001e02e88b2800b0714053842902e900060058001033a042400080230006001c164801918de0014000810d0f521e9c0a48798800f00040118005000204340d440058002000c00840018212004c0058007108e005443d83cb10ea0f44001800107ee216c0a4887d080e00843718879000a1b7c354801f02450086009800b000e211c00a887b10b6052443e82190006016c0008873004200e42f581948043004c0058007108e005443d83cb10ea052443e84070b0a000c02d83f706de23cc00fc5510069005608480130002005414a8046802b001c00980010006002c43a83c701ce002c43a81ed108e216c10c815910fa17a41138ada800f004c0058003000d004e000858f021200540018001059200646378227005e007c60480a507ce0fac07c83e100260d7401886cd1841007e0018001059231bc00c8015044e00bc01383f7038a007c01b802100860104022886710d20e144804045802a000c00082c9003231bc1fb80f7008a22dc0a488b8808b0b2400c8c6f008a22f459982710b0a0bc402b88f108da0c62022c07d076e06ea021c85310ae21540bf8844804f000416481cf002a000c00c8c6f044e00bc01b80e905da0e440718027062d00de0e2801500060004164801918de0fdc01b8043116e22e40a488668087000c00082c918de006400a8227005e0fdc0218869070a08a442e4043802a000c00082c9003231bc1fb80430b1a1b6c36f86850d52011445e8271187d011600a82190006000416480190292237c030805e808722140a48886808321844508149113d00de429885710aa21144248c330cb900be1fb817301ce00dc21380dd009a07cc5718aeb15b21c9412e89e308322112010c85f112622541e888f50cb9007e00f83790041007e448836f111500560018001002a163c41e4015800620b40008c6f10820b2400c883f07a21d1c599800907ee20bc0dd8835010a007c0b982f5080a005441b836f08221b6c370816700c21ae43508833103611d417e84b4803f0f440dd88350b0a156c0968044803317c40cc40018002000c00c81090016007a00cc00b000f042441840018212000c003804f038a00bc00082c5014601840158173072a0e4c06e80650dce06c2000c02f0006001c027810b00020fdc0348019118221b442c85a901ee0aec0a482370c9622fc02087fc8033000400c8043108a21ac43483d103b9013e1c680a0808717ec034800107ee013c00c884510d6161c0bd85a70f060d3442f817300ca0e4c24884cb05da072413684ae803301a402784f707ee00642d581650446018c42b87310e6e1e0c12984ad02e610645e985510085013e42689d510c100de1fb8173006e01340ed402f80060fdc421802f00ee20b2022c167106500be001884307ee001c40d882d0002210416087b10e62094c2d38747105e04a42a88801005e20fc3d2860706be05cc0228837014a0164065808300250116421882d0b0e0fdc0bd834d106a010e2658064805f000c42183f7000e206c416800110820b043d8873104a6315426085fb008620dc1c68059130a151c01780730fe5010e421882d0b0e0fdc0bd834d106a027403240078212001c001800b1062007e43f884713aa216a003c109000e007c16280a300560d7c021857700c1010e0b983f10db60a841698042803f000c0228007003e0a8440c401f800601a408583f70816013c052806b0f3e007c2e880f7003216ac39889db00ca1394627835b07c60c7419586170a2a0e74233817300261b341d3406b809e029400180690216001c1fb806b00da21143678737095a1634032838b189e0d6c0b0831b00ae004a035c5f7000601a41fb882d105e08f42c385ab13b6200403284dd07161bf441a814d0fe60de45ae404f800601a400383f700de01ac00f89d5109a013c42a406f8a3201a42fb806f00da0a84400406f89e20fdc430884506de05ec2c38bb310be0d341c8806480db2754150880280d7206c4178837107e013e1b787a4800f0424001804500de001a022c06d10a5001e003800307ee01a402788c110da216442180f7043216a40a480450c96237c11b88bf0aa21a2c3fe84ad0b1a167424b8064809f000c03483f7009e01ac2c389d5008a1b3c43587310b4e094c3c189db021e16ec0b980651432217a035c069108a0064035406980d22072027c00307ee20b440d882f108208f42c384f10d9e07942d589db0e6a200441a80650cb602341c8828d0192013c3f940078212000c003806f858a028c015835f00ea01ec460886d10861d94037407b80060fdc03b89d510d61d2c2d380610f0605ca03bc587058a028c015835f0e8e) (ReplayFast.packedGroup 5 0x240158001001a001c001800500b603ec53a4005800200340038003000a27ac01b40098002034c00440018022003400380030002089c0094001801a002c0038003003e00044ab8011002e001413782950f7d00260038011041e01c41184007800a002c0038029001a170c2e080090022000c00f80010bd217ac016897d0032005c1438015044e08640c68b8f0a522e42003c00b003601e4006800301620094011800f003e0ab400680170bd200f400a801100020354016800701ee182c20084de8037002c006801b186e00b200dc01b0b86009c08c800d0b8a1704008801d021201442f4897d050e09244bc8a17006a003c0088287055a012c10c866d0c150076006801680370034008800b01aa005e00088768027002c000803d005a012c018829a801300bc00480050b821714008837100060072004c02f0066002c0088009000a17040098029048612a4015803900ce005c0018187001a00842f4803d002a00c410c8b71172627f405c8095027a058c0204017805600240148003030e004401c80130486019c25481470caa195c32c8bd51316186430f8613003600ec4e38ae3158a005c05c84cd01022b741978337026a2b7a01dc0110012004c0148243095200ac01c80670006061c01f803b046a13344e28ad502f202e422d8183001610bc473403b816a005c05c8081065e0cdc19c80b7026a2bc200dc011005600e400480130006061c220801b008600fc120823314022e6c0bc80b901e2116c029818300762d1a021c011005600e400d8009002600a412184a900ce000c0c38043016a2e145d480b901020cbc19b8135016d010e0338003030e004411d8b71171a27f422d80b902ae060c09e800b008307044734039807202fa01fc03f048208cc5ba403f959a08d45614039807229b41198a728073090411d8a66806f002c06f816c806b00340584031850209c400ac00112ad002600280090022000c2e385c3002900be00182268023000c0008010801306dc004402b836a0022014c1ab0011009e0de8008804b02240044023811a002200cc00d0309003e0078718802b089c0604005800a011a009c013002a2e4411d8bac802b004c12082331741004e57b8ad7046a2b82002c00500910046005800d1281003e0f0800d800a002602480010006002c33e8c6f001d001e0058974800b000c00080050b1e003a002c2a1000201440028003000e0b2400c822700021e2c4a7896312de267c2af81af02e6018400940058006002400285f103b100160018009000e003416385cf0146069c002802b0bce07c4287805700aa054c0088396801b000c003800d0592049c00080150ee6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18499 : (runProg 6 (evenMask 217) (s18499,get4 s18499 0) p18499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h64 h75 h78 h79 h81 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u75 Z2230 75) 107)
  have u105 := (R u107 (R u75 Z2234 75) 107)
  have u111 := (R u107 (R u75 Z2237 75) 107)
  have u99 := (R u107 (R u75 Z2239 75) 107)
  have u123 := (R u107 (R u75 Z2240 75) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have good : Claims4 f s18499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4953 u22 22) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,Z6837,Z1206,Z1206⟩,(R u45 (R u14 Z2338 14) 45),(R Z3316 u112 112)⟩,⟨⟨(R Z270 u22 22),(R Z5023 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1426,Z7039,Z1426,Z1426⟩,Z2662,Z3582⟩,⟨⟨(R u79 (R u75 Z767 75) 79),(R (R Z5456 u22 22) u93 93),(R u79 (R u75 Z767 75) 79),(R u79 (R u75 Z767 75) 79)⟩,⟨(R u43 Z1802 43),Z7405,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2820,Z3829⟩,⟨⟨Z1014,(R Z5782 u112 112),Z1014,Z1014⟩,⟨Z2067,(R (R Z7648 u88 88) u92 92),Z2067,Z2067⟩,Z2998,(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4969 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1278,(R Z6889 u88 88),Z1278,Z1278⟩,(R u49 Z2505 49),Z3385⟩,⟨⟨Z330,(R Z5040 u76 76),Z330,Z330⟩,⟨(R u94 Z1560 94),(R Z7192 u92 92),(R u94 Z1560 94),(R u94 Z1560 94)⟩,Z2679,Z3632⟩,⟨⟨Z907,(R Z5510 u93 93),Z907,Z907⟩,⟨(R u45 Z1899 45),(R Z7449 u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2841,Z3874⟩,⟨⟨(R (R Z1089 u81 81) u93 93),(R Z5867 u112 112),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z2155,Z7728,Z2155,Z2155⟩,(R (R (R Z3102 u92 92) u108 108) u123 123),(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4989 u76 76),Z141,Z141⟩,⟨Z1323,Z6935,Z1323,Z1323⟩,(R u49 Z2528 49),Z3495⟩,⟨⟨Z392,(R Z5056 u76 76),Z392,Z392⟩,⟨Z1590,Z7225,Z1590,Z1590⟩,Z2734,Z3688⟩,⟨⟨Z941,(R Z5612 u112 112),Z941,Z941⟩,⟨Z1990,(R (R Z7511 u64 64) u88 88),Z1990,Z1990⟩,(R Z2889 u88 88),(R (R Z4063 u22 22) u76 76)⟩,⟨⟨Z1149,Z6750,Z1149,Z1149⟩,(R u43 Z2220 43),(R u94 Z3197 94),(R (R Z4808 u22 22) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),(R (R Z5005 u76 76) u93 93),(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1365,(R Z6978 u88 88),Z1365,Z1365⟩,(R u49 Z2579 49),Z3547⟩,⟨⟨Z505,(R Z5411 u112 112),Z505,Z505⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7253 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2782,Z3761⟩,⟨⟨Z994,(R (R Z5699 u91 91) u112 112),Z994,Z994⟩,⟨Z2050,(R Z7565 u64 64),Z2050,Z2050⟩,Z2963,(R Z4112 u76 76)⟩,⟨⟨Z1174,Z6799,Z1174,Z1174⟩,(R u45 Z2312 45),(R (R Z3260 u111 111) u123 123),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4957 u22 22) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1220,(R Z6844 u92 92),Z1220,Z1220⟩,(R u109 Z2363 109),Z3321⟩,⟨⟨Z285,(R Z5028 u76 76),Z285,Z285⟩,⟨Z1430,(R Z7081 u64 64),Z1430,Z1430⟩,Z2667,Z3593⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z5468 u22 22) u112 112),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1859,(R (R Z7424 u88 88) u92 92),Z1859,Z1859⟩,Z2827,Z3845⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5810 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2079,(R (R Z7686 u64 64) u88 88),Z2079,Z2079⟩,(R u43 Z3019 43),(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4977 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R Z6900 u64 64),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,(R u113 Z2509 113),Z3417⟩,⟨⟨(R u79 Z340 79),(R Z5044 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z7200,(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,(R u49 Z2688 49),Z3641⟩,⟨⟨Z922,(R Z5546 u112 112),Z922,Z922⟩,⟨(R u109 Z1925 109),(R Z7487 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2853,Z3878⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z6121 u88 88),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2178,(R Z7752 u92 92),Z2178,Z2178⟩,(R u45 Z3115 45),(R Z4749 u76 76)⟩⟩,⟨⟨⟨Z155,(R (R Z4993 u76 76) u91 91),Z155,Z155⟩,⟨(R Z1333 u30 30),Z6943,(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u49 Z2532 49),Z3501⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5327,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u79 Z1608 79),(R Z7234 u88 88),(R u79 Z1608 79),(R u79 Z1608 79)⟩,(R Z2756 u22 22),Z3713⟩,⟨⟨Z962,(R Z5638 u112 112),Z962,Z962⟩,⟨Z1994,(R Z7523 u92 92),Z1994,Z1994⟩,Z2893,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z1153,Z6758,Z1153,Z1153⟩,(R u43 Z2244 43),(R u94 Z3203 94),(R Z4821 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5009 u76 76) u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1385 u11 11),Z6988,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u113 Z2605 113),Z3557⟩,⟨⟨(R (R Z509 u73 73) u76 76),(R (R Z5426 u22 22) u112 112),(R (R Z509 u73 73) u76 76),(R (R Z509 u73 73) u76 76)⟩,⟨Z1755,Z7269,Z1755,Z1755⟩,Z2786,Z3769⟩,⟨⟨Z998,(R (R Z5738 u93 93) u112 112),Z998,Z998⟩,⟨Z2054,(R Z7587 u64 64),Z2054,Z2054⟩,Z2975,(R (R Z4349 u22 22) u112 112)⟩,⟨⟨Z1188,(R Z6805 u64 64),Z1188,Z1188⟩,(R u109 Z2325 109),Z3291,(R Z4889 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4961 u22 22) u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1224 u22 22),Z6863,(R Z1224 u22 22),(R Z1224 u22 22)⟩,(R Z2456 u64 64),Z3326⟩,⟨⟨(R Z294 u78 78),(R Z5032 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1434,(R (R Z7117 u64 64) u88 88),Z1434,Z1434⟩,Z2671,Z3610⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5484 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z7431 u88 88),Z1879,Z1879⟩,Z2833,Z3858⟩,⟨⟨Z1042,(R Z5843 u112 112),Z1042,Z1042⟩,⟨Z2088,(R Z7693 u92 92),Z2088,Z2088⟩,(R Z3074 u64 64),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4981 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,Z6906,Z1309,Z1309⟩,(R u113 Z2515 113),Z3436⟩,⟨⟨(R u16 Z355 16),(R (R Z5048 u76 76) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1574,(R Z7205 u92 92),Z1574,Z1574⟩,(R u113 Z2713 113),Z3658⟩,⟨⟨Z927,(R Z5580 u112 112),Z927,Z927⟩,⟨Z1946,(R (R Z7502 u88 88) u92 92),Z1946,Z1946⟩,(R Z2866 u64 64),Z3882⟩,⟨⟨(R u94 Z1130 94),(R (R Z6453 u88 88) u92 92),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R (R Z2204 u105 105) u108 108),(R (R Z7768 u64 64) u92 92),(R (R Z2204 u105 105) u108 108),(R (R Z2204 u105 105) u108 108)⟩,(R u109 Z3139 109),(R Z4794 u112 112)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4997 u76 76) u91 91) u112 112),Z161,Z161⟩,⟨Z1342,Z6951,Z1342,Z1342⟩,(R u113 Z2552 113),Z3517⟩,⟨⟨(R Z429 u11 11),(R (R Z5358 u91 91) u112 112),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1630,(R Z7238 u92 92),Z1630,Z1630⟩,Z2770,Z3733⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z5646 u112 112),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2020,(R Z7527 u92 92),Z2020,Z2020⟩,Z2946,(R Z4084 u76 76)⟩,⟨⟨Z1157,(R Z6781 u88 88),Z1157,Z1157⟩,(R u43 Z2248 43),(R Z3234 u64 64),(R Z4845 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5013 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1417,(R Z6998 u92 92),Z1417,Z1417⟩,Z2637,Z3569⟩,⟨⟨Z579,(R (R Z5432 u22 22) u93 93),Z579,Z579⟩,⟨Z1772,Z7276,Z1772,Z1772⟩,Z2796,Z3793⟩,⟨⟨Z1002,(R (R Z5746 u93 93) u112 112),Z1002,Z1002⟩,⟨Z2059,(R (R Z7633 u88 88) u92 92),Z2059,Z2059⟩,Z2986,(R Z4424 u91 91)⟩,⟨⟨Z1192,(R Z6822 u88 88),Z1192,Z1192⟩,(R u45 Z2330 45),Z3297,(R (R Z4937 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4965 u22 22) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,Z6872,Z1255,Z1255⟩,(R u49 Z2495 49),Z3353⟩,⟨⟨Z300,(R Z5036 u76 76),Z300,Z300⟩,⟨(R Z1490 u30 30),(R Z7171 u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2675,Z3616⟩,⟨⟨Z883,(R (R Z5500 u22 22) u112 112),Z883,Z883⟩,⟨(R (R Z1887 u99 99) u108 108),Z7442,(R (R Z1887 u99 99) u108 108),(R (R Z1887 u99 99) u108 108)⟩,Z2837,Z3863⟩,⟨⟨(R Z1064 u22 22),(R Z5856 u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z2099 u112 112),(R Z7711 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z3089,(R (R Z4739 u76 76) u91 91)⟩⟩,⟨⟨⟨Z87,(R Z4985 u76 76),Z87,Z87⟩,⟨Z1316,Z6914,Z1316,Z1316⟩,Z2522,Z3488⟩,⟨⟨Z365,(R Z5052 u76 76),Z365,Z365⟩,⟨Z1581,Z7212,Z1581,Z1581⟩,(R u113 Z2720 113),Z3680⟩,⟨⟨(R Z932 u81 81),(R (R Z5593 u91 91) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1962,(R Z7507 u88 88),Z1962,Z1962⟩,Z2872,Z3886⟩,⟨⟨Z1140,(R Z6721 u92 92),Z1140,Z1140⟩,(R u43 Z2212 43),(R Z3179 u64 64),(R (R Z4802 u22 22) u93 93)⟩⟩,⟨⟨⟨Z183,(R (R Z5001 u76 76) u91 91),Z183,Z183⟩,⟨(R u94 Z1352 94),(R Z6971 u88 88),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u113 Z2557 113),Z3525⟩,⟨⟨Z475,Z5384,Z475,Z475⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z7246,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,Z2776,Z3756⟩,⟨⟨Z990,(R Z5669 u91 91),Z990,Z990⟩,⟨(R Z2046 u111 111),Z7543,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2957,(R (R Z4101 u76 76) u112 112)⟩,⟨⟨Z1164,(R Z6792 u64 64),Z1164,Z1164⟩,(R u43 Z2252 43),Z3239,Z4868⟩⟩,⟨⟨⟨Z247,(R Z5017 u76 76),Z247,Z247⟩,⟨Z1421,Z7013,Z1421,Z1421⟩,Z2647,Z3575⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z5439 u22 22),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1781,(R Z7291 u64 64),Z1781,Z1781⟩,Z2809,Z3817⟩,⟨⟨Z1006,(R Z5774 u112 112),Z1006,Z1006⟩,⟨Z2063,(R (R Z7644 u88 88) u92 92),Z2063,Z2063⟩,Z2993,(R Z4569 u112 112)⟩,⟨⟨(R Z1196 u88 88),(R Z6827 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2334 45),Z3305,(R (R Z4947 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4954 u22 22) u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1208,(R Z6838 u64 64),Z1208,Z1208⟩,(R u45 (R u14 Z2339 14) 45),Z3318⟩,⟨⟨Z276,(R (R Z5024 u76 76) u112 112),Z276,Z276⟩,⟨Z1427,(R Z7041 u88 88),Z1427,Z1427⟩,Z2663,Z3585⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R Z5459 u22 22) u93 93) u112 112),(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u43 Z1804 43),Z7406,(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2821,Z3830⟩,⟨⟨Z1019,Z5789,Z1019,Z1019⟩,⟨Z2068,(R (R Z7649 u88 88) u92 92),Z2068,Z2068⟩,(R u43 Z3005 43),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4973 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1279,Z6890,Z1279,Z1279⟩,(R u113 Z2506 113),Z3386⟩,⟨⟨(R u79 Z334 79),(R Z5041 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1563 94),Z7194,(R u94 Z1563 94),(R u94 Z1563 94)⟩,Z2680,Z3635⟩,⟨⟨(R Z908 u22 22),(R Z5516 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1913,(R Z7451 u92 92),Z1913,Z1913⟩,Z2843,Z3875⟩,⟨⟨(R (R Z1090 u81 81) u93 93),(R Z5868 u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z2171,(R Z7729 u64 64),Z2171,Z2171⟩,(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R Z4746 u76 76) u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4990 u76 76),Z149,Z149⟩,⟨Z1327,(R Z6936 u92 92),Z1327,Z1327⟩,(R u49 Z2529 49),Z3496⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5313 u22 22),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1593 u15 15),(R Z7227 u88 88),(R Z1593 u15 15),(R Z1593 u15 15)⟩,Z2736,Z3707⟩,⟨⟨Z957,Z5614,Z957,Z957⟩,⟨Z1991,(R Z7512 u92 92),Z1991,Z1991⟩,(R Z2890 u88 88),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨Z1150,(R Z6752 u88 88),Z1150,Z1150⟩,(R u43 Z2222 43),(R u94 Z3199 94),(R Z4809 u22 22)⟩⟩,⟨⟨⟨Z194,(R (R Z5006 u76 76) u93 93),Z194,Z194⟩,⟨Z1371,(R Z6979 u88 88),Z1371,Z1371⟩,(R u49 Z2588 49),Z3548⟩,⟨⟨(R (R (R Z506 u73 73) u76 76) u78 78),(R Z5418 u22 22),(R (R (R Z506 u73 73) u76 76) u78 78),(R (R (R Z506 u73 73) u76 76) u78 78)⟩,⟨Z1731,(R Z7255 u92 92),Z1731,Z1731⟩,Z2783,Z3762⟩,⟨⟨Z995,(R (R Z5700 u91 91) u112 112),Z995,Z995⟩,⟨Z2051,(R Z7578 u92 92),Z2051,Z2051⟩,Z2964,(R Z4116 u76 76)⟩,⟨⟨Z1185,Z6800,Z1185,Z1185⟩,(R u109 Z2315 109),(R Z3261 u111 111),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4958 u22 22) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1221,(R Z6846 u92 92),Z1221,Z1221⟩,(R u45 (R u43 Z2383 43) 45),Z3322⟩,⟨⟨Z286,(R Z5029 u76 76),Z286,Z286⟩,⟨Z1431,(R Z7085 u92 92),Z1431,Z1431⟩,Z2668,Z3595⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z5473 u22 22),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1861,(R Z7428 u88 88),Z1861,Z1861⟩,Z2828,Z3847⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5819,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2082,(R Z7689 u92 92),Z2082,Z2082⟩,Z3052,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4978 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u93 93),Z6902,(R (R (R Z1305 u73 73) u81 81) u93 93),(R (R (R Z1305 u73 73) u81 81) u93 93)⟩,(R u113 Z2511 113),Z3418⟩,⟨⟨(R u79 Z341 79),(R Z5045 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),(R Z7201 u64 64),(R u94 (R (R Z1570 u78 78) u93 93) 94),(R u94 (R (R Z1570 u78 78) u93 93) 94)⟩,(R u49 Z2693 49),Z3653⟩,⟨⟨Z923,(R Z5572 u112 112),Z923,Z923⟩,⟨(R u109 Z1930 109),(R Z7488 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2856,Z3879⟩,⟨⟨(R u94 Z1126 94),Z6173,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2201,(R Z7757 u92 92),Z2201,Z2201⟩,(R u45 Z3121 45),(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4994 u76 76) u91 91),Z158,Z158⟩,⟨(R u94 Z1338 94),(R Z6947 u88 88),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u113 Z2549 113),Z3506⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5330,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u79 Z1618 79),(R Z7235 u88 88),(R u79 Z1618 79),(R u79 Z1618 79)⟩,(R Z2757 u22 22),Z3715⟩,⟨⟨Z969,(R Z5643 u112 112),Z969,Z969⟩,⟨Z1995,(R Z7524 u92 92),Z1995,Z1995⟩,(R u49 Z2902 49),(R (R Z4080 u76 76) u93 93)⟩,⟨⟨Z1154,Z6760,Z1154,Z1154⟩,(R u43 Z2245 43),Z3205,(R Z4833 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5010 u76 76) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1414,Z6989,Z1414,Z1414⟩,(R u113 Z2614 113),Z3563⟩,⟨⟨(R (R Z510 u73 73) u78 78),(R Z5427 u22 22),(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,⟨Z1756,Z7270,Z1756,Z1756⟩,Z2787,Z3773⟩,⟨⟨Z999,(R (R Z5743 u93 93) u112 112),Z999,Z999⟩,⟨Z2055,(R Z7594 u92 92),Z2055,Z2055⟩,Z2976,(R (R Z4351 u22 22) u112 112)⟩,⟨⟨Z1189,Z6812,Z1189,Z1189⟩,(R u109 Z2326 109),Z3292,(R Z4895 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R Z4962 u22 22) u76 76),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z1225 u22 22),Z6869,(R Z1225 u22 22),(R Z1225 u22 22)⟩,(R u49 Z2490 49),Z3328⟩,⟨⟨(R Z297 u78 78),(R Z5033 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1435,Z7125,Z1435,Z1435⟩,Z2672,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5489 u22 22) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,(R Z7432 u88 88),Z1882,Z1882⟩,Z2834,Z3859⟩,⟨⟨Z1056,(R Z5853 u112 112),Z1056,Z1056⟩,⟨Z2091,(R Z7695 u92 92),Z2091,Z2091⟩,(R Z3075 u64 64),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4982 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,(R Z6907 u92 92),Z1310,Z1310⟩,(R u113 Z2516 113),Z3437⟩,⟨⟨Z356,(R (R Z5049 u76 76) u112 112),Z356,Z356⟩,⟨Z1576,Z7207,Z1576,Z1576⟩,(R u113 Z2714 113),Z3668⟩,⟨⟨Z929,(R (R Z5587 u91 91) u93 93),Z929,Z929⟩,⟨Z1953,(R Z7504 u88 88),Z1953,Z1953⟩,Z2868,Z3883⟩,⟨⟨Z1131,(R Z6541 u92 92),Z1131,Z1131⟩,⟨(R (R Z2205 u105 105) u108 108),(R Z7841 u64 64),(R (R Z2205 u105 105) u108 108),(R (R Z2205 u105 105) u108 108)⟩,(R u109 Z3143 109),(R Z4799 u22 22)⟩⟩,⟨⟨⟨Z162,(R (R Z4998 u76 76) u91 91),Z162,Z162⟩,⟨Z1343,Z6955,Z1343,Z1343⟩,(R u113 Z2553 113),Z3519⟩,⟨⟨Z459,(R (R Z5368 u93 93) u112 112),Z459,Z459⟩,⟨(R u16 Z1642 16),Z7240,(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2771,Z3735⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u91 91),(R (R (R Z5658 u91 91) u93 93) u112 112),(R (R (R Z986 u67 67) u81 81) u91 91),(R (R (R Z986 u67 67) u81 81) u91 91)⟩,⟨Z2032,(R Z7528 u92 92),Z2032,Z2032⟩,Z2947,(R Z4092 u76 76)⟩,⟨⟨Z1158,(R Z6783 u92 92),Z1158,Z1158⟩,(R u43 Z2249 43),(R Z3235 u64 64),(R (R Z4854 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5014 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1418,(R Z6999 u92 92),Z1418,Z1418⟩,Z2638,Z3570⟩,⟨⟨(R u16 Z582 16),(R Z5433 u22 22),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1774,Z7281,Z1774,Z1774⟩,Z2797,Z3810⟩,⟨⟨Z1003,(R Z5756 u112 112),Z1003,Z1003⟩,⟨Z2060,(R Z7640 u88 88),Z2060,Z2060⟩,Z2987,(R Z4452 u112 112)⟩,⟨⟨Z1193,(R Z6823 u88 88),Z1193,Z1193⟩,(R u45 Z2331 45),Z3299,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4966 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,(R Z6873 u64 64),Z1260,Z1260⟩,(R u49 Z2496 49),Z3372⟩,⟨⟨Z319,(R (R Z5037 u76 76) u112 112),Z319,Z319⟩,⟨(R Z1491 u30 30),Z7188,(R Z1491 u30 30),(R Z1491 u30 30)⟩,Z2676,Z3617⟩,⟨⟨(R Z904 u22 22),(R (R Z5501 u22 22) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1888 u99 99) u108 108),(R Z7443 u64 64),(R (R Z1888 u99 99) u108 108),(R (R Z1888 u99 99) u108 108)⟩,Z2838,Z3866⟩,⟨⟨(R Z1065 u22 22),Z5862,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2100 u112 112),Z7716,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4740 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4986 u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,Z6915,Z1317,Z1317⟩,(R u49 Z2523 49),Z3489⟩,⟨⟨(R u16 Z367 16),(R Z5053 u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1583,(R Z7214 u64 64),Z1583,Z1583⟩,(R u113 Z2725 113),Z3682⟩,⟨⟨(R Z933 u81 81),(R Z5595 u91 91),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1965,(R Z7508 u88 88),Z1965,Z1965⟩,Z2877,(R Z3976 u76 76)⟩,⟨⟨(R u94 Z1141 94),Z6725,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u43 Z2213 43),(R (R Z3181 u30 30) u64 64),(R Z4803 u22 22)⟩⟩,⟨⟨⟨Z186,(R (R Z5002 u76 76) u93 93),Z186,Z186⟩,⟨(R Z1357 u92 92),(R (R Z6972 u88 88) u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2558 113),Z3540⟩,⟨⟨(R u14 Z477 14),(R Z5403 u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7247 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2779,Z3758⟩,⟨⟨Z991,(R (R Z5675 u91 91) u112 112),Z991,Z991⟩,⟨(R (R Z2047 u99 99) u111 111),(R Z7545 u64 64),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z2958,(R (R Z4103 u76 76) u112 112)⟩,⟨⟨Z1166,(R Z6794 u88 88),Z1166,Z1166⟩,(R u45 Z2301 45),Z3246,Z4869⟩⟩,⟨⟨⟨(R u14 Z256 14),(R Z5018 u76 76),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1422,Z7023,Z1422,Z1422⟩,Z2648,Z3578⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5440 u22 22),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1782,(R Z7292 u64 64),Z1782,Z1782⟩,Z2815,Z3818⟩,⟨⟨Z1007,(R Z5779 u112 112),Z1007,Z1007⟩,⟨Z2064,(R (R Z7645 u88 88) u92 92),Z2064,Z2064⟩,Z2994,(R Z4571 u112 112)⟩,⟨⟨(R Z1197 u88 88),(R (R Z6828 u64 64) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2335 45),Z3308,(R Z4949 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4955 u22 22) u76 76) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1210,(R Z6842 u92 92),Z1210,Z1210⟩,(R u109 Z2360 109),Z3319⟩,⟨⟨Z277,(R Z5026 u76 76),Z277,Z277⟩,⟨Z1428,(R Z7052 u64 64),Z1428,Z1428⟩,Z2664,Z3589⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z5460 u22 22) u93 93),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1837,(R Z7410 u64 64),Z1837,Z1837⟩,Z2822,Z3831⟩,⟨⟨Z1025,Z5792,Z1025,Z1025⟩,⟨Z2069,(R (R Z7650 u88 88) u92 92),Z2069,Z2069⟩,(R u43 Z3009 43),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4974 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1280,(R Z6891 u92 92),Z1280,Z1280⟩,(R u113 Z2507 113),Z3405⟩,⟨⟨(R u79 Z335 79),(R (R Z5042 u76 76) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z7198,(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,Z2681,Z3637⟩,⟨⟨Z920,(R (R Z5527 u91 91) u112 112),Z920,Z920⟩,⟨(R u109 Z1918 109),(R (R Z7452 u64 64) u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2844,Z3876⟩,⟨⟨(R Z1091 u81 81),Z5969,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2175,(R Z7732 u64 64),Z2175,Z2175⟩,Z3105,(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z150,(R (R (R Z4991 u76 76) u91 91) u93 93),Z150,Z150⟩,⟨(R Z1328 u30 30),Z6938,(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u49 Z2530 49),Z3498⟩,⟨⟨(R Z401 u80 80),(R Z5321 u22 22),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u79 Z1606 79),(R (R Z7228 u88 88) u92 92),(R u79 Z1606 79),(R u79 Z1606 79)⟩,Z2745,Z3708⟩,⟨⟨Z958,Z5626,Z958,Z958⟩,⟨Z1992,Z7519,Z1992,Z1992⟩,(R Z2891 u88 88),(R Z4068 u76 76)⟩,⟨⟨Z1151,Z6753,Z1151,Z1151⟩,(R u43 (R Z2225 u11 11) 43),(R u94 Z3200 94),(R Z4812 u22 22)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5007 u76 76) u93 93) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1381 u11 11),(R (R Z6981 u64 64) u88 88),(R Z1381 u11 11),(R Z1381 u11 11)⟩,Z2600,Z3553⟩,⟨⟨(R (R (R Z507 u73 73) u76 76) u78 78),(R (R Z5420 u22 22) u93 93),(R (R (R Z507 u73 73) u76 76) u78 78),(R (R (R Z507 u73 73) u76 76) u78 78)⟩,⟨Z1742,(R (R Z7256 u64 64) u92 92),Z1742,Z1742⟩,Z2784,Z3763⟩,⟨⟨Z996,(R (R Z5701 u91 91) u112 112),Z996,Z996⟩,⟨Z2052,Z7585,Z2052,Z2052⟩,Z2965,(R Z4120 u76 76)⟩,⟨⟨Z1186,Z6801,Z1186,Z1186⟩,(R u109 Z2316 109),(R (R Z3262 u111 111) u123 123),(R Z4884 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4959 u22 22) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1222 u22 22),(R (R Z6847 u64 64) u92 92),(R Z1222 u22 22),(R Z1222 u22 22)⟩,(R u45 (R u43 Z2393 43) 45),Z3324⟩,⟨⟨Z289,(R Z5030 u76 76),Z289,Z289⟩,⟨Z1432,Z7092,Z1432,Z1432⟩,Z2669,Z3596⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z5476 u22 22) u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1862,(R Z7429 u88 88),Z1862,Z1862⟩,Z2830,Z3848⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5823 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2085,(R Z7690 u92 92),Z2085,Z2085⟩,Z3067,(R Z4705 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4979 u76 76) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93),Z6903,(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93),(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93)⟩,(R u113 Z2512 113),Z3433⟩,⟨⟨(R u79 Z346 79),(R Z5046 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1572,(R Z7203 u88 88),Z1572,Z1572⟩,(R u49 Z2694 49),Z3654⟩,⟨⟨Z924,(R Z5577 u112 112),Z924,Z924⟩,⟨(R u109 Z1931 109),Z7498,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2861 u64 64),Z3880⟩,⟨⟨Z1127,(R Z6185 u88 88),Z1127,Z1127⟩,⟨(R (R Z2202 u105 105) u108 108),(R Z7764 u92 92),(R (R Z2202 u105 105) u108 108),(R (R Z2202 u105 105) u108 108)⟩,(R u45 Z3125 45),Z4789⟩⟩,⟨⟨⟨Z159,(R (R Z4995 u76 76) u91 91),Z159,Z159⟩,⟨(R u94 Z1339 94),Z6948,(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u113 Z2550 113),Z3508⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5335 u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1620 u91 91) u93 93),(R Z7236 u88 88),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,(R Z2759 u22 22),Z3719⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u91 91),(R Z5644 u112 112),(R (R (R Z983 u67 67) u81 81) u91 91),(R (R (R Z983 u67 67) u81 81) u91 91)⟩,⟨Z2017,(R Z7525 u92 92),Z2017,Z2017⟩,(R u113 Z2928 113),(R Z4081 u76 76)⟩,⟨⟨Z1155,Z6762,Z1155,Z1155⟩,(R u43 Z2246 43),Z3211,Z4834⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5011 u76 76) u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1415,Z6990,Z1415,Z1415⟩,Z2628,Z3564⟩,⟨⟨(R u16 Z576 16),(R Z5428 u22 22),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1768,(R Z7271 u64 64),Z1768,Z1768⟩,Z2794,Z3774⟩,⟨⟨Z1000,(R (R Z5744 u93 93) u112 112),Z1000,Z1000⟩,⟨Z2056,(R Z7595 u92 92),Z2056,Z2056⟩,Z2984,(R (R Z4352 u22 22) u112 112)⟩,⟨⟨Z1190,(R Z6818 u88 88),Z1190,Z1190⟩,(R u109 Z2327 109),Z3294,(R Z4896 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4963 u22 22) u76 76),Z35,Z35⟩,⟨(R Z1227 u22 22),Z6870,(R Z1227 u22 22),(R Z1227 u22 22)⟩,(R u49 Z2491 49),Z3337⟩,⟨⟨(R Z298 u78 78),(R Z5034 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1477,(R Z7134 u92 92),Z1477,Z1477⟩,Z2673,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5494 u22 22) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1884 u99 99) u108 108),(R (R Z7433 u64 64) u88 88),(R (R Z1884 u99 99) u108 108),(R (R Z1884 u99 99) u108 108)⟩,Z2835,Z3860⟩,⟨⟨Z1057,(R Z5854 u112 112),Z1057,Z1057⟩,⟨Z2094,(R (R Z7696 u64 64) u92 92),Z2094,Z2094⟩,(R Z3077 u64 64),(R (R Z4736 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4983 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,Z6909,Z1311,Z1311⟩,(R u113 Z2518 113),Z3452⟩,⟨⟨(R u16 Z361 16),(R (R Z5050 u76 76) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1577,Z7210,Z1577,Z1577⟩,(R u113 Z2718 113),Z3672⟩,⟨⟨(R Z930 u81 81),(R Z5588 u91 91),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1956,(R Z7505 u88 88),Z1956,Z1956⟩,Z2869,Z3884⟩,⟨⟨(R u94 Z1138 94),(R (R Z6565 u64 64) u92 92),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z2206 u105 105),(R u109 Z3145 109),(R Z4800 u22 22)⟩⟩,⟨⟨⟨Z179,(R (R Z4999 u76 76) u91 91),Z179,Z179⟩,⟨(R u94 Z1350 94),Z6956,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u113 Z2555 113),Z3521⟩,⟨⟨(R u14 Z471 14),Z5373,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7241,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2774,Z3737⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R (R Z5661 u91 91) u93 93),(R (R (R Z988 u67 67) u81 81) u91 91),(R (R (R Z988 u67 67) u81 81) u91 91)⟩,⟨(R (R Z2043 u99 99) u111 111),(R Z7529 u92 92),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z2952,(R Z4096 u76 76)⟩,⟨⟨Z1160,Z6787,Z1160,Z1160⟩,(R u43 Z2250 43),(R Z3236 u64 64),Z4859⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5015 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1419,(R (R Z7000 u64 64) u92 92),Z1419,Z1419⟩,Z2645,Z3572⟩,⟨⟨(R Z589 u11 11),(R Z5435 u22 22),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨Z1775,Z7287,Z1775,Z1775⟩,Z2804,Z3811⟩,⟨⟨Z1004,(R Z5763 u112 112),Z1004,Z1004⟩,⟨Z2061,(R Z7641 u88 88),Z2061,Z2061⟩,Z2988,(R (R Z4496 u91 91) u112 112)⟩,⟨⟨Z1194,(R Z6824 u88 88),Z1194,Z1194⟩,(R u45 Z2332 45),Z3301,(R Z4942 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4967 u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1266,Z6884,Z1266,Z1266⟩,(R u49 Z2497 49),Z3375⟩,⟨⟨(R Z321 u15 15),(R Z5038 u76 76),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u94 Z1556 94),(R Z7190 u88 88),(R u94 Z1556 94),(R u94 Z1556 94)⟩,Z2677,Z3619⟩,⟨⟨(R Z905 u22 22),(R (R Z5502 u22 22) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1890,(R Z7447 u92 92),Z1890,Z1890⟩,Z2839,Z3868⟩,⟨⟨(R Z1067 u22 22),(R Z5865 u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7717 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3100 u92 92) u123 123),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4987 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,Z6932,Z1321,Z1321⟩,(R u49 Z2524 49),Z3491⟩,⟨⟨(R u16 Z370 16),(R Z5054 u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1585,Z7216,Z1585,Z1585⟩,(R u113 Z2726 113),Z3684⟩,⟨⟨(R Z934 u81 81),(R (R Z5603 u93 93) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1969,(R Z7509 u88 88),Z1969,Z1969⟩,Z2883,(R Z4032 u112 112)⟩,⟨⟨(R Z1144 u88 88),Z6742,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2216 43),(R (R Z3182 u30 30) u64 64),(R Z4804 u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z5003 u76 76) u93 93),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z1361,(R Z6974 u88 88),Z1361,Z1361⟩,Z2575,Z3545⟩,⟨⟨(R u14 Z478 14),(R Z5408 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7250 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2780,Z3759⟩,⟨⟨Z992,(R (R Z5693 u91 91) u112 112),Z992,Z992⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7556 u64 64),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,Z2959,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1167,Z6795,Z1167,Z1167⟩,(R u45 Z2306 45),Z3252,Z4870⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z5019 u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1423,Z7031,Z1423,Z1423⟩,Z2652,Z3579⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R (R Z5449 u22 22) u91 91) u112 112),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u43 Z1789 43),(R Z7399 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2817,Z3823⟩,⟨⟨Z1008,(R Z5780 u112 112),Z1008,Z1008⟩,⟨Z2065,(R (R Z7646 u88 88) u92 92),Z2065,Z2065⟩,Z2995,(R Z4572 u112 112)⟩,⟨⟨(R Z1198 u88 88),(R Z6829 u92 92),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 (R u14 Z2336 14) 45),(R Z3311 u112 112),(R Z4951 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4956 u22 22) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1219,(R Z6843 u92 92),Z1219,Z1219⟩,(R u109 Z2361 109),Z3320⟩,⟨⟨Z283,(R Z5027 u76 76),Z283,Z283⟩,⟨Z1429,(R Z7070 u88 88),Z1429,Z1429⟩,Z2665,Z3591⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z5463 u22 22) u93 93),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1858,(R Z7423 u88 88),Z1858,Z1858⟩,Z2823,Z3842⟩,⟨⟨Z1031,Z5798,Z1031,Z1031⟩,⟨Z2076,(R (R (R Z7651 u64 64) u88 88) u92 92),Z2076,Z2076⟩,(R u43 Z3018 43),(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4976 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93),Z6893,(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93),(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93)⟩,(R u113 Z2508 113),Z3412⟩,⟨⟨Z336,(R Z5043 u76 76),Z336,Z336⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),Z7199,(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,(R u49 Z2682 49),Z3639⟩,⟨⟨Z921,(R (R Z5537 u93 93) u112 112),Z921,Z921⟩,⟨(R u109 Z1924 109),Z7465,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2847,Z3877⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R Z5981 u88 88),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2177,(R Z7745 u92 92),Z2177,Z2177⟩,(R u45 Z3108 45),(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z151,(R (R Z4992 u76 76) u91 91),Z151,Z151⟩,⟨(R Z1330 u30 30),Z6942,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2531 49),Z3500⟩,⟨⟨(R Z402 u88 88),(R (R Z5322 u22 22) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1607,(R Z7230 u88 88),Z1607,Z1607⟩,Z2748,Z3710⟩,⟨⟨Z959,(R Z5627 u112 112),Z959,Z959⟩,⟨Z1993,Z7520,Z1993,Z1993⟩,(R Z2892 u88 88),(R Z4072 u76 76)⟩,⟨⟨Z1152,(R Z6754 u92 92),Z1152,Z1152⟩,(R u43 Z2243 43),(R u94 Z3202 94),(R Z4814 u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5008 u76 76) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1383 u11 11),(R Z6982 u92 92),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u113 Z2602 113),Z3555⟩,⟨⟨(R (R (R Z508 u73 73) u76 76) u78 78),(R Z5421 u22 22),(R (R (R Z508 u73 73) u76 76) u78 78),(R (R (R Z508 u73 73) u76 76) u78 78)⟩,⟨Z1754,Z7268,Z1754,Z1754⟩,Z2785,Z3765⟩,⟨⟨Z997,(R (R Z5712 u93 93) u112 112),Z997,Z997⟩,⟨Z2053,Z7586,Z2053,Z2053⟩,Z2970,(R Z4296 u112 112)⟩,⟨⟨Z1187,Z6804,Z1187,Z1187⟩,(R u109 Z2317 109),(R (R Z3263 u111 111) u123 123),Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4960 u22 22) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1223 u22 22),Z6857,(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u45 (R u43 Z2394 43) 45),Z3325⟩,⟨⟨Z292,(R (R Z5031 u76 76) u112 112),Z292,Z292⟩,⟨Z1433,(R Z7094 u64 64),Z1433,Z1433⟩,Z2670,Z3606⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z5483 u22 22) u112 112),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1875,(R Z7430 u88 88),Z1875,Z1875⟩,Z2831,Z3854⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5834,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2087,(R Z7692 u92 92),Z2087,Z2087⟩,(R Z3073 u64 64),(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4980 u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R Z6905 u88 88),Z1307,Z1307⟩,(R u113 Z2513 113),Z3434⟩,⟨⟨Z353,(R (R Z5047 u76 76) u112 112),Z353,Z353⟩,⟨Z1573,Z7204,Z1573,Z1573⟩,(R u113 Z2708 113),Z3656⟩,⟨⟨Z926,(R Z5579 u112 112),Z926,Z926⟩,⟨Z1943,(R Z7501 u88 88),Z1943,Z1943⟩,(R Z2865 u64 64),Z3881⟩,⟨⟨(R u94 Z1129 94),(R Z6309 u92 92),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R (R Z2203 u105 105) u108 108),(R (R Z7767 u64 64) u92 92),(R (R Z2203 u105 105) u108 108),(R (R Z2203 u105 105) u108 108)⟩,(R u109 Z3134 109),Z4793⟩⟩,⟨⟨⟨Z160,(R (R Z4996 u76 76) u91 91),Z160,Z160⟩,⟨(R u94 Z1340 94),(R Z6949 u92 92),(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u113 Z2551 113),Z3514⟩,⟨⟨(R u1 Z414 1),(R Z5347 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,(R (R Z7237 u64 64) u88 88),Z1625,Z1625⟩,Z2762,Z3722⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R Z5645 u112 112),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z2018,(R Z7526 u92 92),Z2018,Z2018⟩,(R (R Z2942 u105 105) u123 123),(R Z4083 u76 76)⟩,⟨⟨Z1156,Z6779,Z1156,Z1156⟩,(R u43 Z2247 43),(R Z3232 u64 64),(R (R Z4844 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5012 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1416,(R Z6997 u92 92),Z1416,Z1416⟩,Z2636,Z3566⟩,⟨⟨(R u16 Z577 16),(R (R Z5431 u22 22) u91 91),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1770,Z7272,Z1770,Z1770⟩,Z2795,Z3787⟩,⟨⟨Z1001,(R (R Z5745 u93 93) u112 112),Z1001,Z1001⟩,⟨Z2057,(R (R Z7596 u64 64) u92 92),Z2057,Z2057⟩,Z2985,(R Z4404 u112 112)⟩,⟨⟨Z1191,(R (R Z6819 u88 88) u92 92),Z1191,Z1191⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3295,(R Z4897 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4964 u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z6871,Z1254,Z1254⟩,(R u49 Z2493 49),Z3340⟩,⟨⟨(R Z299 u78 78),(R Z5035 u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z7136 u64 64) u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,Z2674,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5499 u22 22) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1885 u99 99) u108 108),(R Z7434 u92 92),(R (R Z1885 u99 99) u108 108),(R (R Z1885 u99 99) u108 108)⟩,Z2836,Z3861⟩,⟨⟨(R Z1063 u22 22),(R Z5855 u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2096 u112 112),Z7709,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R Z3078 u64 64),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4984 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,Z6913,Z1315,Z1315⟩,(R u113 (R Z2521 u81 81) 113),Z3456⟩,⟨⟨(R u16 Z364 16),(R Z5051 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1579,Z7211,Z1579,Z1579⟩,(R u113 Z2719 113),Z3677⟩,⟨⟨(R Z931 u81 81),(R Z5592 u91 91),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1959,(R Z7506 u88 88),Z1959,Z1959⟩,Z2871,Z3885⟩,⟨⟨(R u94 Z1139 94),(R Z6719 u88 88),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u43 Z2210 43),Z3158,(R (R Z4801 u22 22) u91 91)⟩⟩,⟨⟨⟨Z180,(R (R Z5000 u76 76) u91 91),Z180,Z180⟩,⟨(R u94 Z1351 94),(R Z6958 u64 64),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u113 Z2556 113),Z3524⟩,⟨⟨(R u14 Z472 14),(R Z5377 u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u94 Z1655 94),Z7244,(R u94 Z1655 94),(R u94 Z1655 94)⟩,Z2775,Z3739⟩,⟨⟨Z989,(R (R Z5667 u91 91) u112 112),Z989,Z989⟩,⟨(R (R Z2044 u99 99) u111 111),(R (R Z7530 u64 64) u92 92),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z2953,(R Z4100 u76 76)⟩,⟨⟨Z1161,Z6788,Z1161,Z1161⟩,(R u43 Z2251 43),Z3237,(R Z4863 u112 112)⟩⟩,⟨⟨⟨Z244,(R (R Z5016 u76 76) u112 112),Z244,Z244⟩,⟨Z1420,Z7012,Z1420,Z1420⟩,Z2646,Z3574⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5438 u22 22) u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1780,Z7288,Z1780,Z1780⟩,Z2807,Z3813⟩,⟨⟨Z1005,(R Z5769 u112 112),Z1005,Z1005⟩,⟨Z2062,(R (R Z7642 u64 64) u88 88),Z2062,Z2062⟩,Z2991,(R (R Z4536 u93 93) u112 112)⟩,⟨⟨(R Z1195 u88 88),(R Z6825 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 (R u14 Z2333 14) 45),Z3303,(R Z4946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4968 u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1267,Z6886,Z1267,Z1267⟩,(R u49 Z2499 49),Z3378⟩,⟨⟨(R u79 Z328 79),(R Z5039 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1558 94),Z7191,(R u94 Z1558 94),(R u94 Z1558 94)⟩,Z2678,Z3620⟩,⟨⟨(R Z906 u22 22),(R Z5509 u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1892 45),(R Z7448 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2840,Z3873⟩,⟨⟨Z1078,(R Z5866 u112 112),Z1078,Z1078⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7721,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z4988 u76 76),(R Z113 u11 11),(R Z113 u11 11)⟩,⟨Z1322,(R Z6934 u88 88),Z1322,Z1322⟩,(R u49 Z2527 49),Z3493⟩,⟨⟨(R u16 Z373 16),(R Z5055 u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1587,(R Z7217 u92 92),Z1587,Z1587⟩,Z2731,Z3686⟩,⟨⟨Z936,Z5611,Z936,Z936⟩,⟨Z1988,(R Z7510 u88 88),Z1988,Z1988⟩,(R Z2888 u88 88),(R (R Z4061 u22 22) u76 76)⟩,⟨⟨Z1148,(R Z6747 u64 64),Z1148,Z1148⟩,(R u43 Z2217 43),(R (R Z3184 u30 30) u64 64),(R Z4805 u22 22)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R (R Z5004 u76 76) u93 93),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨Z1362,(R Z6976 u88 88),Z1362,Z1362⟩,(R u49 Z2576 49),Z3546⟩,⟨⟨Z483,(R Z5409 u112 112),Z483,Z483⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7251 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2781,Z3760⟩,⟨⟨Z993,(R (R Z5698 u91 91) u112 112),Z993,Z993⟩,⟨Z2049,(R Z7560 u64 64),Z2049,Z2049⟩,Z2962,(R Z4108 u76 76)⟩,⟨⟨Z1173,(R Z6796 u92 92),Z1173,Z1173⟩,(R u45 Z2309 45),(R (R Z3258 u111 111) u123 123),Z4872⟩⟩,⟨⟨⟨(R u14 Z265 14),(R Z5020 u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1425,Z7038,Z1425,Z1425⟩,Z2659,Z3581⟩,⟨⟨(R u79 (R u75 Z761 75) 79),(R (R Z5450 u22 22) u91 91),(R u79 (R u75 Z761 75) 79),(R u79 (R u75 Z761 75) 79)⟩,⟨(R u43 Z1792 43),(R Z7401 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2818,Z3827⟩,⟨⟨Z1009,(R Z5781 u112 112),Z1009,Z1009⟩,⟨Z2066,(R (R Z7647 u88 88) u92 92),Z2066,Z2066⟩,Z2996,(R Z4604 u112 112)⟩,⟨⟨(R Z1199 u88 88),Z6833,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2337 45),(R Z3313 u112 112),(R (R Z4952 u22 22) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18499 ok18499)
