import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 127557308317776) (lf 57349)) (node (lf 125906229502117) (lf 6715326490739862650896) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 918821190502776862) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638249700) (lf 8265060179407863906358) (lf 15638249700) (lf 15638249700))) (node (node (lf 684626317392527492) (lf 107212584484888) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 83565568294936) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 11543085096) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 114358336749576) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 138549404860456) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 9371756720948718764056) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 105564659515436) (lf 974871) (lf 974871)) (node (lf 16980599021) (lf 134149948997646) (lf 16980599021) (lf 16980599021))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405471) (lf 837764092583575580) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556769360) (lf 139651667968076) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490079) (lf 130854635290686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1134986279256391696) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 123155906297886) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 9371846811632964010042) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 6715326495137909162008) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 927840484519739432) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 8560145008904202862600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114910844559503) (lf 12482723875) (lf 114910844559503) (lf 114910844559503)) (node (lf 3691421737) (lf 9297996766251510611992) (lf 3691421737) (lf 3691421737)) (node (lf 6510288921) (lf 7822239236948668891180) (lf 6510288921) (lf 6510288921)) (node (lf 17114718399) (lf 97866467393556) (lf 17114718399) (lf 17114718399))) (node (node (lf 118757524684948) (lf 927851487487967304) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953575601) (lf 17046683676) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 7822239241346715402292) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 8560036937906308562980) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 3288670217) (lf 7600869285471334072336) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 7527091324072197799966) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 7822347334334842257472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95117487743109) (lf 109964249595932) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 954846689523728408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573325) (lf 1008908577555300392) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 134149814779916) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 9298086838244058185752) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 109963377180726) (lf 1007643) (lf 1007643)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 1144030864524427348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1008906378532012060) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9371810779537410097204) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 96768163708966) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 810737552788455440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9371810767442782191646) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 9298086866831360507980) (lf 7449976937) (lf 7449976937))) (node (node (lf 9961593089371192508422) (lf 1597480) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852171315) (lf 109961363914776) (lf 7852171315) (lf 7852171315)) (node (lf 12544308438262711230532) (lf 954875276826345512) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16980599027) (lf 130851279847436) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108257235077) (lf 1008913530995081268) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126002723126591642) (lf 1134993975837704220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 112163071557696) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 129754184122416) (lf 3178773) (lf 3178773))) (node (node (lf 104464276177038) (lf 7822104113566684741648) (lf 104464276177038) (lf 104464276177038)) (node (lf 15503843527) (lf 1135017065582231580) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 7379535399074901999670) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 107763951239216) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 130857453863016) (lf 1106053)) (node (lf 1026915284114751620) (lf 9297870661063897497616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 1144001175226744862) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 9298086854736732602422) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803498022609030) (lf 878296495538143256) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577765) (lf 819738698689249304) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532684431) (lf 12885426216) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126035163149394098) (lf 6493992579054663139336) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 44533509398543) (lf 878301994438541356) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638307680295) (lf 7527091320773662916632) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 116559775957036) (lf 1777815) (lf 1777815)) (node (lf 16980484317) (lf 134149948997646) (lf 16980484317) (lf 16980484317))) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 1008900880973791260) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 139651802185806) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 127557308317776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 3288670247) (lf 100065222246416) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 6862999530218191224862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501029) (lf 9298086856935755857978) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 10939072540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670225) (lf 7526983234382605828120) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1144013269854748712) (lf 5436465169) (lf 5436465169)) (node (lf 134705544077493) (lf 81373255860236) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114910844559497) (lf 12886237248) (lf 114910844559497) (lf 114910844559497)) (node (lf 532535) (lf 7600923333064909127704) (lf 532535) (lf 532535)) (node (lf 15101272277) (lf 100067638165556) (lf 15101272277) (lf 15101272277)) (node (lf 17114603713) (lf 134150351650836) (lf 17114603713) (lf 17114603713))) (node (node (lf 1269787) (lf 1144024267454660680) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 900818886352863260) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 7084387492795500675124) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 96768029491236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9297978755151535980574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 9371900858127027437632) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 774698310208405636) (lf 123158389325852) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816485367955) (lf 94568200896536) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573265) (lf 918839882200645672) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783927) (lf 8707601870102859120652) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509587) (lf 17046683683) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 9371900836136794882072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810587) (lf 123157516910646) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 10478164980977407000588) (lf 1144052856904466556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 918836583665713180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 9371846808334429126708) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 96768432144426) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 819734301515366416) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 7822320286348798918672) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9298059819944828796958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944113) (lf 9371900865823608832078) (lf 7449944113) (lf 7449944113))) (node (node (lf 113809185431687) (lf 107214866432040) (lf 113809185431687) (lf 113809185431687)) (node (lf 3557072917) (lf 123155503644696) (lf 3557072917) (lf 3557072917)) (node (lf 134704738771093) (lf 1008919572671741992) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816747) (lf 8707908114877520871436) (lf 17114816747) (lf 17114816747))) (node (node (lf 954846693886673028) (lf 837769597188259894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 100059182333980) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 138551351017536) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 114361155321906) (lf 3408153) (lf 3408153))) (node (node (lf 352291) (lf 711647907975233552) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 1144026463994478620) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8264979114614571089974) (lf 16040911015) (lf 16040911015)) (node (lf 3440975) (lf 130853695766576) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 8560226106682844512324) (lf 1597573)) (node (lf 10847144912192706764834) (lf 819734300642836496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107668906121) (lf 98966650126366) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 9298167919530025418806) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 819738698689306648) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907620) (lf 927825091356753944) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074416623758) (lf 14227767336) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 6494001586253917896712) (lf 8389566565) (lf 8389566565))) (node (node (lf 10035389090457605750796) (lf 12080021539) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802505322663) (lf 9297978751853001097240) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254427353238) (lf 6862999537914772619308) (lf 135254427353238) (lf 135254427353238)) (node (lf 1720444884832141374) (lf 1212436) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 12482723868) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 138553498501216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 129757942218856) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 116557896908816) (lf 7046766631) (lf 7046766631)) (node (lf 15772278987) (lf 7600869293167915466782) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 9298167921729048674362) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 1597468) (lf 24740957921293) (lf 24740957921293)) (node (lf 12886352044) (lf 9371657641756916432920) (lf 12886352044) (lf 12886352044)) (node (lf 6510223437) (lf 918834384642424872) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 93467883945996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936845489248256140) (lf 13423370312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 532533) (lf 7600959361861928157208) (lf 532533) (lf 532533)) (node (lf 15101272217) (lf 112162266251316) (lf 15101272217) (lf 15101272217)) (node (lf 139654889996480) (lf 91270471270436) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 3959660571) (lf 1008918479804039244) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 1008905279020367900) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8264979113515059462196) (lf 7315726437) (lf 7315726437)) (node (lf 3244351) (lf 104464611000356) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 7822239221555506102288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 8264979101420431556638) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735119) (lf 9371864833728054919240) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 810737553727979550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 7379472332187444281368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085524113) (lf 1144019866924613672) (lf 123709085524113) (lf 123709085524113)) (node (lf 958569) (lf 96766418878476) (lf 958569) (lf 958569))) (node (node (lf 46732801155093) (lf 837768497676632116) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 10603446300) (lf 105015911211163) (lf 105015911211163)) (node (lf 137453719077018) (lf 109963645616186) (lf 137453719077018) (lf 137453719077018)) (node (lf 3293453) (lf 1392682) (lf 3293453) (lf 3293453))) (node (node (lf 1288063580369010710) (lf 83572547584016) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1630279) (lf 1144016568389681180) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9298086853637220974644) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 104465013653546) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605869319544422404) (lf 864780748316999696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 9298077826646756917264) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 7822347315643144585246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315529777) (lf 9372081013107238862932) (lf 7315529777) (lf 7315529777))) (node (node (lf 711647915559436422) (lf 109964249595944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99517816152213) (lf 6862999526919656341528) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854716052) (lf 1135023662652096552) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9372081034555501134010) (lf 91268994875406) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 112155286634524) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 116561655005256) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 1704016) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 819734300642738192) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 1135030259721961500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 7600923349557583544374) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 9003056039848619868208) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 9003074071839315427408) (lf 1597575)) (node (lf 100066766635142) (lf 918813493921382416) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262138234951729288) (lf 109961766567966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 7527136375461634375738) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 711652306692849688) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412365) (lf 819754091852234792) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 8560081958509419560968) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316511015053) (lf 12214255651) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107986125593821334) (lf 7527109335172172431384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729173) (lf 8264952087519248678956) (lf 729173) (lf 729173)) (node (lf 17114816759) (lf 134150351650836) (lf 17114816759) (lf 17114816759))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019321196298398) (lf 13825064988) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876163) (lf 7084369478396991160372) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 134156257230956) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 6715425569931664982032) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 9371756724247253647390) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 7822338327135587500096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 107214597963804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 837753097467265048) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 1144014369366392872) (lf 53331750363153) (lf 53331750363153)) (node (lf 974963) (lf 114358605185036) (lf 974963) (lf 974963))) (node (node (lf 10109040946669330530323) (lf 14227767363) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 532505) (lf 7600977376260437671960) (lf 532505) (lf 532505)) (node (lf 1007709) (lf 138550545711156) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 12550660251) (lf 1008922875703066708) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 864791188308672540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 7600923348458071916596) (lf 7852630117) (lf 7852630117)) (node (lf 3408193) (lf 130852890460196) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204834) (lf 7379535378184181071888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323589) (lf 7527136360068471586846) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 9298113886230101524552) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 17043571204103) (lf 837759151492251678) (lf 17043571204103) (lf 17043571204103)) (node (lf 8929061901273685835922) (lf 98966247473176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322158224) (lf 1008916274136809512) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523849851) (lf 107761535320076) (lf 8523849851) (lf 8523849851))) (node (node (lf 99516071190675) (lf 918841538447507508) (lf 99516071190675) (lf 99516071190675)) (node (lf 855786745484361882) (lf 900806791724777500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 123157785346106) (lf 8389402717) (lf 8389402717)) (node (lf 3440913) (lf 130853293113386) (lf 3440913) (lf 3440913))) (node (node (lf 87421577519247) (lf 7084234350616960499728) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 954868679756480540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 9371900851529957670964) (lf 7047274567) (lf 7047274567)) (node (lf 3293515) (lf 130853293113386) (lf 3293515) (lf 3293515)))) (node (node (node (lf 84122371432581) (lf 1008913528579162128) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532859376786243596) (lf 9371873810140984098832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12322920481182758551566) (lf 9298113863140357341214) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657384043480219696) (lf 8781289765007005958152) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 927828394321764486) (lf 116561319460904) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517749035156) (lf 7600869289869380583448) (lf 99517749035156) (lf 99517749035156)) (node (lf 974937) (lf 1144052852273938472) (lf 974937) (lf 974937)) (node (lf 1711436586065756252) (lf 104463134605326) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080563207) (lf 954870335600754742) (lf 2080563207) (lf 2080563207)) (node (lf 69823216672799) (lf 138546786926620) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401323098192) (lf 113263388508236) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 1998964) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044227608610) (lf 927820693310242832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485861384) (lf 819741997224230942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860201) (lf 7822320307239519846454) (lf 860201) (lf 860201)) (node (lf 3490133) (lf 127556100358206) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 129756331606096) (lf 90117)) (node (lf 125906229436549) (lf 6862900443329807499280) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 954849988058611742) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 9298077847537477845046) (lf 15638249672) (lf 15638249672))) (node (node (lf 7379382255801213173892) (lf 734173610880778264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 774702701744455704) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 12080021544) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 138551552344104) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309043) (lf 6863008534118911098904) (lf 4228309043) (lf 4228309043)) (node (lf 1540295949652901910) (lf 109962706092076) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 139105067245805) (lf 96766553096206) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117051) (lf 900814488306286620) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305041) (lf 116562057658446) (lf 15101305041) (lf 15101305041)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1143993478645350416) (lf 2751782949) (lf 2751782949)) (node (lf 7181279307) (lf 138549069316126) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 9298077849736501100602) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 954862082686615592) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664461525) (lf 8707908112678497615880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97316510998665) (lf 12483584058) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421721) (lf 9371783742546483036184) (lf 3691421721) (lf 3691421721)) (node (lf 729161) (lf 7379535393577343860780) (lf 729161) (lf 729161)) (node (lf 1148555360443678910) (lf 9002812830075578630164) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953567408) (lf 819754091852234780) (lf 12953567408) (lf 12953567408)) (node (lf 1892515) (lf 8264961099116549947444) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 6494019616045590200356) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 7046832169) (lf 9297969740255699828752) (lf 7046832169) (lf 7046832169)) (node (lf 59928551661581) (lf 7600878300367170224158) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 9371873836529263165504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112709673787525) (lf 112163272884252) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619602099) (lf 1008889885857480728) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858316945) (lf 1135009369000722472) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783987) (lf 6272631652368769122316) (lf 17114783987) (lf 17114783987))) (node (node (lf 801725406134829203) (lf 15033983072) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 67623924949035) (lf 9371873814539030609944) (lf 67623924949035) (lf 67623924949035)) (node (lf 1558312547454107674) (lf 112162400469046) (lf 1558312547454107674) (lf 1558312547454107674)) (node (lf 3326211) (lf 96768163708966) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1144030866671910996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 1135007169977434140) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 7527172400960118521908) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 8560081975002093977638) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 878300893047848976) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 7600923328666862616592) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 7527172388865490616350) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 9298167931624653324364) (lf 7449976913) (lf 7449976913))) (node (node (lf 87420906365067) (lf 98966985670696) (lf 87420906365067) (lf 87420906365067)) (node (lf 29140480991253) (lf 112160387203096) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672429617172) (lf 1008918473160097832) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980599019) (lf 134149814779916) (lf 16980599019) (lf 16980599019))) (node (node (lf 117110136316053) (lf 1135006073083625524) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227823600260169882) (lf 1144001175226662940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 113262583201856) (lf 8389369933) (lf 8389369933)) (node (lf 3227925) (lf 130853695766576) (lf 3227925) (lf 3227925))) (node (node (lf 855771350710796430) (lf 8264825971336519286800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13893165191) (lf 954875276826345500) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 7527109351664846848054) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 114361021104176) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 134155988795496) (lf 1138821)) (node (lf 1026919682161262724) (lf 9371657637358869921808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 94568603549726) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8265096208204882935862) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803498022609028) (lf 10939990040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577741) (lf 837753097467166744) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 13422362664) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 918841537910636588) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 7600878297068635340824) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 123156845821996) (lf 2023623) (lf 2023623)) (node (lf 1139548161054703836) (lf 8781587005880947834894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282224791) (lf 1135009369000722467) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 1144008871808172060) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 123159530176596) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 129756331606096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 102264245534736) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 7084360459103108497438) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 9371873833230728282170) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 13086556188) (lf 1155085) (lf 1155085)) (node (lf 4362477585) (lf 7822131139562495524888) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 837769590141796392) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980628) (lf 81373255860236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 792713258540826760) (lf 13087801408) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691323417) (lf 7822284261949826400280) (lf 3691323417) (lf 3691323417)) (node (lf 14564368585) (lf 102266661453876) (lf 14564368585) (lf 14564368585)) (node (lf 16980385985) (lf 9002866873271107174420) (lf 16980385985) (lf 16980385985))) (node (node (lf 2080612379) (lf 1144024269602144328) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 918833285130780700) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 7379535397975390371892) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 8560081973902582349860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 10994520700901422022666) (lf 7379517363785671557136) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344827939109294114947084) (lf 9371765731446508404766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7600977402648716738632) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 138551552344092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619585683) (lf 6641602569237720039448) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 927847081589604392) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 6494019602851450667020) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124557991190806554) (lf 9372080980121890029592) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 138550679928886) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 129753513033766) (lf 3211529) (lf 3211529))) (node (node (lf 1279072873654419468) (lf 684626310076760080) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 954865381221548060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 7600977391653600460852) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 8560081977201117233194) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926016521) (lf 878301992559493136) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 9298059812248247402512) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 9371846796239801221150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449747505) (lf 9372081009808703979598) (lf 7449747505) (lf 7449747505))) (node (node (lf 113810124972175) (lf 105564055535656) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171301) (lf 138548666662936) (lf 7852171301) (lf 7852171301)) (node (lf 134704470204565) (lf 1135020364117164072) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816699) (lf 8781713105571002810380) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087250813074) (lf 878304194132918326) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823350956091) (lf 102258474024988) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 139650862661696) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 129754318340146) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 79167521783824) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 954876376337989660) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 9297996782744185028662) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 134152230699056) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 8707800059272789360708) (lf 1138823)) (node (lf 10847144904496058220550) (lf 837748699420753936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 100066161770526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 9371954895824997842998) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033287691) (lf 819738699561877528) (lf 5033287691) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 954846689523630104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 15033172008) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 91268592222216) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035389090457605750792) (lf 12080930868) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855784546461073558) (lf 9371765728147973521432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 7527082324569524437036) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075838) (lf 107762072190996) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1677910025) (lf 900827140743299136) (lf 1677910025) (lf 1677910025)) (node (lf 864796144299327646) (lf 12885426204) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 139653010145376) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 130857453863016) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 123154966773776) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 7822230222052832739358) (lf 13893197963) (lf 13893197963)) (node (lf 110016824868412175078228012) (lf 7527172407557188288576) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 98966985670684) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879678096) (lf 10200875032) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395921) (lf 954863182198259752) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298262528114529304756) (lf 96766418878476) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 936845489248256136) (lf 13691805772) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 434217) (lf 7822320290746845429784) (lf 434217) (lf 434217)) (node (lf 14564270233) (lf 113261777895476) (lf 14564270233) (lf 14564270233)) (node (lf 17047486656) (lf 96768029491236) (lf 17047486656) (lf 17047486656))) (node (node (lf 3959676955) (lf 1135019269370642508) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 1135006070465789980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9297996781644673400884) (lf 7852597349) (lf 7852597349)) (node (lf 3277119) (lf 114360215797796) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 9297978747454954586128) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 9297996769550045495326) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 7822347338732888768584) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918828891648401540) (lf 878300893987373086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273753084066) (lf 7527046284777389129752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1008921229322191048) (lf 918844280247222312) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958553) (lf 8560081960708442816524) (lf 958553) (lf 958553))) (node (node (lf 46731190509573) (lf 864790095440904244) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001528610987) (lf 810734797835190300) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 112162668904506) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 114360618450986) (lf 3244303) (lf 3244303))) (node (node (lf 1288063580369010702) (lf 6641512492847125954576) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 5302198343) (lf 900825483422728220) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 9371873829932193398836) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 114360618450986) (lf 3457353) (lf 3457353)))) (node (node (node (lf 84122371432583) (lf 878307490117713936) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416781) (lf 9371864802941729341456) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197556239) (lf 9298086841542593069086) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657385143260479568) (lf 76974940848136) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7600770206283894702214) (lf 112163272884264) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573477) (lf 7084360455804573614104) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098997070629994644) (lf 1144030862041055272) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2072701) (lf 93468018163726) (lf 2072701) (lf 2072701))) (node (node (lf 2080579607) (lf 900827140072210486) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 113254932480028) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 123158724870216) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1900648) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 837748699420655632) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1144052852273938460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860263) (lf 7822284278442500816950) (lf 860263) (lf 860263)) (node (lf 3391829) (lf 129754318340146) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 927820693310341136) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443769480) (lf 112160789856286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 7600923351756606799930) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 837768490630152232) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 114358336749576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 12215148598) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220062870) (lf 7600896311467144855576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 9297969755648862617644) (lf 5973385241) (lf 5973385241)) (node (lf 17114816751) (lf 90169885884436) (lf 17114816751) (lf 17114816751))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 14227767324) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7379517383576880857140) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 134156391448686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 6862999522521609830416) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710789) (lf 6863008537417445982238) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 8265060184905422045248) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 107214866432028) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 864774695634141208) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 864793387331960872) (lf 5436416017) (lf 5436416017)) (node (lf 1040503) (lf 127552744914956) (lf 1040503) (lf 1040503))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 335897) (lf 9298077831044803428376) (lf 335897) (lf 335897)) (node (lf 761883) (lf 139650057355316) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 114360215797796) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 918834384642424860) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 7822284277342989189172) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 134151425392676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 107212047613968) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 7822257235954015617040) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724033677) (lf 7600923336363444011038) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877774) (lf 9371900862525073948744) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43432789811215) (lf 327715) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 100065759117336) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 1135017065582231592) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389615675) (lf 114358605185036) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108257235091) (lf 927840490224205876) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078634) (lf 918821190502694940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 138550948364346) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 1441840) (lf 3457297) (lf 3457297))) (node (node (lf 87421510402190) (lf 7379382255796850196496) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893181639) (lf 1008911876090232860) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 9371954894725486215220) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 134151828045866) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110510650499205) (lf 1135014318145765392) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 9371900831738748370960) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758518798) (lf 9371900839435329765406) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1990771) (lf 90169080578056) (lf 1990771) (lf 1990771))) (node (node (lf 927828394254614662) (lf 123151745089571) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152566751396) (lf 7822230218754297856024) (lf 134152566751396) (lf 134152566751396)) (node (lf 729111) (lf 98967589650476) (lf 729111) (lf 729111)) (node (lf 1711436586065690716) (lf 114358739402766) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3691241495) (lf 1008906383028650038) (lf 3691241495) (lf 3691241495)) (node (lf 11732417495893935570974) (lf 139646432772124) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401323098192) (lf 116561923440716) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 114361960628286) (lf 3408159) (lf 3408159))) (node (node (lf 88255274378863047984037892) (lf 1143993478645252112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 837756396002148382) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 9298059833138968330294) (lf 7047028777) (lf 7047028777)) (node (lf 3539285) (lf 129755123646526) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 130855843250256) (lf 90119)) (node (lf 810742502000967812) (lf 7379409277394614468624) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035269) (lf 1008893184392364062) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638233288) (lf 9371864823832450269238) (lf 15638233288) (lf 15638233288))) (node (node (lf 900799099506311300) (lf 107212584583192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 10200776728) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 12214255656) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 129751499767816) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 139648916504616) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405351) (lf 7084369463003828371480) (lf 3691405351) (lf 3691405351)) (node (lf 1777863) (lf 112161729380396) (lf 1777863) (lf 1777863)) (node (lf 16980549869) (lf 8560081961807954444302) (lf 16980549869) (lf 16980549869))) (node (node (lf 10671546515) (lf 918841538850160698) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 918828887084204060) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272273) (lf 123159127523406) (lf 15101272273) (lf 15101272273)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 94567664025616) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 139648580960286) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 9371864826031473524794) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 1144021517937393688) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 7084261376612771282968) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223439) (lf 1008905279020367912) (lf 6510223439) (lf 6510223439)) (node (lf 139104664461493) (lf 78074720927756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697043081) (lf 12482797626) (lf 114908697043081) (lf 114908697043081)) (node (lf 450613) (lf 7379562404179991855128) (lf 450613) (lf 450613)) (node (lf 5973286937) (lf 8265060173910305767468) (lf 5973286937) (lf 5973286937)) (node (lf 17114833121) (lf 104463537258516) (lf 17114833121) (lf 17114833121))) (node (node (lf 118757524684936) (lf 1008916280780783688) (lf 118757524684936) (lf 118757524684936)) (node (lf 565315) (lf 837768490630152220) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9297978767246163886132) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 93469494558756) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 9371756716550672252944) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 7822239229252087496734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 8265096213702441074752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 116559171977244) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617462112403) (lf 1134990677302902808) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573321) (lf 1144016568389681192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 6493992581253686394892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 8265096191712208519192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 113261912113206) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 1359910) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873654468628) (lf 1135030264486920288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 1144014369366392860) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 7822320306140008218676) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 127554489745446) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271621) (lf 819734300642795536) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131661) (lf 7527172381168909221904) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 7600959365160463040542) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 9372081008709192351820) (lf 7449976881) (lf 7449976881))) (node (node (lf 113809185431691) (lf 100066497314856) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987412517) (lf 113259898847256) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 1135019264605519912) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971))) (node (node (lf 117110136283269) (lf 1135014320561684532) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 327708) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 116561118134336) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1458226) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 9297843639466133225488) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 1008918473160097820) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 7600896327959819272246) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 127555160834096) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 130857722298476) (lf 1204357)) (node (lf 8412526040113556504708) (lf 9664004112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668971721) (lf 6641602572536254922782) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 9298113876334496874550) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 900803493189877784) (lf 130303739076749) (lf 130303739076749)) (node (lf 936862535504150670) (lf 13690830888) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566579) (lf 7010501413119470108680) (lf 8389566579) (lf 8389566579))) (node (node (lf 44533509398541) (lf 954870334929666092) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617327796375) (lf 7822239225953552613400) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 138550008840236) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 8781695092272004923406) (lf 2089087) (lf 2089087))) (node (node (lf 12282159239) (lf 1135009369000796218) (lf 12282159239) (lf 12282159239)) (node (lf 140200551866551) (lf 12080021532) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 138552693194836) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 130855843250256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 105562780467216) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 7379508364282998194206) (lf 15772262603) (lf 15772262603)) (node (lf 8389500973) (lf 8265096210403906191418) (lf 8389500973) (lf 8389500973))) (node (node (lf 15944059559947) (lf 107213926793244) (lf 15944059559947) (lf 15944059559947)) (node (lf 11215908654132547092496) (lf 8264852997332330070040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 5436448841) (lf 864791188308672552) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513980596) (lf 7674512144379207122956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 936828446616682632) (lf 13422362659) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 450601) (lf 8265006119719660945432) (lf 450601) (lf 450601)) (node (lf 14564368537) (lf 105565196386356) (lf 14564368537) (lf 14564368537)) (node (lf 17047716064) (lf 8707800032884510294036) (lf 17047716064) (lf 17047716064))) (node (node (lf 1946378259) (lf 927853686511222860) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 927840484519739420) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 7527109350565335220276) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 8707655926492527198244) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380184383522) (lf 7527091316375616405520) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114897932) (lf 7084387480700872769566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 8265060189303468556360) (lf 8523735147) (lf 8523735147))) (node (node (lf 7527046280383705464964) (lf 139651063988252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213631667) (lf 6715389545532692463640) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724066449) (lf 954868679756480552) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144050111280365750) (lf 93467883945996) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 86864103194652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 139650191573046) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 130853024677926) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 5829855753602429288464) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1008908577555300380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 9298077846437966217268) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 8707655929791062081578) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 837759150552727568) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 9371846788543219826704) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 9298077834343338311710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 9298167936022699835476) (lf 7315726417) (lf 7315726417))) (node (node (lf 113810124955787) (lf 107215269134376) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171285) (lf 139648178307096) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269854716100) (lf 1144027563506122792) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16846315707) (lf 9003074034455920082956) (lf 16846315707) (lf 16846315707))) (node (node (lf 954862087049461892) (lf 864791194952532022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356211743) (lf 105557411561500) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980386013) (lf 112163608428616) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 1556542) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 9663905808) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1135023662652096540) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 7379562420672666271798) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 8560172052492199690288) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 8707908152260916215888) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 864770297587630096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 102265185058846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 9372080996614564446262) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 878301993096364056) (lf 5033517067) (lf 5033517067)) (node (lf 1062946280693907596) (lf 1134990677302804504) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 16912449576) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 8560036922513145774088) (lf 8389566517) (lf 8389566517))) (node (node (lf 10035389090457605734408) (lf 12080144436) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107989974220161190) (lf 7084387477402337886232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 7600869300864496861228) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640382) (lf 127553281785876) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1677893641) (lf 918839888039215168) (lf 1677893641) (lf 1677893641)) (node (lf 1144019871287689398) (lf 13422362652) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925349) (lf 139654889193596) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 134155988795496) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 138548129792016) (lf 3288670245) (lf 3288670245)) (node (lf 15772246155) (lf 8264952079822667284510) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 7600959383852160712768) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 107214463729692) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564995944592) (lf 810731499300388888) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448785) (lf 1008906378532012072) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 1146892) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 936845489248239752) (lf 13826023502) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 434201) (lf 9298059816646293913624) (lf 434201) (lf 434201)) (node (lf 1008925627771322520) (lf 116560312827956) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16913268928) (lf 1343524) (lf 16913268928) (lf 16913268928))) (node (node (lf 10671579283) (lf 1144026468625399884) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 1144013269854748700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 7379562419573154644020) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 9371765723749927010320) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 9371783745845017919518) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452495) (lf 8265069196502723313736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 7822194189957278826520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 941365585509941392) (lf 927851479636181032) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693418338862825560) (lf 8707655913298387664908) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 46732801187861) (lf 878307492533633076) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 819741997224149020) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 113262180548666) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 127554758180906) (lf 3375377) (lf 3375377))) (node (node (lf 1288063580368977934) (lf 6715299469142098378768) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 6912811079) (lf 918839882200645660) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 8265096207105371308084) (lf 15369543845) (lf 15369543845)) (node (lf 3490121) (lf 127554758180906) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 8265069165716397735952) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920481182758551622) (lf 9371873817837565493278) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1657385143260282928) (lf 78074452492296) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 927820697673220230) (lf 113260637044776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322573461) (lf 7379508360984463310872) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 1135030259721961512) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050675347548) (lf 96766553096206) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910023) (lf 918841538581725238) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705591) (lf 116553870016540) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232471756) (lf 138551887888456) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490077) (lf 1933420) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 900799095143366672) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527523827993837576) (lf 10603528222) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274569) (lf 9371810780636921724982) (lf 7047274569) (lf 7047274569)) (node (lf 3424597) (lf 134152364916786) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 954842291477217296) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443753096) (lf 113260301500446) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 7822284280641524072506) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 86871619387416) (lf 3288703017) (lf 3288703017)) (node (lf 44535523155985) (lf 864790088797028392) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576213) (lf 127552476479496) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 97316511015049) (lf 12214362166) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 7822257240352062128152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 9371756731943835041836) (lf 6510288969) (lf 6510288969)) (node (lf 17114816703) (lf 9002758786880050085908) (lf 17114816703) (lf 17114816703))) (node (node (lf 84122707067016) (lf 1144021520621748288) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592305) (lf 15033171996) (lf 4362592305) (lf 4362592305)) (node (lf 1925351) (lf 7527091336166825705524) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 7046766629) (lf 7084360451406527102992) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 7084369466302363254814) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 9298077853035035983936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787531) (lf 105564055535644) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878470707) (lf 900803493189976088) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223377) (lf 900822184887795752) (lf 6510223377) (lf 6510223377)) (node (lf 974951) (lf 129751768203276) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (node (lf 11511056562061215858712) (lf 9371864807339775852568) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1007691) (lf 102266795671606) (lf 1007691) (lf 1007691)) (node (lf 3252619) (lf 127554355527716) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 1135023665269669972) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 927841584031383580) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 8265006135112823734324) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 8560145024297365651492) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 107212047712272) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 9371783738148436525072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960662733) (lf 8265006123018195828766) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663182) (lf 9372081006510169096264) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 43432789794827) (lf 1335336) (lf 43432789794827) (lf 43432789794827)) (node (lf 3557187621) (lf 102264782405656) (lf 3557187621) (lf 3557187621)) (node (lf 1744981) (lf 1144024264971190312) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 127552744914956) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078618) (lf 927828389891653660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 139650460008506) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 114361021104176) (lf 3522833) (lf 3522833))) (node (node (lf 104464276209814) (lf 7526956208386795044880) (lf 104464276209814) (lf 104464276209814)) (node (lf 15503794375) (lf 918844280247222300) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 9372080995515052818484) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 97868346441776) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110511187370117) (lf 1144003925214478352) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292621) (lf 9372080975723843518480) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920480632667160590) (lf 9298167906335885885470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852679219) (lf 96766150443016) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 123151745310760) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 8264952076524132401176) (lf 134152566751380) (lf 134152566751380)) (node (lf 974919) (lf 100067101294636) (lf 974919) (lf 974919)) (node (lf 1711436585663037532) (lf 127552879132686) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268893331) (lf 1008913531129298998) (lf 10268893331) (lf 10268893331)) (node (lf 11732696719620923932726) (lf 11543085084) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 193520556802136) (lf 123158993305676) (lf 193520556802136) (lf 193520556802136)) (node (lf 3440927) (lf 127556100358206) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414891845003001860) (lf 86871082516496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147973) (lf 864777994169024542) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 9371846809433940754486) (lf 7047028777) (lf 7047028777)) (node (lf 3359063) (lf 134153170223166) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 129757942218856) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 7600770206279531741200) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 1134993975837786142) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 7822347328837284118582) (lf 1925227) (lf 1925227))) (node (node (lf 900803497552822404) (lf 774702701744513048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390243469) (lf 810731499300290584) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 12482723880) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 6125057697579801018376) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309031) (lf 7379517368183718068248) (lf 4228309031) (lf 4228309031)) (node (lf 2023641) (lf 113261241024556) (lf 2023641) (lf 2023641)) (node (lf 16980549853) (lf 114358739402766) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 954857684640038940) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709823844560) (lf 138552290541646) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260709) (lf 134153572876356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 98965710602256) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 6715425577628246376478) (lf 5302214667) (lf 5302214667)) (node (lf 8389501035) (lf 7822347331036307374138) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 107212987154460) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 7379409281792660979736) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 1135006070465789992) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664330421) (lf 78074720927756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559501) (lf 13087752250) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362526745) (lf 7527136356769936703512) (lf 4362526745) (lf 4362526745)) (node (lf 729113) (lf 9371900847131911159852) (lf 729113) (lf 729113)) (node (lf 17114833089) (lf 127553281785876) (lf 17114833089) (lf 17114833089))) (node (node (lf 118757524668552) (lf 1135017070347386952) (lf 118757524668552) (lf 118757524668552)) (node (lf 581699) (lf 864790088797028380) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 9371765743541136310324) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 8707628904894762926116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766601) (lf 6863008529720864587792) (lf 7046766601) (lf 7046766601)) (node (lf 100344237589254090412032012) (lf 8264961087021922041886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 9298113881832055013440) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112711552835717) (lf 116561319460892) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602945179827) (lf 1143997876691861528) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858284177) (lf 900825483422728232) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783975) (lf 90169349013516) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104751532957843482) (lf 9298113859841822457880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056413) (lf 116560447045686) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873654468620) (lf 1144037463741677664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172896167502018) (lf 900822184887795740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9298059832039456702516) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 130853024677926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 819744752043212816) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416811) (lf 7600959357463881646096) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 7822320294045380313118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 9298113889528636407886) (lf 7449944145) (lf 7449944145))) (node (node (lf 87420906365063) (lf 102265520603176) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 116558433779736) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 1144026463994478632) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114816755) (lf 8707800028486463782924) (lf 17114816755) (lf 17114816755))) (node (node (lf 810731505810817156) (lf 1144021519816441908) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356244535) (lf 98959536488476) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369885) (lf 123158187999296) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 104465550524466) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 9371630615761105649680) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1135019264605519900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7822257256844736544822) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 129754184122416) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 134156257230956) (lf 1335429)) (node (lf 10846928731713944436742) (lf 810727101253877776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035209) (lf 9371720695450234617886) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 9371900852629469298742) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 878300893584719896) (lf 2885787659) (lf 2885787659)) (node (lf 792728653582860428) (lf 918817891967795224) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416656526) (lf 13825065000) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852679253) (lf 8560027915313891016712) (lf 7852679253) (lf 7852679253))) (node (node (lf 44533509398537) (lf 1135014320024813612) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 8264961083723387158552) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 139649520484396) (lf 2023575) (lf 2023575)) (node (lf 1720444884832141422) (lf 91269397528596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6715326495144419672198) (lf 1135014320964337722) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866527) (lf 12214255644) (lf 140200551866527) (lf 140200551866527)) (node (lf 942183) (lf 139652204838996) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 134154378182736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 112159850332176) (lf 2751782921) (lf 2751782921)) (node (lf 13758980235) (lf 7527082316872943042590) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 9298113878533520130106) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944059559941) (lf 1335324) (lf 15944059559941) (lf 15944059559941)) (node (lf 106114751766673) (lf 9297870665461944008728) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 900819985864507432) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135041812513849524) (lf 91268860657676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 450585) (lf 9371810764144247308312) (lf 450585) (lf 450585)) (node (lf 15101272265) (lf 109963242962996) (lf 15101272265) (lf 15101272265)) (node (lf 17047716032) (lf 9003074038853966594068) (lf 17047716032) (lf 17047716032))) (node (node (lf 1946378251) (lf 954875284275494988) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 954862082686615580) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 7600896326860307644468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 97867541135396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 10994736873683535806474) (lf 7600878292670588829712) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 7379535385880762466334) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 9298077857433082495048) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891648401546) (lf 13087522846) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945163411) (lf 6862963498122637312024) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556881) (lf 1008911876090232872) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 8707628891700623392780) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 878301994975412276) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610995) (lf 774706000279355420) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056347) (lf 105565599039546) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 96768432144426) (lf 3244301) (lf 3244301))) (node (node (lf 1288046537603203086) (lf 684626310882066448) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8412670172895966150788) (lf 1135009369000722460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 9371864822732938641460) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 97867943788586) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605864921497911300) (lf 878304191582781456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 7600977371862391160848) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 9371864810638310735902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726385) (lf 9371954912317672259668) (lf 7315726385) (lf 7315726385))) (node (node (lf 113810124955783) (lf 109962102112296) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 6715425574329711493144) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573102740) (lf 1008922871206674472) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16846250171) (lf 90169483231246) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087250813060) (lf 878307492667850806) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956087) (lf 109955994943516) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 113263120072776) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1605700) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 810727101253779472) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1144030862041055260) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7527136373262611120182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 8707908134668730171440) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 8781713142954398154832) (lf 1335431)) (node (lf 127005875298439) (lf 900799095143464976) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 105563719991326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 7379562422871689527354) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 878304192119652376) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1143997876691763224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 17046683688) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564565) (lf 96766150443016) (lf 7852564565) (lf 7852564565))) (node (node (lf 79724190736521) (lf 13087703092) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220161174) (lf 7379535382582227583000) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 7822230229749414133804) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529086) (lf 130851816718356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573011789929414664) (lf 918841539252813888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656606) (lf 13690830876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990885) (lf 6863008549512073887796) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 130857722298476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 139647641436176) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 9297969747952281223198) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 7600977398250670227520) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 100066497314844) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886352016) (lf 819738698689347608) (lf 12886352016) (lf 12886352016)) (node (lf 6510223433) (lf 1135007169977434152) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 14228414548) (lf 3422724115) (lf 3422724115)) (node (lf 532521) (lf 9371846792941266337816) (lf 532521) (lf 532521)) (node (lf 761931) (lf 123157382692916) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 104464611000356) (lf 3162371) (lf 3162371))) (node (node (lf 10671579275) (lf 1008919579315667022) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 837769590141796380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7527136372163099492404) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 129753378816036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 837764100167843978) (lf 7084387473004291375120) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 7379562407478526738462) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983758) (lf 8265096218100487585864) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 17043571204107) (lf 878301993499017246) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929061900174174208146) (lf 9371720692151699734552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322190992) (lf 954873077803057192) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 104463000387596) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 918833290969448500) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 837756396002066460) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 116560715481146) (lf 6510321741) (lf 6510321741)) (node (lf 3408145) (lf 129753781469226) (lf 3408145) (lf 3408145))) (node (node (lf 10551816850382935736334) (lf 6862873421732043227152) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4899528711) (lf 927847081589604380) (lf 4899528711) (lf 4899528711)) (node (lf 1892455) (lf 9298113875234985246772) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 129753781469226) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110511187370119) (lf 918841536031588368) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532859376786292748) (lf 9298086833846011674640) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12322785372643846045710) (lf 8265096195010743402526) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1657385142991847472) (lf 78074452492296) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 927828394321764490) (lf 116559171977256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322458773) (lf 7527082313574408159256) (lf 134702322458773) (lf 134702322458773)) (node (lf 729159) (lf 1144037459110920232) (lf 729159) (lf 729159)) (node (lf 1711436586065756268) (lf 1163278) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080563219) (lf 927841589735833654) (lf 2080563219) (lf 2080563219)) (node (lf 69823216705567) (lf 123151745089564) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 139651399532616) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 1949806) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 918813493921284112) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877768) (lf 810734797835272222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860233) (lf 7600959378354602573878) (lf 860233) (lf 860233)) (node (lf 3473749) (lf 107764890763326) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1008885487810969616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 116558836432926) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9298059835337991585850) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605713) (lf 6641539518842936737816) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 900818886352863272) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664576181) (lf 130851011411976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362526773) (lf 8264979098121896673304) (lf 4362526773) (lf 4362526773)) (node (lf 794713) (lf 6863008545114027376684) (lf 794713) (lf 794713)) (node (lf 17114783983) (lf 96766955749396) (lf 17114783983) (lf 17114783983))) (node (node (lf 972861642219094152) (lf 918844288233209928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028272) (lf 16912449564) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 7600878312461798129716) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 91270471270436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 7527082309176361648144) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 7379517371482252951582) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 9371864829330008408128) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 107215269134364) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031319406406334308386) (lf 918817891967893528) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858317001) (lf 954865381221548072) (lf 114912858317001) (lf 114912858317001)) (node (lf 974903) (lf 130851279847436) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 7822347312344609701912) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 105565330604086) (lf 614427) (lf 614427)) (node (lf 3293443) (lf 129753378816036) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 1135023667417153620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 954863182198259740) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 9298023803242437673012) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 7379562399781945344016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510062301325) (lf 9298023791147809767454) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017630414) (lf 8265069198701746569292) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 43432789794823) (lf 548904) (lf 43432789794823) (lf 43432789794823)) (node (lf 3557187605) (lf 105563317338136) (lf 3557187605) (lf 3557187605)) (node (lf 64327135043605) (lf 927853678659469352) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114833147) (lf 129751768203276) (lf 17114833147) (lf 17114833147))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998013082) (lf 1008893184392282140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369941) (lf 109964048269376) (lf 8389369941) (lf 8389369941)) (node (lf 3391763) (lf 127555160834096) (lf 3391763) (lf 3391763))) (node (node (lf 104464276209806) (lf 7600743184681767469072) (lf 104464276209806) (lf 104464276209806)) (node (lf 13490512007) (lf 954873077803057180) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 7084387493895012302902) (lf 16040927463) (lf 16040927463)) (node (lf 3440973) (lf 8560090987698906873904) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110511187435657) (lf 1144021517400522768) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 711652306021744664) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967751) (lf 9372080983420424912926) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1114120) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 123158389325864) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566636692) (lf 9297969744653746339864) (lf 134152566636692) (lf 134152566636692)) (node (lf 581655) (lf 102266124582956) (lf 581655) (lf 581655)) (node (lf 16980599029) (lf 130851414065166) (lf 16980599029) (lf 16980599029))) (node (node (lf 10671562903) (lf 1135014320695902262) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405495) (lf 810742494416699420) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556802128) (lf 138552156323916) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473695) (lf 129755123646526) (lf 3473695) (lf 3473695))) (node (node (lf 99517413499013) (lf 6641539514444890226704) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 900806791724859422) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 7822338321638029361206) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424599) (lf 127556503011396) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c817518f82c613c22bcc51d096e15e28c6c0eb2099462e04e8024a31313f41fb51878db244c28c2c14d038945062e48206a1db06ac36c8377038a43b48a05183870a460402881e0a3030e148a390e9036a00928bfc6d922e745cc812517d8a3a12e42bd51538a1e44b61c0902e9023156c89647798f6e1eec42688130ef220448a981d0a2f705640125179a25a05cc40a81d10f071efc3c151779ef20bac79a51758ad6133c2c3476b906a1daa8b9d03d226120fe420883f0df545c629d857ca1ef43dc4255149a2921de28b7c4830cb545b637486e70b5d44ee01d8167003603423c0c78122760e7a8b5c6eb071e1c8a8b4c0eb0919459e1e88510a2cb15bc2785163877613b28b0c5c30c85457e05581c6a2bb071c055812aa2b7204c4085159827e0b428abc1b1038945560d5817321e20742045c1732241022604480090115454e27d857ca2a3053c882514f85860d628a6c6db0df1452e161835ca29321344045147870a45160c581dca28715f4404884d22831de4425904ea27f211c4098775038944f60db80e303b544ee40987baa21344243f95139901244de426884aa26b0b0c18b51338d820dbc38851318d820de4388512f8716062c817512d8a4215f2895c1b30db644a60bd82bb06e60d143d588410ef60742893c3db08354496420883ea2474184272512186d206cc0e8511f90861fd4272511d901640a288dc7f91026211c37c511987f2445e3f987cf90821f3a88ad05120511fd641a87f4a2271454888c4e5221f4184814510d8db243cc388910b907e4426420884e8ed31fcc4208768a09f413c0e851078fe621043bd510589ca1fd441a87710389440e37c857d20a3414441f51018306068287fc0db022543f64098780a1f7414c0e2476f90821dba87cc811102620da87bc84d0f6d43d60c186c9062d43ce36c86f8a1e30714877c77921db21343b650eb82fe40ba874c1b703b907ee01881faa1cf15bc1dd84eea1cb10cc82450e38136424286fc5ed0bd6144286cc61d0cb1434e2d285a902820b5a3d9c5a90b3a015410e47a5807603423ccc09b01911e562e884eb0d691e3618385dd21b1034e0528550819f033c00580d28f0f1ecc40f87988b13185c12c400183ca1e943d38839103e1e343c38211041e162400081fc8f1f07cc86f458d8ba21ab22c5c611052d07e602681e50b16084c2c4858d03f2434c86e458b83ca1e343c7883910761e143ca81f90b164372870cc8519060b0c64350df827e0bd484b50dd8122093a3b2c765103e1e1a86dc56909e143660f282230421435e050825aa1ab0e9422183b8a1a71e4c3c247c7900e1f1a868d0bb0f09433e1ef8024984f0da41b38c26a19b14ac28850cb8b861802864c04309d605b2863c5c50c01186e021861aa18b184432150c3837a06ec012508f827e059a39ec7970e7a423a39bc737000d43060dd835c8e731ce4003481b8b9e190a231c82d1035115623184550aa11d863b087a190721e821e7c3ab079d42fe02f8510a17b0aa4644481d80b208723a2c745103942ee41c878ca17307b402285d5041542de2ef86008f231c14320473d8e7a1e4285ac3ad00b612242f383e6a1671904858c6130c2a1542857c5af004a085c2d780250d96063418d50ad8036094c16b50ab83da174c341820d001a0b52854c6830d59429e3c790a590761e5284cc1ed214608242c985952131428e004800b043a167412d50a18c2e096a3a6c7930e99427e1d580450baa0f2a84ec7210e651d9e1d580450baa0f323a0c1570e821d9a3c9c8390f25426e30b8644a1330874009825a88e3142418d446b88e215142354751900e1d4284bc68305ad42560f680450baa0822849c621014e097240bc73d102e1642848c61d04b519262b485290b0d191e32385950c91423e0f4804d042542363aa908b909a1de207cc5df0bfd03de07b801301f129be34182f30d61299e53384bb095a29ba533d08b14de126c533508b896a12a47255089866e0ca419c8ab6a10f0cb419d8b04a10b12b42fb901494df29bc2508a64a107029c2a850818d061714355507f813e028c2a8507d8142185c12f507b8bee17e45ff47d390521f4a83cc52f09a2161a302c5f71859180e30285930c0541de2948510a0eb08b41108e8ea0e71304838c42b0919102604d827d01910ff620483fd0a2141be30e865aa0db187c12d506b86c241a637786ed0b5d419e81d81e3083b06dc0124417883a141420b461b875613ac2e883ce8c33186c30c8550a0cb14cc0d150638a660692830c80b20bf21043f9505d836e02a282dc1c320b31fd441a8770a0af156c0e190558af6414e3b790519082202a3f6c421088d1d1e3a387eca09f1404388504d87b610ac25f848ca09713141ed8490a0930f6c262848ca08f1b9438550458dd61a1c16b50439d2208c474c465f8c3a097a32ec65f0b3a1972820c1b30dba074c81fc711207b1e04409885486b706c41a241a78c4215420cec1a70a1206721acc35b0a9e0d6281dc185036a078a81cc5c50bfd40de31a863b0b5d40d615584b5206702cc088502d835640b2818c6370c7a16ba817c1b903b940b61b69024a057199c3319006a05314542aa857ca04f07740da8166a04b05ec0e85023897a14842c0409d813202742a850218b521654020820ca03f04fc16a501d83ca07ea80dc03b0195) (ReplayFast.packedGroup 6 0x65a949c09b01a14a468ee8414a443488436a526d8bee0fe2919c0450baa0832910c4fd07e146162108474a3071dbc402518185860c4a889c4ed09e205941e550ed80860f2a3a7c74f017111462288550a1bb194423a50d58b8e0f1a3a7c73b0e9d1d2e39c874aa15b0f6c20950a3828a4592843c68b0de941d601a803909dd41060c6884d80ae1442420c14509e520ee02084f29073061c01248358a5a49b2419c561244120b60c591809053062c8c1481f8ace43b240cc1b32465204e2aa9112900f147c8cd48058ace4612401c377208107ee2e081fa9003159c879458983e216220f3c1e721b91ffe2dd90d48fc30cdc84347dd845641d23dfc01d21590b060f890a2841f079c10741eb83d60b0215fc1eb057d084e0f382128423079c108424f83d2093a125c1e9049509360f4824c84a307a412843b5874a0ed21dbc3a5076d0ee61d283b883fb07940fe41f783ca07da3d7c7bf0f5d150e40985428eeb204c3ba47d590261f5239dc82d0e751d8e41687628e7320ec39c47d990521f823cec8290f391d6e414875a8a0720d428147d7906a20ca3e5c8410f9504e642081388f9b21043ee47b5909a1f323d4c84d0f511d0e3da87428f931ed43e44429900e10a23d3c81f0f4d1cde41c87368b2320642c84543900a150a3e6c8010a851f2e40185428a071ffc28144298fb210a23afc7d708510f663e583d88e871f341ec41398ebe04e2003c743000d1cee39d8006a51f1aec8f6c6dd036647b210ac1e704294a361a682590b4a095c945c01b05ad458e295856f22c54a260bf81dca3f315c48fc523b8a6648ea8acc1f322b1435e0f890d6903b07bc40e50e383e2438a83ec1f120f929be2e98a6ea12f07cc84b50ab85e642aa943c5e920dd41b60f8906ca08b07cc822465f83e2197a106c1ed0419082e0f6820a878f0eac1e343cd87560f32103c1ed040d08260f68208840b07b4102421f83de087a12bc1f104ad08760f7821c843707bc10d421983de086221bc3af086d0f261d583c8a50b026480d43cb87560f2a1f3c3ad07cd097e0f8825e84b307c412c425d83e2097212dc1f104b50b5e0f982d685b307cc16c42d583e60b52168c1f305a10b4e0f982d2a03f07cc80f526b8a5e49aa8f2c38b23c9424e0f89092a13309ec84c528382fa067a940c3dd0a2149fe0e7927d8a7e11da93dc42b08d949e689e8024a4ef0e448a25275899a1052939c5c50d5649c62cf8600a3f31a8c8fc526f87b61442936c1a1034a056c8d8511f8d36447a935c56b0996161a3e1c2a90ced118e23187c2a4d3159c8ab525d8d364972412c1ab22fd1f4641287d0a4cf211c3f1c8130fc5447e2b3911ea4cb1fe442347cf8f9e1f7288fc6f902aa447a931d11707e149861d8868b09d9497e07180e7004947a6293856723d149762b39220a4b705fc8c852598db6440a92bc56b0982119a92ac8310da9494e0b191c4a4a305cc0e8524f8ac2053c8ab524d893e48a2925c4b70ced45060f69140a49305142785247828a0682922c603248717e47b946e38dc61b842d752418a92153c385523f906a1f4291ec81522ae1dde3df8776a47705fc03f819e909721344258710a20b158428b9104a4731b741ba86c10e2148de2ad86dd228706c41bb914309f613e481f51958dba0dd48ca523581663ae2919c51f0dba0ddc8a1516987b6131c8b4523187660fe28fbc52d23ed48be0618024a45b02cc0e3522b8ede1ee23acc7d1106a1d62914c3d307ed47662b291d8904b20d441252278ac24412912c1ed05f5488e382846aa4430554882521f87660fc290ec04102d1486e0aa81c4a4170bec90582fca4330b9c0e252178f461cfe00388070e7d47ee1c691faa42b156c0d59178a3ef1a9c8fb5213837a42460f89090a34b15c48d25211828a0712907c379204948360a284e4a41701041045209828a02ac0e152078a1a067a902c76f0ead1fe640987f88ebb1efc3ae47e5909a1f928a5c6e52295480e01980c8a14307c48505201a26e20828ffc5410a7207128fec51902aa1a642b084e4904f20a441351fb858643d28fcc3bf09d947de2b8918ea3eb05fc0ed81a50342038c8fa50439f86091c82151f582b246c28f9cd01066e32028f8c14f038947be89287b8a3db0ddc81f51eb8db2478a8f4c14f237d479e0b2815d004947960c581b903c5478e34a9102a3c317dc1fb51df836246128eec50d0a160c5a8edc5710e15476605981c2a3af10ac2a851d58a9a11ba8e9c15b004946662ac86d9233147462af87f2a39f05542b0869922090c5615983a286270c4c2878314a39b1dd440988468fe71b6435d85190d261fca8e5c6db0d2a1be28e4d1890da940fe81f81d0a38f180c7b951c58306470e29681a0a383151c2a4835ca37f1a4c27251bd8bee19da8a8c5670a4e1a4c8a850f7a1ee0e7a8a2c549228946ee1c69134a37301fc83147f389ca1fcc3fc8841102620c44278847236f1b5438791b58cc21bd28d9d05f106146c603c8073004946be35d910ca207147c2ac91028f5721043d540cd806603328d6d137105d46ae1e987fd909a1ff428151a98d861b1c2d751a78a8244c28d2c52d09e11ef63df87bca347214c3f5c8290fd545fe1bc917ea34302cc75e519f8a3e46762ad857ca3371afc36e837523331c448cbd1390af9465615d835aa32717dc3159006a323)) (q (ReplayFast.packedGroup 6 0xed294ec1b5253950fe1c081dea87b0614896543b8c7e11baa1ccb1105762c82a1bc80b102150d624184d6a86700cc0655431893250be2108478a85b0b541ae542b8dca0d72a14c6510e29509e0dd82d4a84b1a1c16a52ad83124ab286ec4ad08420f4c86e5195a32a1eac4279238a84714642918b32a84317dc6e4541f83564942a0ec62b0db61beaa0dc5a50c89506621b8550a82f1a5492c54158a86211aa09c62b08424aca98dc3d32635446e2af869322361392a08c6e90e45503e31886faa0fb0a3c83e8298a81b1afc35d8e14a80f501ca07940d1f91503e131826f1d9950361348ed0a80f3ea4a038fa4a817098c1388fd6a81309ac7f3540784ca3b1a0c7c13b031d501602094038ba60832a00d40118260ddc69e540186ea0de460a53fd8a3e4ff298dc06926354ffe29c857ca7fb14642938b448bc7178c2f08510a7f712b488c52bb8aba112c95d84e4a7f34fac7bc484b909615ea9fbce0d18f20de473853f58766138a9f9c69914854fc635d86bf1c1d4fbe1ae906d06b14fb6005825a8123024412553eb9eca0b9479a53e9850a42829f3c53b0a7240fa9f2c6990d2a2d1a9f1c50903b942963498da48f3f42943cf4e758362159c0e3410b9d4a39d40858ef4a7c312f42bf53df8ab6147c9bb535b8ab64d6a9eec55b233e414c9ad53bda77a104a9edc37f05864702425c84b10114f6640c8acea23b41848fe416f8ede44720b5c16f001a05aa9ebc4b30166415a9eac6930df14f4e94a91250ef54af628b92bca7a3449437c53cf807a03229e6c0a100491d7e40b875e86970d2c307824ea79740a4405905f23d1484e16186eb274a1b241ac92130e45206e30b881aa793053c2b081ab21f620429e3d269278b414c40853c38ed6065a9e0c09b04b54efe8d38808a77b00e41e753bb875e15429dcc5d30d554ede0358112a76b13841d88468a76720543ae8112a76315542bd503da07a1c529d7d08b26694eb628781e2a7571884053825aa26b1424283837f22694ea60dc914aa43b0b0c8a582fd05f604f490e4743807a0832003c743000d4e9e2c887c707694e9616193a38dd60d728dbc6d90d7646da998c0db266211e29d0c53f08954e7e06d81ce970b18ac5c247c98f921e2a329c6550ca616ba9cec5cd07954e6e0db80ed03b54e662fb85230d7610841e9865108ea4e143f4520f8356483a9cbc7e508ed4e563238f74a7271f5442353918ca21b6489b932d0e2603541b281e0a71f06ac0e8538d87ce14429c5c83d0de94e263f18854a70f13848d9d1b30da94bd63f4885125e94e1691f850307ee05c49b553838eda422c3f29339a672073a9c0c4df07f140e62e2903926ff167c356537d80c64b3a3d7c3450f5e21229bdc42f08dd4de69ad9377a0a615f29bad15b0af94dce34086aca6e30604042536f812e03229b6c6eb0e454dae03181a4a6d3060c0d25367898e4d961ed848aa6c7202c953c76f224a4a9a9b0c56f22ca13bc34583b124414d7e29e844aa6bb1f5c91f9220a62f18ac98b8444a6b706ac0e25359908e456c2bf535788421ed29aac5070a1e067a9a9c03f07914d4628781a0a69f153423652b78aaa145425583b3256d4d360748024a6970f342e6846ca693016410f4425a6261c2a211c42508464a628e4c06b0bfa47229a3d1490af54d16312846ea68711ec08286768d130b3434452078a0a481a9a0c6c125514b3e91f87d7259d17562ea83cea1030be484082fea67f143c0d2533d8fd6203a99dc17f03494ce627f8476a66f12648c2533586e606cc81253338ca211ec23c84ff266314fc0e7532f882a0ec4271532da26e1f9436c86510e1e13f423d532b8ede070a994c39103b944661d9855d2232138a993c0db10054c96325870ea64700fc1e553218d0e407a98fd2650de94c7623a91a30e1d4c6e0b980db032e1dac93f531987a6036c98c927e8ed31da42725319a47e0fda1f9d23f07e54c5e29e86f4a62b149434584f507621b441fc53138a9611ba988c0ab08dd4c3e36483910e454c36225930b8fb21dca984c6d925fb1aec97e530781064c1600a8166a6071fac3bf53018dc61542906c68b24194bfe36c870ea5fb194438752fb88ce00fc1e652f98076032297bc6c5058e1a2297ac47525e714f438751a7a11644dc8d3920ea5e3213c89292948ddf0d741ac86ef21ad4bbe3f58478a5db1b64975c6bb0e1d4ba600d8166a5cf171481c92e58b3e1aaa951c18725454b8e0509090a4ff1df43f4927e8e8f1d1c42352e18c4a19d296fc6dd25bb1aec38852498d16492296dc3db09194b6636f8732a5af10bc23452d58d764662969c3d308ed17be2f7916ca5a300e41e452cf8d264b362fb91c8a59713f436a52c98b96190a41cc18d1071488e8b183bb24454b1e0b981ab039d4b162aa869320524b0e83084e0a583156c2be81ab1012422c0e752bf89c6417c405857ca57b0ecc271844525771f643fb52b98aaa1a6489152b789c64ad682f880b0af5498e2ae83b324c6138a959c4750ce620ae3a3882a8f9f0fc43e78444a56304f40ed52af87a64782956c18500494aae35d92a98db21c42953d1ff0df14a963158674a5470b140a152a18ba20f2a35ac42b09151abe35a85970d5d4a7e2aa86932247448c2bd529d830a050a94dc4f5213e0bfa94cc73f0b214a5e2e383caa52b159c8a647698ed2) (q (ReplayFast.packedGroup 6 0x96c1af490fa01e0bac7db490b9216243c31789b292cb563c4ae869312c956462d085990c01563e34c8695137d446e28a911aab1b1b04a6a490b8c5618b4485558b909e449437a546b893651aaac4c84f224a43ca92bc3ab075e495aac3c36507455616294856909d955de1d785a7075a16842649576ab070eac1d7856b099e119aac0c3ab075a16842cc852f09a255fe3008412aafb1334ab0557b875616ac2cc852d09de13b40b186acaaf3499437b531f8d264c7aabbc659091555d632c8492aae7194406d8f0caae317dc44d555d8ca225323eec5551095089e113955d0fba3e8411b8e94aadf0eac1d68533083155b6a279062a97f52fc7e9556b8366413e1bb904e86a30d442a855698eee0722ab3d4d1052155961d695598d9255624d6c6e50aa126864d68499095626824d6c9ad093e267aab1c7d9101d55861d583ad2abf01fc2998414aabb089c74c8fab044a3f0aaadc555293e1e7aaacc1830a21555e0c5831a8fa3128491487d10cf15556072843309194c7e2af931f09c94a9625a92a4aaa715a4277555189d60f32aa7c2a32a9d1bde37b85390df9553e3168674a53f147c94f554d902244e491c554b8afe45240e955498a7215048bc554785fe172caa2c2f90d061aaaaa1c009001603ea4a2c945128e16baaa0c2f106b954fe12b8259001654d2a9ec25b06c14fa604d93e8aa77015404055398b3a096aa9bc5c9041152c601e94b0aa6b165410455338136095aa98c5c90c1b00f4104424d8c1a0932a97c5e504354346009825a841f434410747638ec61e5aa96c5c92a5700dc10455298b3a1912a93c5e521955496305824eaa4719446c355218bd2086aa8fc6511731547602c8218aa370ddc5a8551996a22e8440c8b90aa2f00d4042551580aa0872a89c055043154461b08398aa1f1944647550d97ea324c64b93e719090136868804caa17087400c85aea287159c36d9142aa13015410ac5e90439012e025821484270e6c399404d809a084aa83c6f30e5954166438c9706ee2fd2109c5dd0425540e0d5855b0385540635d8802a763147c2c0479f8a2a4ec2156c79f05593ef62f4881c83ef00b40fb4ea185d23eea746ce8d047a08ec7504e8d9f7a091c746418f8332063aa7fc2fb09d60be2a7ec61704fe435a8b7c6110bd245baa7dc02d20391e7e3cf824ea9f314c48ba54f787a6127c23b54f58a620682a79c68305a9392e2588e4a9c9b126c2508e4c9c97129425b8e4aa9e3184432054ef8916124c08f84daa983014c0cc94c0a9db0ecc2569012a9d70f0c23353018ae64c02a74c4e520b24762a73c51d093e15eaa72c13d013e0092a38c51d28e1538e28e8580a9c30164a3a54df9a8a48e46aa54dd83160e140f054db8a4617dc9ae54d990a621543f5915b08ea13dc2bd54d78a5a01e40b0819ea9ab147425b884aa9a73b447d482751fcd534612c825f01360a62a67c6170b9e0a0c32254cd8bf217dc66c54cb9f2e19be7b1866f1f255326140803d01a123062fb88c0a8e7088c11d8e949d13147c74485809d23209c4074e89a8e6203a743c3e90bfd327e2fc8b6e846717dc64f4227844e08e411682451d0d089e119823f044e3a42119c2331d11531e7ea8fb504c63f92a62cfb51dba09bc7f254c38bf23202a60c035010d52fe7d982691db552a617f813f05b13b36a5f94a91d9a09ac76354a984da52a2a5fcedf1f6e09a47eb54bd8232049c24654bb8016006c0b454b9801200540b451a992d225ac8d454b79ff63f441368ed6a96b06fc2a854b3802e00648d454b18b9e08224dbc9a5096e12c44cf49a5934a12844db51238a2a448aa57c75d102952b60598114a957174c10354a984ea3e92a53c03d04095296080810d268f4d1c0e754a386e63042a50c09d25f1527e82981c6a93b43ec2be423384663e72a4dd3c523bd3cde16e8f36a933006c0b65497813a00fc0645495a92a0cbc1928ad8a92b2b6c19a8d28a92713b40b651cf8a32473aa48c0eb0cb5523e2e78206a91b00ec0b653498aca02dc0e441cb8bd24d220e0c1c10a76072a2f0c5e10d99522e34a8b208ddf06e437754898a3e15f28c6d18d0af5521e23c85370af552162ab857aa9070e2492f54818aae12c42bd547f808213d2a3ec041008a13baa3dc5a10b4e196aa3cc59b001e16b40b386ad09e151de2ca865aa8eb087c36385e90e454f9e0bd86bf0a3e0de49f393bfa77e15f2a39c8270ce9346e68d862d0c56344a68dcdcd0c5e346aa38c5590af551be3be83d30a054cae995877aa4c3158c930546d8a7a11d2930c6d90c5614a42b48649092a1084984884f0f9a449422292610de951ae210865108964e2438754678a5215a4a328683203e519a377c6ef03bd51a62e586aca8c713b4a3184f0a8cf1ab42e884eea8cb13c4276813f28c7010c0b354618a8e15241af503d86f240f4907545f8dbe1542a2ec4d921ce135aa2dc4330049439e29590e6a8b31f240fe54578b3a17fa01fc03b007e13ba92fd44724bd4c861af932106b1497e92f841da88e07840ef8189083946362bc84b1097a129457a8af713a6463457c54558dba212aa29c54b08cd51460dc81dea89f14242868418a89b0f8c074848ca897169435840078bb2001aa24cf651e220b8c79a51998d824662a23c1b5030a0772a22c69b102544462aa9110a88720342be54418f92) (ReplayFast.packedGroup 6 0x20f484586d50a024482b63c6932b155b164118678ad870f4c21084ad107a211c42287e50fc61f544138477089648a433c80d50156018c14d812aad831a543498d34ad7f14a486d50cf875a433ab5ec5cd0521376634a8dd8ad770cd41978d98ad7314a401f9670a77b13141ed852f277a449ab5bc5cd0b86104ab5ac6031f115ace317844aa11b423408850d59f0643547c456b189925132824c0d520915abe1d896ad8d165612b55c4c90c915aa62e185fead4f1b1c39156a58d4613c2b51c6a30c7a1c2a928d08b226e4942b50c5f7095a19dab4fc59b0b5a1ab2b4ec135090604aab4dc3691ab15a6601e9628a6ff164c9bf47af8f5e4532b4bc5990b561ab2b28c5932ca15a562d085ab0d9a579ab49c59b0b4617fab48c5990b4217fab47c5e30bfd37663498dd8aaeb16841d685a7075e55d2257c06b095e17f488c568d812e5a22b45d12b1c155a2602880f0ad0f0c6c18986c505ad2b06560806b13c1175602285d49f0b17dc1d98f84ab9b1084ae6884ead0b0cd4b41c32f1b495a062ca859d0c0159fe020820aacfb18bc33c567b881e180a9a6c041269952a6a5482faacf3025c0785677827e0b5ab3ad09f2b0959ceac2867f0d5a164c366405d8432086c02e90dea52f4a5c81c9584ace314a486d92a12aa559be10e805d062d59b62039075079559ae41c8510a837029c12f43df87be4332226c597283511262248537089959a689b92dcaccf0aa42fc8678accb17e466b566387460e0c396566187460e1c39642338bf208ca94bc405252d29ee67982a914f5597e09f835cacbb14648df565b8b865944865565995c256ec5725657865e369a589c32516252b2e19d8acaacab173c10556538c2e1902b28c59d0c81593e2838509062d59362ca85a50d59592e06d8476ac6758cca34564980a20202ac5c6d92b15591e35f86bb197159162ca85a50d55590e36d86d9198959062e982870c1958fe11a8feeac4b589457e8333158558f6189831b030e0b5ab11d6332c4558ee0b9939ea7171b6cace938aab17562c95556398516191ab1bc6832c1d58d62e585cd09e958ce2cb85a50c8158c628c85231cad58be8958cc0ac5b1264a42534d8b9e0832072c0e5269958ae129835eac53174c10556279b260ddc6ac5625866a0cec65256238b961aaaafec6bb2bf958861ed90ccac3f0154041561d8a3e155c34c92c2ac3741448a64da18d261a546d044718a0e11c2b0cc37725bd585e07581deac2b073c06a8492ac270f6caaa561180660e8c18d812300aa0212961c4ab07664b0c2bd560f8ba61ab2b06c48f09260f6c26d54118b9653c4a088640a1071bac841835eac1701a498a529ba53613c2ab3c5cb2acd4a6e295929aa8971654a25560983da0be2b03d5490e2158162e9870aac071894345870aac0341d40cf55ff85422b22afec17323d957ee2fb9384942f17dc2fc8a16abf3158ca0e91efa3de0e7aafbc009001603c2893c52f098a449a4e7c2a70556273a80cc2a705423202796d0191e5a137c80955f58df64d7e29c935eabe70b5c18e55f18d960f8483b55ef8d2a18ac37b5251a5ba150492855eda11644dc0e9854125b957ae0d995e986d2516a723ce470d2a1a4c6dd4e479b7e1a647234fd79ff63f5c1a08ff2abcf0eb428855e58c5e19d2af1c5570af157862b886df0139577e05d80c100494a0e296815b2505577686585c32a51576e164814382fa050a9a8c50726a157660c08060abaf07cc0f783189fef3c947fb84df1ff957561ef8060aadf01fcac8956eaba7106c20a95d18b8e0f3a53ac4b50962126c53a55cf909e1eac1a255cd8aba1f2a462c8c5118e0092ae5c8b9116e009264fc5f7193d572625685f72231571e3288715234650ba98fc519263d235e17f82f90d060b6246ac8d511ae0092ae2ca47149e294ca0e86db03661084a0a55c3830201dc0cf510d86d6443296dc4c725b556e624d84210c5617dcadc55c18d921b0c16a55bf8c5617dc25695bd88420f4c959510d8d761574349910cab7714bc2628586ab73148c2b1869307664d743ef8444ab6f07840ef85090a92161aadac5630d260ecc8a6926509c156ce2828586ab6313242c385050a1212342a681daa7eb15749fa4abd8bf217dc55e550b83de542a8d4c6c9235156be2ad93beab5b158ca0e5129836644a2916c56524594fee28b93faa573147c95c51198a2e4462931c51724c539362528e4ca813171485b51238aaa448a0c2c18503b53a861768ea0a74b098ca0452c58a2a4b12214c38d27490f661d48428874f0e9c1ec55518ba25542ad5c5df2195063e029818ea993026ca645423806e08129d4c52728454ca605082568717062c99441fb87164ea20f2c1e503f51ffe01787fe8d0b1a142d2859f0cb61a1c39155a982fe44b2aa9c5292aa5501617b9404a3f314ac8fc55a78dba0dac96e55a585720d241248294ab47060ca7a55a18a32566aac9c65128da1c4aab5c1552b251eb61a287ad0f5643f4427956aa8b71e040e944918922123c1f1945aab3f15e425b880f104e19e223ac49f07a611d2acec6db03661ed28ddc6c923750ffe02b83ff07cd5516aa282feaac712cc22695630f3d566e92e8541223d56660dc86e50ae61542acbc1b903b556560bf81a5227a46c2ac9c5550a2a4de2a7bc42129ed55fe1d583ad0b421664295957eab1f)))) (q (q (ReplayFast.packedGroup 6 0x3c4479a8f73026e00a42db823f02ae1d940fe47418e821e8a415c70d2e2110fe21f839b0e5e20ac9358c9f238d20ae19c8a8910564ed49358567035615ac0e68b1d0b0e14144f0842b0d6a123438d907f0aa203c400a81be93c3278434995b313a12c769d48567035613044f086932b66275c4ed92950bee5b224f0cb1d167e57a44f053b595120ca4935882b275215ac26796a1161a2c0c34993b52bd64a52b50d26b1512133cb9981cd2d425ca47b856a1a2ea14242838505099e15ac21586b50caa5ac4aaa87210e3615440df82c52d4157ae05588470eea39d2544c82b151206ac8a892e7a4d63e3e30196651ee52a26194882b0ad649acb9992e72dd6161c5448b0d13aa2c1c34984bb0bee3e3a544c5070a0a0e34544936d08561954af5848cadd70ca4b7556f78bf22acab62c0b1038d4b9e194882b24d65ccc26791752d8a2a245868b0716161a4c2fb84a11f1f3e3c9738f88ad8b45d428284cf08561ad432a848d0e422b6caf5c5090a0e0b0c40e831c95131424283838d05864db4b62831c90570ce432484c1099e125493596f710562a444e58a8b01b60aacaf5482b95222a344e580db07a60aac2fb972d10562a2432596e0adef192426084cf24d65ccc19496eb2ded57a615580db2bd15bde2b38649092a14a44e895b30d161b4c368958521b60ec40a297310ee21dbc91f87b905560e7c1b48b1716360f4c1f855b385562b741b495b2add71304b678ada90631b5441788310fca449423b853d0df15b3e364838d05864db418996c5a50e0d62023c1bd2186479c1e29075008d10fe21f9710acb718b437b443facb610fc5cb565b887e18acb2d56af80b203c2b50c21d0639596e7ba965b24862d92afcc03f019557d622296af0de911061e09075007e011ea3e8046887f06ac21f84412bea45446bd47818f020742afacae308830ce40d5844113a256f63158567016612d40e388238ee61ddc3ec88492be9110619c843f0882208c2688add21ab159c0d595bc9047159c0d5882309924354adec3692bf2507414d883d108e422c3ba81d3038e0354055813090474ea441196cf16622ccc349938a888318ac19c843f0ace0ca40d595bd161a1a4c37b88470eea1fe40e396eb0766110458384d11ee156f619c973323761424ade84c90b0e152421455bd871a0b0c18991bb0a121b249b686eb250e0d8c2a490790b0e1254baa476182ae1d840f555b98bf22ae2411d5b9162d10fe21f833915c510fe32484950ad20ca4ade8339087e56ec411862b2e421ee4bab4823892a0d941b4839d15ba18acb908757104619d4325936d0d922c2c4ea80db206910fe19c95bd0c92125419496a12d8a5bdc21f9757939e0e7ab7bc9d705565d5ab62d75b1ed95a8619c832903560d941b4839d2eae5a849b686c92d8a2c1ab50c64b13a25a8457055bd86520ce4bac8f6d2eb6192426884c9092a159c0d5862b2e421dec3dc81d1073e13ecade8add15c22b9433496f6aeb70e3456d57598672192426884c9092a0ca41b28369073a5d5cbaa8adaaeaf2c5cb62c62b0bee5c84b6257558d924db432595bd95c22b9431585f72b7945c64049171207d5d4e28f972eae6306acb9857518abe597288bc55f07a6148c0d081a5028a018cb2e911707ed4ed62af914d107a211cace87f9083e4ed2ba7c0c508d55d361dd852b219e01d420a574b8abe4532ba4c5f90bee334aba3c0c502695d160a293dcab671b6c8f786f88d6b15ac26095b30d69516e15580db28b55d0e1b48d2aae8306ac0e881c52e7f05c4923573d86722b62b9dc4c10b0d5ce62688648ae6f14c42c3573386625ccab9ac3c32b095cce19b8c8287e70fcc40657318ace0712b97c5590af920ae33b882b08f55cb606d85230d7e0db40bd946f03a95cae2fb8f72ae532b942508ae0ae4f196c9b6443f8356158c3db87b92b3a1dbc21f9720ae4b0cc469557238bee471a2c6c4ef0b1a13c221fc43f038d5c863e691252e3e5abc37b571f8ac61bec29e8444ae3b47340e3571b904e2112b8cc5770e614e0e06d84212706071ab8bd37f2e2b593432d5713a24a57bab88c39b0e5d5c3e3498f78ae1b0e6c39a56a18aca02cc15581c72d42209c3b9570b895a1fdab84c5f71f295c0e28c86992e054c36059930d24595c1e0a78ad8ae0b1abc7bc5703835620cab80c32906620ce457756ff8aee1cd2b7ec6991a715bee1b4836d1b2d5be631585230bee5bdeb61941caccb17dcb3256f5866e0cc465156f399960ccc6dc56f19b820ccc66856ef8bf217dc66356ed87665baa3fbc55d076617dc3fb56eb8a32157427056e983020f7ab6ad6d50aa15b9e27f81d0a5031b2c94056e5866e0ca465a56e3854a324ab70c6c9071a4db23fbc5230fed5b7e0c18da287eb0fd4b6ec0630339503e2b1940eadb71a2c3129046adb30f6c262852f277a104c2e896b70e154e1e28c9386adaf1aec0d983770dba4b7442788510f561f5c36a82e10689487e256921ea1ab10e458b8b1d0bee12b486a56bd8c5e3af2910d09f2d7a0f2a3fbc4e10fee417c3e9883124415b56375908306be5b4e31084368fdb12743f656d183660da48a6883d2116567420f904903a54e2e31584210ac64e2aafcc3692bf156e658e95b916355b3e2fb862b0ac65074ada96c3167d43561d990d4ad9b17dc7c856cb87a61f3ab64c8430fae) (ReplayFast.packedGroup 6 0x146434991be889f2f4c22780290c56331a8dfc1452af246fa663c6930c06331c2fc8f952c463e425e9c029089e3592593c6c9071a4db418e928706c51f7e93291fc889f113c01487df17a62c9a94bc3251bdd2f4e5e98db721b70ccc6644bd3a4a633241968dee8fbf1cd432484d100521f7c2918d5e8fbf00a422787350e5e2b7c324849509a21324b618bd32d421f7cb67862b0bee436c0b092972d91436e29490db20725b22b67cded064a36d23efc64909a212540b1955307625b3ca6d87df10864352b67cded065a331ab50c64909921344294925303061b2483b96a1071a4db42f383e720820692b50c64909a25b2c2fb84c92d425bcab64d6c91f295b2e6da8333198d2f4e56f8649092a1344264856317a62f5c31585f708420f4c3e783b12b0a554c0b08163252e5b26b198f90ad87158c294868b0d2a436cac283b12d92058c6da96c31b715b262b18b2516525b0e31585230bee1084b6556b18b9a172c2765693828a4d6ab2ecc9d065a3662ae2c44f2b8956d601d8168889f00a42278d688fdf1fbc3c181ce889f00a4b2e95b5089e06ac8a891750a523592227d5b5035645440148d6506760cd4197965d00521924397849509a2132422796932d6233242fb8335065e5b0cb5d8db9071a1b2421083d326da192c95956c3ad865b3c6f856c388420f4c959864b2dc234fab58cdb52d9e37b2b49c62b1991113eb2e86490992134424a95b50a4e00a422796930bee358cb50c62b0c9212542b3842107a65b0c3e783b12b0a1a2c94a8d4ead2719242688d5e889f149c7198e191c6e17dc1e9844f252a211c3ba87d524d206541fb444f8a521a2c36890db2b0a05141d89269089e0fc2b36c5cd0c8557ae3168f74a61757ac415930b26bd57ae2b395eaacbb00a4b7f8d66abd718c441595e9a39a1bea838c4c320e1576e0148d68ab8b00a456f55b580522e4aad9c6bf1a7d54d69e28e74a8b70c941998cb4a83b167432153ff896e129472953d190a24ed63eb86d4a2134aac8849750a717211c8ad9752a6fb16a4321534ba17211ba98bc69324b149fe26683bb08d148ae8c393d1109d489e423915b0af11a8635092f6a2f315648bc51ef855e0e8a88bc33b191143fe349970aa1ab158c98b508d873e48ac0e34e2782e605ec5884dffa7fe4b726fbc1bb2bb52c761cd8730951317e465b4a5b8652352a528d34b08d100a60148a4d866e32524bbc15f033920c626786489057159405b81c68fef00f404d82812a6a096a3e9cd8701b628d23d6d08d03a51dce0d987ac8ee3157c3b2c69322991d0609b87408eb70ca45c746d38b32009221fc6a9078613d2014c0292e19011e21584c308d900a641586d3008e10fc298802906521d6c5db86930abe453441e884721161fe4890973f2cb91d6e2989101028a157c349965d0fea210c8a6833716d500a63698047087e14c4b99875b00521d942b5858709821dcc0d9836906522ef4a2d89f08ecb5ccc21f86d30eb61dc4b99843f0da61d6c1948765177d1dce02386d32e6610fc3ad8329176d00a601487718c9241fa014c32909a253e401489770ac637fa3add25317351b4e0238567035610fc29897330fa649ac2b594f90b0e125426086d30a321a4c913814522021dc428c86930356489c0a28329148e37846f285f707a6036c88b8171033a4df493f46d38a6215ac2c384c1092a53e4935832903561b4c3b9816322ca1a2c3ad477394a2379caf48e068eb714c42b5858709821254a7c926b0ace0ca43ad877186d2453441e884721161dd4ba0475b948e379c6f08de52aa6148c2fb83d301b60ec441894db0a0249fa369c56724a64da48808063028a5cc43b687710ee61dbc3bb908b247e1d6c3dc88490fee0da48a69121073e1b4c36884ff05560fdc53447f794b6389c15590fe8fa7159c19481ab087e14c43e985190d26489c0a291010fee2a2452695bd2b8a291cb6895b514952a261948a8921aa0cdc6554a8986522c723fbc43f0a621f4c28c86930356489c0a291010ace0ca424a8a89149a56f43fb84c52b8929366f18a4d06d2453415591ee8f7b1ef41cf47f78d2656f43fb8a4a9513125429885190d2606ac913814522020ca426884c915122c7619b8cb095131a4c3fb8de1271637da3e9c329035610fcb9987d3151227846ff95bd14a11d96298856902c61d92544c567065225dc3248de721aa37fa4bbc4d1099200a46f38dff1bf25be470340298a62064416d856902c659c42788603001a41d4a3e86a105b200a23e9c43f0a625ccc9299101028a5cc43bb884912ee06ac3e98d7a92ef4da4929807f1f1d1f4e2b3941d2b7a296a023c43f2e66011c1948b8f23f62e82023c0470d26146421f853103560ca491381450fa649ac88083370c065cac65747d3887e011c0d5832909ba1a4c3e985310a32489c0a291011eea0cdc3158cb092e318b475e47d3ac463de2023c0471639113e3e98772808f5ccc21f839b0c9215a40b18a890e5e55ecaa986eb089e15440de864902c6554c22d85310ad2132c26084cf24a6073419493b50342060402380f312e25a4c4bb85f701b63bf29dac64902c6554c22d84cf24a615a42988867008e06040d0507f86522efa58ec43f2e660ca46c791fb1a8d2a2621f973313c3058c32485690a621d96aa984f10ba259b40ce45b784a60d82014cf651cfe)) (q (ReplayFast.packedGroup 6 0x38ec2b685310e4a161c71f849509921aec71b83d30ca257ec97a43eba22e0fac298933f089e1c942b68587092a13241ef8cd12c3a37d49cc832d1be137d61968df499a34cfc71c911707be113c1f5856d0a621c942c38495099233442fb93991c824da48808063028a4fea668ce4919a2390c88085fd07a6051493143eba67e38e45dc83df07d636f472286992e154cfe1ef844f267e15b4ad956dd8302462ab0ec523195a05ecbb14e39889e0f7c88b8bb91c72436c88b852d2c3a0f7cb6e87330c9212542648d6b2732358abbac3e10a215b7622783df17721c946b3561d889e0f7c2b8933f2b6741e46af4e398a5a15c48fb8dbd1b6e1c9483c86491b8236d424a84c9273236e25dccbb90aee4cfc1f5911707be56ccb0e8e3917aa447688e9028ac3b0f7c88b857707d64cfc5dc95b32c3a3592ad9c51f1b6e36ec2558557256e0ecc2bd8145101a48fcb6e8c9c977315dc1f583df2eea2ee494b8db69773147c2ab8577267e12ac2bd977707be5dd440687d710161dbc5dc81ab0bee56ccbb64bb9864a2ee2bbbc3df0aee0fac6965773aee62ee2bbac3df222e15dc99f97410a5a060c28f86c90a220f442fb977517aa156c2be880d096e4daabbac51f0956155c2bd880d26d748fc296936b07ed5dbe2f18600aba71434ae9804308294cfebb883df222e4cfc03f8d5ea67f4cfc1ef8d60a67f445c0ce81450aae147c1ef9379172537ce99e857a87d70fac3994ccd8a0e4cfa1f5d7712ed20fa488b844f23ee0f7c1f5832d1be601e41e48cc9199a3e163018f849be7445c22791f707be332466696a1256d0faebb7855b2ed2148c2be880d247e445c22791f707be0fac6f98def256e0ecc2558145195a5b762fe96dd07f10faebb7855b2ed2148c2be880d247e113c1f4911723ee0f7c0c186c92eea018c30197771c725d24baf83f707f20f4427f84fd0a220fac0cd84df1e295dde29184ab0bee0fe41d98d64aeeb156c291857d10161dbc88b969303395dbebb49117089e0f7cbb75773865a2db2bb7d1f72ede0674031852307d25d7c2fb8bd5290a203491f83f907662f62bb7c14517aa4adc5ec5769aed25dbc19683df19115dbe88b807f0a664da4bb7577187be359abb7c3df1a7d5db636a82ed03895dae05581c0aec7334466586bb2ec55da61ef8d5ea22f0f7c88b8adeaecf02740685765829e4ada88bc3df222d5d8e86e83d30a061fa2bb0c4f109ea14ac84f575f896e12c471943cf8b9a0f3abaec29d2cf95d6e1358f50aeb30cbc656575787be2e4abaac06307ed55460219550a9c712dca715747896e16026ffc82f1bfe20daa71c80929c50f7e1ef83e92e455d062bb8732a49717dc925573f828a455a9bac4ef254213c299bc3d329c620243f293368f774dd43dd40478ae6031431f8046ae7b4bdcb73d0370e1541fe198973c9bef12dc7c443df87be113c2b696eb0a62161c264849520f21c94a7c8df703560cdc66e8cd519a61aec1b886510e2a214c42a87eb21fa5b9c8c24df7866e2dba1efc3df0e650e5e1cb8f6c978b05646fb43dfae7e41fcb759729178a5d041ef8d8b2e0634dab72c12b026a131c07d43df889e0f7cb725741a3f65b92b9fcb9d20ff5bacb94973f00fe41fab9fd6eb2e5257143ad572d82f60db40ea56df8a66058422053af86622e32593c33317190f7e0c1838d0d92379c9b685332aca1b948fc8571219a0f7ca6b926f07ba430c30c8b27059a16ba9aad21109e137fe89b915b1bfd45760c186c9071a379c9b686e50ae214b4ab285112186179c1f384850aa143c6165816c9bcf07cc0f7831c9797327c7c44477825604d406a849508ed2f16b759729178a2f2c0d9807f089e57146f383292dbe46e40ce91f702e2051470591210ac243c26f3c32917812f2e299807f26d20ca46f44bc5add65ca403f844f1796379c5e2907fad424f725e2d5c50a3e01fc5e2855520fe47dc8ae4bc58afa206440493af1789379eae28de7233e2024845902d1a79379e5e893e7176d2f2eb75807f089e2f2c6f3935522bb0cc428f915d0ab60ca45d1515d86d206cc2be87791012202c845876f266a074c5d180d522b94d568fb8329237205c4890908b1012467c8148bbe9bcf5714b754bcb8662113cb75972d0a3e14cc03f973f23ee4d54ba084cd17962024405908b20be379c2aa91b9033a14340a2932e9797467c8148bcaae832f24b988de2a6ab5bacb96853300fe4d540a2832927ba2eda9aac51f0aae15f4404908b089e1b7c9aa819f02e25d040e881ab16d60cb45db57418a3e155c2be880f104e0d941b687231956192c25882a69bcf2f2c8168de6ae7f365c5d29731a05a45248cf572d8a6601fc0c1819f028a4f745c856df86520cc4b6f91b8ae530cdc64557219d2219dab86c6a72d7d5be634596beade70cdc64956f18d3a1a22891c80f2246209c3688678add70ce4b68c337156545762ad915d073d5b3e06a904c854f17e41538676ad9307cc0f88358abb71334ba351db8d4e476a8aec29b22b9113e22795daad87018cb50c1450339571603f853326d1333e66783331b794e1ea7c8d6687d7146436a9387105e20dc3fe915b07d615ea227c44f2b8a53e439a43f5a47e1f5c29186d509fa0fd28dfc6d50d765bc2663c80b17a71dbc9ad444f80523584ae28bd30d26331cb85844e998f158c03f862b033a) (q (ReplayFast.packedGroup 6 0x595617b967ea9a7012401380ff00dd41f683e80412caa082c14a85950142097a763d4d31d8d51d637596d48a4b51d4a70818903c5064e29284ff03260fda8c7c52d231d11062958440af7f2b24bdec33b19015eee30f825caf734ec489c95a6af6f1f9489b8478af6b157cb0a56f98eda20f49349295028a5be2bd9d0292f63414494a46138c2e184c1af57af8916123c1f180f0af5b17a415797aba122004c10e57a9811a02e2bd3c055010d5e9679982431e79534ebd294d304de3b7abd2c27504e23b42763cfb71d8e534abd1c235047a3d7abd0d0df27195e7e30f8258af3b05fc8314b6d8fca422c5b650ad897e42b2bbfc557096615fa9abc55726ad43de87b95a6ab6304f40b34cd1897233423f7c39b07bd1c5e364872288f311ec23c84fd25e511f607595b10a8a1524246850d03b5075625384f710125dfc3f741d383aa074c27f85010a7e150423e91a30e2d5e6e0bf81e08b63009c2d8844307de0ed2755c1551d5520ce0d88832a3eb47d40da9594af33185c86b579785fe42542795149a66a4524ba957958ab6201abc9d18719f95e46189978f862e5e363659786af1705149dcd3b905f95e1ea8a81a4944b1ca45128d0ea30f0cb46404d078306418c03e88289a0b1a4c8814d03828a065498a4a258e56343429886bb230e34243248495144a49ac2608d031a0e17dc98483d3270a2142512c72b1a1a461c68497871a0a18ac5be86471a0a468451251878e5634342af85310d26474428c81452b4633f48c38c0b2f1305fc0d051878d760de48c3958b10a218ac3eb8d050daa49ac2fb8d02af0f192441884c91a0a498468351a1819e4682bc2c6511dfd59be189859f0d8a59babc1c18d062d58560a79154abdb06cc1b481d2a5eb0dc4af64e4382e21434b0a4e2b9c560ddc1b48e429c57386c1b88e2a89ef1f9484592f4854b0a949db444f8efe113c3f584f708f51fbe2bf85810a6e1fba93ec5590afd14ee93e88090a755e0640591252ef715649bc41438376050a9c3c515270d1a263628688ac63147cb1853f58a2e4fd2ae1c5332b8506160da8184a8371884a0d53858a464e129b0c52326c14e6624d9398a68712a49a154e98ac253a2a3cc02128f1472629191c8a59f145c967535d8a464d723b4c51b0ed159b6b368468ac371564b0d972ea64b0aa42fd811307ee03541e884fd264a124ab25c55928854c0e06d8d88a09f06cc89b908b0dba413a29dc0db094e5dec2c0853b0a6e13dc0e993032c951fbe27d87eeaeff14ec2bf47ef81b61fbc23c52a381b6129cbbd857f06ca2024391908b0fca192c95147bd8f7a2052bbec4a724f95dee253857f24fa2022bbcc5fb2b3d3b1e1398ec6aeef1a6cb2d5773901215fa50eca1d00d2335a9a6d405269a1c2abb8c6e506bd5da61d783ab08dd5d8e36c86faab271c5427e9592aebb1a2c4094df5896e37d2aa4c52102e60de436093bf2a9214ec81f527d8fca422c06d81d503a613fc93e525195e60c945824dff8a3e37fa8dfc68b237d45c6aa481730a3e1aec9289170ac27131cb09526d876649b2a27c533289e068ababc55923954ee69dc82f8ae1712f42c0567d896e12f452f561d8bee19cab04c46f08d610ac26c55fba01e3f6c1338fea82870b2c0a155b383e65822a73c42b091d521e31f870aa887414437d4da19b42383434c8da4a70f155427053798db64dde31686faa673129c06d87e52116150429e9338a6d70f14277533f8d2a34aa999c0db26654cc63258674a5474a8c2539330a5eb036c97a532f854659f2966c06925994b8632592e0a5eb4cc4951c4ff08f546d63169167854619e28afd1b50da938fe34986d49bef10ac25f936499a301a40894ccf894e155c2bd880921161f945d34bb9a0d215425d3c42116db036c99c444f8efe422c3f58809290d0fd62fc975c87d70cbc65843df87be445c1f594f916da333c1fa932f00c62db4bb4852307d20fac1ef86030bee12dc2278e3f223a3592227cdbb205237dc40684c3247e48a46dc43f5aed20f7c5d383f5028a4bd4bb943f587be445c1f5844f0ae65da42918ba70a5a4594277868b076217dc1fa9772974f445c5b697690a460faca7c83df030617dc5d38bb907be38fa5d3c5f70306148c5d38bb9896e156c2bd8733101a1b245dc43f587ea156ca2143f3893e0fcca734cc78ab6331c2bd4bb98a4614b48b3936a96db445c1f594f907be359c668806316da0facbb4852307d20f7c5dc86030bee156c2be880d247e12dc7c49229098637c41968cca99a3445c1f594f92ee2445cbb48523177206ac2ad857d10161dbc908819c97732db41ef977296db445c1f594f907be359c88b932f00c6060c22791f72ed2148c1f483eb0ae653e41ef8b6d0ab615f4406923f0e661b24aeb8cd11772125426185f72452358a5dcc07914a20ebc2a6842f177246c40cd92a299a3156c2be880b0ede06ac8af4b6da22e4cbc03c8063089e0fac8fb97690a460fa42b983df17b22db42aa85fd096e15e4406923f24520fdc5eb83d109863342997d11707d60f7c9c39757222e06740a2976925eb148c2ad9378a36747ec3994e498bee567a722c55b26ee540a720d1b309c938fe1998b6c9c73417c9974df5894a38d2668c42b14a2045c2464bb9a6d2440403c807302b2009421780bd14a10fae88b83df089e2ee499f852307d6) (ReplayFast.packedGroup 6 0x86ca9096a6b02b15bc1dd8466b0270b0c1bf918106b20becc08d09907451f0e2fc87c2b01f03fc0cb580d89ae458c26c56fd802e007407a541dadfa5072c05c5f71bf56026222866107e1601e0c1831b034a0684bdfc0552a2d28060148a00a0334064680829d05462852a0ed41d186d5bf634a869918f15b7675980ff1cf95b0602e8226a83b1a4c619484d830221327d1c26d1f45502e2c9941ca7e75914964500da01a28c29d2d6c12dfa3632184c341061234f2815c17d2db9403634993f29a17342c512d7bf144a47ca7e4cfc92056400433090029f934014804866d20193ea67d4940b274a3f227d4cfa91f6e099c7d2580581d65372c01c1c323b202b41ec58018d264a54932d2652ea14ac60bf81a52b2a047495857ffabfa3562bfec1b703b55fee35d93d12c315fe611d822f1f3d5fde1a68588afeb04fc80f837f05ad01de03b807d2c570094861962aa437158490d57c5895213daa7dc5bd04ea53eaacbc17f2b2d4e8632897c526111f8e2b380b32ec6211c3ba87e32742071abf9c65109521b649528821230b1f9489b918509fa1c3abf8c6bb12b55fbe0c18316afdb15acb9d53778ace4ddabf5c03502d95fa688595acafcf0a6c1d154858a0e5f42828d05129094f1e0a693c6afcb1b741ba95cf8576573c91c435b8db60d6a96ac51f25a91eee3dd839eafc71304a7357e18a625f7ebef979a80bf017c10e57dfafa207723d7c6db0f5d5f76bdb8808a32f147c8cb95a6afb7060403b9062a75b4eb439157d9a2b6467a1f9c51d07a60fcabebc56920ea59c205fc0bf018e0092beac499290a4d5c40453a78e2e1b247de831c8e7b0e949d341e78e7a079abced63509ea13c4232852b26452b062f2881c886b10d4311854f015129a678882ed1ef128765608a1d00da019c5344ac195822cca322c2610c895b962ca8600abb73db41a08f50aadb09841584ff583063eee29992809e4317240fec5e50c01013602681fc85df032404c81da85cf004c005808484433cd47ad82211e890b961728f1b1f760b9c7d742e585de3c841728f2885df0bbc1718ff48cfb004c0058080860b19f40f5404b860a012aa88c533219e009403b8414a6e3010c23452d782fe0694aca90dd823e06d40ed465583161b24987831b0caa20723f3c62b0ace1b6486e883f0fcd2e9e3f2908b03562e9a23ec4c908f94b2e0c080e703b5429e03f85330ade0eec87384cd2dbe10540ad90cf017a4b5a6e2c1a126e20672670c2f5203d310e218849297c7005400d80f4977b339467091d119cd2d5609e81be879f0abc03f906302fa5f540c0956f2bbe04ac0c1979d033a429caed96e50016027c050816d07460a3c14a82f104020f3cab696510e4e1c04a8844778a3e01fc15795db214e5f54ab791b9030205f4aef8bbb026a131c24a812b01aa060c0bf817108ee15ec40487e516aa4d1c06a8bf5065a310c620942f0ca21c9c6254b55977a2d341968b54977b03545c786bf065a1c9c6e24bbb8aaa155c2ad8be288ef147c1578135092a15ec5dd84770dfb31241968c0688ef04d424a851f0af620343eb88090fca1bf419685f91886311423b8c408dfb147c2bd880b224a300c41986930df92eee28f82af025603542bb95c7101a1f5cbeb88090fca0abc09580d52fb22da45de8bbb177e17e423bc4210d264b2c23b57d99012422cb6a832d2cc62daabebcb79065a2f0a419cc070c56300234dc69b106555b603f86012ad9429e85397d583da07bc2d1859b00fe0abc300822711b9429eab7807f2506429caef818123715f262ad95030ede202c2bf57a381ce0174aec53478356147c2ad9346a14f429c03f82af026a134424a812b01aa418c0ce979d02e2060c0a281632cc6552cbd197c92fa70c945c657c9af4a331e28f8cc6af4b356469b912b1b215e8e6a48b8f2b8f147c960554b98260c9460850f98356552a853c07f055e04d4263812b0ae25b7c831819d2f3a0e8c0c0818301f61c9ca7280a3135a0e626e2c51f02f637149608b7a9b8b147c1bc95af16e6571c5b84da180fe0672651d77f0b1f52bc088424baf465e92025d0bb0f42012c2c781ea8423092c853821092c71aec35f8da691675f2438697d3171a22cc28f856726a205142be895fa0a649a24adc51f0bee15e44abd0f90da922ce6e28727116636941968ca691671c34be988b31b8a1c9c92c86931b420cb465148b382fe0e240ee854f0e46152487494470e4e1ca429696010a22122485a85e7219e166c2d485ad12be22cc4b1895b0d5a524428f84a522c6218482a8956afa734dc3948d3aafa306940d08051006a5392369c1ed0da6082abe7c0370b92082abe4c7271a7137168a381b52b5205fc1c281b703c25a1c02c81ef2f925f3401297cf006a06942988d372b52451c0bf8385036e06d40f0968700b207bcbe497cd004a5f3c021803b028a341c2a685492fa234c4237862507460a6cbe98baf1b8a156c72457d38aaa392469757d19a6a4adc697516f88d211bc8b787230e593fb61d98fecaf9f451c0da817f070a0784ad4968726a20c5c16b859f10395f362d5801105ae05b4be5d351062d5f260bf838503c2451c0da95a92d0e016429697c7a1be0872b00c52d02c25802be2d1a308f55f0e0618134af8305fc89e81db026606d48d856d5836605ec1b981d6a0ab158c05990551ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x2b86033806b15c14bc6955869325e15e8e0b191c2ad4f1b7496e91392911573eae78a268fbb2b6c3ee8aeca5ef0cbc6a647ddaf2a2a12389ca292f2a27b2190c14f029a34d2156c7dd055a0c841c296a6855b11f497b832101fa0e041c2838906ca0e6c32e97a31a7a35346a286dd0ca21c4c42783a1171e44943d5856703624ddc1a38fe90f96183c04a833b05595e8e1978320a5ef0c843ee838525ee5a9e1978d48a5ef0e14395920b9a9635be1968c9486431f741908ae91ade41f63958aea9adf0e241908aed07022b743ee8ae9070a2b6c91c884f224a2a1494a95ad0d262b8c4188ae691bb15dc39647dd87021f74190838911ba24be1978aec91bb0cb4643979516c9201e912920a8fbb0c841c28adb071235341c08d3d0dba0d9496e885522b620445c7432187020e141c48365125e0c846b7880711ba34f46a6891f0dba1aec28c91f50a621f746a448dd9ade24bc1c0836511ba155428a907d25ee4ac61968c86a0fb0e2449bc32d192d237646e891b865a324a46ec80702fe0e141c485312d2a41f2403c38512360cb446e432187020e1419087f19a7a0c946954321925e0e141c483650642353469486dd171e1fc48fe432186420c9448b880720fa34da403c92f064a2e342b08389100e34ea190c385064124be49b817f227a0e041c2838906ca35bc497851d2562351c6c78d570d821b74425855b17354ac60bf913d07020e141c483650a5a06840b192b1106a0c8648d88dd0642244a958c91f124e253445895cf122d24be8dc892f126220d46b8493782fe4ac48dc8936a5634ac40bf913d070a24fc4a18d731b1648ec299807f29ae056c86797a300494ac60bf913d256224fc4a188351b155656ae78d36a5630fa449bc389070a05fc298969508fa0694039907d0b4616b449b83e70d9a41da83ec17f29ea14c4958817f0a62069403c94f50e5653e41c097dd23ea045c83e86471a1608147634d6fad4e56540bf91b9096e12946b75595892a05fc1c480eb03b615340da848d091e14141d683e12b2a16a432c56a7892a5a9c23e80eb127e250c1d097c0ad4f05fc8dc96a71ae612846c256a7892a05fc8dc83890c9253e439594f5028a5a9c6c08d7f23a235eac3ac32d171d61ce78881951cfd61c69f7825b0b4a0b52c37c68505a95f7696b92b12f81573e0d886dd2b9d44ce89b876f23fe44caa36c6512309176e25286512fb908462ed82108dc30f4c250865128da4baa34fc69f0dc11dce36e8772b0db17dc7c9586ba9ba3ef4c1858698c4a4c42c2dd85b2efd414e059977f20a60702c33c16309e55e3e161978f2301484e1c19212a24315f427d9120ab2712a4c334f67a26e1f9432884a92b253cde79b8f66b0cf0dc40e95865893618ac36c97630ca2461441e57f38db21084bf99308b0c71a2c8c755d3ae72574aa0ad4152b59574e935853109a201fc0d295d3033961860a29800afe71f2c427546b86d643da0e9c65108f2036c0e947e38c5612d43f152efa6121084328946b2fe6214c08092eeb0bf053c8e8585d83562e9e5d391d8af430f24968819c9d4b02cc7525403a8fa500a98cc069263142fe85f97a0a34303f48d050ef83564d6c87781d0b0b7414c9165853a41e614c3bd41a7834e0d8a670c68319c13cc67a4823d1e6161662cf86cb05ae0c5a983c035260d615e1c3831a9d275fe47495855839e202427d857ab0a71dbc91643c980860f22c28c4592739613e10d951d04321684004841ca233007c01181bf2775409e036814f22310f0629584ed09e20f04813584da95651fc10256158ac2585224ec5650939612e0b681672eb714b427656418c4a5d6c79a983f1ea2099c7ad96411ef20984a9886d11ee5012e09b804ab093004c06458479b8a0222c1fd83f1d696116bad8f74b087033c75a49dd9ea209a479a40b593ba02d405b89ca93bb27740588a8eb0831b447c8583f9eea09b47a8583db06e60ee7ad8eb504ca3d42c1cc2610c8d60de13080ce9e9f60dc139826d1e9d60de7ab82651ec13ac67598ebd04ce3ac23e4c55b036202c4a4f857e88f31e0c42b877f0fd6036c3288478876f17041db87c903c960d64269516aed70514bb5547f808a51fac19c68505ad60c61c5854f261d4ab69568510b05f1b2418d582d87a6128c23d57ddafba1e7ac15cd9f247236ba97bc6c128a90a96a5782a48f03147c35d853d0a6e212a388c019003e03d2280c1ab0f020e7c28087b70f7244dc3b791ff0e211b8637092f6a5e74bcc23a4175829e138a024c04902ea065ac14c6932221499e93386faa81f20ac2a0940ea57714fc95d5827828a1102c12c0130195608e2b0814f03850dee39d87b106f5608625192d28fdb159405987eca62b4c540a281970da2064ac0fc5710aa11d4e8e6880081c31cec3a980e0afaf018c832574d8a62058cbeb819cae9747340e450dd82fe44f486e91b0a707163c2bf45438db61a4c2a188472e9512760d580b3093a4e0a5d3cba70ed959a60b881a08fe359a43f8527f877a15342a484cd21ce49fc853813d2b6202f4ba691e6877b15342a484cd077a030c23444258ae618fc212581d8ae650eac0dc4830cb9449e39291270cb942a62e9835905e642a2bf0c17f2fc15dbe2e4976eacab174cb2a44038a22100c0d2581983e607bc189581783721bac1c7835ead4f12b424d8d6eaa43) (ReplayFast.packedGroup 6 0x6234bdc89aa936f0ca436a83310d76259cc46894e91ab0044011801f003220bc41b913722b6569c8cf88cd116a623418f95ca915b51641a1849f23ee24ac46a833112c1127e49588d528b20d0c4a189350a3e12942c0880b0ede11cc0a283391102156c8ab4473867215c41d584f50d4e0cc4447434391aa0d0c4db84d32d2224c41d585f7202224cc1d9893a86872354399892b11aa51642b983431376268c2fb83ab00220ebc011801f00321b7c9dd88c50352467c2ad880b0ede071cab89310868724c446a892b28b258c4b4889352ab660242aa849f0af62024407882728be620489b95a7126a15cc19f83ab075e169c2d58023003e17dcab8846f08ce0314093811b119a22b412e86df054262249dd91bd1f963c1416c81a908e63f7c1a187b4aae3189431f95712b3d62062b983ab00220ebc00f84d93101517e49588d528b224d4c04849f2c6215ec40491372b4e15cc19f83af0046007c46681bf28bd602646a88c8aab7516449588d5128615840d88573126a127caad80ab2ed2189431f8e492ae30a844835337894a1e7c406923f10161f342aa851d07a610841d99809266d516639a88d5ad2224ac49a83ab0022008cc4a88d50e4a627c26e95532b0a059c17b82db31360ce40d883ab2ae2228c7da8fff0ace00c42e08337282a51641dc589f8e4a5a442d585990d560ce4ab8889f114662763498f94b1370ce444058998756004401195532b0a625e353816691ab1c94ae788d4a82b1b6c210941491ab0eb4298955911aa0ca44b948d5875a14c4aac87250a4617dcc4b88d51275625e392894691ab14c40088023003e006436d86930abe495435b86bf0052579c0bf88d4b12b169c2d08657126a624ec4986511eed624e4d585f72d223dca8dec4a1237962467c98efd0ca2036c43f56ad87be233a886d5a7109e44941d580110046007c00c910d0ac643ccb5688c4b11f15bcabd588d875a14b4aac588b8ae213bac44c5a70b42196cc185887829e6002c42d553280a561292ac6f9224a4952c41c3ab00220ebc00f856b09961cbcc40c46908ce18fc06453438952148c2fb83d3268561fe058949eb0fb053c49d52c38a2a4b0ac3bc8a300d2269a9abc1b32c753a960d981b1114d1d364da9877119a06c49ab40b981b63a92047c6db0ace39d493486fb0056023c05c874d2a4961de36e86db1391619e3729844b0c714b4277584583724eeac14c51f30515f4e00880232b46604c0b655cf8ad255eaacac52d30cd52be2d0801904394d8ec228f34a49b062caf3507d8a3a4932668c58f0af529cea578cd08f631cec3d8484b86660cd456347f18ae213b23c3c0b7016229ca128c37d0f0e09423eec6c90e651c4e408814d26c50ab615686f3125e0e2439642ada0fa24bc42582ad07020e141c483650e2647dc3ee8d491ab2364caca8b9c8fbb1fc43ee97d31452573c51b57d38ab6147c25e857b101244dc96f973a8fbb5f4c5c74713b0c61c4c3ee8adc8e270d9489c871325ed44e61978d3c8e274b7c89c8712b0c73524a06c32f15d1212e1568381070a0e241b28d5b1b22365451a940d0dba147c25e884b0ab62e7a83ec385071241f4b9d57c199fa59ce25e87c8a27344e4811507d925e59cc1c0838520fa4ac469e56738a3e14646c5507d86ca4b7c42a915b125e0ab483e8d8b2e1628c283ec2ad070a41f4514920b865a283283ec36525be21548ad892f070a482c3cf907d0ac22e72905c4bd123541f61b292df10aa456c49783850af6246e48d8d488ebf0f4c1ea875e925f0e14395892f241535b61978aea925f24bc395907d30ee0ab41c283891ada192424a84c52ce65f0451b8d811b1218ac2b18421174206c498657c18c921314be0832f1a8649846a256738c9214bc0bf933b2f461004203967321995f06571926115c935b61c283891ada5cee49b8d4c9adb61dc83e83652556213c8928d6d0abe4bc4349958b0c562e5a6b6d5ad1af524be83e892f30ee0e241b28d771ada4b7c42791250e5656b46ba507d925e49ac83e872b1ae941f61b29877125e0e249358d7720fa35c49788b94a0fb0d94c3b892f071249ac6bb92df226e5be45ca492f871224bcc31987720fa2bb40bf872b1b2a2e84c0091ad828a53d283ec38507124bdc497d863070a0d94497872b1a964aac35d91ad1c7d24be19798772472214491f884f20be618c28b892f055a0e241b2987d0bee41f40bf872b0a6253d499d8a35028a018c25d93f52f8248a42b5973b1b0d61f6c3b923910a21f5c36098631c7f145c2fb8e3ea6874d0c9145863925e61dc2bb838507120d946a38d8f0dba48e4197884f15ce1dbc3d5912502fe1cac6c68b9b0362159c9bb86fb068e342c312824929ea05140e483a101560a52497c3850712618c6a6892f070a0e246a6817f29ea058cc3dc3251a75618e395856930ee0e14c3d8d4b0d8248e429185f710a21f5c192832f0daa34e4c318aeab0f70ab41c283650c92125429492ab0a461aec2fb88510fae48fc36a868b2b0a0ec41fc8063267661ec56d8069145161ee1969879865e2acac3bc381070a0e241b28d3d1aba1b043958d5b255221443eb98771aa217dc291832f064a1b5456e8d2b0d2605fcbd18d56b0ef49ac6a9862b0ac6562c3498d570c9249842628d54afbb040473957c19b0235ec8848d7e95c32b8455980691915)) (q (ReplayFast.packedGroup 6 0x147c2bd880b224a06c436d9379118a3c4c37d888910b218940629768868724d4460855b0a3e12942bd8809226e231c405912511960d0c4e4874d252a623c4644343919623041d68343311e11dc2999559121a0cb4481490d9d4a25fa481c903262e23e223bc93511821294465834308ee623c2bb969109b240042fb89a7262e268a23bd57d2d2223c47b94343919624d404588c10686243446588c10ab624d428f84a50af6202c892876f0aee11da1a1c8cb1182156c49a808b0a3e12942bd880b224a1dbc2bb988d068611de26b913f232d0d0e29685990b4e19047ba834308ee242a486c51f121a3d9c9a1490d8ab6147c252857b10161dbc0d889b3137e4cdc41589a708ee24328cbc1b1232e55ec8de922d13664d0e98b89aea37b21ecad68876a32f15dc2ba988d0a5a0d0e2ad81b1075607140a284f306861a2c35f925912b6269a89fc53307560eb48cb48cb81161c9c46089350ab6147c252857b101244dc4a688c78dba4bf2462c811237a202a460c943011624d40088023003e00649a288c7227e149c9a188c531321ca446583ab2b0a1a2c2b48529119a1aec98488510fae161c93086d51186132c460534381164d149a194590e5626faa2cd343126a022c9a288c7227e6264a1dc33b12054d0e49a934526861ca404553438db606c41d59343282b554cac293bb828a1a2c45653438ace270c98497f3109e26bc2b591bc918f1cacae788c7137e06c42b387291386194498497f310a2214c4d7923f0fd6209ca7c926b14624d0c4d1513f8756227c44095532b0a62640d881450d16228c94a8567227d4d160458935268a505436d86932776220494a883d226e4bf439488a4a77713742d58599282a1bcc3558693011624d42d385a1310e1ca49dd541580221374011934502d2022ca0a943b1146053c39489350b4e168432b89c90ca23c5aa1dc72b0115505639588caa68b022c39593450ac2157c465534581164d1439593c58b4e16ac2d0859912894d1626e85ab0b32022c39586ab126a4d143948693126a169c2d093bb8cae23343288f9aa68b1a4c36d85ab0e5614c419f85a70362600494a9415028a20f4ad1913725fa1ca437889b52d2a15ac0bf9118a623119c234930f818a190a8dec56707560ebc3b79125038e61a437d510d865e25d287bc145029e439c4df4fdf867623ca7b3c1b10db65f52789c55b0a3e15ec40591250ede0eac1d786db20aa39d444e86fb015615bc9a2449f8a5615c41d580110046127c2774ea5a62e25e2486cd0d262e24324dbc389251126c60a78f1291e317dc2fc88f087df036c1f78874920f227c34988a29193270c34989c8914f1a4c4d34343875613bc27985710d1649644bf431f8d264952045c343125624d40088023075a007c00c831f1192241c25289b12b96022c44085332ab25ee4466408b8022008c49a892b06860c7c4648907003e006425289b12b96147c1d685812f72202440588cd21164494364808b114e062c86688c50aaa1d9446586df136d26c619688aa920f467c405876f120e493cab7888c920f24ec2ad81b1233e202c3b781c5028a0eac29584ef09e615c43459259128d23261a1831f2b02250a43cc4211361150e0bf91b8863f0d0c4958935120e0c7c2a181b1119221e42978f671d4a0ce442c4f6790fe620c36e95a72b9a21da752d565065221aa464c8c905560ce4a3588a1138e14ccab290f6919314bc2a181b10ac20aac8de833911923a947b380b31f9642341b3897e9ecf0ca44ba4ea5855651ac7ef8fcb1212559444e48c98022007c15591bd019651ac392890901663ad22a1c8c910b60044011801f003246f446184210aba3d9c465910d0a8623340d48ea506520e2cae54f6789521c94466836b1ece194441087c311550c7e483892b063e231c464930f2b9e626a987c3ab2b0a1a9c45ac33111690c7e4838343125624d418f8a3113760aaca3589c3237a26bc7e58725137d46f629783ab075a132c8cbd59108253f2e2b381b128290c7e495831f0e6a0eacaa995852b9e051434588ad0672228a18fc3431256241c008852b075615c4277802309da1a9c0b3801f1f960c7c4e3887f1212620c05980cb1d6943de194897c9f970dac19890f70556218a18fc3ad0e4a55644b0831f12f924264e398831b01241e1a1892b126a0eac4848fcb233e156c405876f22ae05148de89070a56622a483d1bd0de606c42ad919f10161dbc0e3919714620ce448351bd8ab6467c405876f22ae0514892893b03620eac29590e709e61a2c94a887b245a26ca7e5c51f118e216c29584a52e165ee440588cd224a3f2c46595ad0ab24534345916311853f2e1d5801100460eb400f80190ae213bc27686a70652059caac95ca921324ac1a189350022008c00f80190aaa242442d84a5232e15fc466880b224a1d9446586df1f960ca4ae54fcb8d9224d42aa92a3114e26dea3d930e921315541d681b1233e465c98b880b0ede493c0e38329120e216443f8fcb10d5241e0558329075a129c3e480b312123f7c48389b71b023f2c44e49b787560ebc4db943a9fbf0eb44e488a31f9714ccaac49b78ae6251a484c3ab075e25fc4ba981d121123569e2924e915b159c93487771092453224fd89709d90d0e49a892b28b20d0c2b883ab093e14b48fb84ed0d1622b428f84a511aa0ca44db85f712e6) (q (ReplayFast.packedGroup 6 0x21ec06d87291392195cbc2486f8e5224d408f890d017222c43be886f0d26169c2d085990cae49ac7cd853b0c8218ac7cc486fab020eacac281ab137e28c4254886f12f21ca4be989c3113e11e4b1d486f8356225a3bec3ab2b0a047c45881ab0172243449a886f2fa61df44df8979112f45fc39489c28efb0eacac288b1121a24d408f80b910de5f4c28c889707a622644bf86bf02f6140c3be920f0e52272244cc6930e5224d42d385a10cae55747cd48978356269c4b9872922fe26aa437c3ab2b0a0044011816910de226c45389a3029e3c62437c3ab2b0a21bc44b93a90022008c0b496910bee128444c89af113e05cc45193191461228e2d385991195226634988a3029e3c5244bd6912e1121be1d5958510de225c44f833512ba604c4cf489787560ecc7c3486f8022008c0b483ab10de1a4c1d989b1114521be21c85a70b3226fc32096912325216e05c872c8a7719444da436d89464c6a05cc90d10b61c9c05c811f126a0f7c1b6899b117e21cc28f81d501b64b04325817b2dc225ba1b6c90d10b61c9c05c811f0b4e0f7c49a85a110be12a432d96e1128614ec1b6891e90b724d408f80b90b4e168432b88b1129a250c32880110046147c8ce81d510121f9489b86e110be24c4ab7849f120502e62d385a10e4a195c05c811f039a24d400f80190e56267432883df01e621cc06d8efe8173047c49a80b9073623341ef959310b502e608f839b0b4e168432b8577039a24d4008801f00320f7c079886f3106032c44b887f0172242244bd59310bd21be1cd83df2d2262442fb89ab2b2621d227bc0b102210c9e48f93e71299047e0458327023e225c19d88e8864f13dc467912f119e06e400f8019064e22d4437811f11310c9e49a88cf064e143cac0947b22d6624a45ac0f5287d21be46781b9135a5c4446783270a1e169c2d0838f2e4d0c9e467811f064e44b444c4327864e047e467817f023e21bc27b8531225e5a5227bc4f7128521be467925b023f233c0bf84f70116169c2cc89890a62579c45a8981023e0ca48d4411f8116264449a811f0ada15ac78b8984823f24d404589910ca2169c2d0865702fe14c4af385ab0d9a161c08f886f2201047e0bf8531003e00640ed80f5023e4cea437c86f13065a44c3647e98fd22144370486fa0f249ac437928511763afa45ac17f0a62579c2d585a10e521cac4c886cd131e573cad18987028a474227bc8cf116a022c27b95a9124d13de04584f7124d266627682f709dd23ce17882f309e922e6b4b888982ce13d23a6cec7190113de1c0801f0032514427b80f48e23605c39644f789ee0e04a2880d50e221d348a985771103169c2d097270e591d3649a83af2b321c9c5dd955d11e51c460dc912d0a120e041d585a7003e25646f989a089ef243427b838128a244b4284959107560eb4209811f083113de27b87110d1624341d580110046007c00c88890e9a14ac8b184f3028a22041978d052b951d3649a84a5121a13dc3a6888911711d36486888909ee1c443a68881865e21aa3a6c8890aee1d343f6c99f0d260cbc4bf474d91120ebcacc910d0022007c06584d7246913de388890d0aee24d400883af0046007c42c84a70e9a227c349879f1146202cacc87cd113a032c0b488810fda02cc26f84f68e9b1a2c1d5852b22c613cc440874d11391c46486899912b214ac4d0852b070206e41d585a7003e51443888df3a0a644446f984eea2230bd48f793eea0a70eac2d3801f09da37cea3091ef04b53416829897493430eac008802302ce5a5c2794999921a22348978999133f0cbc4bc4999a25e147c46188b9865e22e2461c14f222122d6467890d0aee230c45a873112b315c4c3348b5916a611436b9867128e341449d48b591865c6449583af2b3222d4499851f126a58b440487e50652247c8f280d529ee07ec4ac888d066a245a4acc533126122d64cf88c3126a15dc2ba899912b222d4b4a817f313522d60fd88b492b324ec8cf880b20be47f44ac81fb122d2566b4a817f12b1266628f8997117e2664b16880b20be47f44aa81fb2d2a05fc44cd1971131267e4618577075e5664398495992560c9e4468327123d229e45389a291e7147c4cf89a11be5230eb7f86eb308a0ebcacc85712306230c4d7919f1016417c8fe895903f625d419688f2a3071bac1c781b90b4e16848c1865b2759465e197833912dd460e49a851f2c5a20243f2849901aa50bc32590f7a2d6143c8c8499f926a2684a17847b07a6267a83ec2c32771232eac1930f119526b61d7856d13593f7e25481d29ecf12a423c48bb917602cc4c24f17931e158cc324f1380fe41921f9c06307e53c2e2ab842129b24614387880909f215ea756d55d1e15240e0b489029d4b1944979490d8116249a481c6511e2e61f444648cb87560ebc267856b08d123268c1880a918b1c1476348c1837250fa27bc4d71d59113e2ad81ab094e036c22784f730a9222600f801901ea47923a6c14520a50d0e8ad9480811722c4460808b0ab624d428f84a50af6202489b88c706861c9c4a644778ab647c21a1c8c10b4216641a186012486240a1a1c93511820d0c2ad851f094a15ec405912508ee1d34ad68fdf11391d36a1d88a288ef156c28f84a50af6202c3b781b108ee228c0e2855b0a3e12942bd880d247e43dc4d385f7032a41f223bc56f0ab6) (ReplayFast.packedGroup 6 0x4d1c08f817302f60d94446891f295e146a184c931022216642d3808b075e0eb439386410612122c24981212d221d3a184c64b128624ccaf1880f104e12dc4a3862b2c39087e088808b075e169c2d58023075a007c2d08599003203aca6e82ad092612344789451043e0b64261872704be251ca78894f061104462d08599022224c42ff972a854b0a8c27b411190be24d4152894310be12f404583ab27622054407875d104e22c448b8727128e238406a8111015602cc49984bf1bee4b8423549178116169c2d0865911e237dc06a90331265238604583af075a124c826864b254a24ca152c943125622c42ad82a51262245c19c888c854b250c42f84bd12564ec44078827121a022c1d783ad0bee19dc325849301aa0a9447049179162243442f808b0022007c89f84bf1266032c4709591056e02cc2fc8ed2854f0a9c470442981160ebc1d6848d01d6233c2d085990b4e250c245865901aa0eac4a39311116215242b7893b0a2a566c960891702f610a448f495781160eb41d7848b0b421664a78893312ae56042ff90851261255e49988b10022007c42f80cb096a02cc773494f8116130c3158932926b0aa4470490d9256242e155885e913b12cc82a420f895a2272018c031041d230e28a88c2876f00c41db451b830660ba0bac51b02e924262ab92c2877317041dc481b8506206a483c1172d19240e01b97a691031bb444040298de600a2478d57501152336abb808a91970a1ca98428d851a52c245fc0a72da522ee92b808a916b20742ce90d6914f15ccb9e48a58a464b32450d819215d227e2b696d8913b1464936489b89524cca44cc5191c81225e2ab9562912b12d4997488f837a420a2aec55d2579221628e974691031b14b78487f8ad25ae21dcc031077121ee38791a3305921e69e9933490ef12cc65147d98aca1f6429f853d2bd248b23ecc5650166112c98687d90a82211437d42a5854a45f243ac1ab2d8921be0bf94d724bd218e019936e90bb2c040a78bb48d131bb4344420f8b8251040f24005872a0ab41cc4003800a000c107901c90b715bc9b5485990b2410c12182411d2921661148231045e3a62420c841044608a41188faa9083210411a823d1f8521067ce82431f411fb60f8800b003e028420e477d840e08142ca800b04b90fbe99483ee8ec73e2c2218f828e9f532c27fc4ff0cca19a47c844ff9ec219847af444f89e615d21f7c1df036e095a1b5ca190936286a000c00106790c9e0c5968686133dfc7b58f5706123d2a128cf7f1f02198c7bd41578b2e49c208fc55b21f103ee1c080eb28a103ce0d886dd06d6455c0e38345068e00ac09b80ad05be093c3b1815681bf133cadb40dd811a037c3a740b982da00940c08834815f158405781530385022e05c808b125502e608f80b90051022e08f88b1017224d427f83ef011603742d385ab0b4216644a281ab01e65a5c48b919f10161dbc1d5911d23c61b648ff844f138503ce4e289c712c2159c36c95a10d2a26ec879988f107a21e43da40dd81ba02e4045811f116206ac9e2917f1299037648680dd09fe25f40458327023d03762d385ab0b4216641bf950b2301022e1f784ff073602e4486811f039a022c49a85a7003e16842cc80190e1a0e0c0799663055e52bcab7860111e203ec32d825b0c863e4c7a48efd1f223df47aa80dd060e1824128444f8a5a2102079c8b10fda467c404908b0ab6243437583ef023e06ac05c81cd126a007c00c80f3089e216488e877d14620c94c46886a8efb467c404908b0ab606ac06d92a3273e1df4364817b12fd216643192a3273e1b240bd894e889f467c40687d710164494404908b0ab6147c37581ab23f621642278ccf25464e7c99c86b702f625fc4ba915f311e1a4c4bc485990d60cb442e47ed89fe250a3bec2db0d2a5a5c78443ef89fe22c405c890d002216ac01183ef02d21df483e88590fda241a42cc5ab0022008c0b4877d20fa4ff42cc86ab10b216642d08601110a17e47ca4859933e230c42c477da7fa25943be885b137626fc4ae87138ab61c4a42dc8c3066a25823bec8a1113e447444743ef89fe1df41f795910a560eac00883ad0032020420c43ef823e073400c801f01e624d41d5801101065a4426c885b1d023e2477d83ef1f05216e49a84a513491df6ac8890d0efa0e0c1d583ad10b614acabf841902520e8a42dc90d0efa0e0c27f811f116202e449a88f11102216c3648943233e202428f86cf10de05ec19791ab113521be4b9889507a605cc3fe473b828e1cea42dc8b10172243444086b71286147c4ab919e90b30cbc4be477d89fe216a29dc2270e9913fe05c89350b4e16ac2d085990efa1aac27f973911461ca4b4886572aba16642d386411f2e532c157890a89ff16ac05c85990efa0eac3559553028a573c345811f039a24d42d3801f0b42006407987290cae13fc42f80db09523ab227fc5a70b42195c458811f0032073400f80f3035602e449a8011092a14ec265808309fe21d443f85230bee1fa435d93b489ff036c27f84790ca261dc73c44ff935622941b6c52306d911e606d93a108f213fc9cf453b892a22c408f81ab017224d442c817310de4e7cc2e8783136614ec4da885725d921be43d887710fe159cbf94859835621645d3889c8efb02e408f81cd126a169c00f85a100321df4ac080f310de)))) (q (q (ReplayFast.packedGroup 6 0x1c740a689a312aa254c4d3894d0a5a250c0a296770ef6202c0e289910eee4a244248c2b252a56b499a868b1b6e3664b9a8183133d269e36f89a59c8e5c124d1c5670dce1b7c2a391cb2b42211c3ba9269028a25346b2414d93021d944c181b10ace0e4c36b89a3134a05344cd81c4934b268c4c0876513060e4c37386df0a8e159c8e595a1108e1dd48ef9269165605144a749a38e3a1c644c08765130606c42b383930dce1ba436f86eb0a8e2bcc4aa895322a236ec4ab8529129e0514b3b81c5065e1ddc6cc8849252a56b43458db728c65cd40c3899f8b5e267686f831c829b05348f18b2c93371ddc42491ca93235d4c6de49838eca26042b383930dce1b7c37586d70a8e260c6d486950df2211c3ba87f923fa38744c88c4d0dd6153c1c5871d1bbe4a241978b14932336a42b383350356266c58a49838dd634ac3b289810ace1b9c36f86eb0a9e1b5c2a38983132226dc3948c510d2a06ac37c88470eea1fe48fe8e2d133748444a6499193061bac19a8729163d260e36b91e2930326044c149898af6202c8929756930b1b9c3758387030643d4b3b81a093032e343b28981282e2e724c1c6eb172126063948393172525fe2a7854703ba511c28494628ecb1b7c5cf854f130a1d944db89808ecb1b7c4bf83930eca26144c48d6903561b9c36f86eb0dae151c38c871d0e52260c0c183172cee25348e78e6c93131b7c62f872918f925fe36f897f1845261e2e385c509d925fe4c287650dce1b7c37585470e3a261c3648183062e59dc4a686df0a3e4674405876f035625fa4c3d3df0dce1b7c37586d70a8e06ac9ad921b028a253471791291c1926164c283350ec9261636f8aea930738c463e91291c2126061c986df1ad125fe90d8d8c92f3156ca4d4975897a294a4aeca7312b92596006808492bb156c8be47658dbe34e21c9c6df066234e42a7896507261c7494443938dd60cc43b2895d07360e4c7b649738cca1bea4b2c7652e01257661396fb18511d962a7838b0ec9256669b8d2b262e34d23b2d3af12ca159c4ae830106621b5c4ac876f0f5644941ad87650df225cc0c891571cea1d0609b802b0e820c124b9c02906722a7a4acc95d06621ee41cd8c1107be25641cf49658dd65c924aec6eb066225724b0c3d30bf6504a4aed743182125661558a2692af1b7c39a494f8a5216324a6c52d0b19251e2b381b12e964a524a2d0b909d90ede1f483b69287159c36b85470ede44940e292490df124eeb368646926b130421592fb24f524ce64b837917e924c617f87052a8d24ae1838c84924f2104640491f8c22172c3828642922f1bcc39a404d844a0132486c6110cb5242ea5c821c91c32384137827304ca3e9a470c8e11d92098c76748e184ce09c476148cf84c20ad2458d09f2caa13b2451c20105f5223619b832917f1217e2c985950cb11f8e10082968b4f15142454599890e15422c5cea11e360bac79444838a160c62239c65921b2162a1a9cdd70766371a1a8c35306a110a609f81688613592c2c042a78b2a164c2a5842b0cb61c5a088c1b92745020e04583ab075e169c2d085990222020c1538933098222ec2b5846924d624c42ff87250e5217dc4518643121a0a2c7af42a78106044439289470c5616642d384390c8204440458011003e168445889570992131442f80cb126217fc05985f71dd103ce1d98ee48107022c08883ad075e169c2d086590916131449888cd10be03cc44680690032004404185990bfe087e2fb8e8281e704444668019003e23c407880f3125624bc04583ad075e169c2d086590916131449884c112661cac94489470a9255ec87f893a81e7022c08883ad075e169c2d086590916131449888cd10be006400880f3111a020c034808b098224cc42f8011003e22c406580b31ce503ce10f87570ede1d543d48111119a242c4a6839b01160eb41d785a70b42196424584c512621304499885f0032007c47880f1075600442d58599032222c406580b30aca1f8c7598eb71d7e251415a858307661934c33826101e6249a10fc111119a022c1d683af0b4e168432c848b098224cc42f88f101aa40d4458411181160ebc2d383ad0b42250c088821f12560a9c32c88f1129a122c06a80eb098e233c49892f529c50a9e0458111054e03ac10f96ac854f044410f892b054e5ab44a1808b075e4b6c49883ad091a130c499855711620c244468429124e2564bb2893a885322344a18931110a202c3b79157249e0514239893a861305fc0f083290722247a153c947043e24ac08885990b4e250c04583af075a0a9c46780eb22d2124c24689310c961254261894f28e224cc320880b101e449441395ad0cea249c1c7839d1efd0a9e10f892b0222250c04583af075a0c2449884b7054e24cc2618429091a22c449380d506d2047a153c5990b4e250c4a38111043e24ac1848931096e51c4407882710164494404908b01160ebc1d684392b5a18ac32089271f16120c249864b054d120e04580d509065cb4b70891e8613022c1d788e0843f04444a1808b075e087c467830911c3131c96d956101aa22342908173258222c2184c21f119e04442d085a71286022c1d783ad12621474184865911e225342458121098624cc2ab93bf1032247c49384f786fe0e8a184c943126212dc10f88cf0222022c1d783ad0612130c24688b101aa) (q (ReplayFast.packedGroup 6 0x22a45bb8b690ab21afc1928b672f465f445ba85330d26256c5b742bd809e324c15e84e119560c9464d44e182fe0e240f08dd711650af60bf97a30ace0e240f089b7057a32ac47488e7197e1afcbe886930a66256c65e42bd82fe5e8c1c481e1136e06d40db86db057a4cec0d08145223600d402888f911ee009215ec17f2f46159c1c489b70a9e141c29987230c9649643498cd72cca15e425b880f104e5f9c33b404f809e2fd215dc15509c9024e2ac95ad09624d62027cc87190a1bcc0e68bfd16ee0aec2b388fb11fa0dcc0278cef057a4554561816301250af61b98145012721e434593350ef61eac1ad82b905f9013e35f856706e606cc36d817b0a321a4cc00929524aa1ebc0a98149107a211c15e908b0f5256743fe87f92daa0d1c3078093009e176427085b525312ff68a48c8485770aec6de8d0485770aec6538c9917ee326c0d98bfd22fe32a25fecc9906521ca464e42bb9bbe0aec6558bfb16d60ca465d85670d2a1ca4b21922b19890aee15d8b6917f2159c8e5883d226e586465c8729066232b215dd12b169a44ac34a82bb0362159c8ca87af18120d9c3948bfc9a0b34146524dbd9b7a375c6efc325196d375e28f86952c360c946554dbd97ee329c64d91491931341665a8cf52c5e3012681c56f26f533a689295ef1a55222e25a862b1115333e2a685490186130c0758469007204b2651c65f0521317e2a093d498a3137c37a4c3fa5fe4804339420fad86083a619c5310349309e4708fad1f9a09a476a44638b76268c23186329777156c91e9028974f198c3358f60965b05ac21482fa9657096c9d58259037a154258fcf4f1d611e9604e87a495fb0964447825a95f718ec23744a3897a33642518ce895ef15c4b524abba3ce439a4e2c567254d26beac290ed2d7d0e3e89287cb0df2107c345846f0ece0bfa088c38f022126b61799628934716ec01783b49337028407a4107820e3bd24c2c98521122aea4c2d0892eb1260e2c99528930315cc236497f8ade475a4a1c56d2b7524fe2e486008ec71d8c75c48b9897a2832445c53f0a82499c2254765836256f2206c3892c2d0c8629583db0dce37dc25f86532d6e152c2a394ea829b0c844898985064205344c0876513061034394893e881b4f1c44543f38e522ba2190c98106420fcc3b289830ace266c8ef43f3829a1ca419089850eca27144c1432186420534394898513061d944c0856707e6103445c8afb0a3e1a4cbd8918c917306c4408880b0ede11dc69a440d95fa621c6ea43f3829a1ca469b8985064205341c489810eca260c0d8854f07e610349f189a2881b151c36f8985117205341c4876513061b9c2a7854b13a6520c28f81dd12fe26c428494690d5a174457b803f08dd0fce0d885670a8e250c25e85130a5615ec405880d0ede449491f81c5229a2b640a2960b1a5d0c864c28ad9081a0c840a689810eca260c0d885670dd61b5c2a3871b0e520fcc61a8527310e26c48819753186630bc345880b101a458c3b7923f185a07144acc4b71a050fce0d885670a961b5c2a3817312b234dc4d791031346571c0e281c70d16141429580d5028a02ac27a84931a5e04ac1d883f31a6510362a386df0dce1d944c08985081a159c6088ad906ca4554b0a9215028a34dc4a78d34881b103436486e70dd6151c36f87651302260c0d889850642304456c963d0106454469a8b1f129e50544cf89ad008620e258fc1b115b2454469a852702e6289c2b386d70a8e26bc69b81c5038e48b496091031346051405594a51a625b74345852b09ea0f14b0f471da94634a2206c98508190c8638e8320881b2b64641832b1a510c86190840d0c4a0a244c289810eca260c0d885670dae1bec42387751e6a07141748ad90f7f0cec641440d829a1d9437386df0dd6151c3df871b0e523dd47bb8b1f1ef21b447b986030cc63dc4206840509da256258fc6ad0b8a19847b947bf86422c7c4c286e70dd21b7c3758b2b2c1e0a5c12f87bf133e5122595cf7914d259dc1708f64963f0c8437386eb01560a1c58f868b27d659dc2c54b1f93021d944c181b10ace5c7494a4aef8b1659dc9fc4321930a1d944c18aef163e0c8437586e904b22b64559862d03ea2cac7eb8fb7208a00341024b2ba91e3cd2190c6eb0dd209644c089830dce1b7c2a38a732c823dd4b3b86431e2258d41904b1f8dd61ba412c86e714e659dc5348cfa95df26144c087651306159c3458aef229a211c8ad8ac91022342a577d4ab0dbe1ba496486eb04b24d8a54fc52928c529ceaed8f6494372a7c99a8aee9173008c00883ab117128661b98ada939351bc9cf49c780124c124e2d41715d126be3b7880b2ea634da4d6d677062d26163b28981130605344d789c50a8e1ca42a789b70dce1b7c4e38985139226b44a649c993920554c0049c78e521b5c4e349c9ad1631da4e3c52d0a26447c6c549c58eca260ca0b89ae928712f44a149b58af230fa4d7c7651302260c4d781b10ace1b9c36f85472ea64c5c405876f038a05144a68d349367180c3a749b189624144ad649af935e05324a1c5670afe250c40549af8e5234da4d6c567028a266c93449abaef656b404749a78a2a49724d1c943286d267e00592e89323583cb3a49558306254e85f831c87274b2c93c414d8dbe1bac4c08765130606c42b383930dce1ba42a785470e32) (ReplayFast.packedGroup 6 0x10a423484d928ba100486682f50626063a214c4eb09ce0f141dd984680071b9c33f87228003007413f828b05121ca41d0802d05b60abc130839b05fe0bec09f803503e61954283850b0e321b2436386c300ba432ca54981728c20d7c447854d2d12124c04590c303f2000c0c8816300ee13645288a671ef63d1c79d83070001000e016827f05121b2436194a928c20a2c19f850700ba0bec17f82af04c21acc21496b1301a52cc30380031d5e3bc40818f468007079c77c8f011dfa3bcc77783070b66000a0f3c5dd03ce324c45c8f5283f33d647a08f4d03f23bfa32ac2ff26da1c8c37394a90f26146c0c1819b0333437ca8a401d84fe0a2401682af0e3e195400e82ff0336066442685112a2e0f74937890c803b00b414582af051209fc32a83a12a12146c308871b0e3e192c31287270e520a6ca0885cb0f8e00743ca904d0ffe066cc1a47ffaa8e14b42b787fe8f2b196c3ca859f0d5614b42b781630fff41d46e2401d8036007400f842f05ce417403b804f19ea1e3c51047c787425424157802d051209fc32a851b0e361c7c3e3801b003a007c04f82e700ee26dc29988d7031e49bc07b47c780a20e84a84851b0e3e1c9c394968901ea511c388817f0912235c0cd85108cab184438d871f0e4e1ca41d080890cfa1e4ca0885cb0f2a4134b449649288e1c4432a803511ad1e56045865b0b3e168c1ee86ab1576014c86647938cfa022417f82fb027e00d40f990cf0102014c86694b88f1f12f474446f983720d7a10fc21f0df21cac3c7478990be42dc3c4478f8e1a23a23c4c65d10be4ef237cc729192d087e14d8729192e1cac3248c950df2543c26280890c06322c570821e8df3192424a92ed10a6209c33b92a50bee32349358c8a8d670abc506424d8bee336a108c4bd0976336200cc531267605fca7a858707425e6c008824d2df90046bf0853100320044045933b0422161a2e0cc09180e4744601402d805a17041bf8c830c370dac30d82a714d20034a79461b86d65fd467085972cfe45da2e0cc8307730dac1dc91770f1e0ba21dcc8fd06d73d9416e82e105be3de479a96551e210a9e534962905d1093601a805104231314042402d805a320a018c359284a0d7a016c879005a511c897803104f60d64a7982a6806321e4016912f037243aca2382af22ee0ba4a79932123820d7413f827d1566152c75a90c916ca11bc19180308123339c3158cf8806328440598cb0805b21e41b582a7005a0ee4174861b0d160984048827f04fa00c475a41e581662d92018c2e9028a00c479c82111e7d00c67b78f7503ca110c3c48b71180200c43e381ab220a1ffa108c443191902461b58879054e00b41dc82e919c20c0430d833f04c23d4479a8f6f0b8207943c28793049a3ddca048f7300063d147de80911ded000e001821085d33cd41748f1087730a9c34182af04f659544d685d328c242a4afb872b0dca1ac41af947d0882153428284db091a299c7b842a794d245dc09f827b21720104a30984a805b21e40169177050e0a2413d90b9054e5184989835e876f1b941dac573290d00b643c836b0d0600b41aa83b52c1e1acc016854906d61a0c1da814129e621e40de854d03525b24055828b018e0edc39495c12dc25a5c357937f0d5a593432d90c310720f0c1f184670a22125429683b9066a2a021dcc3b90ab6159c67a43b9838e1dbc405857f19250ede0d4868b192a2d942b381c70eee21248798c96876b0dac43c802d06aa06a43958705054e0a5c5b28c930156156c9ef81c6854f15342a48287269500b643c802d04f65dc4854402d86d61a0c43c82af0df20d7c13f827d005a1c9c39486af0d5a15bc1e1855123ae11ac1538ce128b900b643c86f906be09f413f8f6d08720dac15787af16ca0b2c0168c950e56324c79a868b04c20ba47888813219217641db8f6e805b3cd475a8f7505d253ec01685bd1e221e2486487c71ede0ed41dc85172b351be61b586830d1621e436b86ff06ae2d9464a8f3505d21acc2b386f90156211c3ba81c08d6751a414b436b90f247041ac8f6d04fe09ec13e944927f20dac3ca87af2cde24cc1ae854b0dfe11bc2e8955107761aca499c54d037643242374795a3821c9c375879523aa0d721b5c87906b209ec9fc9449028a094c157893306ba06a41b587270e524dfc20c831319262834646977f10161dbc8ec832516d1106610d821d0d925e0a1b5c879055e0d6413d825312660d742a693f92892186c13e8f6d0f5e59bc18991dd2d5e11cc249836b0e561abc9bf86ad0a521924a8a84d50b8a1062239c5e908e50daeb0684d716ea0dac25e8c9292674fe4a24861b1eda1bac3d7831323ba5abc4994b759e760b747b449338dfe152c9b9872d0d5e4dfc2e2885f0a521924a8a84930832135243cc879190523f647e8a69212e00344d648fd808259dc47dc597041521e67b68c8710f20c9ca8287270e523254a0b8c9290f321e43938729064a32d4a0b8cb690f321e464248f99f623cdc17582e91ffa1e3c79248f7809e3252193d447031607841939859103923a65b28ab3192e3254c2f8c9091573214643887986ea325a3d7c93319091e4614c828f0b96185c3c8460f80f206722ecc63f0ae658222dac23b04823eaa272c17310224b04722880d01fe4f0a270d7e924710af6027817f136e0e240f082bd1156))) (q (ReplayFast.packedGroup 6 0x14b43194449895a0ecc22442ef8066218c17745ed91c217b231bc257265202940ed46338ae248cca0187f08c0f15c427a45ef86ee58522f6cc270bda09d47d145ed9d8a09ac76545eb9a560dd469440c98036003406445dda09e1db22e5c00b293116f6945825c8b67174c3a1458f8e4e2e8228dc59325c9139e4cf95b12831139668682a31485136e35f895a89b300041d144a38706180485b86c726d911ce1c18f6c86431794a8a832088530e1c28d427f9e6208c41118f3c83ef018ca5641e59cfe091c7b941b38bf648c2016c1a102fa235a00cc06917fd00061d08001080200643d788ab28a254744958f4480330abc0168001003206443598401074207dc8a795050316078406a827f0156451414d8b65016632340f281b31eed079632e8fbd30360c6c93d85070c7e161c39641b38366324c15e864b192e2b84a878df703ca32320d9c72b03650af625e93b3204509fe14d821f03661cac649421f897a163c81141f784fa09ec0f884010d6600041d0802d05b6098479a8eb503ee1e1485d827f0f5e22ac10f94511e8a0c1c3c682bd1eee606c7b8427f84c200b416d827d1d6a09ec79a81f70f161d1413f8f750b7a100400c86b300020e8415781b30de610a47bb84730c3a460412f87ed2a0910a630486610cc618cc7b98f710886180c2028f6e843f613c3d741b38322087c396401987423db42148001074200b40d98ab30032110689a84408033060c016925307420a2400082af2a0a511c8a290e90032020c39689310d3e18dc31e815f114110a600083a1005a0abc20081b330322acc2148533088254140418d068883060cbc744298742494c2149505228a0064220972319b911061d095052512153c5b28c911926322c39685610e161a2cbf84429830644d48c098070bd65e1a20cc56b2e6d10061d08f6c8643060c8318602857b12d425e84bb196232d49358cae83672acc3d795a91155000600083a1036600740e741b3800206cc0e7d879190906ce00086b30e4e1ca41d0802d055e0a6c3648217057a1c5c2a58c9311722fd45598c87276205cc0d9880921164d5c0e78c8f01aa390c249831b07c20f8c10e42bd8d920b6c325871b04220c8418d81710d920c0464988b9192a43845fa93b11d12156495181b31012203c3158c8f2116209c64681cf0cee035415e43218c963ef464988b9192a2fd49d88e890ab24a8c407862b191e209c6468677057b41342fb8c8a842308441894217a3025b8416182118bd2106200ec6c90316000c18d400187421c9c394802d003a494c0b197a3033a56cc0be80830002325415e86eb00ed0006016801d02c6067429686b300021ca41578dc5006600e442d84db04221d8c646401d87421c9c394802d055e0074375821719263244814880d192a60a40a2819d00c622e49678c8a842f020cb648bc52fb601dc0ce96c9178a05140af821711fe58aa10bcc913052325200ec7270e52321c6498c95262e3242001d8311f7a0782000c7270e520e8401682af05361894144800100060bfc0a2801d199a058c10b8a1f144260a4518421782c605141908401042e147c678970b097a448a190cc930642330c25e936d0c963a22190d7533052203c65f882726da12f4998401d805a0a2400182ff04fe1894393872905361acc190801c88271b6c184432188020c8410b8ac48803051467a86db16ee159caf49268864305141978527042e32dc5bc84bd09ca3a24603864b3061085e36d85592ea6202c4079125104e1bd436881e7897a19e200ec145190e605cc098ab31926149c1978bf909ca2da2001c00104fe18943938729074200b414d85cb0006192ca78801d0d66079c34182f50d56439c5708e7e83cf0d64539878f198100760ce82f506b229cc87a82bd1985000e2e580010e4e0e8401680030d560074040c1630339007601683a10e4e1ca4000808103ce09fc1458289055e1acc00e82f506b229cc655832f157100760f385cb00061aac34595b3042e1bacc0b936d28c20d7c283850f0a161b1c0d484ef21960eac1d885af0c72325400e84410836430c24a806101aa0c842008bf9065e2a62200c1cf02e605ec55b43218ef6422c3e69125101249f486a8ce2803b0f2c26d82112bee007210bc8d7288e23da0f3c5cb00061aacc0c86c906261c5c18d941105ea151c284850d21ce13bc30183ab0bdd02062e580030d5609fc1458289005a0abc0f3925301021aca0f3d52100ba086437584e9002a235a040c1ef0b96000c355868b05361b24c1887172dc250442a5854f0dd2542c2d082170bda020405480d501ee0c840f3840114e60bd4c394401958a496456141e799822ae465e895d16d502060f796af1576124c26c84a3003b3a0475c80ff1df5000639383a1005a0abc00e80010b96000c355808103de544ca8a805524a61684b2880890cfa2aea040c7270002172c1d0801d00061aac13f828b05121ca401682af0102079c28d81632f464d440be936d11ad079e39387290cfa5924b44800d006a1c44c1888d6831f014407b80f5036e4a2433e40818b96000c355818f01023d120c7c18f0a1a0f6cbd18088831f124c621842b0c81020613082db03f2172c00186ab031e141c287850b0d8e5e8c86580890102104c1dd86410c0e079c77b408189ae517431c8035296602020c7c7232822151c2a5854f03be) (q (ReplayFast.packedGroup 6 0x1abc1bf872d22ee29a487a804121e10a9e15388298e4e363a153c2a71b1a1b648f18d34854f06ac2ad82a7146212f42bf880b101a1dbc3eb8d350a3e1aecbb685f919210a9e69a837f07460abc372857306d60b2c153934d0b9652348bb8705289624ccac742a78c1e0a9a3a6c80d0fae202c3b781ab0ab6530c28f874c8fb70c9469a47d1ab52307a3dec2c30dd64e9a3c8c4a52f6d1cee405919c8297052c39d478f95ce0cec6484761866a34d23a6c6bb2ed91d0605e922e8d9b1b346a346f1ad8a15049bb46cd865a32422dac32d19e5107631295a505f90c3e15587bc83f314c49b48829006a568a09bc1b106b6159c94a92691cea48643a04091826e1d82002d7390a5215a4418800500af23a443c4005ae72180c0488729119a192426488310e5600141d081210252049c157864700ae07e40f7841d061e17b483d85b5049a5d2464f85f70ac606ac66a97f319b918c63178ce48bdb401c7da82751db916d611e8483848e39ea1f5c6312e910c3e3018c81298608d6741823b1e7907e6b9c8005055e07e4b9c80910236320c3248005024e15a4418872b055e191c76697390e52024402b9671046a0bd44d7859504b20d5c5954235ae7200141d086490242049c418872b055e191c39488cd0122015c76681f1083a046c18987af1ed9046e301827e80af191c32484c9092a15a4b9c800b023607e476688bf04ae096c83685510b2a16941aa89af00ae1ab20fcc60304fe320208dc0090c8e14a402e82c1043a3b3486f87db061a015e0b282f8800b5ce42b488310e5614a40029075007e04ac02b811b01770a6405d828e8237180c32388b50bda3204a6185b51d3208d474740578ad214a40029075007e5ce430188310e56089c3c98057053202eeb58965280af191c3a64005ae72180c3e888310e56001400b859b03de07c42d480870c820a4408d4005ae7220c4b3883eb0c061f44394872b0c9202ec00281252982021c02a805720ee1b34b2882991d8e249a08dc9270f1e4a4c763400581760e8c08d87290009046eb9c88310ad2192426487d107d602ec24182610c061ca429487910746017408d8227061e07e4273cac7065e32e20fcc52900ba192426487290cba0244a8781f88907180c39585690a52191c1d1805d0f1e0c3e45f835081775ce4418967107d61f442b4864909921cac27380bb2c9a21fa05dc729119a139c3789739106259c41f586030c921324395852902ba0bd41d1837f061e23fc3c8811b0176577c41c848300c123fe32389270f1e23f6a998ec68de35ce4418967107d6180c3e8872b0c9214a409280870026015482086c50d5a0bd418988410f221e4c1bf825689cf192426487290ad216541f586a90b2e5ce441896710fa21cac27384f70de123de1c2925e87d714a432484c90e5215a44189739135e164c2ca86572d625ce44d9431187d62afa187c30f062242fa474d09f133121fe9b984e68fb7344c68e8d0d0fb634523e8d7390e5620c439485690c921324048974d0f8e22e429488790fa2125443f97491b86372c35d88e18fd20f4c9c2487fae721cac41887290ad2192426480912e9a1f1c45c852910f21f4411988e119420cb443f48e18a5249849cc8dc690ff37446cf862b26d23efc094963e8fa3374ca108ddd1b9e3724654862b0a463efc11a823b0fa1212e0b0860e8deb0ab492f4327a25e0c9a048c87f0c92132424a88312e72024436c86950d76212c19988e10ac61f6c37a8cd51086148c2fb93b491c31aecba48cdf0ca230fa425c09110fe5ce44188649099218ac35d86952e920ccc66f8cd30a464ed43f4409190621cac394884b06660242425d7390c921ca443f86950992125442580630666337467685230bee48a49c986f690975ce4294856910620b6c43c86490e521cac3e388b911c2212c47496cd19b9212e09493691095238639488e091d317e47f78ea3046e3efa470c333064a32e245cc5690a5240e44c389ae907f1b64898883f109d1f6e32886d90ac618ac21091850fb620f4afa487f90621cac43f833319c921fe2b497390e5620c4394864909920b6c3e3860310fe0abc32e874e9163548c6ca487f91622894317872b10620b6c45c85692e721f1c324887f024e243c766964d04b6002c4cf967090ff238443f8ec691c344ec76348b98c9213242b485292e72427ca3e89912aa656142d2868109cd22c632484c90e521cac2949739116233e4675939919b522c6b9c85290ad220c416d88790c061cac3e385f91162289431781f51f7d22c6b9c86030c9214a41578299024a4da4b604879a8fa22c4b14976090c7058405c47ff80c64da23f8c59b2d3e26ba3e3c5292c665ac44d7419f8a6205fc0cf47958ad6475a3c9d407051e3202172c1f303da0b923c7c2271f5232023c6d44d08561dea38cc71929191e2e01f97668d9b19fc3664785aa3a544c095477b8012004c06843618dca0d823b1cf3504c73d441318f5a8e8b0eb41d7848b01150b2616490c08e871b94bcf425d8136097238fd3ed04111c6eb138c208e33006c00680d08e23324c64b8ab322e22fd2374cca9156a32948b88bf68dcf167c36595f28043346468e8b7f1a2248dc606400f801e00840b646c782aa47f482c93488d87095c12c8013003616742d2821d05ae0c4a359c015001205b233ed819300a1956045925e8c73) (ReplayFast.packedGroup 6 0x28c46ab8d7b0eca36324b9cd571b1e1ca43c780df1af627246c58973132127262b295c51392362c2bf880b0ede44940e995ad1a1a29ee1579660939312c42568e56935b1aec25a862b0db2158c97744a99b1a12a460f49558012609249dcd8f0ca2360a270c4e11a8d24e6059887689af583426b47d98c5612d43ec454b8a9615341ae48ffa24a1dbca0748e18706085a43dc0b72d650db61578a1c83a706c441540df927215ac06f872924d6074c1b694f90a6256a4518858718f6319c25d84c10bee1aec4708c7086db24e439581d3127249ac06f856b0e520db443d912d1182142406a91750b0e28c426089ad14f64fc436c88ff16660cbc6fc48ff93862cfc1978e0690f72aac1978c4486db074c47f80de83a724e4395893924d6037c2b5872906da53e42988a310b0e125426081d317da2fbc5ef8beb12761b6435d80db10f5074e518895516ea06ac0e689c915264fdc0e98e66952706ac41284791c0d272629193f11c1e39a40bd89c892ab14c4ad1818306fe4da401a844102da0b2c4aa978d06250db649c926b01be1ca41b68a9317da2fbc5ef85270bee1aec49d92ed10a21f5c19a832f0daa2ebc5df868b302524ee32586510d6a2faa1b6c9390e520db4586836d12721ca419d8d8f12762094659436d86da2b9a3b0c5670d2a49521b6c1ab127249ac06f856b0e522d1c8ba8587146213041b68e5b1cb211e4729436d8ec228c41bf914f05860e8c8c0909905f205141b68d82968f44d43b04b0d968e2d245864b759cb639644128df8969320945a444a98356363c8bf8d4688f312a423c40df81be355a220c37f08812d1617e9209052928761c283a293830fbcb2048e9a6ee5c6caa747e39c160c946ea46598ace4de206fc659127215ac06f94f90a621cac3948a310b0e23a493584950982270451287e31ce2396c9bb85f7108a209c8da47e3943a1cac35d8b4501aa1f8c497979a968b2d1472c89c31ccd2d169bb883d226e4cb491c8e06943b0a8c05885310383568c9b4814500c60704902811483f30e14c0c81f881bf24e406f8a1d0e5229ee5a4832f1c1d287606f865912722e6c51286dd0e56287c427912526ee26b65a3893b865e383206fc939143a2e6c32c8939144a49ac3868a7b146226b48ba85090a0e1cac46684cf24d615ac1c2914708fa037c6f3854d0cba180c47b831b1f92030c40e859d12752aee1bb89af935e3db253dc6dd0362257439597231cb128763948d8e9387194443d49af87423d6a4aec56726ee4734b6246598cb224e42b594f90a621ca42c3926b092a13044d789c10e52363c3958191138625741ba83771889257696f884f10aa1dbc3d5912521fa2874907813712b92876622832d1805270e298817f26760684a8b8017125e00424e0cbef17be2fac4d9c6bb0bee23823f1c7e3183d26be518865d0a624da4ad1808b0c065994a8b801700a207e46c78d832ae6307a45ac2ad0745196632c87291271196645a84390cb24b9c5a2832f1c1522d66c788b5055e10e432c83a3070a03144d784cf02620354a808c1e935f2d14afe8c76916b22d449c49ad95ce57f460f4939887219646c548b58e561cb49358089143a39fa3f1c37703a6360a3bcc33b09b11a46364838730660c5a32cc2a7173513e682788092e1613ec27c91ec854f0a9c6b285d7866e32422e8c55b27c116d6058829f21190c3e18793e08817425417f85d12a89047e0d8855b06d21de41cf840b038e0434080811e88171db43b7908b101644821c7d3a51ef10a9e3c782a71af616d42eb817f07120e3c364800330ad0e3e0bf838903c226dc2a685490e4e06c42ad86590db6467ca0b9103101622cc3b791251cea49a437d80ab028a1894368819d071e11bc2058f728cb338341968cf08baf0a9c2ad89ad146219644d68a31054e1e3c2da88b5070e43d415c98190362156c130919f1012202c40787a90ede449441381c7015602b44d786db282e440c37d83490d221a3431282491a6a1f8c25e860b03d224e40418c912a4a1f0c3cb864b102e1c5c2eb916c935f16d43938d8c935b0a9c3c788b52b8a3e3a45ad19f1012422c45a8d4693235f64423855b233e2024845895d116a4de46904973afb2211c2ad82af07461c846c686db1eb625cc7bb4659a33e202c3b789331a1116d66bd82a70f1e26440bf8659146220b44e189c1097a467c40a875d0b6a0e1468381e11cb603546798a7b276d20b62ad89af233e202c3b78933097a1b748cf8809226e4bf4406923f0fae202c3b7855b0a3e0e14c0c817f03c2020c6848d831a0e03bc6b8882d0bee5fc44d9868b1a6a057c0ff82fe8cb326b432c85b58b6a383a4d6c385135a537409083a28cb305fc2ad851f143e21548ad857b092a19642a193fe8cb344f421580eb289a23c40ed848d29ce06d466785e70cb2299e2d48024943f48e46a349b38362455cbb6814509fa5d540ce49afaf2a351a4d6c385228e19f48a2854d0c1e030c9b84991983e48dc6c7495d9c1a4cd463c493383625b12495c80910161ea43b79125026d23a636e86db1ce122d699a8c1e854f2e6c6ab878f054e22d4474490f85464e0a47fd12f183d23a6ba0925b183d22d6153878f116a35942bb91b32de922d66b297311a8d21fe6a393e71b1d0dee1bd92dc854f35ec3c795a9183e1b341bf84410d9a0a9c43ccd350aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc6198907f03f633b23f1c69f2e1a059435385290ad2411c65f9037037a430c36583e52cd51d16198872515d90cc61cd87f106621d143978bf707be1f8c6114bf78e8a1fc4929833119be33523a2c3310fe20e6c397874507be308c36485290ad2062c65585108e8b337c198833913c90cc63f8839b00520cc419b874524a61cbc5558bf68e8b0ce401487f107361cbc00e8a9c89231d14248401d8722007257dc57315f53426364985680970b7c0254d07870e43d24d1c44313453416179963682eb15840ba4bd981be2f62633c52d18cd33ce29193148047008cbe64077ad9201da51cc53f30051d7e1d4875e940310e48d044038a66100a452c4bb1149012e117804a911b07bcc2748758ace21d23f8c39b0fe222343f88cdf065228023f8c5690a524224ae7817f2c0228e44189739227a4dd40b1815b0fe128e6844817f19be5e8c51c488d87be2232678c60320f63dca677c5f90499042e08596dd020a5f72676c32915b5337e07e839b05562ee615b8f5a933b0ca419c8aa08d430274afc46898dda1a820d3c5690a52519454f86892e6a06ec0c381a692a715a4aa996bf12a60f0c9bf8bb8834f069c365899c977306f42178bb892a715a429496bf129e216c36286831072254a66bc183034533561988a4294730ca41988a3899a748ccc42445988b2561265fc6e50d4e476c22a95848fe31fc405c444589361084a149389088932f64c385fe9967059442d4caf899632ba658c56907765b7c2659223013a5442657d0e72ed6488a0a1c15b02851e563ca83e321850c7602f831c99570e440c59079306242d40f04b498dca06345a44ca18d965dd264cc5af0d460f0cbad4293807e51f414944978842125a648d03123b531ee1558a36834f41a40d385ae98ef31dc5184c798d16428a63bd85b054d125e24b92d298e322b460a4c6782c2216a622c359284e0d7a621d0c30c31307e9ad90ef0ede13ec39d4be397c640ea3dbc5670f72373a1cfcc1f15d50dbe1b787b7073d309e0448e7e9117434c30c44998932309ca1847b98166222cade47b78f6e44cc3dc4c3f8a9206a49aa4b9bad6242ca533c17f227a06e43728b9b259615445338436984f4cf42bf4c1f92f234e241dc48d011516fe919883a877f0efc279404d9eee39fc7bc8f451e6a3bdc75a80270b7e0132606d0e72776458a601d0b10c85227e82590b7113d241e1db863f085613046018759130250248268907224d300e1db863f1bee1a943ac4bfd8c7e27225f7d69500492c3658682fa97db0b0c8a783132c9e095486f950a91471a944514beb84aa0a425efc82515b52efe13a8eb483ef12cc0fb4baf810600925cdc0eb2b2d2dd69df8d3c8d831b0481e4b49a50240c25a3c0c5084916d60d583710b692cfe0a291009667060403981a48a030dc42804935afb600923acc56b12690fe625a851700d617ec1d994ad0eb20fe22dac5b514492c3690682f880bf144486f805e90bb055442e4a93899e5d3a2dbce6519f22a4c72e418d831a20e486185b695cf0f6caaf4aab8a6255940c186c92bae0e44bf04a938bf64fea001c1830722000c4de4a1f8bf60fe23dec3910f792726260927a8f770da43dd47bd83161ef48f2465581d619524dfc08b249a45a429a49bd8d920e44aab49579e223dbc26f8f7885cf1b241c882e688bf177ca3b90b685cf255c39140cb80660b9c065445388a6117c2a849bb802a05f49c649b9a1c63b1a4c8d0df103925ce0a2975c92c304a4235493b836226ac36d8348925f473437b487f809e33d243cc04f180d20b60aa9444905703ac838408f84da023a414d39b01de00923f1c53107224514c18979b20f242d4aac47d181aa51422ebc5d709511e3e07380608e9b06c40e346cd89761fa491f852700d24aba254cd6501bf037c5cd43438d8a0c5a06fc78f06861f4406f84a90d9a35ec51881ab30b51b3625486cd0e4e21fc3c784a90356037c1a186cd0fc61c9c6bd856506fe0e8c25882af0afe202c3b7882b1a2e1d3469347e3ab52307c220872710fd1f6e0d581c68d9b1f8c3c783430d9a1f6c6a347e386861e3c25488790d9b110436644a9905212a2348c62b107d12a63f186910f1e0d0cad484a8904718bc68647e38f1e0d0c0c1837f0d22110439685312b464da401a816d05965e42348c7291b151386041925e8687355c3c7897301be35ec1a18a3109c21a44395882d1b151a46393872b016606c42b28e6f293e1742270c0df1af60d0c518878f12e61a4406f8d7b14621e3c3f180b3096a208c298870d02fe5a5427089bd125e5f82411d5a303f205144df81b10aca18ac41181c88fc71c343964691896a02cc0d8817f0aca1a443948e710c56208c8d681c88d2306c4c2d84b51cda18acad68845104e599c67743438d221f8c4b980df1af620a4258893b143e215428f834292771b743868d7b300a24ec7858d8290531cac6c546918fc61e3c4b980df1af61a442708d8c8fc720a44b9878f01be35ec3f195d30e5211f472d8e71127639a467984ad12c11f8e3c789730d22037c6bd87e3012636323f1c78f1cde26e44dd94830fc625de03c89768d2305fc1c298050cfa511cc0c808b0c1e5f840af86910e5925ce6ab8c1f13921cac4c889729393355c4b98c1f01be35ec6c686dd0aca18ac37d904f1079264691b8d8a92e7363c39380df12e6) (ReplayFast.packedGroup 6 0x34da302c2ad23dd149e19a8188863b0c7419a8c371872159c3bc86bb0db2159c2938529000a27fc30287b9185e458c1dd90e70d1605144e29255109e17c498490ad1861181600289ff0d761b642b38527032230b4034860524aa1ee436684bb0d1630bc61896bf0982270a18ec335063a34e22f5c0050ad25afc54f899f138e03d40c2431d8bd6451c0d4831d22a2037a18ed14703520e14a239145225e062c19a8191153e1a2c84b85290ace34ec40088470eea07140a2894f0d8a0c722f5c3352cae28942b385eb0ef3037c0a787f28bd706443bc82ad0ad2511c54f868b0bd60cc23bcc3810ef12fde1c091ee97730c9470a4b3fa39e037a597c0031ad12c5632e8f7693874c1c74d474583120e5619a899a831306244e78745072a30844e18b05870a0c9a4e1cd371b26270cad48d58938746546a443958312273c1ca47458312273c57443f78bee148c25d86bb13861fa41e98745247e04141fb4af39be2250c6f649cf8e56000c696833319111f1e34c87618bee2262170c5230bee0b8436a41898312342a278c52d0306253427886c50d060c5a0e8c5230bee1d820c4c18903a21cb2149c52d2af65f420e8c1d105261f1c4cd80231821266e0018d2c8f8f1cbc0118c232b46051434a8c708047060c1c281f92b9e008a149cad903a204dc54e914703160e142a481b7036a07844cd8aeb0ace1a54879883d108e44dc3fc91fd01be14a44d08649153e51e4b26825f15ba0ccc463800115ca130441495bb0f8e0a4a4cdc333158d07468978c1103a20dfc1d183330001074689781d0831306244cd8d491b2634dc8ca8d589337266c0c48ae92b5230824cdc189072b000c6b3418983120e54460899b1a520ccc642499b864a17ac69c85670db20cc49a0868b0d26213c06f876f0f564494b5f95850df605143128d2b03620d1c0e48249015642e414b48c1b0f635323f7caed0e9b1d3456d47bb8d2a0cc23a6cad9232a2b721cac0030e9a0e5461e8c4d18c246546154395872a000c94481a91ad634fc6a797e51a591d360018b1515e62c148ca8b2e867331fc63790ff18d50cc62b391ae861f000c6b5418983121cbc00286af01be3de434c941d0d2656a457f41898e5e552c1c081b92b52230489694470a120624018899b2fda0a865758ae30fb227420e8c003182d04de0018ade823f35744bc8d3a81c31a2c92c40dd8d161a9c46185d680070ce400140298d161a4c8c785d68007000c3f7855b0a3e0e6c01480dd23e60cdc15087bb190d0376b689733026e47dc2eb802903a2060c00187ef233e202c3b788092116156c1308b49023e0da43a691572bda0cdc01581450292236c46f8a0d1e260384645933701b900a6b68973303a2060c014839b23761cca09bc7ef233e20248458003205a202c892876f0f520c3c19b8c95026e321a187c1d12da25ccc0c191bb066107463f7919f1012422c001902d167d000e00189ce81c306ac8cf8809211607440bc817710161dbc2ad93dd038e0c3c015808d01c104de1b48136963b2d542a847ef963a2ee43f7802914651dc6621865a826f1dc409b4bb98052000c6104b1d805203f41cd96e3177123c604580eb11e1296e0ac82c5253926768e785d6920f1b447f24329819e15bca4b4213a73a0a62001d6d10426000c19448a38ade463a44fc9870c01220e005899c8f5b159c8e542138052084a3c8d165213d16d636c9376878f19443c8437195b60cb45594331963a00a61cd888307be0cdc5068a5b066e0aaca358c87073600a44418a5b2b260cdc0d583710662175c2b085b52e660ca464782ab120e0b0c37282b7191a02cc25a88a30f5a035444f860319160f1c2fb8fec920f07341db86a5120e323a59fc337190923d62b085651af5220e19b888317ea1c34014856d2dd614c42c38b3f17ee41e446688f5066e23bc96b48f588fa125429886bb0bee31d4ad38851270a0cdc1e988f525ad31d6298833711ce4b5a5fbcb3f06625bac2eb853102fe2fdc2b08a2b2b4e213c3b7973f03412fde155946b167e2d2619b8c86967f44bc194c337065232124d4c4a10e8b17dc3a24883805215b41988a5b0bae220c298907929f2161c3928495099236044d48c6b18ea17dc1e99263028a440455fcc09065a312a4d4c0290e4a23342b685310b0e41e455f89a921ba33749b4832d1bf92afe19880290ada41e4a7c83c90bae1c947c28d8087934b441e4819e910700a4392888294b700a43928c7b07362ee2526cb3f2ea100a60148a4c925f12ec967436f8c5a24bc43a402980520dba4cec42f14a10dbeb88836f184626745558a5a933b0ce4575436fae220dbcb75899d139f0cdc5fa499d955605fc92d8531065234f4923980091070ce457647f1ae06175a1b7c5d706630dbc19891f72e651f8e8fb8c108e8b194433b88210a031f9489b86e086df0ce41b744458dc632421b7c36f0e8a41fc198970d028a111419b8ab90362569c427876f038a159455f444586de1d1441889cf28d62b721b7c5690a520cc483f86a709da411c3a2970d02ca0514c4c836f273a111434f82c329fe07b45a495ff0a021fc454e4445a0fe0cc4b8681650d4e15a4823852909da0dbc9ce87f10c4a1d1435d83b10652267458483710aca1114add8b0a86df1fc43a2833120fe5c340a286a731320edc51282a106de140455088830fc5)) (q (ReplayFast.packedGroup 6 0x377452288750f6e25743b697ed0a7a2db46e942e3800a1cac17183970666288a1cbc649092a09841cb82a51cd6130473286470c5e2802152c1ab01b60a943aa875716da1dbc29b96c4872f00141308397019e191c4b843978c9218b41b78f750d161162171c649092a0014395853101621e1c53e926b2fda1a54b2d8a6d14f2211c29185f70faa0c9491487ff14a909de187872b16020c3c5a5869504ee09e406f4277800a0dbc4f341a78dfe56120c6c18d1bb62c0461c80031b82259c0fc987b1b4d06360c48d93031a0c3c0d380df04ee1cac13c8c7f00462ee213cc7df2eed09de0aa8b2330021cac5a541a7831a0c3c0d3872b2b9e09dc63f81f930f6385213bc2610e5615a4002852904f2315450586950f5a02c431682a3128e21140a2879d129a5afc13b85970b4a1a04a0182490c860ca476642798e56573c0fc88c0834f0c3c00285290ad206341308b2313ce1cac0588b4b0d2a1eb44a38845028a1e7431682a32d7e163413c964d0d060b8c9648ff2831b0c3c57695a91849062668583970312069c24e84311a6e06343958d38831b063426a881f1a5513560b981ab028a053c06f80050e8a5afc51d868b100220f4423908b226e1dd4963939f25da48b406a8daf0c965f8c6d6418d835645fc36c8567032213540e291550eee0d9442488010df61bcc69493a5031a18ac69844d5835645fc2b386f3032205140a780df000a5afc3458801107a211c8458775283e071c1b28d29144e06340598d30893b34ec218c335034d0e5e1ca81a6871f000cb5d420f841e4fd21a2d68730b208720d3c1a71a6e0b861998c9284170abc27b41a78312069c395820a85430de48b9420b944a0e5c1878003026e082c150834505c25c0c518434587be28f2170c2e10356000c1ef8a5714c2586436e83770aca213c3d583452c32213c3b782df22ad0b860c185310356000ca7c863f117621c452b86bb2c321b741bb884f10a21eac3eb834505c20e3c52f42a18ada06ac00182a10fe236a46dd86bb209e1584993876d038e36e491680ab17fa36da150c5310356000c1508da90d76413c993876d1b7248b4bf68db68543135435d82a10a4e16da150c18305421274af881ab000647e42629621227e1b14218922d0eda413c6a74431932a38642d78803086241222dbc1ab000638cc2ee8e168a4f000c29185f72dae353a26ac53109aa5fb435d80031c3638ac8278773105e1db41708caf1c69135635d81ab00063d9c3289327273e226cbe284fb0fd620bc3b68853195e4bf470b91ff0bee0bb436a449d8356000c70d85dd1c6d0a86001849d264e3862105c99b144a06ac2db899d0542060c2b696010a62161c44080030dca0f7c438887314c21a841058a5f09aa17dcaf89031197a1c2c76e90072542110c7ff420b9102060c8fc92810b5e082c8188255052d0a8644086e5030615b400194f90c7e22ec1db88710d161a8c35d82a114be148c2fb86d50fae1fa42938a628b6f06ac4ce80fd0dca060c298856d0006161c2db86a11d6a02cc2ff89432be238cc65e972a8bff03f40c1800309aa4a0444f8f730bf2332424e8cca8b6f289431f83b724d65fb47ba86a32d1e3dcc3308b148a4f2724af896990b5e0adc5f54397861e15b40d58003072e36641bc83df147a614c8d391731b6e1db429c863f038e3f7c05589c91b710e5e3f885b7061e000c2ff852706f207341cb45ff8a6215b400185ff129e254c6f7849d15e5253e935894e8bff1aec1f485f71ee6261c2ff859f0bc605f416a8f6505c220bc8d38d3e8bbb177491649538356000cc298d60929f000c6af45b7800649421c7d1f913860a86658815b21cd069e0c4872f0b6e069c150838e90b7060c298837f2f210e3e357838e8fe705542b086bb064a1a6452988992ba6602a3ddc6d90d761464349823324a90a860c480050542343451a85310f7619242b481ab0fe6356c1bb904f0ee61aec7ef882f0eda361c91697ed2b76393c1708d388fe714c49b484f7000259ec92147bb9a720c946a542a183120a8451244078d760742150c2a12b46051429893690ace15a4324800503561d140e2877710922004345975b080e1eec27b933e8f77000430190b92a2e015413f42a1800a0a8451483790f76289a150c6490356209423c95bd1a8613046a241a795b21cbc56481a705421e5606f86af02d605549f28f288cff05542b087f2854300144e841a795d606ac8e780df0e8a2b740d591cf01be310c1bf81ab031a03f4150418d8ace15a429494791342069c3458801108e1dd40e28145129e439c42d86810cfe0b344a9818d0f29310e5ef88b9864a2c422dbc5b71a751ee6a7c80052ba6373c06f90ff1b9116de3978aed0f7222e406f81550d5e14c462195a326d2018c01a816d027e313463094f92ba616dcc008c6f9c4243fc7124c6194fa600452e4c4d86fe4fe41d1835921320c4a621cbb9188653e406f81552ea21fd442183252bde3812621c32514a922e60028a368f7306240d58b3f031231343248c43098a22e47b987b90bee39723dcc5670f7217dc7284c4d8a625fb4621c0fd039a03dc9818ef6987b17dc9b04a9f82c2430a518c3df14611e563ca85108e8b413cb7c452787be29220c4c1890e8a1cac29349c3a5021b8a3bcc6511ac51b362159814863b000c6a7418983121d1418e85278a4e) (q (ReplayFast.packedGroup 6 0x506c069825e872b1cac5ce4375853619e42fc800086df0dbc512862f17cd0dbe3168b8486a70d4c4118e6286a718b43158d24863f3aa475b84df1d810c3e2cb85a50c850b8e35d86d9063d0b8600185650ace38f20e4c5612ea21fec3fa87771086317c0e442a5829e06c42b395ad107a211c3da87750ff2072421e817483f314c4bc440238312008c69b872b133507460b395b12cbd0706b208f74834f09bc79a4023866a008a0c8cf75177e3cd20c4c18900461cb40c88395034e00140e041a7872a06440d381c182d6037c0a78f10834f09840c881a7133e4be466985290ad2098479a8eb504ea27747ba86172d62190a0d3c26119a614a42b496bf0b1a593434092c9292e2cac766419fad62300a0c6c6511b09008e0118d3700460b82067d423040a01040ce40c9a95616fc10240b58a5a48cca01975a804706340c480c90e56008c05a853104c2067c0d381c101be23d406795d30c8e346c3dd8dcd1b8e02dc1a984ad273237442648ee726a6404a067c261019e346c323843104c2033c3578a3f201a02dc77641c184c20014067864703a2290c51f862d016e3b7a0d3c19f0a6215aca7c926b2fda161c24a81a71b8e26cc6e841a78db24ddc41e8847226e1dd443a92fd1481067e0cf970301bd067e0e082610ad20014067864703a2067c53880b72d79067e0d585670db218b49bb883f107a211c89b8775033e56ec0d392fd149d067e36c9377108e1dd40cf95a3028a4d242038a6483a302c475a41c18a6215ac2c384952fda49aca7c81d1038229dc4d98a6a838314c42b58587092a5fb4058836f05460a940e08e0883a349aca7c81ab0ace1b643169377107e211c3ba8875033e069e90895a2833f1b642038a4a816b2b640cf80b501be05ac357830e816b067c1308005019e02d432382771dbd067e0d58b3f0a5200142b5858724d65fb424a819f054a0b8c5a0419f93ca276c35d86d903a1008e395819f034e07e41cb82610c8e346c06f86af0046507461b8c2f016e43fc7768c2d2ba6033a011c2610c8e346cad48023201e42943498db306ea0ab47fd439783f2069c1cb82610c8e037c0aa86af0792507463680b70c5e3cbc38c8eec87930984ad480230fe603f40588699019e3b8a1cbc67f01bd07e60d3853104c215aca7c926b2fda161c24a83c908121b649bb883d072e44dc045817f2b5207e49c8982a879349ac06f856102aa19fc1e4941d18d21aec3b043c982aa14c4bf6808b24d61584ad481f907ee1aec3e341a784c2001466981a7019e191c1e4845913fe346c218445984c2334c00281a7019e191c1e4864908b22824636862f0861116636c862d26ee20f489b84310d76074497e8a05098a281a218c0b11dbd0f2613095a91d8e3b341d083ee834f0014298826124d65fb41e481a7081313946e389a91ba1069e1e485312fda49ac3248495000a069c1cbc39713fd0f2629897ed24d6192424a83c9081231a44d98c72881314c4bf6926b0c921254ae795a903f20fdc4d98e09232a38a21fbcdfb232a387a1e4c0050c92125493585312fda1b649bb883d226e069c1cb92fd140d0e5e36c9377108a209c47491b50ca217dc63241a78c92125436c9377107a05fc9c895cf03f256a489b85312fda537a0cfc19f01be15840b586af034e0c3c57f86d90d761a4c28c92550bf22ad2187c2610c8e05549f28f2f04ef18b43178b3a834f037c2b0926b0f2a2bfc57a86d90d761a4c28c85f724a9067e002819f04c2191c0678a9d04c2334c0d38ecd070a44bc0c5932903c1067e0028529033e2bfc4e986d924d65fb457a83f715f1067e0028529033e279434a880124d65fb441e89db0a02277a0d3d4670e9a0e04377419f816209846698529000a15a454e926b2fda17ac9bf964d20724b2432b874f1d6a4d8c01f8408819306340c480c9034e0f7c0cf82613085069e0d380030fe234b20d3c8310e5e14a413b8003034e49acbf68649092a0c3a0d3c52904c202c43248eb508b6069c194436f8356469c150876d0a725b1213bc00313b20a8c13b42ef827e5232171c6950ea621d215ac62d0c5e38f2064c18d0312000c09b853106de10c42b685870bae125406482b5185631640aa85190d3202dc363862f25750ad60c4818d026e03241b78531086215b42c38003056a13243bc8b14856b175c13080cf033e000c15a89430ef2127215ac261019e067c00183c91db20b8c75586991dc60ad4a0288c485c736dc1d98db4833f000c1cb40c9886215b4298836f0b0e1254130800329f249acbf682e302fe116406482ef291a067a24ec65d1dc11166a7c85312fda000c2b68587092a49ac18780b104c20a8c15a8ed088630dbc00189a4872f02c405b8a6086df14c413080030ad2192424a8cd30e5e0dbca7c88cd2d565ce4171817f227a58043bc865d01a24dd40ad8a670c6e3ee477082691fb10dbe1b78261019e14c46698569056a3b1ca0396b121350dbe2988649092a0984001926b2fda0c3c15182b50ef219747f4430f94c626cc52f42e398b626cc62b4277a4d65fb459289a9165106360c4818d04ee364a13cc0bd106a05f40c0874084ef0c3c13b872b05c609e46ee87b91bb20dbc52242798e560b8c35780df0356055434c83970d8e09e453e94f91cc90e5e13080fd01623c6476080c929190b8e395853103560014324849505c6) (ReplayFast.packedGroup 6 0x487a30dc4dd27c916463c686a0893347dc31c440988ca102205cc0b902cd118e16d861a805b440401643f985520fe2190c3212a5d11162ab849888870e1433e441d8886118a1dcc2db07710fb634586a7147d064e408880d0ed648fc405905f1012148425b85f703260fb2209c6db1022202c3b788090f5214840d8953524d2104c055814508390dee1968a1286db0aa42fc86d514ca19e20d7cc81065a2b320d6cb210de22b3a032c72d0e1e01940d68a2d035e087e1978a56835f0cec15681fb0316321cc0c833b1022202489b81b10dba231c975864d0c9e1a7c0418811101a283446d88df191e06bc06f857100d2322cb1091f90d9611120d7c81110161dbc2ad814f11861a5c34787cb147216420d6c36d0fa10196408880b0ede156c52580651a1e28046ae81fb25ed01961568811102a1d74406876b10161dbc40491370a4207340018a67149e44e40dc86e506be4eacc0f80df065e053c67e8a29123a246405882a3097a608c10f81150a8206b40d7804900ca0dea527c5210ab60cfcaa697c1149d299e0fd833b190e0cec50696731901292e52587d1ae7620444048a572a9a4ac415680fb28a203543e84a4b90222024a6e980501aa1f44516c33b192d1f461e3833b191d1c3e396870f0fa22b24530835b13a11f461518a2d13a11c3e57687d106e21aec53089d10ba2202489b82ad03f6062c56e86dd118e1c3c572864b0ba2203c41388150eba20343eb84bd0a3e2acc52585f901aa1b5433c81e314cb1a2c312924094c30db41b847d18a3e0ab45648a2d13a259cc51887d115b928b65598a2d14bf0cb456d4a2d95da5374c028a1d02421974516435b85522aca124c6d9036209241ad4347855e461a124d0f32ec60d1c15c868b0c4a09245a24a5786763212527ca2b233628a2525c93902262b8c6fb8ae0948312f425b8a58947f230c06f45b5a21616d2518c55b016212f46684a2f9eda0c1c7a24a2d95ca19442529004944b15cc849858904b2095ca9980a508de1654005981f079923a629988e8940f59047bf43ed829e05d43fe83ed032d28160bf97de858b060c0ac82c52f95272604580f500b22722500cba1126628da4e0c2611381277e4b88a9c93b7253c4e849718a2a25c24eccc5d00062d7a4e4d819290a0c6a4b8c14f1255257e1c289770cf90a9e0d582a69257257cb97430581be054e0bf97a2812b06c436d8c1f233a586c404880b1256422c3d4897102a605249c7834706b602541828179242d0a9e31689c90dee44541534217871a085a4e4c62d016e12c498549c388ee0a9a4dcc9b91f512696bc0919c88ef06c423b499d896e357a4cad16315190ea61d488c4930b077c0f08509187d125e6fd8e09092e380a4b8c55f0f9510fe0b1843e91471a2c34988a292cf05140b1980101bd257628f919d101212ee84584ba92a705140b1935b02de037a378c5670de1228e45180de929f159cc3f9752929b502c8654947a62e037a415c0eb105614340f048a5a8865d4a25dd3351a950efe29583be887f15bc21f4069897601a43eb923f0ed62292378c5d110161dbc89286f0928725640ca918912b5229667988a491eb4e2cbbd4747abde1d1ca1748e98306057c03e81a2918b1b6c0d887b491832d744d68b62917317e4b6b45638abe158a3e3c6930f8d2126524832d1429211662b800316b120fe52f800313e9208eb428822907b2ed419a8a969077148c8f0482f8a624da2411c8b915fd207e98f86db17a120061ef8aa48fff051493286f68fe714c499d47f18b2a515a3bcc7791ad51f8689287568fbf2ecc19a8a948fab4b8ca2847c7aaf247a23ddd3ab0aa11ee68e880de8f6f133cbe147ad816e126c80b81271dd51e769bf865a8f2b0ec43e691252e3d1e1e0018b968eef0a6c3b9cb9513522e622b1c5631af51d863f089848eaf157c9ea42759d0a39ec13a8e728ea75904742471f80062d92171c51905c50fde2af9588850712c453042698c2e0a0c2e7871e8213392c1fb41039faa09a47da41018212040408143ad875a0ebc41d410982123a9a081cf0302063f8a086c6170ea61622084ced102123b6a080c10d02023c1a3aac37f04b1033604d80cc8ea71b94595474d845e3a723a2cfb51dba09a47ea46ef9f623f441348ed68d8f277475a4241882e14d2083c2411fca091c74b4105820a041c74b40ff81fe39fa362c5e92f5513062c9859521a2087202ac03700aa13047fa80848d430024c24468784c2096a340c09b05024f3a083c1071fc519fe516800313d903fe75a80ff1ded198601b96288b7f4eac32e90d925c616fa32bc207040a16549f645ff8a8e4c4a2f5c549269d1776b798d668b7f179c24642d3a9520b4a2dbce932ff2088c74544838b6e120c7da45b7847608f474e458d9fa23ec41358ffa8acb086c10c85930012082229cc2190436004ca9c4537a0063ecc13a8eda894f35e451784a71af9149e009800b010d14062b7898689cb172485b4105820a3a6c0848e7689ab0d5c34382d8898300dca9d449d81123a72037c04f16f1009e013806e8483090c1208e9c821f0d44a994105821e041478344598c3a10f613e93c08863173c144952a88131734991436797262e441b38b8e880f547c5d043f79c9a39542568e5e831b06346c9401980322a9c0358a988033019c00c43c993da036c5cc43978c2e)))) (q (q (ReplayFast.packedGroup 6 0x4bac32682df0692093c3cd83d90f690b460fd941715d50aee07089d0848307ec08fd11d01bd03ee0aa8bba81c303ec19a80e1026d03ee032899b01c3090419a8065068e047c1c48241288e1c9c0a680e1037243dc8c880fb28a211cc292864b0a12035415d8535065e36742228d9e8577037c0b588c3029e3c3c18390a481c301941a3811f07120904a23872705761034075854903c21424b4188111016417c8f480df065e518c0708d9685770b441a38065023e090439388230e4e148415d832f1b2e3f2c6ce42d1823e019412083470e4e208c1c4882b0872511c168881110161dbc1c584a5078213347bd8f690606365c60689c28783204419783af8872203491f880b0ede365c6cd89c324b249a42b7895887170cbc6cf434780ca047c12083890e4e05342bb818b0d920e2c93b9831225e5374c028de70352192c1d780d50116204447b880b0ede0d1c4bc88051c52111471143479022202c3b788090fca148415d84451b5a373425289c324d2609c1a342bb857637421a3c44508f60f4c6e142bb9b5e26c46e54241878207ec08f83890e4e0f1c12090f701f6514432583bd01aa0c945888b0b0e8e2c22120c3c7078207ec032811f0712511c393855b05a20aec120840d01d615242a681b703c245a4284850d0a1e111c4d0946328f24ab42499411007e51f483a969d0cbe3b341a34241823e1c9c0fd83c1078e156c1de8241064a2c440498b02878f0f040fd8065023e0e24a238727029a20ac25581b921ee464429285090a6a037c0b586af078a055430d83c71e560c1c78e45358ade18643ce94628957047c1c4882b01160f040fd8065288e1c9c16882bb0956458c87383bb0a561334b4f8167006a105493f850d03b912ae1e081fb023e1c9c2ad8447064a07ea223cb1116062c1c91391ca8847129425b8b30878f129458542bb8ab6037c0b582bb0d5e055430d87f51e563c8c42183032872453458143c183f6019408f83890e4e05342ad857703161b241c59277306244bca6e9805075e0ef41e28241078e14ac1e092812e290f1e06a864b0ab642d428885130af6202440587e5224a50bc58d95ad1681090658c824116750f1606f82bb20c21e7a1dec4b1094a2ce21d7d8050116062c6f388f729ba039c2a6912f288e1d041de90b50a2214d41e2846f22de18443739490871f01944cd42bb8ab615dc06f93fd0c360aea0fdc06515b1047e1d781fb023e01941c74323864634fa1d7d12f00ca047c0fd80031a5a0c764bc8d4e83f7000c56f811f878e01941d781fb023e0c744bc83231a790f1e03283af078e07ee0dc8381287a00c43f691ef03f50f1e03287ef075f019489794dd300a03541d7811f102220241e38d5512f234ca1d7d4dd01aa60142ad8aed06872b9425283c72ee50c76694954d1a55090628f898883f761c401840658faa0cbc1a182410faa07ec032888684831f5419780650482221c3ea40718e9601c2120c065063a22941c8818b0d92379c1a186df0e4606c434f875f00ca15dc3ea881101ba202c40783b50ede417c41384230bae0ebc0a78175076249dc0f090e90e1650d431e84472062194c2ef85e701ea14440288240888f000c4cb91d910e5108e1a1875f0dbe0ed41c886c90e46192c0c58de70d3e01948ed8625088e108c64844478006127cbaf961d13250ebe3ea8343114a03741c8818b0d92379c36f87230d3e1d7c2bb83af084640c492081dc884717a44de43af875e26fa109d09f04250f5e2ad92b7076612ac48483d507ae0524223868f0d2e108a452c0652e811d7e3af834300ca1f540fd832f110f000c19d8cac8fab019409b475f8686019409b82b1000634042bb87330dbe1f54408880b0ede1d7c0e989c30b12476a3eac33b19751d7e408880b0ede156c0d881d31386071c0e286a701560514a0390950c0d0d0e03296fe858f0b1c1a1470f86760cbc65b46a1a12a23ca341c7e11015196625994ac835b1b6c96e884f0ede1eac892824880cb06b403287270cb20cec64a46598e4e2baa209c16505fd06b632c8065035a085c10f41af865e32120d6c1ad0cb20cec64341ad8cb206bc25e927d102a1d7440591250ede06b403283890ab625c494a85d70d16104c4c2829b01aa044c03380008cb301941c4801d111a28bc56d41ad80ca06bc32c81ad0d060e24393833b0e1e330a341c3890de21a0c38786f1065e347a341d21319fd06b61c487270e1e06b233ec6f1159119660d785d1101a48fc40591250ede202403284bd01fa1c9c2ad96731a1a1d9436d8e75252a1bec05580ad0c4a18a431397bd0aee221c569851f262e1a3456a8c0d0ade2b44b0485f707620fc43af867c835f01940d786590d061a843ea4683871247ba1bdc37b148d19660d786830cb21f56342832f14211a161968a288cb306bc34180650e4e484c32c833b14251966408880b224a0cec510865919011a0e03283890d421c3c89c806507121c3c1f794470d422044405876f000629cc0f982d90d06165c2d586852906103466780eb0a9215340f091690a12444c23b84a88fa31a2c0a282fe835f06bc53089d0835f019435081af07121c3c3c6cb03065a2ae20d7c0650d420e24393833f288e0fbc0d78a7313820b641878f748e1f43dc3ea98168d4361ac4de40658aee019233ec5671189193e2ac88a48c73126ca3645178a2e) (q (ReplayFast.packedGroup 6 0x175c37983e92e821b7c0af868b076a32248cf88150eba000c19682a90cb237ba0afc4bd0a3e4e1c36a86bf195a1f0c154815f022906de0148003036e0aee2fc8c88836f000c0328029038a078c52d88e92b8656cc076919f101e209c0e5833f0aee06dc399429385521962076c495097a1294141913f14c60094076904c850712f414141e380ca150c0e241cb80525bfa0dbc17f07221b2417390f506363ef40f18549036e192c36f86770ce60a6c80c86250e160bcc65141c58052000cb7791c6836b25bc19688ec81d715dc24a8df52ebe03ac215848f213a20aa0d4c0292e8105be035938082bf19e4304841c822f07cc9124113828a156c0e2816f18ed01f62bc84b70bf65c82014c11300fa057c03295a9022e00a40d480df036a0c944b441b582fe26dc2a4872707120a4c0f041a982aa0c9495c84bd148d00a6089806500fa1c9cad4817f00522544bd1831c8053044c032815f2b5200a40b6cd97065a326a014c11300ca05fc03e838903c226dc0da854f0e4e057cad497a301be00a40b68a050a0e1c8c0e58a2e82db16ac4c782d92f1660a2014c06500fa0e241d1829b0a3e045c089817f03c203544db85490e4e057cad48a471bd625ac2e884bd146200a4502880d1a3e14cc3eb923f000247246f041178226019403e83890e4e156c08b86bf057a0c94ad4895102fe0784075808b2b520aec4378db31b5e037c252929f0d2605144ad923b1b55045e032817f00fa0e240f080eb0116044c0af95a912d2379415d886f094a365c06f81552571044e032817f00fa0e240f089b70a921c9c2ad8113116603ec06f852d05265a7c9ef8c3e822701f4032817f071207844db854f02be044ca708a2e822701940bf97a301be40a440a875d00fa0e241d1829b03c203544db81b503521c9c0af816d097a044c0318116857b05fcbd1831d057505b60bf97a3063a0aecad4816d10d6063e0ce88d7006e063a15dc17f03c225dc32a419b8db20b420c7c1e11052063a0b6c96714a5045e032817f0ab606940ce8513028a527205cc6030a665dba03ec2ad02be01940bf944703c243a408b80b900a2066c1d1888d00fa09fc01b86d280fb01f407e816c83370aec301416d80020aca08bc06502fe078406a807d2f460e8c06f829b205220543ae80b900c612f408940b980ca01f494481a9033a05142ad90fb0ba101f645a83a102da0194ad4815f022e066c176817f288e07848748051017201f42998bee817305b4032817f03c256a408b815f033602e444680510c06021401b827e8577055c2f0840282db22d403295a902be045c0cd817f034a418c0ce852d0c06285c05c83a1288e22340b6947300823cf205cca0f142628448ca8a228013002400a80b8844f166c2d688e30d620b920cdc06502fe22d40cd811d074207820cdc117033634ec1998c96833701940bf81a50a5a037c08b82ad03c2035407585db1a660ccc6474117822e057c0cd88b50d0a00020cdc117056622d208bc06512ee23c40bf97a301be23740af855b044e045c0f686f4822f150c3018073043223c40bf97a32b520d1c1b283a11082045c0cd82bd23e9045e49888d7030a045c15d82992651089e0bf97a301be06740ac854312ee23c40bf913d0c06089c0f682f724be0c8c01283a10f0a4b2c1469240844f06740ac854312ee23c4ad4834706ca0e841c58323044e0af6473890511de0af4472438b8a2a547410d81330b3e125416c857b20c22c321a3c54312ee14540bf97a3251207841d1925f0a9215340758121023207cc5288b0d1c964ad21a1d65521720104a494323a3ea14140bf913d033a1e3c8bd431d83e6166c0f685ad0d560bea176c86110fa21b48ca8866857b1b74ac642bb823a045c420879282bf00740af424194764c5c521415f960a15dc032872d026e090401cc17f070a43a40f09147143a057c01c4241826e451c0bf838521d20784a2398191392020c41440398a9a06849a8819d0a0a14cc18d961100a254244e48085056653bc01c85d8826f0e144af832680cb000c0328241026e0c8c032912f048204dc001831c826f019409b424180ca0e3a070c8111b2e369460680e083f70e241d140e1875e3692032c0e1066a038403287be83730cec64d411180ce0aa415e403184a600c2070c24103720bb403282bb029a0e0439380e10686174425e880b224a07ec1e28111068e25fc57595ef064a2c221a3cbe330dd0d0e176806501c2274c19289d485db44bc12042bb85760194a4a42bb95da0aec17682410372479406a81fb233e202c82f91fd01be15c4372855b0686475c571835b12710bb60fd834705da2c4a1a3c1fb048206e407091e501aa0bb44f38b4b105a467c8f1869501be202440585410a7a1b5c4e287e530b6051459e856f21ce475c59b982116850bb657591eb03f50b46341919e849f0c94581424181c207ec1208727049e156c2bb82d113ae2c84a4591e30fb2467c25e85411632202c406856f0ede44944e281c70dee0514055862521ce582458b82df8762536a168c2410e4e0b42127c0df02aa186c409424195ba0904168857103f606c4070855b0aee0aecc2d824f167a467c405880d0ede24cc8ab81c715ae0514055863f21ce582459b83b109720bb4a6d424f85761b740fd81b130b6156cb3985d11012202c3d491370ede455c0e380ad118e) (ReplayFast.packedGroup 6 0x1a4c153979285b31baca908a2e85a32b6c8f4870e84830dfc8c0914f01be1454814880b20be156c1618217b0222c320e2c217038a037c0328c1304820b4461142418d7e01942ad85770de61a4cb31895b055e0cb43498bff1902368431687fe842f071406f8065042e09040e582d18e4e0cb4604424180ca1a4c4618240842f0194550833b17f107162208065042e064e604833b156100be01380df038a0b44017902910121454ad7880b20be203491f91370fca064c4a98da0832732142fc8d410c0612dc370820f1f1235142618d42805f071406f82db067e1454ad78919123a2b6c01786bb03250b4601381c5057701946098283865a2fd2120c32d1531072e03281ca838b1c3406f85150aee0dfc2209029101a1f5c396921d0d160fb435d96f70da906a62bb950682ab07cc0f68b0c81f701946094049acaa19840ce4027804e1c9c06f80fb0092009c0d4815503560a0c4d38d2a82ab01945018c2902aa0c9495c8c3b096e07120d4c727035206ac1208283a23a36ca120c9a727962bc20d4c065185220b46294049804e1c9c01380fb009206a451582d11ab601942bb89531b4249140274049804e1c9c12080fb01be0b6c141898b131a2c84024802e8507037c814880b20be47a456e424181be03ec03280271546053cc14872718a503ee013872701be009c15d828305b203ec814880b1012203491f91250ede1ea4357824105da40a4404908b266a03ec85297b31b490bb628a8d072b8a0ae449d8dc70bee12dc9ad8145033a180c03193811f290b6614182bb004e1c9c16c42e580ca304216cc0df00ca507416c8c370666301a16cc51500ca156c34d929513fe211c8ad87f90af615e49c38495094a30b41d88ae718610aee01387270576037c814880921164cd4141802705b20b9498b8a5285cb009c14182bb05b2037c814880b0ede20243d491251a0e0ae449d8a3485b3037c16890291012422c99a89531b42180c7b9931715110b462bb84292cc20abc06f8953033a102ca8a851b12ad0aee01387270506037c03282bb262e282215dc2bb057f019461142bb81be0aec36d80650ab615dc4b387571b42211c43c915b065a26d215dc0652b8a33c2141c0270e4e037c46a80df262e2baa0e5caaf065e31220dbc1b711aa2aba0dbc06513bd02561b28387242a224444980951621009e06f81b7004e44746954139a23a064c0174027836e009c6ae402fa05220343b5880b20be1dbc404908b035614540a788c302e64b1cc118175065e0cec017404991861b3c0c94027836e072c013804901be1454ad78a2b2b8a34f2024c0df20522024406923f1016417c51586bb226e1f946a885f7096e3a941078d551aa6130cb5a402781be06dc0e582db05060fa4013402f8d1e065c024808d005e534a013d02910121454ad7880d0ed6202c82f876f211606ac56e8921124a053c4618173258e0cecc1181750d1e065c024808d004e00be01787490f421cdc15f81388507037c0db86bb15ba064c6a841cb836e06a20e2d5c5189d06de06f81c5036e48dc07d8d3a836f06dc03281cb1872282c0aa83252572312c25b95c518d5072e0db81cb00ca27f403295c528024b7c427905f23fa30420e5c0650ab63064bf88699182106de0db9029246e202c42e8bd2838b07140e58283246e28da141c0df205220248459335246e0a0c4a98da1248a32e2141d5c5246e5c8c6bb41cb8396019461241cb838a037c0e581e380ca27f20e5c51500ca078c1cc91ef0a2a078c35d80650ab650040e592df28aa14cc03f91b91b42213c24a850d028a38e20f1c8dd0dba01942ad95c503960abc1d183650d765154a6a84a5096231940238c628397019435d86dd0ab630642bc85f7096e5354404880f226e209c60588c72a0a180c60e83f52002130c60d41c5838a037c9e4923715d9071606f902910161dbc0328477153906de03280fb182106a60328c1481d712f4487406580ca06a492d80ea836b01ac50f415f82fe0e4a077c55b0d0615f2076c3071f8903ae00180291a9e147c0d8802900ca156c00180eb02be06dc0da80ed0af6202c3b780ef038a072cc2d9296839700a40af81b7000603bc1928a48838b156c90890e681df000c01481b701de59720dac0ef0052000c0da85d6836f057c0d881c5036e00a400181cb30b6436a0e5c333142906de0e2855b0a3e000c032802901d6057c0db85d701da15ec4078827101a1f5c07781b10aee28f464e8db70bf21f0c44e93d70c9636fc0a282e7237e46920e2c55b0a3e000c032802901d6057c0db85d701da15ec405876f2e7e439a076c4bd0506439c633815b01d906de0778029000606d607d8d2c82bf03ac2a1806482270f5c28b40eb8ab6147c001802901d659f42bd880b0ede03bc032817f0226057c2eb973f2385044e0148577003a1cca075c0ef022601940bf913d0052000c07585d7036a20d44b6832d11d503ae001802901d6057e001880b20be47f4b2e411380ca00a4077817f0226175c296974107221b24ab28de710dd044e014855b0006044c2bc96ca81d703ac3cf41138052000c405905f23fa34b2077c1e300ca06c40e591f70226057a076c871094a0a0c0768a6301de41320afc02900060aec001802903c601940bf81c5036e467c40687d7109259cc680880f104e20543ae880b20be419403181cb23ee))) (q (ReplayFast.packedGroup 6 0x156c2be88090fca422c386889b05b235540c18c87097a051428a855b0afa203c41388150eba203491f87d705521f0c0b7864b1aa237dc83281f71aa505be28a84b9239217f40b7415581de037401380df0a2a156c2be880921164cd4405876f126648dc0d580af000e1c9c0aa417580c60a4a0aac007028a037c28a855b004e15f44078827102a1d74406923f0fae202c82f8d4d030605546c08c9705520fe432c97d71aed0556687851502aa325c21c8949097a145415487c30bf2079c3048175270e472436a85bb0d7a1ae439e41758306020c0a2868b09be0bfc1da81b504021b8c7dd8d7681df019460a80070e4e019407781751849044e2fb811282eb009c0d880df0a2a156c2be8809226e03f403285770dba231c60d87b525d63074059841f0c96583406a887705522fd2077c0070e4e009c0d880df0a2a156c0328c25097a15f440a875d101a48fc40491370dba231c3da92eb183a107c3258df7183204e45fa40dd804e001c06f85150ab615f4405876f20be03bc0a780dd036e05d41d8819b00ca156c10b81b103864f5c0558425057f0cec600419b81be14542ad80270afa03bc0db819a85075a9c607421786762fea0cdc0df0a2a156c013857d10161dbc0328c0b12663052077c0070e4e03ba08fd3d915ad03be03281cb1539005600a8964817334ac91b8d3a80ef5c842be400781be001cab580df000e20b415f4007800e34e403b80ef023e037c01381ab05ee12f400380b90a2a156c2be880f104e20343eb8d31033634a40bd82d125825b3c697419badc2192c3e18c82823f037c28a855b000e15f4405880d0fae449440491370d2646dc69d40ef81be14542ad8027000e15f403b88091a664ce4077407785ca001e0038d6f0172047c03b91fb000e352a03bc0df0a2a001c03b80650ab6308c07dcd4b277e365203bc007023e02e4161837f03060b1c9dc814506fe453c01380fd00ca0b0c2a593db01be14542ad857d1026202c345905f05f6138c1348681076211bc61181ab27ae35fa003c0fb0172047c0cd91fb0dd60e0c5e2802701be145425e86f10f3e20343eb828301065e4c0038077042d001e01380df0a2a05ec96080d701b212f43cf8809211606ac9cf880b0ede02bc40687d730521a4c96286bf05a205241d286d50ffa24b400343078be60e9a141c02701be03ec0d584bd0f3e202c3b780af10120bdc05c811f033647ec37583830e1a2f140018283064660a49628145074a0ec4299833f010624646a18077060e481c20a84bf1a890c8e01386f12f250a0e06f80270d2612f43cf880d247e1f5c6a091c9190903ee03280b90336047c8fd828301f5085ec148693258a1afc0a283b1042e1b52168c6bf1c7d085e2f8944e83370b4408f80b90336085a17bc4bd0a2a156c2be880b0f9a0bda183d08b2efa2db49cf842706fa05e40bb87b0842f15dc2ad80df0a2a009c2be880b20be085c3e68809211606ac25e83071a9a05ec960939f01aa36248268d8105ef02cc315935f05ed0c1e06f85150ab615f440687d71a9a1afc71f8d768337066c06f42f78a2a156c2be880b224a02cc315889718a24f5a168c0df00ca066c612413980d64c9205cc0b91a72251c69580b98172356c05c8139023e037c28a855b0afa202484593351a9648dc6ca8429192a17e41908f728173037c03280b9262e15dc69e832d009d02e609c811f01be251c0cd8d5d0172037c0138947053614542ad857d10161dbc0d580af101e209c406923f0fae12f428a8921190e1a4c96285f923921b5433c86bd0d7218ac31486270e7902e606f80270306251c1688387058e341c17b818330521a4c0a280b885ef59143558a6f2acd02e617f8c87055217e405c8ff085b32dd46ae42d18a2a156c2be880b0ede21d467f413980ca308c03289471829047e06f8515004e047c81481b705a22b6406f90290a2a009c0db8aeb0ab6037c28a8027205206dc405905f038a1dbc43a82d902722bb4176c3830746297c00042d981be14540139029036e2b22168c0df0a2a009c08f9029036e2bac06f8515004e40a40db931715b9072e576923715b906de406876b10161dbc404908b0356053c0b992c7301e608a08fc11f00ca304406f85150ab615f4405905f038a072c2ad80df0a2a01942be880b20be47a454e411f81be01940db8c14804f037c88e8026805f15ccb734027804e00bc5134027823e037cab5802f004e34a41968c82804f009c06f811f2052202c3b7802f05a24d6c1bf95c50306037c0a2819d0c1e06849a8964f06360b34a8a8593079a1ac44ab42d181be047cab580df023e40a44058bd3005e5c1c06f42a79a760906ad78d2883c715e4634411f805e047c1724139a052202c82f85152b5e0b42017c02f2416009c017813901be28a40f185150ab615dc8fd910f042d078e0f190291016417c1538a550e4e0902153c32f13a109064ea91e914a5078e28a855b038a417c39d41398e1a00bc01380df0a2a156c2bb81e3205256bc405905f027228a410bc2c306fe44d48c093db229e060c58690df0e5a09a4a8a904705ee335a09cd0291016417c28a95af067e156c35d81c510ca21a409c89d4838b0b0c1bf9181042e453a017c02f004e090406f81c52052202484581ab00ca0a9c812832d06ca0b643d742a7838a09046a683830e4e0e8c6a582af01be) (q (ReplayFast.packedGroup 6 0x660328c1500ca308c00c80eb00e101a62e880691019013e027802b00e215bc058852d231e058c277868b21ce0ec404781151c3d023e2ad80650056013c03880b10ade463c345816321ce14b427783b1011e03f4929919f10122034845933512ea536c6fd408f98d2023c0f140b1809e356c027802b00e215bc0e282a721ce05140588e272b8e035406d904d1c120cbc5a040b18aee598428f8e4501620a8a153c071054e467c404880d21164cd458880691bf50a9e2bb855b2cc2467c405876f12660a8e686800103ef0cec57541c58aee019455796731a1a0cec000832f2cc23122027c02b00e2013c2968091233e2034038852d02c615bc8c790e709de0ec434584bd29b635420a3cd1f09b6348a08ad19f011f12f42fb935d1019013e0328577011e0454027878c822b01c404781150aee00ac2b7966115ba1484408817310162034960876f01aa036c43a8147209a35520a3c147036b0cec000414780d2348a08ac065012b085c551408f80e2237401580fd181a006404780950a4254d40b980ab2582035404480fe812b0b6c08a851f2292025208aca191ed9023e0388c0d0aee59841c386c9011e19f49228000811f3034290892b0226586c0a281950a121a2c73f831b12060bfa00cc0710056303403280fd0032309a015c1151ab6147c0a3919d101a202c3b78115005601c42b7808f036a28ec19291eb26b6291c52e8145070e13c20dac52d0ade228c0b190e709de296452082de811f147c8ce880d247e1f5c405876f00e214b40da808f038a34ac192935b1bc2051425b8c3c838b01c40dbc52d0aee05ba0dac51f233a2024845807118ce14b421f8163005a59a4104938f032f0abcac34147822a00ac0328a0318a6019403888d9214e313c296855b0af217dc25b880b101a1f5c91f9361028a058c614869513890456038802b0a5a147c2ad8115246e467408988091016422c3b79335028e065a0cdd73f2389065e2b78a7d14a60e1c929973f09e1051e28f919d1012422c99a880d247e1f5c405876f00e214b4089855b0aee051c047816f1bf617dc25b915702eb05149b0416f82921cb20a3c51f233a203491f87d700e215bc8c7816324a6020434590e71512018c36a8dfb096e462208ac065184601c401580eb8a5a024628f8112811f458cb4f90a6805700ac6ad808f005623740388147066a0454048832f01c102460d5814d233e202484592c701aa48541b2880d247e202c3b7856f0ab61c5c0b7809101d505be8b1904d2e2d04560a3811502ab01942bb804f8676013a08ac08f028e00ac8cf880d247e202c3b780710ade156c08a8155012229620aac0712d26439a08ad21506ca05cc8cf880d0ed6147c0388155022a35420aad19f101a48fc405876f26b601c42b7855b02dd051e0158adc811f01940158aa300ca085a015c51f02aa4674404802b011e25e425d8d3902aa023c0158a35242a0d940b9851f233a20343b58071028e045629590e70776458c26681450229051e28f919d101a48fc405876f00e215bc2ad8d75012305bc9ad408f95d600ae0aa851f233a20248459335101644943b787a9036210e403884dd0db639d4a0b92591256193c015868d01224b1c0a3808f069207ac3d18751134a5ea2048c02b0db6202c892876f10121ea40d8808f01220d220aac06502aa2abc032833b180d05be25b85f70a3e250a0aac07100ca30346784149830610a4364805e822b065c17a80632521044eb0d8c79125503be1398fe281d736ac58b8e1f01bb232440840b98e4e3092038c0070e4e037c28a855b0afa202c82f807123fa34ec01380df0a2a156c2be880b0ede001c03880dd035602bc82f91fd10120a9c0db80b90dca20543ae880d247e1f343f2908b0d76226c4888ad9122a34cc0c180eb1a6202cc9eb8113028a34bc8328175190503ae28a855b0afa202c82f91fd101a1f5c0758cfb076a1a2c4ad86d5270e34bc2f883b10a6642b2075c573097a156c2be880f104e20343eb80b101d605bc06a85f7209a34ba06ec5150ab615f4405905f23fa0b9205cc5150ab615f4405905f00ca47f405c8c1080e3037c28a855b0afa03bc06e80070e4e202c82f81c500e204549df8936822b009c0d5985b1a8501c606f85150ab6009c06e80070e4e15f4077880900e206ac8458115277e05ec35f8d0f25824e7c1db80d51b121a2c826895b1aed0456003857301be14542bb855b004e03f406e857d1016417c0e280ef101201c425e81ab0ede33f41db863f0d164e1c1d887db01561764235846f097e107c5b68d4480e3009c06f85150ab615f440580ef01ba001c393905f038a14540588e450292156c07580d701b2036c06a857d102a1d7425e82a3022a06ac405876f015e06dc40788270f9a20340aa8071277e05ec35f8949129636042818739112a18bc224830680e3350c48e891907ea18bc224807082ab0a8c25e857d101e209c40687d70dca15cc0aa93bf02f61afc4a4894b0a0605bc39c85f30bee0e9a0aac5731a9a35140aa904d1a8105be36a960322cd055672496db2fe103be06f855b0a2a03742be880b20be071415d40dd800e009c06f85150ab615f4405905f01de06ac06e88131c8a138c9eb868b015602c41d881550156354c2128cfe82ab001c91b87271b02109468740dd81be009c00380ef02aa1c9c06e8d5d0a2a) (ReplayFast.packedGroup 6 0xcc299801f034240ac376834f277205b406f851925aa03ea17ac2f517410d1e884851901f63642191cc7d00e22d82186c23104863d0a07dc55501f50c2635d869327a24aaa17ac0071b250bb606383a307060d9405580df2b52598c93585310c0637140a282f505da069442c818104310bb6055926b0a625fb40638dc5028a545c42686b705da0c1e07b910918460bde3e9865d0c0633bc4588f0c85eb0bd48848c9485eb591c176cd950abe1a4c44c9751193e41ec3fd81ab2ad1045608a8c8485cb13e46a642df8bf25fea127c24f05be0c94a0b8bc285bf0c945db42d189a21e249b242cd8c4a13fa0e2c7290e560712163c3cf24890aee54095fd16990ae66a4837318410a9e39481c485472b1c91b8a9884f70064649426d93fe57f44e941ff939657f44f440bb83fe002c2948569196602ea03bc5f900ed0956b3d8e7c849f2d7c5f88bc1179a44ac5d8422d891a123c1f090d884271b941da85712eb6469482384090087010c109421f855228ca0f4c6691eb9079e15489ec83cb217c3a741e380e2324a0e8cb7b169a2de45b4869116e1073e19a8c82838b15dc0c441b79416474450441b597d218ac5f94031803600c20bac379171d05be67b8c05196a2ddc4128cf482db06245ce4155806a0742075c01f02a9038629680eb01c10556009800b003602c20a5cca5064a32d20a3c4a5097a27e208ac2a91451044ea3290c128c502eeafc80ba81d742e4b2a962909de0034a7991c081c314b485c975b09e647040b088fb203d036603881b70059024e166966e805b006446e86eb070600b4038857701b2598c00080db138e07440208035012603841b84093adc2085413f940922ee024a06dc0010dd60e0c03480eb2a4209fc04680da81d71b24b70821102264dfcb26808d0cb60ba413f830d2a125884075411394d2036c13f830d00be542429580eb846608d206dd0b904f6518427a40d9803223741c191ee812739fc56c8067144d023613d90a8809b2f140b1852d231e565417f82fd0a8e0eac0ff80932b8602c2016c02d00e2058c296804d11ba036403897970d165d4c40591252cb65e4a026c02d0032237406d8001055e0cb4ba9880f104e20343eb807101b20132034c6030946164c046404d8bf2147c1c18a29055212f433b81e70c9618ac9b68d430d6e228c36a402d809a06ac016806913b62b22034c1ab22f20d9418a402d805a006407082ed00d1038600c8577036a598a06ecf891e8e08b47ae40b1ad9258aa046c4a3218e0efa026c02d03560064026836507060232026c019005a237437582c92a4201c406d82af009a03740e7827f03ca149c058952a81bb1baca9096c900e20384094807500f655fc012888f2c2615bc06e40e1843e07945178ab6809b0abc375952100e2180c251852b0b2a1aa42e489870a02518412d843d21ae584c22f804d2cf6037610f83bd1ee1013616d804c81b700642bb96628163165412d94610d420d62049c2f10f2213ca046d17900d32f7c576404f85860c4ca57914f04aa094c1618689009e0be417d816502ba1aa4450404fa29e094cb6481ff040220e45f6402d803215dc015c8e10e590066015806500321bf400c802d0056257200cc57700e20064296816e803300b401580190aee59848cf880b0ede35fc0e982a2805b356c015c02b009e00b40329417182100ae027802d003200ac049806518820cb4600402b80e2494c027802d003200ac0498065057d013e0328c15005b013c0168019282e34c4049804f805a0064027806902da5d4cb89880a80d336b41928de2809f01c40db8019005a06ac027919f19d2202a016c01901b600b404991491a8500b606d808d00e214b40d580190ab602c4ba988091016422c3b788ff005a0dec25980b323b218ac89287cd26be421c034402d80e2058c296855b1b425e8c0168171213e4e3caca83650d160e8c157814681b70234929807081b3058c2968cd703061b2421490412f8d023606d80930032036c57186db0356156c290953502e62044495961b2582202440581450d1602343d483a90ede449417e86fb05720d240f4826d2a4a1e5c0a580d91355036e56e8155233e203c41380b1101623fc2bb9661096218ac1ba8cfe816300646a940ad896218ac93e880b0ede44949ad808f8dee1a2c034c1450f2a13ca027cdad01ba2c62015c06501262aa200cc0691ab601a400c81ab009e00ac0388d2b01ba023c127852d233e1a54192880b101a27143eb923f028a12f48738c3d1bc1023e027808f00d20064038856f070e2b74ba284f0811f01a46ad8069011e47ac1998cc4811f01a40278d2a80d301c4056852d00d20064027802b0ab634e404780b121ce05148ab876f10161742058c0fd233e0c944068dfb12ea1f5c91f85f702ea331a047c04f011e02b4038856f0ab60e1c278814527be455a056c04f00d20e7a047c069003248dc6ca406980e203aca0b804f00e215bc015801922863034034808f181a01942ad80ad22fa2024845933501c2286a056d1491b35023e03280710ade053488c8c0d0db606ac2ad83870e2e34bc8be84b90a3a2024405880d0f920c2449581132c361ea41d4876f247e05143458e7509ea02b41d883c30a1216e41c398192c9e342415c888b0bd20d242d781e92a4a182c33d8797102e0f542fa83f080d3505c6e480691601))))) (q (q (q (ReplayFast.packedGroup 6 0x2a641c08ab9232a092455a4055801e0cec52f404d801e00b65c7832f1509005600a8001009a00b41d1801100020e8c1c0816e805b013400a800f00aa01943d7802d0a4248546048c0723322fe2016c065153200b45624055802a2d92026c0150002598c0fd8114806b00645b4832516cd0056c3a800f002a0194a06833b161d005600780151ada1c3c5884015801e61d41968d49005a0cec5504011855a0452007c011000200d400783a306ca0e1c00a85772b462d9464a816d190d005613d8b7716f24b545bd4011806a0054ad18145001e00441c28387009a037c02a805d30c2308c29880ea80bb00441c383652b4605146ad91091ab9015600883872b462e7c1b2814522122e82026c035002a20bc298818300ba06641d080ba8023568c0a285310aee1ca4008804d00aa05b461180eb8362365435d9619109e1dbc51a932723b2361cbf68d7e80ab356c39495a3028a35741dc8d2b24a61ee2026c011009a2e42008d819228a0042026cb9f16a2568c0a2804d06ee442406f8163164d01363948ba0802b00d400a801d0e59005601a800f002a013400c8d591b220e1c1b2816d238a037c9788d92809b2e7c1b28387009a2e741c38b510ab220645d0404d97a22f3496a8bce802b003c0ba801500321c6c7b64015801e05d402680350d9210a400c80eb300e14b406f8015028a60046c8401583060674a8a8055002a146c17f985882eb1cb45cf80350d9203acc0385130a5a037c5ce89ed172a5c2c035892f101903ae2998148809b003c5c880191ab100d6075803500021ca41d183650aee013400782ad01c32fec6038b4d1812159c0d68188806b03ac29880e102fe1ca4b4a82ad006905b64b38188806b07e43f9803502fe4a24bf0979b21d2152400b80f52b760212070c00f009a03ac0b680e10e520cb461d8c49189617e4a0092f11ff2017406f416d81d614c40b6817f0e525a5419688b7055a28120b6c04d16a103ae026800f01d621e40b0c001116903ae026800f30ea00641968e11188e37a407583650712384c01192f1060903ae0bf897b12fa37a4a238a050a2614b406f98010d3605140c78da2809b003c0e6804d000203ac08ac87f003201ba026c04d065a17e408a805d1ee504562fc80df1a961a4c7bc92731ee503ae1d180e18e520e6205fc56703590136007804d30ea00640e6832d1bd20ae4200404d801e61d400c821f1eb5003e007852d009a060c9298143238a13dc9b4814900021cb42b4805d0686066413f40bb8ad214b405d8841011b01244a2404d811a003c02680012cc602ec2bb818916c902ee296816313c202ec8738dc480bb15a4324852d01c10136007808d017e14b439686490ad201741d0804d04fe03860ab86032cf610144c380810d5a13b205fc52d2cc6192402e832d022a17e47a18f5f045e0952046c00f07061bac06395212d920e8c000804d04fe01a4ac8860302b6058449a404d811a0134070400f801e110405f872d105e216cad182cb2fd502fe22096e1016710a400fd509042a1acc0ce400f801e56a400f80bf000101de2b082e2803f003c1d1838306ca56a45fa80df157e022c611400f803e003c06f80eb0536000403b872d01f600040b680b301160cb46a540b3835605ec1bc8d431a960fe423c80b3096a35046a284c51d7105b66ca8693035614646c0832d14aa0ccc31580b31a5253a475e81450512551a07dcba102ea2e7c045c519011503ae06f83a306ca0e0c07580f70356325c64a917f190903de5bd8b7916e2158c349862b2b1503ae28c80eb065a022c6a540eb865a3532045c5f90611007e06f801f0536000403b872d24d6491203bc0df07061bac394952100ee001c5178d4880ef022c1968bc30abe14645e09829028a4d449b684bd0c9601da00fc5192b520e8cb318365070649ac29897ed003e325464b9109061205140758c9e803f03dc301973b003e0bdc183814501d70c8c0b894f4803f327c1e481e71e09003e0078001003e56a405fc32d182500c637590c306bd007e0078031003e0e84b644031801e0a1c4aa8219017e02ac06f80fb018e00041d081bd01d600c436b816d035609fc1509081028a47446a5417b86f228a20b6cd9502da0514840827e81f761d400040c787061bac07540bfa03650cc0ce401f801e0a1c13e828b0002031c00f926b117614c41d086031b8a0d6409f80bf03020694a89827e803f1cb4007828704fa0004ad483830dd654841af81bb003e046c065d7db2cf24132045c32d13e1007e04580bf2fb6046a007c01f0b36168c0f781ed063a003c3008841044d007e1d1838306ca037cad482ed12aa086400f80fb157e2554b3c817b019606740a2901b221217040db90e518da12bc634417b82f6308c2b085190d260c24ac5830d106505ee5ad8b61118227a207dc01f05da037c07d8955043256a4b3c83a306ca05ec065819d028a406c88490e50c06216464a40cb81964394a19417b87460d940558347028a44243e982f50ac206ac6a5817b2656075a1a3c3a307061aec1b294f502e20bd419181ab0fa6075c3c1885711621c52191c1ab0d761b6481f42f5b0ea2dcc5bc89eb135a2dc20b6c1ab0ac2416cba840fb87460e0cb9d401fab520e8c1c182f5003e0c8c36c836501be4aac3f0884e803f0e8c1c182ed05ea15d41b280df068e05140ce80cb2866) (ReplayFast.packedGroup 6 0x3c400280df06ca03642bb83cf29f2568c417814500c603846ba95c91afd03860a2816d221231ba045ccc301c257f4562406f80de00040758005055e0e8c1b280f101b2022c0fb8c9481f72d2c19d8cf88117037c2b0851900020abc34980e501160c24884958b0be2053c3128ab7153213fc36040e58176139a037c00101d6001406f82af074601bc06c80f101ca0e6207ac60329f214c41268cdb19ca4e6425683b319d6132480840e5800214c45998005063a23344bb94f9079e0abc1d18365178a430c01295df04a60a3c14a82012c465944320906b0c2a0bc405494f501aa03940b8970f184606ac0eb877f0fd635bc24b40f181b2000415780eb07460d9407a80fb01fe2e7c000800501be1a4c078833b16c903c628c80f115162a5c16f8a7e81ff000400280df079e53e4ad1882f028a018c07f8be12b922f9a07fd109036a207a07dc0f500020abc1d180d9073103d600082af01d60e8c1b2800501be03641bf80f516d20cbc07840f581f62d42078ca8129f203da075c72d01b303643948a7b0001036606c80eb01e21ca419d887e81e303ac06c8729000221fc19682c7161d03ae00082af0e52598a06cc72901b2000415780dbacc6006206cc001055e5984063cb8f065a2d92037c06f0e5215dc000800501be0abc1d18365018e008c28c8bb3176a0c242fc8b66818f01bc39485770046000400280df0d320abc1d18365018e20f43ef86bb07ee4aa2063c001000a037c15783a306ca53e419980f680df1cb4063806e81af505c19a8a8a818f00041578387074502fe1998a8080df02fc063806f1b465e9461a406f80322e8c196806e818f02fca2d8019049d02fe00082af2cc502e61368a44815f431c49f82fe811b14b404640158a3e5c2c4049137015e0ccc00a40af96d6413c5a6404f93d227cc40c89fa807351f401f8298803b00a4542400180021cac027801d0072058419d8ae8809f000400e872b015e0e14c0c83270106013a057c01d00021cac01c8161065a352200ec039003a00043958c20809f062c1c290e903c2511c05f91468073013c05c80af005200040638385031613640f080d5064e044401c80df23ee2a1201cc001070a13640c581e101aa04441939447303200a42bb85db01062a1401c8b98818f02bc0638160819712fc36640c7805261d205fc9c9007300e441440b9815e00a42c78000815f02bc02780b9097a0074000851f0d762d44038855b017e13641b2837f28aa305205fc33b153a0ccc3f140b9803a00046098b5100e20c941978c1123ee2a72057c01d01720002027c0010e5628cc00e89fd005227b200ec0cb009e007400080c7017e036439596271b26324c6ac9619109e1eac35d880301ae4a3c0bc817709f6413c3b695fd15d21b7449e894103560c0413085f907725fec69b91f701be1584057868f0f961cfc3cd87a303d60d2a06cc01d072a0002065c0c706fe000439584d9003a0cec5748441066634da027c01d00021cac519401d800202fc063801d009e032c28f84f92e16202440591370ede2e4406c81ab00e2156c0e592112389032e00080bf009e147cb85880b0ede2e84038855b1aba032c1b2921503362bb2065c0bf0002136419d83b915da47dc69d404f809e1aec1bf84d909ee147c25e970b0bf2203440783330fae209c36a837506da1a2c312914b208e2e342b88070809f0dfc26c837f06660cec69d8441009e01c454b401d800202fc06d8a370a3e07340758809233a520444293b1291200744fb89f5092a051c2a9863f019503ae8278a2a8197032c93d40db818e0dfc26c80eb01e21a2cc0980da81e31aec28f85f90daa20dc8ad919d13d903ae1bf84d9017e27ec038804f01b70ccc51340d98d760cecb03836509b1031e000872b017e0734a8680c7017e0004c3a80d9065a35242fc84bd0a3e01c42ad919f05ca15c416c880d101e1b943eb882706ea189482391db0d161b54199896281b317e41548f5f065a54bc3018f43045e088c73e8f33081e13947ae8f63097a12d40c68df71c01031e000872b017e28a451993e7146d02fe393800081275bb43e892b681134fe48ac858a80d70bfc09f82fa80cf0de46ca405d8d263faa02ac52d0291013615c8d58803b27cc0ff89fa802b2e94b0c8b52801f0ddc5c84001802a007400084f7001e0e8c1b28385070e2d9400c8ab301c2507c3c18857009a33e496f8cc2809b073c64b80bf190d007600e8015001e013402a8067070a062c8a2914703c243a42a6805d0a0e1b2c2c389913036022405d833b15d6161c2b385f905c6024c06f8651113e2b94b2c84c500d6127205dc33b15d9024e7e39009045e59ec74f408986762742033c055009a007400780930176019c19d835b153a2aec56e40679b2a2bb40338d5d0eca360473f926b011102ee007801d012628dc4e889fd2bfa28aa049c01500aa15dc026801d001e06241bf8093009e604c8c0907d0a36242a02ec31b1f7a016440e805f01ea0f842c2848a80ab1cb400ec00f009a007419d801907e50076026833b002a238400787292c4a003c00a8387003a1ca402a96e104220b2c47086eb018e13dc03880db138e059c0aa80f1007603fa02ac9e313ca03644e6404d801e0cec5424015801e0154000801507461ca402681af06ca2b1455b8ac70ace4d0442788550ede1eac89290fd241e)) (q (ReplayFast.packedGroup 6 0x31c1d0804901ff320419d80c880931a9c2b880492a7e1a84b20983d100e18ec7ba40498d4e15c417f816500921c041cb94a1280d032608f8a9a81730cec56740b58aee0ee40008021016659cc05c40b383722bc2037c06900e215c4393802b000247dc05a80c92b8a02cc1d086030aee0ee4010823300dd032603880690ae2060cb00852d23ee000405a8727005615dc06383a1077200840248701072e0ca4a0340b383064714296815b16660d12034c02b003204fa015c07d2dc200049098727005601a4059815480d30004015807d0e4e484c1bf80550222032484a865700d103260008d0d02c20cec57f40bf80e22e3203ec37f11ba000403e80bf088244d48a7918127b6032490e86a50582082205fc07d06fe237400094ab291e411c32b946080fb237403e82c305f20bec0a2868b0d4e204c06f407d82de01f403880df02d605242c5868b1026054405f407d82de00040a388dd06fe15c40b796c90dca03fc000807d190605c424f852b02261c149b193ab1656607c2ce835524fe431c189878b0f6617b4123827482e3180c0b3c2331ee501f62b891770e0a0dac174807d03220b2c01f816682df05bc06f8071171a0ba44b9917682df23741bf80ff0746060cb6486e5000214b42b894d716664da408e8129075a430c3dd835e82db09cc7ba416183ea3cd20aac0070fbd05364ab80de82932d9c19d8a86827f00ac5cf4111994e0cd456240ff86fe031a00fc14d003e1c5a015c6f30056001c0008b7d0056037c349902910164494b2d40e581921a84b2740d9801e2e82034c35928c20b2c03440499d8e1e647d4402b8de600042bb804901fe0124379857700560064072975281af3b34a999362819723f47d440c9a12a2662037d4c52a66531a024c001019601245be40699a0a0522024c0cb00de012406b88f517490126065806f0ab20004034852b03525b843258049066a02fa034c37f3032032c06c806f0de60004064811103525b8409f93632f5a42444cf806905d209fc5b3413fadc20004379837f303204fa0a4d47f111103e62e480f88197000403780cb028f32041998aca827f03244dc81118c8e15bc4d0830f281651a4b58946528c616bc83481bb0c2e0d8a065c06f0de600641bf8559000206a4b7080cb0a2611c4b9786c5101659043b791250df615040e380ab0d8e523c0e040cb800203243798f350222032c32393631eea438c5df41118c063dcc11982eb0e262af207fc02b00322df2065d16326fe593448f80cb0cb5039640591252ef62e4206cc1a9070e031e000831480fb45dc27482e880df01540d44057af7e0c62024cb7f16ce2ea414e807c80730aec5b54001807201bc39580d900020abc0638a1d00921c9c02b80e515863304afe8c0481cb000403782af018e287439580390092039419d8aac81cb01bc06c872b00720124072405780ae01ba024c00100de0abc0638a1d0e4e0364024872b007247dc1e783a301be0d946c98c21299a47dcb188d5925be5fec42788510d16417c91f80ff1afa083c6b940ff818a18fc212876705310396bff8ae881b3000415784f7018f01bc39580391235015e39580391b25012601c806f0e4e008c01c839500dd00e6024855b00020abc0638a1d0072036407280572d4e305202bc0e501b200e40248057246e45c456e40e5832e000206cc001055e01bc0638727143a015c0c980d9009201bc3938057028d036603780c70e4e015c01c8aed00020abc50e87270676541202bc06f009201c42b8855b00020abc0638a1d0e4e147c01c80ff079e47dc29683a3027e015c1b2860301b21aec0728c2902aa30b2072d2370496326a06cc24b19510126088804900020abc0638a1d007203645ab8a7f06760aea06cc0d902220124000806f055e031c50e851f007245c45459619209e214c40487eb29022a3c02382bb152217e425286512ff61e043cf868b08ea265406f40d98222000415780c7143a00e4007c00f2a362d5a024c00100de0abc0638a1d0e4e00e41e783a306ca03648fb80df17421aec2aa851f00922d5c0aa8b58809347dc28f8049018a18fc5c88c9f05325fec3b3868b168d031e00082af07460ab403780010e4e0abc1d18039073101262aa851f00922024405880d226e417c91f9619178e083c5e440498af252045ee403980020abc27b80e5018e01c403786a7076e15c494d8145009200e49ee8a9d065e304a072c0ff018e0394024851f04823042072c06f0e4e00e407240c780020abc27b80c681b303fc5c640c78222012401c80d880932fdc000403980de1c9c07f8001055e56a410583a3079e031c038855b0ae247dc296821316661a2c382869d009200e49ba815b2fea05240b0816d0a3e09020b6c8d111a600920b0cdc912c6256a063c0010416031a07fc0ff0771055625b9454829306f41298360828f4854576413f80020abc2b880c50c7e023414c404980020abc02441118b1e01ba07fc001055e13dc23183a28093031431f83b700920a62037c0010c0a01ba078c4b116e103ae24d86390ca2208433940e1895a17ec81340d9950a2d44aa48b8e81774d046a4408ba0f21514168406f81e2036400082af01d615dc00283a301be0d94037837f01c202ec07d81f7011502ee28c80bb25e20c24884814f2b7102ee05d8ac7310e3312070c001055e03ac1d1806f06fe) (q (ReplayFast.packedGroup 6 0xc680800f1a1500761338fd50da23f6a00ac727002a00ac00e8337117900760018928802b15c429695590d92060c00a8047071a0e44390801d00522d548d284ef0e0a0ff41fd8fc88053007402387210d92060c00a9621311a00a439287272bc2027c052806f22c601a42969559002a15c4c468029003a02940238721013e5784037975b07f61b240c183fd0e4e016c7c68f89056e07a202dc52d2ab200542b8988d0052007405280470e42027caf0806f2eb60fec36481832c420ffc096401d808e1c841c686c903060054b10852d311a00a436f801d0ae25564c0f941b00b6433caf080a300de5d6c1ff9368810b38ec0018be480d3177402fc4a5096235e202dc0290ae2060c296815b09de0ffc0d140478d920054b7481832c42623401486df003a15c438b87710d9200540c196210dbe1c5c01491f70ae2196c44590f4802b14b4c4680290e4a1b7c393801d23ee15c4aac8183197a016c1f1915d00be0054390847f090a154487a8047028201a2023c6df0ae215448fb815b16aa578405290972cee5d6c2cb90ed0ae211b41e180b30932011c0018085011a12dc5e3884517060da4377408d80062d7c5c4969b0ddd0216a5f90010bee2e0a023cd01297e26746b3401580b6060cc46852d2ab2007439380290e4a0f8c02f80470dbe15c400a815b004a1244af084330aa20294037975b30a215c4c46802900b6060c2969559003a1c9c39283e300be011c00a815b004a578436f84330aa20294385806f8d461a7438284350b5d005602d8183311a14b4aac801d0e4e00a439283e300be011c2b88cbd23ee469427793750e0a0234a7384c308b6021415b82990029011e00e852d2ab20f8c8ae86df005215c4c4684890902121c2cc94e5013e5ebc8d28af726ea1a7438280470b5e095c311405f85ce0e4485a906680b700a4296955903060f9c02d805f07220782034d0972349017e02f852d2ab200a41f380130d9226ecc4686df0ae206fcc0f8069086e3264296955900520f9c00986df0d9226ec0df981f0ae201a421b869d2eb6115438540698d9214b40148183217e26ec8fb85a505ae0c6202fc6c9030614b41c6805f0635015e2b896a2809f36d46e089b31b7100ae4758003115100a6010852d03064a02010c02900420adc015404980ca2e32014c0210d96167c00e81830a5a47dc024802926d2015c6e240498a5a060c36590df063500a6bfa8dc48043060c29686cb0b3e47dc01091c521be0c64bfa831a804347dc2b8808d0b461684015852d003a00848d2937500521c1403483e50092013c4c0802502860ac4a0d829680d353e4aac87328053048c0ce402182b647dc2b8808d0d96164c00e81830a5a01bc059802929f2031428880690bce13ac6818020805300742c980b323ee15c404686cb0b4616840c1852d07965d6c37f80290a220a5c1f295de816715c4382863f07965d6a037c2b1005501a696c870a809f02f42178980809304a490340438e3e3222015c6cb0b3e167400e81830a5a47dc015849921be0c6c18c92810bc6144449383e500860d342de40438b4616842968571280e3ea4204975b09de1c0c0ad918a8057007429681830d9614441f2802b0b4616842ce804305320a4404d802502865342021d1f70ae2023201cc0650bb900ae31f801d030614b42b8802b050a1c14bad9281244100ae382863f030614b42b891a52eb64a0402140298a5a060c65088bf0d96168c2d092810a2215449ba83e5014a474a010c59d052e097cb708732803b15c40c19600802b1c143ee805f056214ea007c0690e4e0054007802917410056034800f00560e1400a801d031600a4000914503c20fbc19380d5143a0accc02844316fa0464c1f87050042037c07284128043176c19d8b72802b0e1400081370629003e03487270056012400a806f0042147c01c86bb0bf22e44007951925be37fc2ab855510aa0cec36a8a8f01be456c345888513290086024858f00d10056010804900d21c9c01580b3016a2e84027851f0dba00548fb80df0aaa40a440c8809101a205440784bd169a44dc91f875d104e1f0c1fa88c70c962d6c5ae8df7085604e45ac404f8a3e013c4fd89e913d615542fc80df2dae47dc4f740b5816601240348727174201240158039016a0cec53f40b5abfa2a12059c04900562e42037c04900562e440248b5100d201243938ba12b8a012464f851f0056003cb6b97fb2c321a2c42a915b0dba57145ca86bb096e53543cf8553171a463c06f4021800201245a7802b170201a43938b8b190215dc40c8555170e147cafe8a8323ee22e4010404980d201bc393802b000201241b280b3016a2b74151829d135d02d62ad8811242a202c3b78217000206c44d781c704de099479a953f1ea102ce2ad8c81019202e490a8282809301a4037855b0e4e00ac000804901fd02562b894071f5202f4382870108ae2c74bce404980d2012403780710ae200ac00080b30d4e039417f8145018e467c05a880b016e1dbc0e995030129031e2b880e50d4e0bfc0b2814500d61a7cc0c91630c06031c06b89dd0e0218d431d9119114e228405e811120f63aea088ce452f92148424a842307c25552063d79f144902d68cf880b0ede4d6c15f8a9c81670ee42b8984d0d864d8c0b880b30e0a14aca328a72809301bc03480710ab61c9c0158001016a) (ReplayFast.packedGroup 6 0x4067800901da0c3c62290a1003606f4a1640ed87065b24000804d001601e40618ccd01d304dc9b640db819653e401083a1006a03660078c92806b008408a82bd006a052a065d4f90042032c1d1966107120452065d4f92cc5001e5bd800719ed02fe01380810132036c04c80a98042324a04cc3a300cf0d9401095d329f2001439497a101be016c07a8cf880b71a4c1988ce721fe3372013c08300420004014804d00b6009c091819d02b2009404c809b0152057c41783a10e521ebc503402780b6037c0108001004e051405495d329f25e8405f8b7100ce0dbc5b78495099215742108b72817f53e4ae98021000200a405f862d1dbe02dc64640bf99ca336c31780b701e502a601081e3010300845b2406796f22dc45b7862b29d9009e06f8021000203f40ce8da1025203a43b382092a5a051c2e980a90102009c0338bca810302041a98f2c8153037c01081f92b460e8439487af1fed020666c84ad19c5016e041804d0042000401480050102054c929852d02c65e8c03f812902460454bcb850d02fa430c35480252a56555417c853700d21354084856f022101360418001019e0134091819d00b6056c012809b0225016e091819d00b6051400080cf0042037c17786af27f234e4c148ca480cf009c078404d800200a40678190808f000401482ff2a8e591405f8fa8807f185c0ce800129fa42842c4812d08ba172c17d844109aa2caa015c59b26f900860108001005625dc01f83212a6e16da01fc5f9004200fc3a68fc4807f00fc1d08021005606746668001046a0bc4bf785648057011c0108001019e00ac2414047810600fc010819d199a0e8400094a7018e002402382790e820bbc0be83172372086408d4047804200240ce803b0002529c01480d10e32026c29693690432013402397f901961d4a02dc00129f2001438c402b8c065714ae9968102ae00fc0009141004200a41d0819d203e00ac76690d72756096412d812d25b606f48e0835d099a51d43a1872c805700048a091610e0a45dc00b4021807e048c094807f0056016c2fc8020809b08f41188f9e804310c4010804c80b701fc301402188623b7413f80010052544ca8a940b0ae6008444190a102050136000898321965454023c0471f6900ae01f807f0252048c000802900561ca4301804d0bda54ac42f8f912002198c7c9404d9eea020c01580050a621cac01f812900fe04e418e83a1023a56dc83d85870a921514a7c87290246000401483eb009a52dc054806723620b14072404d805600fc1d08129023a56dc03f907b0e5604e4a7c87290246000401485bf009a1104a9f8190809b0fac072806704a100ae0008029007e048c0c88083007e0004a9585932a2a174c84a94232b2a048c2ca8147074201e40f6925f2a5a047403f8073025200ac026872d0aea2bf2026c00127561c9c11681091ee100ae0008029296e0134393802b28c2411a015c71b00560362026c72d00b600c4026802b193e03b45c74031810600c20a3c12312c104e61198139193d032e86595dd0c060f7423284612abd02fe00093c0807f0004014803f019e25dc10485cf038200fc00080cf12ee08242e485cf0b2a0e8c12c838303c900fe1d18001005200fc05c8ec70136096c2ca859d0c02210410d837f019500fe000803f2816191ca7c894d1082598410d403f8e121c1438083a3000202fc00b897705f6045cbfb8083074600040149407205646e430188410616544c01f40bf81061c141d1800100520b6c9fc858b017e4a34bfa9407089a09e417740cb8002032c01441438a1a142493a413f85b6008a09cc2db054d04de8488068823f31640018b5a822700049b180288223020c2a8902b014e01a207fd4510aa2076481740e98002064401440e58c5e18b4701407d8f5e01f464940d794ea129a063c0c70193000c45740c7816a24a205cc2911f5200a205ac0010052031c0f881f301ae16a40f6859b019202d405c8faf04d6190c7eb40d7818e244c00080290b5a07c40f681f307423ea4a3493f8818f031c48980bf8742000401481f103da3ea40f681f3017d031e06380c983e207cc1ac8922818f244c000802903e207b40f980b501723ebc1358fd7017f1c149fc40b9816a244c0f881f306b207b41a088f8816b244c0f881ed03e63f3c16e8fa48167151ca294095810607c49e6405987c603a4aec404f93362e3201fc2190f0a159402c877b1f5211840994017800200a40598017016a00fc3728095009d02d603f94230466180ca634095833a000401480cf1f52501c38487050f4a11945c6975b00e1005e041803f0dca02cc02783a12d920d7c0de81bb23622e34004819d153e01c2004c01700e600240ce403f809e00fc0078b8d05360194695871d135d00fe05a852d0166013c2b88001005218cca03803f1f522e340328701012a5d9a05ac0bf009d02ce027800127561d0c05c807300f202cc05a82568167020c0008743275607c486180b28173020c02781f101722e34038928310c6067205cc001009e1d0c9d580b5814a02cec0f80be809f34dc2b6872b0a621c94a7c858720f21254264804f00062ed45d48bad27322eaa004c08300260022051c3810df1027e0388022811b096c037cb1f052a00a2034c2971d9a00a202dc4290e59011e1118fc4805300a4bc9402b803247dc038402996fa)))) (q (q (ReplayFast.packedGroup 6 0x3a613095dc81bb0984a9640db84c254c206cc2612a7d035e130936e81a3098499440cf84c25012065c26121ad031613090e28183098484a40bf84c242aa05dc26120d902de1309020816b098410640b1850200a2054c2850051029e13082088147098415940a184c2095a04fc26101a1026614c8028811b0a3c014408b84c2190a041c0c10051020631f802880ef0314014406daffa2eba033c56d0e15012e561832f196900360008029001a50142e994ab0d4e29bca9582db0e0a019c036816d000242541cd89af1fba3c7c7f08e970606065403b87c10f8a012c3d38fc1067a3c8408340779fce16c44d18fe500df0fa4301406d801a00042e9860d1d69019e00687050002174c306952b29561a9c537940500520e84c1f9099062601760ce8e7f1e223d145178195045e2ada006c001212a00342e782090082019a006c1ed00024904006860d0b2616542cb805d074201b4372802f29920d7a036c001005209740e0405d800200a4006860d0b2a164c2cb806d04ba54c400ec05d2bf60074c20406d83da000401486e5005e0166a6481c0801b0034037872b0e4e000484a83a300ce010410485950b92130412d87550142029c02c8afb2a7e0e0442f960d09ae543406b80dc801b49040068001212a0e8403382f128560004014953f307d00360008029291e529c006877d307d00360008205001a002c10385970b2a523c92086e500da0b541bf958e80db1b94000953c80cf181c0a6405d920e57ea02dc6e501450156a0285d300a9016600d8007025605a48fc852680ab54ac0ce404d86fe453cc089180808f030c270403fa0063ecc1388fe280773dd479a82711eb500be041802e806b020c058402781062812012c0830e8100860419482803f020c98040178106194a008c72d000b1cac010801f002e001406f8001004a0044312940b21961f1c32e88b119de3e4a008c021003e19743018011099e3f22008c0170042004400f865d0536000401495eb1162009c7cb862f1c9e26a473040258042004400f829b000e00945a08b4b13522cd2012c021003e197400280df000e000401284cf0c063f249f98abd3139009600080290c5a4e52010c011003e197400b800501be001c000802909a249ac39586470042009c316802520062cf424d8b42804f39ac73288b10c5e1eb2012c62d0f8d00860028011002e007c935872b0002191c268865d01be009401080df029e0004323865d005222c47cb862f06762ef2012c0010c8e1974003802904ee00845a088b10f5a2cea010cfc90be201da00fc005003e49ac045401f89921cac23e8017000a037c00380010052180c0108647004a0ce401a85f7003e009c6734035966e394472e814f016e0722013c5f90ac2007c59e8e65029e01b40b986930ed1009600084c90e5600140108647002e037c00380290c0600943178027210a17e464540278c5e401a012cae330be35fa00fc4ad0c5e405200bc001003e009400b84c90e56180c1b78647172a42145cb4017803e005c3bb8010804b007c00b801105360014000872b0ee6008635a885f218a1d6200fc017000a001c000926b0e560dbc0458b6506762a545478a910db217e4075401796f6001c19d8a968023001406f8577000e0e8c395801f004600840088025002e139c0008029053a0172012c0110e56001c012870f158900461d183650e56001c000801100510096395800703ed0086000964527e6008401285d304121834005808c804b000401480471d8d008600080292976501412d8fa8802328741bf802100222bac6ad85ef1845008607d862d0f8e2bb200fc3a30e56001406f8ba1173e005e1b2800100520046316855f2d8d001e01080070e56324c0088071010100460038001093247dc00b80810e4e04fc007800986d645dc67082e8800f001c00480050e59001e0038009000202041d180110a6253e45998647013e25dc18e8026802301c405440078012008400895a906fe001ca7c800500ce2de42b181d0800f00441bf836500120084000802916ca007c003807119ea16d405d401f800200440128035003e191a01ac84b004a14b459980be804b02d40b195b2803f020c2b78c670a5a2ccc00090c3033e02fa008c0210002007c32394f90022008406c401f86ca008400f800f1926571400480210a6253e4002882f1666037c03c80f7017e016c480401f803e020c0008021022a05fc31b811303da033c2b2897723ea02fc28280730f1d007e1d0809901010026010800907120e0c1c387290229002600080250c8e00843948009006a5714007860319c633d48c98cd88013009439483a30002191c01486eb2d92007ca90800912ee009c0c097db166601cc3bd80590a0a141c0ce84d3021201849b6853725c60bc41ac4009804a5b241d180010c8e033c004804d001601e43078ccd007603a2012c0db0706009400fc05511c2007c214402581b60e0c06596c90dd60004a9080ed12ee00940138181166601cc282850700c24db4090811925c617ac1af402581da25dc06d83830dd65484b648001281600fc018881b004900fe599807300b2141c486936c804b020c00080db0c4a03b45e289770706032c37595212d920a6ca7c8021218600c401287410c26190c964843f007e01fc09488830aa603c45178cb481e301c47248b6e81db032c06d86eb0706) (q (ReplayFast.packedGroup 6 0x26c004803b007a0e8c0638595016a007c17e834d0229007e000804f001200ec02b809b0746031c310861f0b4a07c4a64801f0a92043a02dc00102ea031c05b803a808f015c02780090002011c02b804f0012000404d80c701ba4fa430e874e80af013c00480010382098c1468f34809f0024000983b00020024025817310360004026c7090219012e7ba8f5b04e63ad2010c0210089007e21685950aa2007c2b786aa808f4fa401d40319ace01945c9402b93b212c408f402583da07c405c4019856a000c0a840138dca03da006c03d02d9001600288ce8017058cc3140098312002c093800908b210f49f496811f9100260c4800b024600240278005000200340898019005601f40098149029608742db401383120064004800d009e0e84008802b00fa001400581230026044c380835f06b2050404c80250906002c23281890232048c023402b83120e840048011000a013c00581230232003400981130e0200641af835902821c2404c8007000200ac232802500623a34023d5270c06050caea40318312001c0278009001a1c42015c0e9027e3a342c582ff0dd100660158189009e002400680070e22062400583a1000a00ac091811300323a32015c005031200240058123001a044ca8285f91ee60066a9385b6802706240048011000a00043829362801b0624005811902460e840048011000a000402d94dd111a0034382804c801b00240c4800b02320e840ef854d03c21434a5e854f0a925374008805b024e013c002800101321c2c044804701d652a4169804a8017000400286c7031200240088001000a001c0c8870101e6053c052981f297624c4174804880130624027800507420004393802b00125a0421e811b032100267b980010012045407640098e4e001c00086eb001206440a794fd3072004c00580a50032021c0b7812c80131bac07981f10246049c08c84591ee2123c00696e10a0e143c28581530012106c030810904660b24012402b83120014000802b024e1b1a015c727000a0004015811302be24348658f731ee2199c7bb402b800a00043638001074200140c48119029a1c9c9b196390056057ca73904d018600948658111006205840358166809b16342db88aa80973dc45398db1094a36ba020c5730219006600086c70c2e053c04580f1001617348b180df165a255a007c0f301a6053a006c72326da03d2002c0010146001c00680c1000a0e8414d8041009600640078a95150218b42ac9779151a1334026814708d6232c20b400f874200140258019001e2e3c1958b64809b028c26680c1051a059421885cf016637dc0a1812d014e15240ee954280970004051804f000e00140e0843102fe61cc5744041800a010200cc00d000201c400c946100ae0d62020c00d000260e40e0400587420004079818d0312030400680d902ae0014026804102aa02fc1ab804b205e03fc284844e809700040c480d902ae01340aa80bf0742010400387f7001a03040c694cf2132039402e85930b2a080c02587af02f23dfa025c0010d0e004c0658005000e03cc1d0829b0622012c2ab818126da192c83792db010e04b424a857f101e209caf241818a0e13cc2ba811c80bb000484c818901b2055c02683a100820172072c0e5030105561d081890082000406c8157009a426417e85d300bb055402e40418002001c06c800d0082064c05385950d0e02941ae86eb0021064e02082f1211d063e3178d7c831b000407990990742062406087f704d203640ab846f0bfe01342a49541028e0e8402e418981460002090c61710361c0409041819e9606040c4822301ba3cfa072c277065603920c4cf4b045e3a120c0cf4b04623e420bfc5cf0082029a0bdc0f306a202820bcc62d0c61028607980f501a60282002d56d0e52001405141758c2e031a076c0ed0321013e39480048093013c0248d37038a2e32024c175009230420bac17902ea34ea0bcc001001e2e3469481ab0e4e34e44a78a27000e0cbc56c4175a7ce003c694416180d605d200fc595003d022616d8088822f534405c405782c2015a063c68700010236a03808c8133045c06340959d8e0262028c051012905de1ef8a7e82eb2bbc04482cf27f105ce7ad81a71d6904be081812e82e30fa4043416f88ba1142047d125096218ac04741698e4a17720b2c5cf02d102ce23584690b9e10b40454045808a0014006872c808b1cbc0598045006e1ccc0b2956d0f6d04e6748858081671cbc2b980b320f21cca059c16f0e66059405985cf014d02ce0b284cf0ae6161c28481ed08d6119c05980670a9a04e406782f303b64a74073802482cb02040b2416f8ece20c4399401f8b3a10b400f416d8ae6030405380b32c090156130805482d709843a1416984c24312015c2610055015e130984c8053015c0144165952600a20b0c2610d4100d601a802880030004014415f84c2502a0adc2612405055e1308656821b098408640cd84c203320aac2612a55054e1308538821f0984087415184c20dba0a7c261214105361308590829709843bd414984c2260a09fc2610f4904e613085b2826f09849e7412184c22caa08ec26115f9046e1309160822b0984a99411184c2247a083c2612031040e130979881f7109401440f784c25eea07ac2612f3d03ce13093aa81e3098496440ed84c21622075c2610899) (ReplayFast.packedGroup 6 0x3a1a01fc0f1007a00fa002c0ef000a161a02cc5870ada0292025c04b1ee901560068812808f01cc20c4001800201d4023404f8306016402a8a5b00da01945d7404d9026013c34583b1009901fe02295d1007d002607e800880bb04d402e407b825a017203cc13300b900f601e805c806700cc02e40298052017203bc07f00b901d603b805c80e7133c02e406989920172032c0e300b90186041805c80b301cc02e405580f2017200fc0f1003d013e28a80868033000400c401780ca005a026c00101f5011e023898080970004c1c404780020202022c41b011100fe20a8088807b131c044403380f60222017c411011100b62078088805301d4044402581920342010c6db0549005e00b800300fa008419280488043000c00b807d012e03148fb832f0175005e2bb802f0042005c2bb8070802f000437280291102000c1c696e1002a5b243258017016a037c0ea805c8043000c05b401d811241e402e401b8112134402e40138d760f4c2fb85230fd24c7495987d70dae022a008c725018900363458693018a00042b980810221001e2e390b6800b132c04440018042000402580050136003c003815a800b003c0008021017203740038005003a1bfc04e815a800301340004007806607040198007001a0084a64803a801b00cc0038021017a00ec0068011099e1334016801300890046022800d004204cc0198025000e030c00d8011007602f4009c013007a033cc39803e803700cc010803b000e001400d804580660702006c033004200ec0038125001900ce0038033017a053c000c033000e0a340004033800e003c019809f000a03d201fc0e700060362003c021000e012a01ec00502d60154385400780420014086983a800b15142b9856d000a00fc023803d22d2001a01fc7090ae660dc051804a807b022402784ad0109001601e80ab0e12064401f8045001e04a40024045807a1c24055804a807f1c2401e80ab004201a201ec573007a60dc384800f02460494022403d807e028c01f829b007a15b42b885730aa6151402c8bd9018e032c3cf862f1016203c3e688270896112433a84210112192c9b380cc80b3035c2b685710ae6063c3178d7b0ae215cc2a9851500b21c243838145063e17540c8405980ca1e7c72290571016039429f87cd10f500fe384804a807b15cc01e805d306e0a7c76880a3007b3ad401e81271ee100f675a87090ae6016401f80b900c200f202cc57300b1035e3848ebc818b03ac5cf40a18a660222046c0ff1f15001e0508006810f155495f405f9732000c05a405b880e000c06b400f8042003c079805a808f017c023405b80b63d6a022cf751fc600fc13394c91fa500f601e8f75021e003c06281c0807b003c01e8087099a0112043c09f0136036c05c403d801e00f401d4045801e021c02280b8810f3d6c7ba866504ce021c07c8fd8810f003c022c09b0fe21a1a007c04b001e60ea016c02d0089003e081812f021611740908103001e042c04680870c2e1174084408d88ba0232085d839299e1c24046400f899e160cc1c94cf0e02003a020c6170236170c020864482070174025810b020660ea009c57300261c2a076c2ab01d9044636f870a821f0b34337410982f60472080c13102020172083c12b0216017207fcfe30cca4012079c04301fe3d6c083828d01e6549c110410781fe3d6c7ba81071cfe04943388f70820f03fc7ad8043046e09141158f351ee63c847a240ff824639fc02180ff1eea049c7b8866d1ee6232c11d8f3481ff0a3479a823f044a3dcca938f4481ef3c9c7ff84df201503d6380809c81e73cd411c8f7280db0614036400fa0f202242fb81492d52003c3a2408d821a0232078c3db0111007e044801f0b4e56ea045c6d50c4a022a077c52f011100ae3c380c0800f001c015401f800e007a076c00721790066003801881d7001c59740e9800e1d82073c00702ed0396003811e810b001c04240df800e445a06cc0071001035e003877881a7001c17040d1800e24a2066c00717ad032e0038bda818f001c5ea40c1800e358205fc0071acd02ee0038ade816f001c60b40b1800e35aa01ac2c90069006e00d80b0816b001c6b1407f80fe0222059c007002a1cca053d26b01110296003872e8143001c1ef40398676010a016c0070e6a1c940188007011200b439280a5067e02841ce80a72496192c1738038814f12dc29181388143028405386031ff1029e00183910eb502960038168814317dc044402d800e00b46a78b49005b44bc050800324b600b2050c00724b62b7c19a832f00921ef469f4099800e2d246a74097800e15dc48b408b8d16019a044d729000e357a021c007008500c60038030810f001c398407d800e34fa027c0072ebe12c425b804e80e3001c399406b800e2e4a034cf7501de3b6a000c007000255b43b18001810201a403b80b900020ada030c125019900e601c836680bb001c33f405b800e041a004c009056d015e06d80b0809f000c5ee40479b0a126c6be402f800e1cd2010c0092ad9007e26484c5107d006e00d80f3014202ec0dd85508023025c06b80e7175d001e027805727d2011c0278057013607c40048001007600f4a648137000e008400f80cf0746031c02d859d0b4a187c310802f00ba56d409e8453026603441c1801080bb15bc0ae83512969007e000804f00ae))) (q (ReplayFast.packedGroup 5 0x16001800d0c9212a40608043000a03142b68018800b017402185f900f6035414d8003001a192425480c121fe18ac077800500be550c210849b00fe19e41e893971041001600680ef007e007c07880070089000600a800d0c9215ac2c385d70a0a00140238003016e02ec7b884a100be10ac839800101aa0314963910723d10066b9b801d01c202ea009c05f0842003400180b100b61f9c00980c4802b0054001803a802f003400c804a802b00540018039017500560c5800d000614c4555912f1866494c0d08099095205140d8802501621584013804f0dba0d9402c851925ba1254427885320be1f2c413804301da138c3e185f90c96016c33c86b508760302006c039000602fc01880b7017600bc060800d0952005c2968099246e02c401b80c523ee0054024832500f900de00b809101310036001802f018202fc2ad8039017640a4406923f007a018c01b80a100e2003425b895b09fa20ea01bc003007600dc00180bf2052202c82f8039149a02ea01bc003017e00c405b81ab005e030401c80bb018a01040a28037220201f2020d02910161dbc2ad81c30156013201ec003017e00bc0608039017601c4b508054807701f401bc32d008500be00180bf0962010c00180bf0ab615fc0178063000602fc01880b71012422c01c80bb006e12a400b852d015a02640629335016601f201bc80b0ede4d6c0a281ab20be10e400184dd2436012419685f900fa335c05096ed012601bc34585d501ed00be00180bf0ab615fc40a875d0526000c05f855b006215fc405876f1012422c01c80bb016e4d6c01784a9002e14b404c808f209e4cd406280b1002a01f2017c003017e00c405b855b0afe202c3b7935b028a203491f85150366000c01c80bb014201dc66b832d00f900b60218f5b005a00ec1158f44805b00b401780b91cfe01b4272967b011a2e9c7b186711f2d00be7ad806d2b5600ec0368e7f2cf608a47a6866b1e8d00b60168e7f00763d141158f5a805b00b401d8220805b00b4036806f005d00b60368057006e5f3c2e4802d007a0104028967b020100f6036817100a600f2016c06d00ae00dc016810100a2019409d976e80cb01b4be7803700ae00b40808051008201940c380e880cb01b4be785e3015d01060ac817d034100f62f18e86807701b4790806d0bca00ec799823b2a2a39f201dc06d0076549c05c403b80da1794560803b020e0404032802c807700f401d80a900da1794b728116807b01b456085e52a5e545402082a900ce5b84943806f0079019e036803b03fa171405480a50dca019c0384041820a01e201dc06d008200ea036cf5b04863dca032c0950b86) (q (ReplayFast.packedGroup 3 0xe0008049000a000c2eb91fd0fea210caf780c0800b003400085770022008a000c02d00120034000801b000e00140628069092a1c940094007801a0004039802a800b00340008073000603040068001092a006c034862b0ace0034001805f002610841e990ff0a4617dcadf84a90f9e192c2b483b10016554cac280bb028a1a2c45680992dc20cbc03e4001802a00340018649000202dc06084a9003203140028017000e007401980770052151c05d97b500420d9401a8098800b000c00a8001018200640628005001e0184001800d0c9212a406090ff01de01fc078805f09363dc200cc00d0ada0074003c4ad1ee1) (ReplayFast.packedGroup 1 0x21833700d6000cb958000800701bc000c00d014e003400089cf001a000c2b4852900020314069802b0c560124af78f75108e2e6cb198775187d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37021 : (runProg 6 (evenMask 217) (s37021,get4 s37021 0) p37021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s37021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7782 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z927,Z4772,Z927,Z927⟩,⟨Z1870,(R Z5200 u84 84),Z1870,Z1870⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z5682,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4052 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R (R Z4905 u78 78) u84 84),Z1127,Z1127⟩,⟨Z2029,(R (R (R Z5313 u23 23) u84 84) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2924 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z356,(R Z4306 u84 84),Z356,Z356⟩,⟨Z1360,Z4990,Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R (R Z5421 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3186 128),(R (R Z7066 u16 16) u80 80),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4516,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1601,(R Z5091 u78 78),Z1601,Z1601⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5565 u23 23) u87 87),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R (R Z7374 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z4797 u84 84),Z990,Z990⟩,⟨(R u45 Z1892 45),(R (R Z5230 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z5724,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),Z4925,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2055 56),(R Z5345 u84 84),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2982,Z6858,Z2982,Z2982⟩⟩,⟨⟨Z389,(R (R Z4377 u23 23) u87 87),Z389,Z389⟩,⟨(R u28 Z1415 28),Z5010,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u43 Z2249 43),Z5448,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3246 128),(R (R Z7239 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4596,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u128 Z1660 128),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2513 113),Z5592,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3553,Z7406,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1006 28),Z4831,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1956,Z5250,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z5768,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z285,(R Z4156 u78 78),Z285,Z285⟩,⟨Z1278,(R Z4946 u84 84),Z1278,Z1278⟩,⟨Z2077,(R Z5368 u84 84),Z2077,Z2077⟩,⟨(R u43 Z3018 43),(R (R Z6930 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4403 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,Z5040,Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R (R Z5523 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3326,(R (R Z7304 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4690,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1772,(R Z5133 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z5616,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R (R Z7503 u30 30) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,⟨Z1095,Z4860,Z1095,Z1095⟩,⟨Z1985,Z5276,Z1985,Z1985⟩,⟨(R u56 Z2841 56),Z5821,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z323 u23 23),(R (R (R Z4260 u23 23) u84 84) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u28 Z1311 28),(R (R Z4970 u23 23) u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R Z2176 u41 41),(R Z5391 u84 84),(R Z2176 u41 41),(R Z2176 u41 41)⟩,⟨(R u109 Z3137 109),(R (R Z7006 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z500,Z4452,Z500,Z500⟩,⟨(R Z1517 u94 94),(R Z5071 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3412,(R (R Z7339 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4745,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u107 Z1827 107),(R Z5163 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z5654,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R (R Z7653 u30 30) u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z7788 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),Z4782,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1877,(R Z5207 u84 84),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z5691,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4064,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1134,(R Z4909 u78 78),Z1134,Z1134⟩,⟨Z2041,(R (R (R Z5330 u23 23) u84 84) u87 87),Z2041,Z2041⟩,⟨(R Z2942 u105 105),Z6781,(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z363,Z4324,Z363,Z363⟩,⟨Z1371,Z4994,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R (R Z5425 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3198 128),(R (R Z7143 u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4536,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z5097 u78 78),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R (R Z5571 u23 23) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,(R (R Z7383 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z994 28),(R (R Z4814 u23 23) u87 87),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1913,Z5236,Z1913,Z1913⟩,⟨(R u56 Z2745 56),Z5736,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z244,(R (R Z4126 u78 78) u84 84),Z244,Z244⟩,⟨(R u56 Z1220 56),Z4929,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2059 56),(R Z5351 u84 84),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2992,(R (R Z6901 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z398,(R (R Z4382 u23 23) u87 87),Z398,Z398⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5014,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2269 107),(R (R Z5509 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3300 128),(R (R Z7263 u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z618,Z4618,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),Z5598,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R (R Z7425 u30 30) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z4839,Z1042,Z1042⟩,⟨Z1966,Z5256,Z1966,Z1966⟩,⟨(R Z2786 u120 120),Z5778,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4172 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1286,(R (R Z4952 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2084,(R Z5374 u84 84),Z2084,Z2084⟩,⟨(R u107 Z3044 107),Z6942,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z466,(R (R Z4417 u23 23) u87 87),Z466,Z466⟩,⟨(R Z1491 u30 30),Z5046,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z5527 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R (R Z7315 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z696 u30 30),Z4732,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,(R Z5140 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z5624,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R (R Z7569 u30 30) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,⟨Z1101,Z4870,Z1101,Z1101⟩,⟨Z1991,Z5283,Z1991,Z1991⟩,⟨(R u56 Z2847 56),Z5842,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z333,(R Z4272 u84 84),Z333,Z333⟩,⟨(R u28 Z1321 28),(R (R Z4974 u23 23) u87 87),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2197,(R Z5398 u84 84),Z2197,Z2197⟩,⟨(R u109 Z3145 109),Z7027,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4470,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,(R (R Z5076 u78 78) u84 84),Z1575,Z1575⟩,⟨(R u109 Z2356 109),(R (R Z5549 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R (R Z7347 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R Z5171 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z5658,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3683,(R (R Z7657 u30 30) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7818,(R u65 Z23 65)⟩,⟨(R Z958 u23 23),(R Z4787 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1883,(R (R Z5222 u23 23) u87 87),Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z5700,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4073,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u94 94),(R Z4914 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2047 u111 111),(R (R (R Z5334 u23 23) u84 84) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 Z2957 60),Z6794,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4369 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1404,Z5000,Z1404,Z1404⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5432,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z565,Z4552,Z565,Z565⟩,⟨Z1617,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R (R Z5579 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (R Z7388 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z998 28),(R (R Z4820 u23 23) u87 87),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u109 Z1930 109),Z5240,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,Z5745,Z2754,Z2754⟩⟩,⟨⟨Z261,(R (R (R Z4136 u23 23) u78 78) u87 87),Z261,Z261⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z4936,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2063 56),(R Z5355 u84 84),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2996 u124 124),(R (R Z6919 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4388 u23 23) u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5022,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2275 107),(R (R Z5513 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R Z7293 u16 16) u80 80),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4632,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R Z5122 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z5603,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3609,(R (R Z7453 u30 30) u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),Z4843,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1972,Z5263,Z1972,Z1972⟩,⟨(R u56 Z2795 56),Z5795,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4202,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1301,Z4957,Z1301,Z1301⟩,⟨Z2093,(R Z5381 u84 84),Z2093,Z2093⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z6973 u30 30) u94 94),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1506,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1506,Z1506⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z5533 u23 23) u87 87),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,⟨Z3378,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4737 u23 23) u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1784,(R Z5147 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z5636,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,(R (R Z7597 u30 30) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z165,Z4010,Z165,Z165⟩,⟨Z1108,Z4881,Z1108,Z1108⟩,⟨Z1995,Z5292,Z1995,Z1995⟩,⟨(R u56 Z2856 56),Z5862,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4280 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1341,Z4980,Z1341,Z1341⟩,⟨(R Z2204 u105 105),(R Z5406 u84 84),(R Z2204 u105 105),(R Z2204 u105 105)⟩,⟨Z3153,(R (R Z7054 u16 16) u80 80),Z3153,Z3153⟩⟩,⟨⟨Z512,Z4478,Z512,Z512⟩,⟨Z1582,(R (R Z5080 u78 78) u84 84),Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R (R Z5553 u23 23) u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z5185 u78 78),Z1858,Z1858⟩,⟨Z2628,Z5665,Z2628,Z2628⟩,⟨Z3707,Z7680,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7838,(R u65 Z27 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4791 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1887,(R (R Z5226 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z5709,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u94 94),(R Z4921 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2051,(R Z5340 u84 84),Z2051,Z2051⟩,⟨(R u60 Z2962 60),Z6824,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z382,(R (R Z4373 u23 23) u87 87),Z382,Z382⟩,⟨(R Z1410 u92 92),Z5004,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5438,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 Z3238 128),(R (R Z7186 u16 16) u80 80),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R Z1624 u87 87),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2509 113),Z5588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3522,(R (R Z7393 u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z4826,Z1002,Z1002⟩,⟨Z1943,Z5246,Z1943,Z1943⟩,⟨Z2770,Z5762,Z2770,Z2770⟩⟩,⟨⟨Z270,(R Z4144 u78 78),Z270,Z270⟩,⟨Z1254,(R Z4941 u84 84),Z1254,Z1254⟩,⟨Z2067,(R Z5362 u84 84),Z2067,Z2067⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z6926 u16 16) u80 80),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z429 u41 41),(R (R Z4399 u23 23) u87 87),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5029,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u45 Z2300 45),(R (R Z5519 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,(R (R Z7300 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 Z660 109),Z4674,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,(R Z5128 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z5610,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3615,(R (R Z7458 u30 30) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),Z4850,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1981,Z5269,Z1981,Z1981⟩,⟨(R (R Z2835 u87 87) u120 120),Z5805,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z305,Z4210,Z305,Z305⟩,⟨Z1306,(R (R Z4966 u23 23) u87 87),Z1306,Z1306⟩,⟨(R Z2100 u120 120),(R Z5385 u84 84),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3108 45),(R (R Z7002 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z488,Z4440,Z488,Z488⟩,⟨(R Z1513 u94 94),(R Z5064 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z5537 u23 23) u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3394,(R (R Z7329 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨Z761,Z4741,Z761,Z761⟩,⟨Z1807,(R Z5151 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2578 49),Z5642,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3668,(R (R Z7602 u30 30) u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z178,Z4032,Z178,Z178⟩,⟨(R Z1121 u30 30),Z4888,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2020 u47 47),Z5301,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6745,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4292 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4984,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2213 43),(R Z5417 u84 84),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7060 u16 16) u80 80),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4492,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1591,(R (R Z5086 u78 78) u84 84),Z1591,Z1591⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z5559 u23 23) u87 87),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3460,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z905,(R Z4761 u78 78),Z905,Z905⟩,⟨Z1863,(R Z5196 u84 84),Z1863,Z1863⟩,⟨(R u60 (R u56 Z2646 56) 60),Z5674,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,⟨Z3713,(R (R Z7771 u30 30) u94 94),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7783 u30 30) u94 94),(R u1 Z4 1)⟩,⟨Z929,Z4773,Z929,Z929⟩,⟨Z1873,(R Z5202 u84 84),Z1873,Z1873⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z5685,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z189,Z4054,Z189,Z189⟩,⟨Z1128,(R Z4906 u78 78),Z1128,Z1128⟩,⟨Z2032,(R (R (R Z5327 u23 23) u84 84) u87 87),Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R Z4308 u84 84),Z357,Z357⟩,⟨(R u28 Z1361 28),Z4991,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z5422 u23 23) u87 87),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨Z3189,(R (R Z7109 u30 30) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u107 Z548 107),Z4520,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1602,(R Z5093 u78 78),Z1602,Z1602⟩,⟨(R u128 Z2475 128),(R (R Z5566 u23 23) u87 87),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3467,(R (R Z7377 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z991 28),(R Z4798 u84 84),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u45 Z1898 45),(R (R Z5233 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2731,Z5730,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1217 56),Z4926,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2056,(R Z5346 u84 84),Z2056,Z2056⟩,⟨Z2989,Z6874,Z2989,Z2989⟩⟩,⟨⟨Z391,(R (R Z4378 u23 23) u87 87),Z391,Z391⟩,⟨(R u28 Z1416 28),Z5011,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5455,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3263 u111 111),Z7246,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z615 u92 92),Z4600,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5115 u78 78),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2514 113),Z5593,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3560,Z7411,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1007 28),Z4836,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1962,Z5251,Z1962,Z1962⟩,⟨(R Z2782 u120 120),Z5773,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z286,(R Z4160 u78 78),Z286,Z286⟩,⟨Z1281,(R Z4947 u84 84),Z1281,Z1281⟩,⟨Z2079,(R Z5371 u84 84),Z2079,Z2079⟩,⟨(R u107 Z3037 107),Z6933,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4404 u23 23) u87 87),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1484,Z5041,Z1484,Z1484⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z5524 u23 23) u87 87),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,⟨Z3327,(R (R Z7308 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z693 u16 16),Z4692,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R Z5136 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z5617,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3635,Z7507,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,⟨Z1096,Z4861,Z1096,Z1096⟩,⟨Z1986,Z5277,Z1986,Z1986⟩,⟨(R u56 Z2843 56),Z5830,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z328,(R Z4262 u84 84),Z328,Z328⟩,⟨Z1315,(R (R Z4971 u23 23) u87 87),Z1315,Z1315⟩,⟨(R Z2177 u41 41),(R Z5392 u84 84),(R Z2177 u41 41),(R Z2177 u41 41)⟩,⟨(R u109 Z3139 109),(R (R Z7007 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z501,Z4462,Z501,Z501⟩,⟨Z1518,(R Z5072 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2337 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3415,(R (R Z7340 u16 16) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R Z776 u111 111),Z4746,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u107 Z1828 107),(R Z5166 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z5655,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3677,(R (R Z7654 u30 30) u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7789 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z4783,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1879,(R (R Z5208 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z5693,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4066 u23 23) u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1137,(R Z4910 u78 78),Z1137,Z1137⟩,⟨(R Z2043 u111 111),(R (R (R Z5331 u23 23) u84 84) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2946,(R (R Z6784 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z365,Z4340,Z365,Z365⟩,⟨Z1397,Z4995,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R (R Z5426 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3209 u94 94),Z7160,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u107 Z557 107),Z4545,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R Z5101 u78 78),Z1610,Z1610⟩,⟨(R u49 Z2491 49),(R (R Z5572 u23 23) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3496,(R (R Z7384 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R (R Z4815 u23 23) u87 87),Z995,Z995⟩,⟨(R u109 Z1918 109),Z5237,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2748 56),Z5737,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,(R (R Z4128 u78 78) u84 84),Z247,Z247⟩,⟨(R u56 Z1221 56),Z4931,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2060,(R Z5352 u84 84),Z2060,Z2060⟩,⟨(R Z2993 u124 124),(R (R Z6908 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4384 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u28 Z1421 28),Z5015,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2270 107),(R (R Z5510 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3306 128),Z7270,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4620,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5119 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z5599,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,Z7429,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1063 u23 23),Z4840,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1967,Z5257,Z1967,Z1967⟩,⟨Z2787,Z5789,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R Z4184 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1292,Z4953,Z1292,Z1292⟩,⟨Z2086,(R Z5375 u84 84),Z2086,Z2086⟩,⟨(R u107 Z3045 107),Z6959,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z470,(R (R Z4419 u23 23) u87 87),Z470,Z470⟩,⟨Z1492,Z5056,Z1492,Z1492⟩,⟨(R u109 Z2325 109),(R (R Z5530 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R (R Z7316 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4733 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,(R Z5142 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z5625,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,Z7573,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,⟨Z1102,Z4874,Z1102,Z1102⟩,⟨Z1992,Z5284,Z1992,Z1992⟩,⟨(R u56 Z2850 56),Z5852,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z335,(R Z4274 u84 84),Z335,Z335⟩,⟨(R u28 Z1322 28),(R (R Z4977 u23 23) u87 87),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2201,(R Z5401 u84 84),Z2201,Z2201⟩,⟨(R u109 Z3147 109),Z7031,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z508 u78 78),Z4472,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1576,(R (R Z5077 u78 78) u84 84),Z1576,Z1576⟩,⟨(R u109 Z2357 109),(R (R Z5550 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,(R (R Z7349 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4752 u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,(R Z5172 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z5661,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R (R Z7658 u30 30) u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7819,(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R Z4788 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1884,(R (R Z5223 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z5701,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1144,(R Z4915 u78 78),Z1144,Z1144⟩,⟨(R Z2048 u111 111),(R (R (R Z5335 u23 23) u84 84) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2958 60),(R (R Z6797 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4370 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1407 u92 92),Z5001,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,Z5435,Z2242,Z2242⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7181 u16 16) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u28 Z573 28),Z4556,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1619 u87 87),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,(R (R Z7389 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R (R Z4821 u23 23) u87 87),Z999,Z999⟩,⟨(R u109 Z1931 109),Z5241,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2759,Z5753,Z2759,Z2759⟩⟩,⟨⟨Z262,(R Z4138 u78 78),Z262,Z262⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z4938 u23 23) u84 84) u87 87),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2064,(R Z5357 u84 84),Z2064,Z2064⟩,⟨Z2997,(R (R Z6920 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4392 u23 23) u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5023,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2277 107),(R (R Z5514 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R Z7295 u16 16) u80 80),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4644,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R Z5125 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z5606,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3610,(R (R Z7455 u30 30) u94 94),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,Z4847,Z1076,Z1076⟩,⟨Z1973,Z5266,Z1973,Z1973⟩,⟨Z2827,Z5796,Z2827,Z2827⟩⟩,⟨⟨(R Z299 u78 78),Z4204,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1302,Z4958,Z1302,Z1302⟩,⟨(R Z2096 u120 120),(R Z5382 u84 84),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6977,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z477,Z4430,Z477,Z477⟩,⟨Z1507,(R Z5060 u78 78),Z1507,Z1507⟩,⟨Z2329,(R (R Z5534 u23 23) u87 87),Z2329,Z2329⟩,⟨Z3385,(R (R Z7326 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4738,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u43 Z1789 43),(R Z5148 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z5637,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3656,(R (R Z7599 u30 30) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z172,Z4012,Z172,Z172⟩,⟨Z1111,Z4882,Z1111,Z1111⟩,⟨Z2012,Z5296,Z2012,Z2012⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6715 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z348,(R Z4284 u84 84),Z348,Z348⟩,⟨Z1342,Z4981,Z1342,Z1342⟩,⟨(R Z2205 u105 105),(R Z5407 u84 84),(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨Z3158,(R (R Z7055 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z519 43),Z4480,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R (R Z5081 u78 78) u84 84),Z1584,Z1584⟩,⟨(R u109 Z2363 109),(R (R Z5554 u23 23) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R Z5192 u78 78),Z1859,Z1859⟩,⟨(R u60 (R u56 Z2633 56) 60),Z5666,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,⟨Z3708,(R (R Z7701 u30 30) u94 94),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4792 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1888,(R (R Z5227 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z5710,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨(R u56 Z2052 56),(R Z5341 u84 84),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2965,(R (R Z6850 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z383,(R (R Z4374 u23 23) u87 87),Z383,Z383⟩,⟨(R Z1411 u92 92),Z5005,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2246 43),Z5441,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3239 128),(R (R Z7193 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z606,Z4572,Z606,Z606⟩,⟨Z1625,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z5589,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3524,(R (R Z7395 u16 16) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1003 28),Z4827,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1949,Z5247,Z1949,Z1949⟩,⟨Z2777,Z5763,Z2777,Z2777⟩⟩,⟨⟨Z276,(R Z4148 u78 78),Z276,Z276⟩,⟨Z1255,(R Z4942 u84 84),Z1255,Z1255⟩,⟨(R u56 Z2068 56),(R Z5363 u84 84),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z6927 u16 16) u80 80),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4400 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5034,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u45 Z2301 45),(R (R Z5520 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R (R Z7301 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z663 109),Z4676,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,(R Z5130 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z5611,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,(R (R Z7459 u30 30) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3980 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),Z4853,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1982,Z5270,Z1982,Z1982⟩,⟨(R (R Z2836 u87 87) u120 120),Z5806,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z309,(R (R (R Z4257 u23 23) u84 84) u87 87),Z309,Z309⟩,⟨Z1307,(R (R Z4967 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2101 u120 120),(R Z5388 u84 84),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3115 45),(R (R Z7003 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z489,Z4442,Z489,Z489⟩,⟨(R Z1514 u94 94),(R Z5065 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z5540 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4742,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u107 Z1815 107),(R Z5152 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z5646,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R (R Z7603 u30 30) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z180,Z4044,Z180,Z180⟩,⟨Z1122,Z4893,Z1122,Z1122⟩,⟨(R Z2021 u47 47),Z5302,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2893,(R (R Z6764 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z352 u87 87),(R Z4293 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4985,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2214 43),(R (R Z5418 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7062 u16 16) u80 80),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4494,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1593 u23 23),(R (R Z5087 u78 78) u84 84),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z5560 u23 23) u87 87),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3462,(R (R Z7371 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z906,(R Z4767 u78 78),Z906,Z906⟩,⟨Z1864,(R Z5197 u84 84),Z1864,Z1864⟩,⟨(R u56 Z2647 56),Z5678,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3715,(R (R Z7772 u30 30) u94 94),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R (R Z7784 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R Z930 u84 84),Z4775,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1875,(R Z5203 u84 84),Z1875,Z1875⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z5686,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4060 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1131,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨Z2034,(R (R (R Z5328 u23 23) u84 84) u87 87),Z2034,Z2034⟩,⟨(R u113 Z2934 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,(R Z4310 u84 84),Z359,Z359⟩,⟨(R u28 Z1362 28),Z4992,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2228 107),(R (R Z5423 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3195 128),Z7113,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4524,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R Z5094 u78 78),Z1604,Z1604⟩,⟨(R u128 Z2478 128),(R (R Z5567 u23 23) u87 87),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3488,(R (R Z7378 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,(R (R Z4799 u23 23) u87 87),Z992,Z992⟩,⟨(R u45 Z1899 45),(R (R Z5234 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2734,Z5731,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,Z4927,Z1218,Z1218⟩,⟨(R u56 Z2057 56),(R Z5347 u84 84),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2990,(R (R Z6885 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z392,(R (R Z4379 u23 23) u87 87),Z392,Z392⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5012,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u43 Z2251 43),Z5483,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3293 128),(R (R Z7257 u30 30) u94 94),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4604,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z5596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3581,(R (R Z7414 u30 30) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,Z4837,Z1008,Z1008⟩,⟨Z1964,Z5252,Z1964,Z1964⟩,⟨(R Z2783 u120 120),Z5774,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z289,(R Z4166 u78 78),Z289,Z289⟩,⟨Z1283,(R Z4950 u84 84),Z1283,Z1283⟩,⟨Z2080,(R Z5372 u84 84),Z2080,Z2080⟩,⟨(R u107 Z3041 107),Z6934,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z459,(R (R Z4414 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1489 u30 30),Z5042,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z5525 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4704,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1775,(R Z5137 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z5619,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,(R (R Z7534 u30 30) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z152,Z4001,Z152,Z152⟩,⟨Z1098,Z4868,Z1098,Z1098⟩,⟨Z1988,Z5278,Z1988,Z1988⟩,⟨(R u56 Z2844 56),Z5837,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z330,(R Z4266 u84 84),Z330,Z330⟩,⟨Z1316,(R (R Z4972 u23 23) u87 87),Z1316,Z1316⟩,⟨(R Z2178 u41 41),(R Z5395 u84 84),(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨(R u109 Z3141 109),Z7018,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z505,Z4464,Z505,Z505⟩,⟨Z1572,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R (R Z5545 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3417,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4749,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5167 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z5656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,(R (R Z7655 u30 30) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R (R Z7791 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z934,(R (R (R Z4785 u23 23) u84 84) u87 87),Z934,Z934⟩,⟨Z1880,Z5209,Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z5696,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4068 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z4912 u78 78),Z1140,Z1140⟩,⟨(R Z2044 u111 111),(R (R (R Z5332 u23 23) u84 84) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 Z2947 60),Z6785,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z369,Z4348,Z369,Z369⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R (R Z5429 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,Z7164,Z3211,Z3211⟩⟩,⟨⟨(R u107 Z558 107),Z4547,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1611,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1611,Z1611⟩,⟨(R u49 Z2495 49),(R (R Z5575 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,(R (R Z7385 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R (R Z4816 u23 23) u87 87),Z996,Z996⟩,⟨(R u109 Z1924 109),Z5238,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2749 56),Z5738,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z249,(R Z4132 u78 78),Z249,Z249⟩,⟨(R Z1222 u23 23),Z4932,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2061 56),(R Z5353 u84 84),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2994 u124 124),Z6911,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4385 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5016,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u107 Z2272 107),(R (R Z5511 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7279,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4624,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z5600,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7430,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1064 u23 23),Z4841,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1969,Z5258,Z1969,Z1969⟩,⟨(R u56 Z2789 56),Z5791,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z296,(R Z4188 u78 78),Z296,Z296⟩,⟨Z1293,Z4954,Z1293,Z1293⟩,⟨Z2088,(R Z5376 u84 84),Z2088,Z2088⟩,⟨(R Z3047 u124 124),(R (R Z6962 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z471,(R (R Z4420 u23 23) u87 87),Z471,Z471⟩,⟨Z1503,(R (R Z5057 u78 78) u84 84),Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R (R Z5531 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R (R Z7317 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z724,Z4734,Z724,Z724⟩,⟨Z1781,(R Z5143 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z5630,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,Z7574,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,⟨Z1105,Z4875,Z1105,Z1105⟩,⟨Z1993,Z5290,Z1993,Z1993⟩,⟨(R u56 Z2852 56),Z5855,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z341,(R Z4276 u84 84),Z341,Z341⟩,⟨(R u28 Z1323 28),(R (R Z4978 u23 23) u87 87),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2202 u105 105),(R Z5402 u84 84),(R Z2202 u105 105),(R Z2202 u105 105)⟩,⟨(R u109 Z3150 109),Z7032,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4474,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1578,(R (R Z5078 u78 78) u84 84),Z1578,Z1578⟩,⟨(R u109 Z2358 109),(R (R Z5551 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1841,(R Z5181 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z5663,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3686,Z7668,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,Z7833,(R u65 Z25 65)⟩,⟨Z960,(R Z4789 u84 84),Z960,Z960⟩,⟨Z1885,(R (R Z5224 u23 23) u87 87),Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z5707,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1145 u94 94),(R Z4919 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2049,(R (R (R Z5338 u23 23) u84 84) u87 87),Z2049,Z2049⟩,⟨(R u60 Z2959 60),Z6801,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4371 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1408 u92 92),Z5002,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2243 43),Z5436,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3236 u47 47) u64 64),(R (R Z7183 u16 16) u80 80),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u28 Z579 28),Z4558,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1620 u87 87),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2507 113),(R (R Z5586 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,(R (R Z7390 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1000 28),(R (R Z4824 u23 23) u87 87),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u109 Z1936 109),Z5242,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2768,Z5754,Z2768,Z2768⟩⟩,⟨⟨Z263,(R Z4140 u78 78),Z263,Z263⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4939 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2065 56),(R Z5358 u84 84),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z2998 u124 124),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4396 u23 23) u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5027,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R Z2294 u124 124),(R (R Z5515 u23 23) u87 87),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4648,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R Z5126 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z5608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,(R (R Z7456 u30 30) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,Z4848,Z1077,Z1077⟩,⟨Z1975,Z5267,Z1975,Z1975⟩,⟨Z2830,Z5797,Z2830,Z2830⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨Z1304,Z4960,Z1304,Z1304⟩,⟨(R Z2098 u120 120),(R Z5383 u84 84),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6978,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z478,Z4432,Z478,Z478⟩,⟨Z1509,(R Z5061 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2330 45),(R (R Z5535 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,(R (R Z7327 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4739,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u43 Z1792 43),(R Z5149 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),Z5638,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3658,(R (R Z7600 u30 30) u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z174,Z4016,Z174,Z174⟩,⟨Z1114,Z4884,Z1114,Z1114⟩,⟨(R Z2017 u47 47),Z5297,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6732 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4286 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1343,Z4982,Z1343,Z1343⟩,⟨(R Z2206 u105 105),(R Z5410 u84 84),(R Z2206 u105 105),(R Z2206 u105 105)⟩,⟨(R Z3179 u64 64),(R (R Z7056 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4484,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1585,(R (R Z5082 u78 78) u84 84),Z1585,Z1585⟩,⟨(R Z2381 u78 78),(R (R Z5557 u23 23) u87 87),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3456,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z894,(R Z4759 u78 78),Z894,Z894⟩,⟨Z1861,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1861,Z1861⟩,⟨(R u60 Z2636 60),Z5671,(R u60 Z2636 60),(R u60 Z2636 60)⟩,⟨Z3710,(R (R Z7703 u30 30) u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4793 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1889,(R (R Z5228 u23 23) u87 87),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z5711,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1214 56),(R (R Z4923 u23 23) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2053,(R Z5342 u84 84),Z2053,Z2053⟩,⟨Z2978,(R (R Z6851 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z385,(R (R Z4375 u23 23) u87 87),Z385,Z385⟩,⟨Z1412,Z5006,Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z5442,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3241 128),Z7213,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4588,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 Z1630 28),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2511 113),Z5590,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7399,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1004 28),Z4828,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1950,Z5248,Z1950,Z1950⟩,⟨Z2778,Z5766,Z2778,Z2778⟩⟩,⟨⟨Z277,(R Z4150 u78 78),Z277,Z277⟩,⟨Z1267,(R Z4943 u84 84),Z1267,Z1267⟩,⟨(R u56 Z2069 56),(R Z5364 u84 84),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z6928 u16 16) u80 80),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4401 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1434 28),Z5035,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u45 Z2309 45),(R (R Z5521 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3322,(R (R Z7302 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z664 109),Z4686,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R Z5131 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z5612,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,Z7463,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3988 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,Z4858,Z1093,Z1093⟩,⟨Z1983,Z5272,Z1983,Z1983⟩,⟨(R (R Z2837 u87 87) u120 120),Z5816,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z315,(R (R (R Z4258 u23 23) u84 84) u87 87),Z315,Z315⟩,⟨(R u28 Z1309 28),(R (R Z4968 u23 23) u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2155,(R Z5389 u84 84),Z2155,Z2155⟩,⟨(R u45 Z3121 45),(R (R Z7004 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z495,Z4448,Z495,Z495⟩,⟨(R Z1515 u94 94),(R Z5066 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z5541 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,(R (R Z7337 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4743,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u107 Z1818 107),(R Z5157 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z5652,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R (R Z7634 u30 30) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z182,Z4046,Z182,Z182⟩,⟨Z1124,Z4903,Z1124,Z1124⟩,⟨(R Z2022 u47 47),Z5305,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u49 Z2902 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z353,(R Z4295 u84 84),Z353,Z353⟩,⟨(R (R Z1356 u92 92) u94 94),Z4986,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z5419 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7063 u16 16) u80 80),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4496,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1594 u23 23),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5561 u23 23) u87 87),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3463,(R (R Z7372 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z907,(R (R Z4770 u23 23) u87 87),Z907,Z907⟩,⟨Z1866,(R Z5198 u84 84),Z1866,Z1866⟩,⟨(R u60 Z2648 60),Z5679,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3716,(R (R Z7774 u30 30) u94 94),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7787 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),Z4777,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1876,(R Z5206 u84 84),Z1876,Z1876⟩,⟨Z2681,Z5687,Z2681,Z2681⟩⟩,⟨⟨(R Z191 u84 84),Z4061,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1133,(R Z4908 u78 78),Z1133,Z1133⟩,⟨Z2035,(R (R (R Z5329 u23 23) u84 84) u87 87),Z2035,Z2035⟩,⟨(R u113 Z2937 113),Z6779,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z360,(R (R Z4316 u23 23) u87 87),Z360,Z360⟩,⟨(R u28 Z1365 28),Z4993,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2229 107),(R (R Z5424 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3196 128),(R (R Z7139 u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4532,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R Z5096 u78 78),Z1605,Z1605⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z5570 u23 23) u87 87),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3493,(R (R Z7381 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R (R Z4813 u23 23) u87 87),Z993,Z993⟩,⟨(R u45 Z1905 45),Z5235,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2736 56),Z5732,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4124 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1219 56),Z4928,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2058,(R Z5350 u84 84),Z2058,Z2058⟩,⟨Z2991,(R (R Z6892 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z395,(R (R Z4380 u23 23) u87 87),Z395,Z395⟩,⟨(R u28 Z1419 28),Z5013,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5498,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3294 128),(R (R Z7260 u30 30) u94 94),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4616,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z5597,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,Z7419,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R u28 Z1009 28),Z4838,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1965,Z5253,Z1965,Z1965⟩,⟨(R Z2784 u120 120),Z5777,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z292,(R Z4168 u78 78),Z292,Z292⟩,⟨Z1284,(R Z4951 u84 84),Z1284,Z1284⟩,⟨Z2082,(R Z5373 u84 84),Z2082,Z2082⟩,⟨(R u107 Z3042 107),(R (R Z6937 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z460,(R (R Z4416 u23 23) u87 87),Z460,Z460⟩,⟨(R Z1490 u30 30),Z5045,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z5526 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R (R Z7314 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4708,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1778,(R Z5139 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z5623,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R (R Z7536 u30 30) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨Z1099,Z4869,Z1099,Z1099⟩,⟨Z1990,Z5279,Z1990,Z1990⟩,⟨(R u56 Z2846 56),Z5841,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z331,(R Z4270 u84 84),Z331,Z331⟩,⟨Z1317,(R (R Z4973 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2195,(R Z5396 u84 84),Z2195,Z2195⟩,⟨(R u109 Z3143 109),Z7023,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4468,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1573,(R (R Z5075 u78 78) u84 84),Z1573,Z1573⟩,⟨(R u45 Z2339 45),(R (R Z5546 u23 23) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3418,(R (R Z7345 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4750,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5170 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z5657,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,(R (R Z7656 u30 30) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R (R Z7792 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R Z957 u23 23),(R Z4786 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1882,Z5221,Z1882,Z1882⟩,⟨(R u49 Z2700 49),Z5697,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4072,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1142 u94 94),(R Z4913 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2046 u111 111),(R (R (R Z5333 u23 23) u84 84) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 Z2949 60),Z6788,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z372,Z4364,Z372,Z372⟩,⟨Z1403,Z4997,Z1403,Z1403⟩,⟨(R u107 Z2240 107),(R (R Z5430 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7174 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z559,Z4548,Z559,Z559⟩,⟨Z1614,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2496 49),(R (R Z5576 u23 23) u87 87),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,(R (R Z7386 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z997 28),(R (R Z4818 u23 23) u87 87),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z1925 109),Z5239,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2750 56),Z5741,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z258,(R (R (R Z4134 u23 23) u78 78) u87 87),Z258,Z258⟩,⟨Z1241,Z4935,Z1241,Z1241⟩,⟨Z2062,(R Z5354 u84 84),Z2062,Z2062⟩,⟨(R Z2995 u124 124),(R (R Z6918 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z402,(R (R Z4386 u23 23) u87 87),Z402,Z402⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5020,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2273 107),(R (R Z5512 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7288,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4628,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z5601,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R (R Z7435 u30 30) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1065 u23 23),Z4842,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1970,Z5259,Z1970,Z1970⟩,⟨(R u56 Z2792 56),Z5794,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4200 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1296,Z4955,Z1296,Z1296⟩,⟨Z2090,(R Z5377 u84 84),Z2090,Z2090⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6967,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z472,Z4424,Z472,Z472⟩,⟨Z1505,(R Z5058 u78 78),Z1505,Z1505⟩,⟨(R u109 Z2327 109),(R (R Z5532 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,(R (R Z7320 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4735 u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1782,(R Z5146 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z5631,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3653,(R (R Z7579 u30 30) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z164,Z4008,Z164,Z164⟩,⟨Z1107,Z4876,Z1107,Z1107⟩,⟨Z1994,Z5291,Z1994,Z1994⟩,⟨(R u56 Z2853 56),Z5856,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z344,(R Z4278 u84 84),Z344,Z344⟩,⟨Z1327,Z4979,Z1327,Z1327⟩,⟨(R Z2203 u105 105),(R Z5403 u84 84),(R Z2203 u105 105),(R Z2203 u105 105)⟩,⟨(R u109 Z3151 109),(R (R Z7053 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4476,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1579,(R (R Z5079 u78 78) u84 84),Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R (R Z5552 u23 23) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R Z5182 u78 78),Z1853,Z1853⟩,⟨Z2626,Z5664,Z2626,Z2626⟩,⟨Z3688,Z7678,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,Z7837,(R u65 Z26 65)⟩,⟨Z982,(R Z4790 u84 84),Z982,Z982⟩,⟨Z1886,(R (R Z5225 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z5708,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),(R Z4920 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2050,(R (R (R Z5339 u23 23) u84 84) u87 87),Z2050,Z2050⟩,⟨(R u60 Z2960 60),(R (R Z6820 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z380,(R (R Z4372 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1409 u92 92),Z5003,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2244 43),Z5437,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3237 u47 47),(R (R Z7185 u16 16) u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z587 u16 16),Z4560,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1623 u87 87),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2508 113),Z5587,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3521,(R (R Z7392 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z4825 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1939,Z5245,Z1939,Z1939⟩,⟨Z2769,Z5761,Z2769,Z2769⟩⟩,⟨⟨Z267,(R Z4142 u78 78),Z267,Z267⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z4940 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2066 56),(R Z5361 u84 84),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2999,(R (R Z6925 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4398 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5028,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u45 Z2299 45),(R (R Z5516 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,(R (R Z7299 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z659 109),Z4656,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R Z5127 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z5609,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,(R (R Z7457 u30 30) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1089 u87 87),Z4849,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1979,Z5268,Z1979,Z1979⟩,⟨(R Z2834 u120 120),Z5802,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z302,Z4208,Z302,Z302⟩,⟨Z1305,Z4965,Z1305,Z1305⟩,⟨(R Z2099 u120 120),(R Z5384 u84 84),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3105,(R (R Z7001 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z483,Z4438,Z483,Z483⟩,⟨Z1510,(R Z5062 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2331 45),(R (R Z5536 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3393,(R (R Z7328 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R Z750 u47 47),Z4740,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u43 Z1793 43),(R Z5150 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2575,Z5641,Z2575,Z2575⟩,⟨Z3665,(R (R Z7601 u30 30) u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z176,Z4020,Z176,Z176⟩,⟨(R Z1119 u30 30),Z4887,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2018 u47 47),Z5298,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z6739 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4290 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1353,Z4983,Z1353,Z1353⟩,⟨(R u43 Z2212 43),(R Z5411 u84 84),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4486,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1588,(R (R Z5083 u78 78) u84 84),Z1588,Z1588⟩,⟨Z2435,(R (R Z5558 u23 23) u87 87),Z2435,Z2435⟩,⟨Z3458,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z904,(R Z4760 u78 78),Z904,Z904⟩,⟨Z1862,(R Z5195 u84 84),Z1862,Z1862⟩,⟨(R u60 (R u56 Z2645 56) 60),Z5673,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,⟨Z3712,(R (R Z7769 u30 30) u94 94),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z988 u87 87),(R Z4794 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1890,(R (R Z5229 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z5723,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1215,Z4924,Z1215,Z1215⟩,⟨Z2054,(R Z5343 u84 84),Z2054,Z2054⟩,⟨Z2979,(R (R Z6853 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨Z386,(R (R Z4376 u23 23) u87 87),Z386,Z386⟩,⟨(R u28 Z1414 28),Z5007,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5443,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 Z3242 128),(R (R Z7229 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4592,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z5591,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3546,(R (R Z7402 u30 30) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4830,Z1005,Z1005⟩,⟨Z1953,Z5249,Z1953,Z1953⟩,⟨Z2780,Z5767,Z2780,Z2780⟩⟩,⟨⟨Z283,(R Z4152 u78 78),Z283,Z283⟩,⟨Z1276,(R Z4944 u84 84),Z1276,Z1276⟩,⟨Z2076,(R Z5367 u84 84),Z2076,Z2076⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z6929 u16 16) u80 80),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4402 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,Z5036,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R (R Z5522 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3325,(R (R Z7303 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z665 u78 78),Z4688,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R Z5132 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2531 49),Z5615,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3996 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z4859,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1984,Z5275,Z1984,Z1984⟩,⟨(R (R Z2838 u87 87) u120 120),Z5818,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z318,(R (R (R Z4259 u23 23) u84 84) u87 87),Z318,Z318⟩,⟨(R u28 Z1310 28),(R (R Z4969 u23 23) u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2175,(R Z5390 u84 84),Z2175,Z2175⟩,⟨(R u109 Z3134 109),(R (R Z7005 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨(R Z1516 u94 94),(R Z5068 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2335 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3403,(R (R Z7338 u16 16) u80 80),Z3403,Z3403⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4744,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u107 Z1819 107),(R Z5159 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z5653,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3674,Z7638,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,⟨Z1125,(R Z4904 u78 78),Z1125,Z1125⟩,⟨Z2028,Z5312,Z2028,Z2028⟩,⟨(R u113 Z2921 113),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R Z4296 u84 84),Z354,Z354⟩,⟨(R (R Z1359 u92 92) u94 94),Z4989,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),(R (R Z5420 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3185 128),(R (R Z7065 u16 16) u80 80),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4508,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1599,(R Z5089 u78 78),Z1599,Z1599⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z5564 u23 23) u87 87),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3464,(R (R Z7373 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z926,Z4771,Z926,Z926⟩,⟨Z1867,(R Z5199 u84 84),Z1867,Z1867⟩,⟨(R (R Z2675 u120 120) u124 124),Z5681,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3719,(R (R Z7777 u30 30) u94 94),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37021 ok37021)
