import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 9298113855443775946768) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139599) (lf 1080980471687282772) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 90163711967268) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 819738701508034584) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 680007) (lf 950367283044712462) (lf 680007) (lf 680007)) (node (lf 68727329169461) (lf 17180327984) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957263) (lf 136352529055790) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 819747497601056808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 127557509644344) (lf 876647) (lf 876647)) (node (lf 16980599027) (lf 8707908152260916215888) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 9297915697060171284496) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 136347495694382) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860028456) (lf 747674507178983436) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 7527028270378879615000) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 1135020364117311566) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 140748494700580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 954868684320047128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120901717) (lf 1098994317488193556) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461493) (lf 140753461166128) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 936828446616682632) (lf 131954281152579) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119913) (lf 1080956277062631464) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852597349) (lf 17181597756) (lf 7852597349) (lf 7852597349)) (lf 141304224719085)) (node (node (lf 204817) (lf 918813493921431568) (lf 204817) (lf 204817)) (node (lf 15638077637) (lf 1080969475765698612) (lf 15638077637) (lf 15638077637)) (node (lf 16712016041) (lf 8707908114877520871436) (lf 16712016041) (lf 16712016041)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 15704883371) (lf 94568201322520) (lf 15704883371) (lf 15704883371)) (node (lf 132505178595473) (lf 14160748600) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 8781451911086266007590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95117487743109) (lf 1116999919636250640) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538661834773) (lf 9150512885654113337368) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810635) (lf 116009885728810) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 130849266171960) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556974613) (lf 138551552344160) (lf 3556974613) (lf 3556974613)) (node (lf 1423205656064114740) (lf 136350985551968) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 16443547845) (lf 1099008065611399276) (lf 16443547845) (lf 16443547845)) (lf 141304358985919)) (node (node (lf 125905692598437) (lf 9371756716550672252944) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181279307) (lf 1135012671428460598) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 140747018305550) (lf 15772246187) (lf 15772246187)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 6715425574329711493144) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672045637) (lf 116007872364556) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 93462515286058) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1116999920173121560) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 9372062965723380514840) (lf 99517816152213) (lf 99517816152213)) (node (lf 761941) (lf 129756532932656) (lf 761941) (lf 761941)) (node (lf 141303956300009) (lf 140750239547452) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087049461892) (lf 7600743184681767469072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 6442926126) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 8560036922513145774088) (lf 16040911047) (lf 16040911047)) (lf 141304358969537)) (node (node (lf 88859811120682653817520134) (lf 1143993478645497872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 116554675683386) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1098959680723943444) (lf 132507057823917) (lf 132507057823917)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1134986279256850448) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 131954281152608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 140748494602276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (node (lf 62125695639569) (lf 9371765728147973521432) (lf 62125695639569) (lf 62125695639569)) (node (lf 581655) (lf 140751649488910) (lf 581655) (lf 581655)) (node (lf 136905641320661) (lf 17180360752) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361882121) (lf 107215270101046) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465887019174) (lf 92365419659304) (lf 104465887019174) (lf 104465887019174)) (node (lf 1892581) (lf 17180549176) (lf 1892581) (lf 1892581)) (node (lf 1144052860663513322) (lf 8781713156148537688168) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1269899) (lf 105564660170768) (lf 1269899) (lf 1269899)) (node (lf 5302181895) (lf 1135043453861691438) (lf 5302181895) (lf 5302181895)) (node (lf 16712016103) (lf 8560036924712169029644) (lf 16712016103) (lf 16712016103)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 8855193843688383250456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 1117009263874277460) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 765703199876530214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624270987) (lf 107212047761424) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 1135012669415194648) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901657) (lf 116009617195046) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513076) (lf 140749434191922) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114358941221000) (lf 1080976073842098252) (lf 114358941221000) (lf 114358941221000)) (node (lf 11511308765289750364184) (lf 11543511086) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7315693637) (lf 1044951125180874820) (lf 7315693637) (lf 7315693637)) (lf 1153060609606975724)) (node (node (lf 158336117047312) (lf 1116971880478523408) (lf 158336117047312) (lf 158336117047312)) (node (lf 15637979273) (lf 927840485727911988) (lf 15637979273) (lf 15637979273)) (node (lf 7315742763) (lf 747675607495917582) (lf 7315742763) (lf 7315742763)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1144008873553674264) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 950352988990685192) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 1044926379994841126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 774698310208405636) (lf 107212584632344) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538930286629) (lf 8855392002071987912728) (lf 33538930286629) (lf 33538930286629)) (node (lf 2056403) (lf 1044951123436044330) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 1071961172301299768) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704687637) (lf 1144046259834699888) (lf 5704687637) (lf 5704687637)) (node (lf 69823216705583) (lf 98959939239982) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449944167) (lf 630578717843881992) (lf 7449944167) (lf 7449944167)) (lf 140204578889919)) (node (node (lf 125906229502117) (lf 819734303461523472) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 1080963973644025910) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712141) (lf 9002749779680795328532) (lf 62129722712141) (lf 62129722712141)) (lf 3457327))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026184060967) (lf 7600869289869380583448) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 950367282910494732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 936842186350592042) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 1144021517937393688) (lf 13892722831) (lf 13892722831)) (node (lf 99517749035156) (lf 94569274753064) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832804045) (lf 97862105366578) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284712) (lf 1062963868517138492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 9150269686876188377104) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 116561118134318) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 74770817613832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 141304224686273)) (node (node (lf 126456052383911) (lf 105562780729360) (lf 126456052383911) (lf 126456052383911)) (node (lf 130306155323589) (lf 139646433230906) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1098959680723976212) (lf 139104127590605) (lf 139104127590605)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 9298275985030361579536) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 1117024661869101168) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1153019372147982372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11342651529) (lf 3506557) (lf 11342651529) (lf 11342651529)) (node (lf 1369155862660497424) (lf 954846689523875864) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1777863) (lf 950357387842568212) (lf 1777863) (lf 1777863)) (node (lf 134706483601589) (lf 1071971067906097200) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3288473609) (lf 13087014970) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161190) (lf 954868685393788968) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 116011630624828) (lf 1925351) (lf 1925351)) (lf 14020088513050675347548)) (node (node (lf 499725) (lf 1080958478233501712) (lf 499725) (lf 499725)) (node (lf 1630343) (lf 864791196093300788) (lf 1630343) (lf 1630343)) (node (lf 16175145189) (lf 1044912086343614476) (lf 16175145189) (lf 16175145189)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 94568200912920) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750395921) (lf 1117024657037197408) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 91263223595046) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155085) (lf 105562780229648) (lf 1155085) (lf 1155085)) (node (lf 133052988022930) (lf 918817893310365720) (lf 133052988022930) (lf 133052988022930)) (node (lf 2040025) (lf 950367284655325222) (lf 2040025) (lf 2040025)) (node (lf 9298276040562678857908) (lf 1098976173398392882) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3422773267) (lf 116554675683363) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115755) (lf 1116992774689718326) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778560549) (lf 1062965524495695952) (lf 6778560549) (lf 6778560549)) (lf 1153060609204256988)) (node (node (lf 417827) (lf 810727101656629264) (lf 417827) (lf 417827)) (node (lf 1044953874766020804) (lf 1135006070466150452) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040960235) (lf 78069084061710) (lf 16040960235) (lf 16040960235)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 95119165653132) (lf 105563317190680) (lf 95119165653132) (lf 95119165653132)) (node (lf 679955) (lf 116007604027400) (lf 679955) (lf 679955)) (node (lf 1085498367919587536) (lf 882796790993616934) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918828891447050372) (lf 105563317100568) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 1080947480969609240) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056347) (lf 140751649718314) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 140751447654456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190661) (lf 6198790635077291409424) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114341567) (lf 1116991671687872558) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631)) (lf 1153061709118619838)) (node (node (lf 1026919682631049348) (lf 9371765723749927010320) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634004080183119200394) (lf 9372080996614564446262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 8707610881700160389140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244337))) (node (node (node (lf 9740061028098951421956) (lf 3228021) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 34637770743847) (lf 9150395792063801491480) (lf 34637770743847) (lf 34637770743847)) (node (lf 9003002018649834406084) (lf 1098994316951322636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306159669) (lf 140748897353770) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187857) (lf 13087637600) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1144008874627416104) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 950373882530496562) (lf 794719) (lf 794719)) (node (lf 1153058410180968664) (lf 1071984262045827132) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3825410057) (lf 756683905322778640) (lf 3825410057) (lf 3825410057)) (node (lf 11953940561512599404548) (lf 138551351017518) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500754985) (lf 1044909887320424456) (lf 66527500754985) (lf 66527500754985)) (lf 1157564759124410560)) (node (node (lf 1384489) (lf 1144019868133081104) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 112163071721548) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 1153025968144105492) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 756688303369289752) (lf 57728185999369) (lf 57728185999369)) (node (lf 936862535504150670) (lf 1135019264605683788) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144046262788374734) (lf 140748494667812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 1134990677303050264) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023623) (lf 950367283447365652) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 140753058463792) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059469) (lf 12885688355) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772715033) (lf 1135012670488936488) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 129756532932668) (lf 1925315) (lf 1925315)) (lf 14020088509751603462204)) (node (node (lf 1261710) (lf 810727101253926928) (lf 1261710) (lf 1261710)) (node (lf 15637995717) (lf 98962489425972) (lf 15637995717) (lf 15637995717)) (node (lf 15638241449) (lf 140746884087820) (lf 15638241449) (lf 15638241449)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 105564660236312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132505178595533) (lf 1144050653250650208) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 1071947978161651750) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797105876965343236) (lf 927848735286345744) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 9371864807339775852568) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007699) (lf 1098994318696153126) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 1153055656971763762) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1117009268907638868) (lf 12013756563) (lf 12013756563)) (node (lf 4094124085) (lf 12886311008) (lf 4094124085) (lf 4094124085)) (node (lf 15638241445) (lf 1099005866588143720) (lf 15638241445) (lf 15638241445)) (lf 14093884496544365527102)) (node (node (lf 10773348921001831055364) (lf 810727104206766096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1044953874766020744) (lf 1135007169977466934) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16846282987) (lf 936826793187803150) (lf 16846282987) (lf 16846282987)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 1080947480969199640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 140751649439752) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 140748628918310) (lf 1990771) (lf 1990771))) (node (node (lf 43433863536651) (lf 927848735823216664) (lf 43433863536651) (lf 43433863536651)) (node (lf 64325524299797) (lf 9150666008041444212760) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389402717) (lf 14160461872) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 1071986461069115448) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 810731505810817156) (lf 6715299469142098378768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17181450430) (lf 100062001020974) (lf 17181450430) (lf 17181450430)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375)) (lf 141304359002361)) (node (node (lf 56628540153895) (lf 79171280125968) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 136352327729210) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 9002812830075578630164) (lf 139104127639757) (lf 139104127639757)) (lf 3227955))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 61027123585063) (lf 864791194214252568) (lf 61027123585063) (lf 61027123585063)) (node (lf 729171) (lf 116008006582286) (lf 729171) (lf 729171)) (node (lf 68727597867061) (lf 114354578456624) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898509) (lf 6442827811) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680295) (lf 864790095776350248) (lf 34638307680295) (lf 34638307680295)) (node (lf 12986944728738600517712) (lf 1098994319501459506) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833403) (lf 140753326932028) (lf 8523833403) (lf 8523833403))) (node (node (lf 118757524668552) (lf 864783497095872528) (lf 118757524668552) (lf 118757524668552)) (node (lf 13758931077) (lf 116554675683374) (lf 13758931077) (lf 13758931077)) (node (lf 108807751488355205487820840) (lf 140746615652360) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227907)) (node (node (lf 57727112241189) (lf 8855364976076177129488) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 113262583349326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574823) (lf 747687702123823140) (lf 69826572574823) (lf 69826572574823)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 9371900831738748370960) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806735) (lf 1117009268706312276) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 90163980402724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 26941189333009) (lf 8855256894083166552088) (lf 26941189333009) (lf 26941189333009)) (node (lf 974931) (lf 1044951121556996110) (lf 974931) (lf 974931)) (node (lf 112434676557187077582389300) (lf 127550328635440) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44533509398543) (lf 107215270084660) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 9297978760649094119464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 129756532932664) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 8781695128555888640080) (lf 16980599019) (lf 16980599019))) (node (node (lf 483355) (lf 9371702673355143708688) (lf 483355) (lf 483355)) (node (lf 8412670172895966150788) (lf 138546787385390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803303) (lf 747674507715854348) (lf 136905372803303) (lf 136905372803303)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 7600815246673852039192) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 1144027563506270286) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 1153049058962374692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624254603) (lf 878285499884830736) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 105563317600280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385241) (lf 140751649538068) (lf 5973385241) (lf 5973385241)) (node (lf 139104664330421) (lf 97860561862706) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936828446616682632) (lf 131954483134576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119897) (lf 1116985074618466344) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 17180647484) (lf 7047258181) (lf 7047258181)) (lf 141304224719069)) (node (node (lf 794649) (lf 954842291477266448) (lf 794649) (lf 794649)) (node (lf 14027366537) (lf 1116998272784728116) (lf 14027366537) (lf 14027366537)) (node (lf 9150666052579048063144) (lf 9003074034455920082956) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 128654404575370) (lf 1080958478770372632) (lf 128654404575370) (lf 128654404575370)) (node (lf 16174948557) (lf 950336496316022792) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363561) (lf 91263492096038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112709673787525) (lf 1135014318145765392) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299827) (lf 9298086838244058185752) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056413) (lf 950363986388828202) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 134148203708472) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704458261) (lf 139651063988320) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 138550008840288) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 140753327775852) (lf 16443547813) (lf 16443547813)) (lf 141304358953199)) (node (node (lf 99517145063557) (lf 819734300911386640) (lf 99517145063557) (lf 99517145063557)) (node (lf 5167996939) (lf 918834385984782390) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 6567779561946705330196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260715))) (node (node (node (lf 891803995215036551) (lf 3162479) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 61026184060971) (lf 810731499703140376) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995510293) (lf 950357387305697292) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 801734196187250730) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431691) (lf 1135014318682636312) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 9372080980121890029592) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 130856044576816) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283625) (lf 1062957271447273532) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 954862087250813060) (lf 7822104113566684741648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 614467) (lf 136347495383086) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 8781397851398063046664) (lf 16040911015) (lf 16040911015)) (lf 141304358904001)) (node (node (lf 100616656707719) (lf 918839886764146704) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947140) (lf 131948912312378) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 140747420925972) (lf 139104396091597) (lf 139104396091597)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 1143993478645809168) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 136352327729248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 801730897383931940) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369121227842846736) (lf 105563317288984) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 974871) (lf 950350790772703252) (lf 974871) (lf 974871)) (node (lf 136905641320629) (lf 1044942872669356080) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3288473613) (lf 107214598307894) (lf 3288473613) (lf 3288473613)) (node (lf 135252682399922) (lf 1116985074618155048) (lf 135252682399922) (lf 135252682399922)) (node (lf 1925349) (lf 17181597752) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 1153051262549065832) (lf 2072701) (lf 2072701))) (node (node (lf 4093861909) (lf 927836090902626320) (lf 4093861909) (lf 4093861909)) (node (lf 6912794631) (lf 1144050653250650158) (lf 6912794631) (lf 6912794631)) (node (lf 136904835915945) (lf 1153012773467504652) (lf 136904835915945) (lf 136904835915945)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 9150341748868272947224) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 1135023662652194900) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 765703200144965670) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476885643) (lf 878300893047848976) (lf 11476885643) (lf 11476885643)) (node (lf 100067639189650) (lf 1144019868669952024) (lf 100067639189650) (lf 100067639189650)) (node (lf 1777877) (lf 950357389050527782) (lf 1777877) (lf 1777877)) (node (lf 9298276040563618382004) (lf 855781789896507442) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1204243) (lf 1117004870861127756) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 819754099771097140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7315693605) (lf 1062965523690389572) (lf 7315693605) (lf 7315693605)) (lf 1153060609606975708)) (node (node (lf 303139) (lf 1134986279256440848) (lf 303139) (lf 303139)) (node (lf 15638143185) (lf 954862083492184116) (lf 15638143185) (lf 15638143185)) (node (lf 7449960491) (lf 8781397854696597929998) (lf 7449960491) (lf 7449960491)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 810731499300438040) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118928) (lf 116007603929096) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141303419347153) (lf 1071947978161717286) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 918813498284261508) (lf 878300893584719896) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 9150539907251877609496) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728667) (lf 1062965521945559082) (lf 1728667) (lf 1728667)) (node (lf 16577781943) (lf 1044949469739221048) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190675) (lf 1135043458626453624) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823216672815) (lf 105565196288046) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047274567) (lf 630578718380752904) (lf 7047274567) (lf 7047274567)) (lf 140204578824383)) (node (node (lf 810742502202318980) (lf 8855256889685120040976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13758980235) (lf 1116992771199860790) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930661) (lf 747678905762365460) (lf 68727060930661) (lf 68727060930661)) (lf 3522863))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34637904994319) (lf 7822230218754297856024) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 950373879980359692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1071950177184972842) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 107213927809064) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751396) (lf 105564660367400) (lf 134152566751396) (lf 134152566751396)) (node (lf 16980353237) (lf 116010422566962) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284696) (lf 1071971067906097212) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677893641) (lf 9297843639466133225488) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 12885688366) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044909887320358920) (lf 1908841) (lf 1908841)) (lf 141303956250817)) (node (node (lf 126455112851590) (lf 1080969473349779472) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912724033677) (lf 1135039055815114810) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 140747420958740) (lf 139104127590573) (lf 139104127590573)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 31339370061833) (lf 9372062961325334003728) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 1135039060378615920) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 90163980468260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11216124826914795094032) (lf 83569326637080) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 2023641) (lf 116008409301012) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 140751447654448) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44533509398537) (lf 136352529055802) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772813353) (lf 105564391342120) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 116012436029500) (lf 1990887) (lf 1990887)) (lf 14020088513050675347516)) (node (node (lf 4093812749) (lf 1116987275252531216) (lf 4093812749) (lf 4093812749)) (node (lf 15503843527) (lf 819754094670823476) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 936825693676175372) (lf 132506789388457) (lf 132506789388457)) (lf 3424531))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 810742501127651352) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418129) (lf 1135039055815114848) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 91263492030502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167489035) (lf 105562780491792) (lf 5167489035) (lf 5167489035)) (node (lf 133053122240658) (lf 8855355973274968883224) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777817) (lf 950373881725190182) (lf 1777817) (lf 1777817)) (node (lf 2023543) (lf 140749434224690) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 116554675683395) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 94905178124558541550665754) (lf 11543511098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 1098994321514725456) (lf 15906709733) (lf 15906709733)) (lf 2089087)) (node (node (lf 1351717) (lf 864790094165737488) (lf 1351717) (lf 1351717)) (node (lf 972891882010476680) (lf 1144013269855109172) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16846266603) (lf 78069352497166) (lf 16846266603) (lf 16846266603)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (node (lf 129753983303844) (lf 927825091356901400) (lf 129753983303844) (lf 129753983303844)) (node (lf 1745107) (lf 950367282642059272) (lf 1745107) (lf 1745107)) (node (lf 1153054011731837136) (lf 1044926379994873894) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 918828891648401540) (lf 105563317362712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864341) (lf 1116976278525444120) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020867216195738) (lf 116010422517808) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 13872496543863466164312) (lf 1062977062656868408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108257235077) (lf 774702708455309328) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325175) (lf 1135006070465789998) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 738665108900970504) (lf 6912794663) (lf 6912794663)) (lf 1153061709118554302)) (node (node (lf 1368103) (lf 105562780418064) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 112163071557690) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 8781397857995132813332) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3309873))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 9297969744653746339864) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117540287063797563540) (lf 140751649472524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 97860561813552) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 136352529481848) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930803) (lf 105564390932520) (lf 34638441930803) (lf 34638441930803)) (node (lf 778319) (lf 1044951123972915250) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 140753058463804) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 6641584550441164013584) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11953940565910645915652) (lf 139650862661678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642341) (lf 140746615619592) (lf 66528037642341) (lf 66528037642341)) (lf 1157564759124345024)) (node (node (lf 26940786663461) (lf 7600977371862391160848) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 1080976073640771660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 1153055654958497812) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 6641584554839210524696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1071971074416656526) (lf 1144026463994642508) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1144046262788341966) (lf 1044925280483246116) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 1143997876692008984) (lf 32439284424723) (lf 32439284424723)) (node (lf 135254427451590) (lf 950373880517230612) (lf 135254427451590) (lf 135254427451590)) (node (lf 136905641205941) (lf 1071986461069115440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 114908697059465) (lf 12885688387) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 918826689403387944) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 130856044576828) (lf 1990851) (lf 1990851)) (lf 141304224768245)) (node (node (lf 1556634) (lf 819734300642885648) (lf 1556634) (lf 1556634)) (node (lf 13356277897) (lf 918839889180065844) (lf 13356277897) (lf 13356277897)) (node (lf 16712081641) (lf 8560145011103226118156) (lf 16712081641) (lf 16712081641)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 918828892184739864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858316945) (lf 1144052852273938528) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488242360368) (lf 1098969576328527910) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 95117487743115) (lf 954870333050617872) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 7822347312344609701912) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007691) (lf 116009885630506) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 104457765879864) (lf 16712130803) (lf 16712130803))) (node (node (lf 945853788618653843) (lf 1144030866671910996) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 68723570860085) (lf 112161729544268) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 140753059340392) (lf 16443613413) (lf 16443613413)) (lf 14093884494345342271550)) (node (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044953874766004360) (lf 954868686333313078) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040943819) (lf 1071934784022183950) (lf 16040943819) (lf 16040943819)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 129753983254668) (lf 1116976278525034520) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 950340894631034892) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 8781505954281794551846) (lf 7852679219) (lf 7852679219))) (node (node (lf 43433863536647) (lf 954870333587488792) (lf 43433863536647) (lf 43433863536647)) (node (lf 64324987297813) (lf 9298239960631389061144) (lf 64324987297813) (lf 64324987297813)) (node (lf 794717) (lf 116011630624816) (lf 794717) (lf 794717)) (node (lf 13872496542763149099064) (lf 140753461166136) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 954846693886673028) (lf 684626312090026000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17181450430) (lf 1116992771199516718) (lf 17181450430) (lf 17181450430)) (node (lf 15638257863) (lf 747672308155727880) (lf 15638257863) (lf 15638257863)) (lf 141304359002353)) (node (node (lf 88858040197222780681601030) (lf 1080943082922786832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 138551351017530) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1153019371074240532) (lf 139104127639725) (lf 139104127639725)) (lf 3277107))) (node (node (node (lf 10268778631) (lf 3424633) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 7527091320773662916632) (lf 61026049777679) (lf 61026049777679)) (node (lf 729159) (lf 950357387439915022) (lf 729159) (lf 729159)) (node (lf 66528306044981) (lf 127550328602672) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1140973577) (lf 6442999854) (lf 1140973577) (lf 1140973577)) (node (lf 65425170161703) (lf 810740298346299432) (lf 65425170161703) (lf 65425170161703)) (node (lf 843877) (lf 14160461880) (lf 843877) (lf 843877)) (node (lf 8255332411) (lf 140753461166140) (lf 8255332411) (lf 8255332411))) (node (node (lf 14496768148) (lf 756683908678221840) (lf 14496768148) (lf 14496768148)) (node (lf 15369674949) (lf 1117009263874179118) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 1153049057083326472) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3252619)) (node (node (lf 31339370061863) (lf 954842292282884112) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854107422429315212) (lf 1080977173152399438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 8560036937906308562980) (lf 69826572574799) (lf 69826572574799)) (lf 3178813))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 1080943082923098128) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1135023667215827028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 1044925280483147812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695688745) (lf 9150404799263056248856) (lf 62125695688745) (lf 62125695688745)) (node (lf 679959) (lf 1062965520066510862) (lf 679959) (lf 679959)) (node (lf 112434528969722038816768052) (lf 129749620326448) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140957193) (lf 107214464090164) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730988573316399126) (lf 105564391030824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942187) (lf 130856044576824) (lf 942187) (lf 942187)) (node (lf 17114816755) (lf 1153049061915164752) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959644179) (lf 94567664042000) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 139646433230894) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 747674507984289804) (lf 16175145191) (lf 16175145191)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 92919873962120) (lf 7822176175558769311768) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843434573) (lf 9372081009808703979598) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 1153055656032239652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403045515) (lf 878294295977984016) (lf 10403045515) (lf 10403045515)) (node (lf 92487031319405306755432466) (lf 1080969473886650392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967257) (lf 950352990869733412) (lf 8120967257) (lf 8120967257)) (node (lf 134705544077493) (lf 936846584397103154) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114358941237388) (lf 139651064529022) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524279021593) (lf 1134999473396383784) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258149) (lf 140751649882174) (lf 7047258149) (lf 7047258149)) (lf 141304224653533)) (node (node (lf 794641) (lf 79171280027664) (lf 794641) (lf 794641)) (node (lf 15638143173) (lf 1135012671294242868) (lf 15638143173) (lf 15638143173)) (node (lf 1925227) (lf 1153052355886694412) (lf 1925227) (lf 1925227)) (lf 3277089))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 128654404575370) (lf 1116987275789402136) (lf 128654404575370) (lf 128654404575370)) (node (lf 14027432081) (lf 950340894362599432) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 855775192826708006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552868493) (lf 1144021517400522768) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 9371873814539030609944) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 17180360760) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801155093) (lf 1117024662070427760) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148527) (lf 139649520484448) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 140753864646772) (lf 15369543845) (lf 15369543845)) (lf 141304358953151)) (node (node (lf 125906229469349) (lf 864791193677381648) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291179273090748661770) (lf 927841585239539766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 738671706507608084) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 34637904994343) (lf 864790094702608408) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327135043605) (lf 116007872430092) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 8781451913285289263146) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 1143997876691820568) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 810742502201393192) (lf 134702322573461) (lf 134702322573461)) (node (lf 761933) (lf 134154579509296) (lf 761933) (lf 761933)) (node (lf 136905641238745) (lf 140750642249788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691192343) (lf 684626314640162832) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 138546787074094) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927)) (lf 141304224751857)) (node (node (lf 127005875314855) (lf 927847086018904080) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344237589254090412032012) (lf 136347495694394) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 855765297222090772) (lf 139104396091565) (lf 139104396091565)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 9150666003643397701648) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 138551351017568) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 801730897652367396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (node (lf 1369155862660497448) (lf 918817891968040984) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 103367511432038938879508502) (lf 950352989795991572) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664576213) (lf 1044949469739221040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5435957261) (lf 13087801402) (lf 5435957261) (lf 5435957261)) (node (lf 135252212596902) (lf 1134999473396072488) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990885) (lf 104459175182396) (lf 1990885) (lf 1990885)) (node (lf 68727732084845) (lf 1153052362060709992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 172045) (lf 954857688666898448) (lf 172045) (lf 172045)) (node (lf 1695943) (lf 1144052852273938478) (lf 1695943) (lf 1695943)) (node (lf 15638257833) (lf 1153014972490792972) (lf 15638257833) (lf 15638257833)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 127554691563656) (lf 9297915701458217795608) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843434513) (lf 1144030862041153620) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 8781415882289246978086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 878301992559493136) (lf 13624500363) (lf 13624500363)) (node (lf 133053122248883) (lf 7600977376260437671960) (lf 133053122248883) (lf 133053122248883)) (node (lf 16711885013) (lf 116009617260582) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 1062947375842558002) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3422724115) (lf 1144026468625399884) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 98967590010932) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 1098994320709419076) (lf 7852564549) (lf 7852564549)) (lf 1153060609606910172)) (node (node (lf 319523) (lf 1143993478645399568) (lf 319523) (lf 319523)) (node (lf 15638077577) (lf 1080962874132398132) (lf 15638077577) (lf 15638077577)) (node (lf 8255266859) (lf 1153012773601722382) (lf 8255266859) (lf 8255266859)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 819738698689396760) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 950357387037261832) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 140748628885542) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7527046280383705464964) (lf 878301993096364056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524332597) (lf 9298113859841822457880) (lf 64325524332597) (lf 64325524332597)) (node (lf 2056395) (lf 1071972721200316458) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 1062963868517138488) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117108257235091) (lf 1144050657881211000) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575607) (lf 954862082686615598) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 639585917098639368) (lf 7047274535) (lf 7047274535)) (lf 140204310388927)) (node (node (lf 1026915284316102788) (lf 9150404794865009737744) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15772278987) (lf 1135007169977778230) (lf 15772278987) (lf 15772278987)) (node (lf 62129722662989) (lf 7674593213570546450452) (lf 62129722662989) (lf 62129722662989)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123601455) (lf 810731502253277208) (lf 61027123601455) (lf 61027123601455)) (node (lf 134705007206597) (lf 1044951121422778380) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867123) (lf 1062942977796046890) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 107213658783784) (lf 13892706439) (lf 13892706439)) (node (lf 134152566751380) (lf 94569275064360) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353229) (lf 116010422599730) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 140751447654460) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3825410069) (lf 9371630615761105649680) (lf 3825410069) (lf 3825410069)) (node (lf 55531042086981) (lf 131954281152558) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 140746615554056) (lf 66528037642343) (lf 66528037642343)) (lf 1157564759124410608)) (node (node (lf 1035927981128999046) (lf 1116998270368808976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301325) (lf 1144050653250650170) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 8781505944386189901844) (lf 130307497500845) (lf 130307497500845)) (lf 3211577)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 9372080975723843518480) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717199) (lf 1135043458425127032) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374758) (lf 1044925280483213348) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660448272) (lf 1080947480969297944) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728711) (lf 81369430982676) (lf 1728711) (lf 1728711)) (node (lf 139104933028053) (lf 1062977062656868400) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5436219409) (lf 138551552344122) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813337) (lf 1080969474960392232) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 127557509644348) (lf 1892547) (lf 1892547)) (lf 14020088513050675216444)) (node (node (lf 10478164998019837231116) (lf 1135001673762045968) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13893165191) (lf 9371765743541136310324) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 1062926485121597452) (lf 16712016101) (lf 16712016101)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 819749700382408728) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192721) (lf 1144046255204073568) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 1044926379994775590) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167521805) (lf 107215269789712) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 9150503878454858579992) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 1044951123167608870) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 8781505960878864318514) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 116561319559252) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 131952938975290) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 140751650029648) (lf 16443580645) (lf 16443580645)) (lf 14093884496544902529118)) (node (node (lf 10773132748219717271556) (lf 7527082309176361648144) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044949476048404616) (lf 105565330554934) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906726091) (lf 801718803024461838) (lf 15906726091) (lf 15906726091)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 954846689523777560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 1062965519663857672) (lf 1728707) (lf 1728707)) (node (lf 1153054011731804368) (lf 1062940778772791334) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1171471) (lf 107215269855256) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 1134990677303361560) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321749) (lf 14160429104) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 1071984262045827128) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117110136316053) (lf 684626311284719632) (lf 117110136316053) (lf 117110136316053)) (node (lf 139650863194294) (lf 100059450884142) (lf 139650863194294) (lf 139650863194294)) (node (lf 108203214782563847118569510) (lf 738665109706276872) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 1153061708850118846)) (node (node (lf 30239724216359) (lf 927820693310488592) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 116561118134330) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944845590604) (lf 801722101290909716) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049810471) (lf 9371756720948718764056) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406036) (lf 950340894765252622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867109) (lf 1071954575231434800) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973581) (lf 13086703662) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 92365419561000) (lf 31339772796967) (lf 31339772796967)) (node (lf 1040479) (lf 1062965522482430002) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 1071986461069115452) (lf 8523849851) (lf 8523849851))) (node (node (lf 119307280490633) (lf 6715371526736136437776) (lf 119307280490633) (lf 119307280490633)) (node (lf 14295867589) (lf 112156629106734) (lf 14295867589) (lf 14295867589)) (node (lf 66527500738601) (lf 1044909887320457224) (lf 66527500738601) (lf 66527500738601)) (lf 1157564758855909568)) (node (node (lf 31338833174565) (lf 7822338300747308433424) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117504253868195217548) (lf 1135019269169315916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 747687701318516772) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 756688304174596120) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071971074416623758) (lf 954876377143345230) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144045712696983758) (lf 1062939679261163556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 918839887301017624) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 1044951121959649300) (lf 1777753) (lf 1777753)) (node (lf 136905641074869) (lf 140753326932016) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697043081) (lf 13087801440) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 927833888658145320) (lf 66524279136281) (lf 66524279136281)) (node (lf 1089999768121016514) (lf 134154579509308) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 141304224768237)) (node (node (lf 1556622) (lf 79168729890832) (lf 1556622) (lf 1556622)) (node (lf 15638077639) (lf 954868686199095348) (lf 15638077639) (lf 15638077639)) (node (lf 136905372803241) (lf 8707718963693170966540) (lf 136905372803241) (lf 136905372803241)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 927836091439497240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948559) (lf 9298276037806919712880) (lf 16174948559) (lf 16174948559)) (node (lf 13577312604388730732592) (lf 140748628820006) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112709673787531) (lf 107212048171024) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 927825092565123096) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 950357389318963242) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114800375) (lf 127550328635448) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 131954482479200) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 116559776055380) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 1071986467847127148) (lf 15906676933) (lf 15906676933)) (lf 115457101795695841518534718)) (node (node (lf 99517413531813) (lf 9150395787665754980368) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 105565330866230) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062927584633257998) (lf 16040943787) (lf 16040943787)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 1134990677302951960) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610181) (lf 950350790235832332) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 1153025969352065062) (lf 8255332403) (lf 8255332403))) (node (node (lf 9961448974183116652550) (lf 107212585041944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 9372026936926361485336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241820749) (lf 116012436029488) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 140753863868472) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 954862087250813074) (lf 864774701002719248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17181450430) (lf 1135007169977434158) (lf 17181450430) (lf 17181450430)) (node (lf 15638257831) (lf 747672308692598792) (lf 15638257831) (lf 15638257831)) (lf 141304359002305)) (node (node (lf 88859811120685952419553314) (lf 1116971880478621712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388872717) (lf 139650862661690) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 81367887446036) (lf 130307900154029) (lf 130307900154029)) (lf 3391797))) (node (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169894) (lf 7600878297068635340824) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 974937) (lf 116008006647822) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 129749620293680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 13087014958) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 9150395800859894513704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 116011630624824) (lf 876645) (lf 876645)) (node (lf 8255266875) (lf 140753863868476) (lf 8255266875) (lf 8255266875))) (node (node (lf 118757524668552) (lf 8855193839290336739344) (lf 118757524668552) (lf 118757524668552)) (node (lf 14295801989) (lf 1135023662652096558) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 639588116121894924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3285391)) (node (node (lf 26940786663433) (lf 8855391997673941401616) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 1144027567935701070) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 8781397866791225835556) (lf 69826572574767) (lf 69826572574767)) (lf 3244349))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 31339370061861) (lf 1116971880478933008) (lf 31339370061861) (lf 31339370061861)) (node (lf 100948774286038799349235726) (lf 1144030866470584404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 1071946878650023972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 62125695688721) (lf 9297978751853001097240) (lf 62125695688721) (lf 62125695688721)) (node (lf 974919) (lf 1098994317085540366) (lf 974919) (lf 974919)) (node (lf 139104933028083) (lf 130849266171952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175837705) (lf 1080971125033140276) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 954855485616898088) (lf 105015642841255) (lf 105015642841255)) (node (lf 106994141370981130044981282) (lf 134154579509304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114816747) (lf 8781713142954398154832) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269907) (lf 810742500590780432) (lf 1269907) (lf 1269907)) (node (lf 6912860231) (lf 1135039055815114798) (lf 6912860231) (lf 6912860231)) (node (lf 132506789404841) (lf 7010510422517748121612) (lf 132506789404841) (lf 132506789404841)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580068) (lf 756688306724732952) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523155985) (lf 1080980466318442580) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 765703199339659302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 107213927612432) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 1116998270905679896) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288921) (lf 950352991003951142) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 1098976173398360114) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114358941237384) (lf 112163273048140) (lf 114358941237384) (lf 114358941237384)) (node (lf 11511025036863824265240) (lf 1144006672785342504) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7852630117) (lf 950373883738456132) (lf 7852630117) (lf 7852630117)) (lf 9445872513900345131228)) (node (node (lf 6509764625) (lf 1080943082922688528) (lf 6509764625) (lf 6509764625)) (node (lf 14564237449) (lf 918833286473154612) (lf 14564237449) (lf 14564237449)) (node (lf 7449976939) (lf 747675607227482126) (lf 7449976939) (lf 7449976939)) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15704875146) (lf 1135001674298916888) (lf 15704875146) (lf 15704875146)) (node (lf 132505178579089) (lf 950350789967396872) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 936839987327336486) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 112711552835717) (lf 107213927677976) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 954846690329395224) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728715) (lf 950373881993625642) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 936853181466918968) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704425477) (lf 1135039060579942512) (lf 5704425477) (lf 5704425477)) (node (lf 69823216705591) (lf 819754091852234798) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 5239505895649074839560) (lf 1892455) (lf 1892455)) (lf 141304358887615)) (node (node (lf 99517413499013) (lf 7822239221555506102288) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 954863183003811894) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930667) (lf 738671706776043540) (lf 68727060930667) (lf 68727060930667)) (lf 3326251))) (node (node (node (lf 79790579942186610048679940) (lf 3375473) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 7527082313574408159256) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 116007872462860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 93462515351594) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431687) (lf 1143997876692082712) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 819749701456150568) (lf 134702322458773) (lf 134702322458773)) (node (lf 1024093) (lf 17181597744) (lf 1024093) (lf 1024093)) (node (lf 9445854497302812360920) (lf 1044949469739221052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3691175943) (lf 8855121781696298680336) (lf 3691175943) (lf 3691175943)) (node (lf 1630403) (lf 113262583201838) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 74770549178376) (lf 15503777959) (lf 15503777959)) (lf 141304224751809)) (node (node (lf 100066833784966) (lf 954868683783176208) (lf 100066833784966) (lf 100066833784966)) (node (lf 100344827939109294114947084) (lf 138546787385402) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1062930883168141332) (lf 132507057627309) (lf 132507057627309)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 9372026932528314974224) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 139650862661728) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 9002812838871671652388) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (node (lf 11216124826914795094032) (lf 927825091356999704) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777875) (lf 116008409235476) (lf 1777875) (lf 1777875)) (node (lf 139104664576181) (lf 1062963868517138480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44533509398541) (lf 112163272884282) (lf 44533509398541) (lf 44533509398541)) (node (lf 135252682399910) (lf 918839888374759464) (lf 135252682399910) (lf 135252682399910)) (node (lf 1876163) (lf 107757710114876) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 1153052362329145452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 499733) (lf 94567664451600) (lf 499733) (lf 499733)) (node (lf 1892551) (lf 819754092120686644) (lf 1892551) (lf 1892551)) (node (lf 136905372803301) (lf 76969572433932) (lf 136905372803301) (lf 136905372803301)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9371702677753190219800) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 9372081013107238862932) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 801731996492890150) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7453250302387237781643) (lf 107212047859728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 7822338305145354944536) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564368537) (lf 116009617293350) (lf 14564368537) (lf 14564368537)) (node (lf 9298262528114529304756) (lf 1071954575231516722) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 113262784675918) (lf 3422740499) (lf 3422740499)) (node (lf 67624059232307) (lf 100067101638710) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 140751649931332) (lf 7852564517) (lf 7852564517)) (lf 1139548161054703836)) (node (node (lf 352291) (lf 6715425569931664982032) (lf 352291) (lf 352291)) (node (lf 15638143113) (lf 1116991671688233012) (lf 15638143113) (lf 15638143113)) (node (lf 7181262891) (lf 765690006005432334) (lf 7181262891) (lf 7181262891)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 83566776401944) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 116007603994632) (lf 696403) (lf 696403)) (node (lf 1153054011731837160) (lf 855775192826740774) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828891648401546) (lf 107212584730648) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 9371900836136794882072) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 1098994318964588586) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 1071971067906097208) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283283) (lf 1144052856904466556) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200686117047) (lf 98962489376814) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927719) (lf 666607515668217864) (lf 7449927719) (lf 7449927719)) (lf 1153061709118619886)) (node (node (lf 1026919682362613892) (lf 9297978747454954586128) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893197963) (lf 1144014369366736950) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 8560036929110215540756) (lf 68727060930637) (lf 68727060930637)) (lf 3211569))) (node (node (node (lf 9740061028098951421958) (lf 3178869) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 61026184060943) (lf 8855247886883911794712) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 1062965519932293132) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 1071950177185005610) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 927820697673220230) (lf 1080971124227833896) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134152566636692) (lf 1116987276863143976) (lf 134152566636692) (lf 134152566636692)) (node (lf 138553297895628) (lf 950367285460631602) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153058410315186392) (lf 1062977062656868412) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 31337759285257) (lf 774711504548462608) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412128261) (lf 136352327729198) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129454243881) (lf 74770817679368) (lf 62129454243881) (lf 62129454243881)) (lf 9482770506747171700928)) (node (node (lf 126456052375686) (lf 1135012668878323728) (lf 126456052375686) (lf 126456052375686)) (node (lf 130306155323533) (lf 927853686309896268) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9002866873271107174420) (lf 139104127393965) (lf 139104127393965)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 774711505085333528) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071971074416656582) (lf 954875277631717452) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1080995317913796814) (lf 1098968476816965668) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1116976278525132824) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 116008409333780) (lf 2023635) (lf 2023635)) (node (lf 139104933028021) (lf 1071984262045827120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 139651063988282) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 1116998271979421736) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 129749620514876) (lf 1990891) (lf 1990891)) (lf 14020088513050138345532)) (node (node (lf 12819062927) (lf 1144008873016803344) (lf 12819062927) (lf 12819062927)) (node (lf 14027382981) (lf 105565196337204) (lf 14027382981) (lf 14027382981)) (node (lf 136904835899561) (lf 1062926485121630220) (lf 136904835899561) (lf 136904835899561)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380318601250) (lf 94568201011224) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14027448525) (lf 1135043453861691488) (lf 14027448525) (lf 14027448525)) (node (lf 13577312605488510992432) (lf 1062940778772693030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5167489029) (lf 918841536031588368) (lf 5167489029) (lf 5167489029)) (node (lf 33538930286643) (lf 9298077831044803428376) (lf 33538930286643) (lf 33538930286643)) (node (lf 1007709) (lf 1062965521677123622) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 8781713126461723738162) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 139649520484410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241477) (lf 1062977069569114216) (lf 15638241477) (lf 15638241477)) (lf 14093884496544902398014)) (node (node (lf 10773348927599102173218) (lf 7822230214356251344912) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1044953874094915720) (lf 100062001053750) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726059) (lf 8781451897892126474254) (lf 15906726059) (lf 15906726059)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 129753983303820) (lf 83569326538776) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990867) (lf 1098994316682887176) (lf 1990867) (lf 1990867)) (node (lf 1153054011597586640) (lf 1071947978161750054) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 43433863553039) (lf 918841536568459288) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 1143997876692320280) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510321741) (lf 5570527280) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466033208) (lf 140753058463800) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 117110136283269) (lf 6641512492847125954576) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581246) (lf 105565330522158) (lf 1581246) (lf 1581246)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (lf 1148555360443678910)) (node (node (lf 30239321546759) (lf 954842291477364752) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928820162635) (lf 12885688378) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 801722101559345172) (lf 139104396091627) (lf 139104396091627)) (lf 3195187))) (node (node (node (lf 9731907719) (lf 3375481) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810447) (lf 819738698957897752) (lf 61026049810447) (lf 61026049810447)) (node (lf 9002984002601856041108) (lf 950352989393338382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 4026990640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 13087801390) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508531) (lf 1080956277062221864) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288977) (lf 1071972721737187378) (lf 6510288977) (lf 6510288977)) (node (lf 8389615675) (lf 1099008059235991612) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268868744) (lf 756683906128085008) (lf 10268868744) (lf 10268868744)) (node (lf 15369609413) (lf 1135020364117164078) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 1062924286098374664) (lf 66528037642281) (lf 66528037642281)) (lf 1157563659344281792)) (node (node (lf 22542605918217) (lf 7822347307946563190800) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 954876383585796174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 747687701855387684) (lf 1957999) (lf 1957999)) (lf 3506491)))) (node (node (node (node (lf 873778601320824964) (lf 3375445) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128104447402149) (lf 864783497632743448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071970524325265550) (lf 1080977167783559246) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 1098968476816998436) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 927847086555775000) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288981) (lf 1062965520469164052) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 1099009158747635760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724123619464) (lf 131954281152547) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638497305) (lf 954855486422417448) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315726437) (lf 17180549180) (lf 7315726437) (lf 7315726437)) (lf 139105067245805)) (node (node (lf 12751945870) (lf 105562780319760) (lf 12751945870) (lf 12751945870)) (node (lf 15637995657) (lf 105565196648500) (lf 15637995657) (lf 15637995657)) (node (lf 16175145129) (lf 8781505939988143390732) (lf 16175145129) (lf 16175145129)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 11544125578) (lf 954857689203769368) (lf 11544125578) (lf 11544125578)) (node (lf 14027448465) (lf 14160748592) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 801731997163995174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835723) (lf 1080971122617221136) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538661834789) (lf 8855364980474223640600) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810643) (lf 116009885696042) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 129749620326456) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704425491) (lf 136352529055840) (lf 5704425491) (lf 5704425491)) (node (lf 8389107765) (lf 131952938975328) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 1071986461069115487) (lf 15906676901) (lf 15906676901)) (lf 141304358985967)) (node (node (lf 95119098552453) (lf 9297969740255699828752) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 1116998272918945846) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 1071934784022216718) (lf 16846250155) (lf 16846250155)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994347) (lf 1143997876691910680) (lf 34637904994347) (lf 34637904994347)) (node (lf 48933972254741) (lf 950352989259120652) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 1153035864956862502) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723237347941498886) (lf 1080971123154092056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 9298275989428408090648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 127557509644336) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1062953972912341052) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7822230218758660702340) (lf 7526956208386795044880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2097345) (lf 12885377070) (lf 2097345) (lf 2097345)) (node (lf 16577847527) (lf 747672308961034248) (lf 16577847527) (lf 16577847527)) (lf 141304358969585)) (node (node (lf 88859811084653856798556166) (lf 1134986279256539152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 112156629106746) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 1071938082557067284) (lf 139104396091621) (lf 139104396091621)) (lf 3506485))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 7822239225953552613400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 729111) (lf 116008006680590) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 130849266139184) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3288473615) (lf 131954482479150) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 864791195287994408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 116012436029496) (lf 942181) (lf 942181)) (node (lf 17114833147) (lf 1153052359242137662) (lf 17114833147) (lf 17114833147))) (node (node (lf 14496768136) (lf 9150341744470226436112) (lf 14496768136) (lf 14496768136)) (node (lf 125908377247941) (lf 131948912312366) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044840) (lf 639588116658765836) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3293443)) (node (node (lf 57727649128487) (lf 9150539902853831098384) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 116561118232660) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 1153012775078117412) (lf 62129856700463) (lf 62129856700463)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p29357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38d410c8f2c8f9720043e5507b83aa0c0a83cc43d1e6141de13f9075913a1f2643687c89473068c51c50738dae41a68348888a0e32b9436b506f82ae053c00f506d89d61cba835c3c709a52bae26f8aeaa0d3222c43c50678f42210c4484aeb8dea1ad422784a10cee2baa832c6f70cf2418e19d87149e471b247915061895e05ea791c75d1e45417e227867708d54106262819a95db02347a04aeb88d62084413888b108621e444c88910da61cd4310871095cb160443c4a1780fe01cc00f496f8ed20d7a475caeb15da2b948098187069a067447581a3034a285c4b780e5208201fc0bb817f02a2124c185830f0562144c0f5505d82fe05ec01a90429fef1ad47fb505b896605ea82cc30120af0ccc82ac7e320a7222c3f947e1912e1f82828d00510ed20a644b88290919413e36186c70a3911d62578474a09b227440dc86d10353fbe2f1844707f13c8e37f875095e31a8c275872a95df1adc18b8f2295d31284573c4e7089e19dc38a818f08d52b965728aed034612cc50b4ae595d62bb45738ae515e20d4447581a3034a285c4b7819b033a3f5c0c380e5003e01fc0bf4ae595da13d47f78aef0d6e23ac0d181a5142e25bc57486f9068e1cdc44c888b0fe6412c572901182f605fc01a814b2021412e14c8f28a093055423a504781d23cca20ec4410839411636086eaa07f175c38187269fdf40fc7f75043869a410402b819ca0830d348098fd7030e007a1fbc44f093e13e4234842106d60fda81fc4b502fe2bb40d2808d12dd40f62758474a077134439547e590fa1f923cbc87d0f2d40e635f86bb0a3921c643a8870a06f183420b503586a21d44819c4d1033540c638387050a3940be22b87050cd140b613b8e86a05703a420c502988a613a423a502788a611d2812c37508e1408e22984709083210c4205021826e0aaa80fc39109353fa62c78fe8a0331a2c34d851c8d0f1d7c35e86870d261bfc80c501d8ec2406e1a8835aa0331d3c80bc6050c12147280ac3150601404e1a6819aa02301cc807c01f201b062407081988fd320043f4500b8962166c37750099fe62082803c839200b225c44a50038b36195a800c4ed0bc61cb27ffc38d07713ff644588889ff722347fc846a9047208c38a887d11193fe643e88229fef13d437a8fdf0e6e3fd64448ff3911622623cac82111161e527f8c3510ea13fbe50b81a315d93fb625a817a9fd7155c3a74f3d9e7a22227f4c6bd0b06147438386050e9d3f9e22986990b7214727f2c6870d2614723cec88b0f393f8e420884311013f86364830a9fbf1bd438a4fdd8d7a3f6e34e8fd9895a1baa7ebc189033506e601881b89fab13a41ba84728f6701ac3c1c7b311061e0a2b3c5670aca126a7e9c5bd0c293f4636487509f3f159c7cf4fcf8a2e04e41584fcd80b207aa3ccc8430f313f2e29985a29f9314d42d14f799ef21ea27cbc55d1f2d034e05584d2819f033c00680d29f8f12c424d4fc5896a05f27b3c5630b7a3d9c0f74fc38a821aa27e0c5ab04ee026411c4fbf834a289a7dec1a312f53eee2ab86149f7304dc1728f5e9f6f026413982389f6b1b047d9c4b10b421bb2405c83710153ec67ba87a69f5f0e3c1dc4fad8b5217527d5c391003d3ea61b0846506e53e9e288851703de00541594fa5802600640f7851305653e8e255849a9f43010c23781609f3f01840f64f4580863d127cec66305593e6e15582ad002a144c0f746f18e8e1dc2374c6e909261bc2429c87510a53e662b18f9780ba07ba7cac5170c293e4e2de82409f231d9c1ac4f8f81ee0a2a7c6c7b311063e2e3e6828a9f1314fc2f94f878b7e134a7c2cf6d05250e0e1b283f107051f5625584748e63220c3ea47298e52130c3984f8386ca0e0a7c0c06109353dfe3a386149efb155c2d1487390ca21ca7bdc05d03d51e363c68f79910a1f3a7bbc0a70c3521860f381e90026144412347818f0221827bac8830f653dce0228545039d1ede2ab86e30b451dee3bd87b69097141c3c0884a8f4b21943d24f718082150c0e845b58b5208da2d9c5b30b6a134a7b7c28d1edb1ecc44187cc9ed71ed43dfc8850f7d1f6e096829e8efb1df43ed4f698e8e1dd2122c5b704891ef644187bc8faf22143eb4f678026090a1fec3fd09820fda7b2c4b30771201e43a88069ec701142a281cc9ec300f406447ab90ea1eaa7afc6630561211e3bd88470a0d3d760d7805104e6077a7adc66305c61ab27acc31b064a29e27abcf0d0da23b6a7aac04d0a9a077a7a9c0a71ea316dc12343a5874a0e6424d4f4f8b7a185a7a6c2b30a2e091a7a5cf4b0c6618c47694f4b9cf618b473e4f498bd2067c7a3c189003d0eee1c7839103dd0ed61dd849107693d161b2846f0a820e0a2ddc7450ee916e62dd85b909a53d0e259817c9e8312cc0bf4f3f9076160644588208aff160427d857e9e7b222c41d4f3b877e0f9279cc3cf083d3cde24d874909a53cd60aa817c9e670e341e3843708313cc61c6841c9e5f0f1c1f94f2d9ab6359c1018d6a8c3716f412346198c36144430c4f2b896a05fa794c18306720cca793c5a90ba117a60c3819e8bb317642f4851c9e4b176c2f5851c9e470a641804f218932124c78fc091076d3c76254831d0dad3c6e31386231ddd3c660cd8f17830e056278acaa7177e0c545d140a3813e028c2694f13835606e2788c03b0195) (ReplayFast.packedGroup 6 0x119c8a9cae50da51e4e3c988808ff30ccc3fc8892a2a30f2c1fd514f8cc21aa28a6c09d0191452e18b86d6a29312641dc5147871a105a1f3c4bb07cd175e2ef85d6a28b0efc4085143899e0fe28a0c4b50b3a1bba89fc59d0dd144f60748126a22b44543974f2f88723cba89dc75f22731af43775137811605da89ac7590dfe44ce35e874ea263022c0bf512f8d72433a2cbc5970a3944b62a28f82a257206c41f512988463cd2893c09102fd44961c6844aa2470d4c0cd51218bc6110c1f984cd0e5d447e40d889d0e7541c6838846aa23b13d40b286b90f26227c39a511b880a413439a5119887a43ca88bc6c906a60c2a88ac4cd07f5444e36483530ead443635a910ca22300540ac50918cd64242887c5fd0e7144362fd8734a21700e401983fca2130f2428e51078bb20f241f942a98d8a0aa4334510589761cd2881c51d079a181c20b510191323ff481b50ff89520c8c57348518b4e147c2bd85d31066214287ec6f521f71ad439a50f98032056287bc6f921eb1ad439b44158b7210541e850a5863a4292879c38d0831421684290b70e5543c61e583f4a1df023c25885a121c143b6205904d0e71434e35a90cf8dea1cda866c3550339225e2e786388d6312c42d08897076d048606a81208d571ac428686aa9ef33c4c7bc8294a1830efc203507b9052207a416c56303dd1dfe3bf882ca06f139c37b833d0e293f9e0f1830e9f6f1bfc3a74f55a1a61d3a79ac3bf0809225e24c86ec91170f1c20c48898bfa0d2c39d48858b420ed20e2c1c503863e0a441c6c10dd921f61c683b090f700d401c847280b7016c24d487586fe408a436c38f0a39219629d853d0dce12641d848638e16433a1fbc4f107ed216e3448fe690af12bc866484d896a4302424c4d91111211635c907a85b70b6416d4843887a40da0dcc531037120de0d68fb68fb706c43ed4835840a3d522dac1af0b6920062578f3483b706b40ed42a383620a8a150c1b105410a960d882a4853f06c414f41df835a077a0eec1ad03b908e60d78238846b06bc11a423b835e08ea11bc1af046d08f60d7823c86e30d841b8437386c20dca0dbc1ab036d101e279840688d7113c2354467889e119a27cc4f109f11cde27a87368e7313d439c473589ea1cd239ec4f50e791036279840c881713cc205440589e61012204c4f3081106ee0d581ba836b06ac0da47f990021fe2415c84310551e4e42187928f43210c3d0400990ea00223c3c8750f0d201644288048f5322143d44833910a216a2aac86d0aa9205643688148f7721b43dd448d90fa1232099c87d026520c643e887a901f222c40748139116204a3eec88b0fb9204644b88108fe3225c3f847ff8ffe215a406c7ff10191e4641b87908f1320dc3c447ef90ca1fba283c8830a0d0f1644183c4905f220c431478f91061e3a2aac84d0aa9141e4228506905b212428344bd906612f2415c8350979204641784bc901f20c425e448d905612323c9c82d09190f1640783c48ef320441e241338f2604ca004c779001143ae2a681e1835a0782812c4ab09d2409239dc4f50e753c7635b8f1c88e313ac23850a9896a42a2858c4b321613f060d78fc09eb7150c7ad50e98ac63d3a334c4570cd104ee22c813a88e7114c239447788a611da1e8c36907a141fe37f907e9e470d3c791502f8d8640ba873c56b0dd14396258859b0dd93fa638387050c123fa480c86e8a1c70e3c24d50e1871a10fc1dc50df878e0fe286ed0510dad436e1a99040a1b301940b950d78a26168a86ac165060511c6229869f08e13fae3638feaa1a71a7c34690168baf175c82750d1871a126a867c7330dea1dcc38a859b0cd61bb216dc2d305b6384a866c17b02fe053450b50cb873e126a864c46519c93fee3408ffaa18f0a2431d4ffb889e139c19f8ffaa18b209c4484ffb8e2a05247fd50c383aa3962860c6bd0dd61bbc3458fe8a17f0384072801ea17b0ed41d985350ab6168a444c4a5111142ee18d86b70dad2b9e35a86f509ce0cfc33c8889a0e61c52410c6b50dea128433b86d710f2222c410888915cd41860aa9060a17304f40bd50b78e061c0428e50b5898a134439750b38bbe42ca3d1c8010f4542ce2eb851ca16302340bc50af8eb61bfc80050ad8db221dc44ac89709ea225439b47d990ea1f62855cfb90dd93fce37c84f5068e1ae439b47f39fe61fca854c6c10ddd3d1e37c834720952ce622c849a80e7049c0cc807300fe28e60c38f469313262451c8b38a0570e3421f902aa14f0c6c852c6b70db141262579048a1470d4c7e850a181620f9a84fc60d01d21d3c24c841ca13b030c00f4469889e11a24c4cb3915da262281ec4ad2079426e377855b093542663ac90978d7a1baa847c2eb211e0bb284ac7e506051dfe00488370efd4126351904888eb114c2758474a12702342248126a123113c09e846aa11f01040e65037871a40da413c843104d205e44b8816a11b1a5c395508b89ea1ad4845507b869641ea845c5fd0c761cec8028866a07b114c81e508988fe11f41815087889e12840a4867d09c211aa812c45320493f562298fd490d721b4435503f89a61c9c81f85e307a1421635f85830dcd420e2768726931306944c450818aee1b62238c37b08e141fe3ac86bd0ea11f5622984eb0d461f5281ec695207941f63b28652a093114c27590489e5b)) (q (ReplayFast.packedGroup 6 0x4bc629c8223006e0732974c22125d14bbe03587890f5d3f2e2ae8fcaa5db158c0f64fcb8c923f2a975c55d03d913fe27f82a2a5d31574973c05903d94b9604b92e38b5208e25bbc5fb16ed4b862b181e8a5bf01740f345d38b4e174a96ec05903cd4b6e02c92d98aba07aa96bc34306ad4b56314828ca5a7013495d52d1816208bc12a52cf8ac607aa966c7a90f9e0a3a965c04d03c14b262d58238a58f14943148549240e06da962c6290a9215ea961c05104f64aea960c059003d4afe078828aa57b05c403352bb8a9e077a95cc09925454a862d592a0a56f177428e52878d3a4a1a95acb19067a2c12581c2f516054ace3ff87b8a563026413092a1a5420a2a957c5631ef54ab608592a8891700a40da42ff85960b3c70f42fd85fe122c17e52ab804a3c4a954c097254519062d885630c824a9e2088616a54b00a478952a38b56098c14792a1a33208e23c6c051254102e6147878d01714a862a6929f84ce0a3c7b681dea53b20343c5529b812e097411c4dd5a536375416a8e0aa5370b0415f8dc4a5330c5482a52978c021ce294ac033022e4912523c1a3148d4a4e2d885f0a52312b427586952045105e3058393082d4a1e25a8155250e11da052c135014a007a947c4410ca14a368128a9ca2db1be48b6523980ba48e2945c34d0339101644e889f10362104202847b09f101fe257807f02a605e2944c241048e028412d52878d821bb41d4817c9d9b3b3473c862f1d954a162db853f049617d2068c249007a0342941c315179549ae0d1893e9aaf49ac70a8dfb0402355a935d26b03ea08346b0526b9ae207dc7244d5b89d613b47c14d538a7a15043944d519aa6082c0ff82171aa1354e6a9821103f2356a6a9d26b1aa54a0600780ca848716f4121527f934e06945bf527d965e068c51a527b85de04dc1595279801a00640ad5277801600540ad5275894a10bc8d549bb937606945d6527392e6069457d5181a302168a938c1a5133546a68d491dda3ba2a028d4c1a5034625624e5c1a513951b668d486d8a4df485c094526d810a01e400f526b840a37d2934c01902c1499e0d18a4ca4c7498c59452658146485c0645263834628c2930c9a50342295a92fc1a5134d49763ae835ca4b7408c0b052598076058292bc5590d9946fe39991a7237d495654b86791531494e9298431086a2aca929c967085e257a928c59f2329493e26b84f8a49b0d4490a524b89ae10bc27c524981da03ac00f5247807e491604e80caa48719ac81252418142032a91fc345067a3b8291ec041008a11ca91dc50b0c2d48e60f786c70ac61d5a91bc37523853d563968f550e5548d622185e30cad48ce25d8404a45b408c9169026a4633c94396522fa04e408c09b922d80860562915c0c504ad48a6224859f07711b5e37a86d720a21cd2913d0b7229d48961c684110771488e00580caa443159c0f7521f833e3d24267921d872a106290dc4cf033d3f562558fd4a43312ac1dc501b8ec6406a90bc03b007e11ca90ad1fb24293d5637f85d71ea9485685f819ca427413c3aa5211810201d400f41d1807a0742907c6f70e29483604e80eea4170fc40945209811e049a903c57b0ffe1ec2902c6f91129480e26683f2a4030e540738418a3ff03540ce51c3811e470a8fec769200147ee0c3819aa3f30b0c180515fa2be0dc28fbc449025147d60c3813aa3e71b5c8348718a3e313b42f7872ca3df06944b442dfa10e052419c829905bd47b65438299153147ae2bd806b10ab1e2442a51e99e8e1fcc7f951e7830e134a8f2c4110895478e01980caa3c3108c8efc3bf081147760d081a31391476e0d18a7ea3b306840d189faa3af179439651978d6e465a8eac49320691e4e3c986d8a3a7096c7a98250a3a313148e7c3510335473637b85cf0e2d472e2a5877ea3930f4426951c789b2466a8e2c82b11211f7e383875685bf1f7c16f51c38b3e11241da4bd18d6e1ad45e8519b8cf2466a8e0c6790cee2eaa8dcc4a5237146fe35c8a84a37b414436c51bb8fca226c7f950078e76401c27c51b9894212a456343ab89ba11aa1cec3ab073a126a2adc55b0ab2126a8dbc4d508d5129e56584a718512b96572846aa30314d48c05177a2ee05ca8dac4d5086a225644a84f883a314fc12781d0a3671ad435b89d0a36343147ef51af8cf2437637a90dd0e6d46b642084f8a3571b5c8d4cfe309f1469e35a86b71511469635a86b7179d468e04c82610469228612682448fd31fa445047df904e1f7a8d0c84b0f61467e33e8679159946768288ff2a33741cc832505582ca0a641a386b91e8e415418051998f7e1f3a8cbd0dd1fe546561c6843d0771464e0488f40a3231a84394518f8f02174a797c5e31e5d46363609174912b225441c416389da178c1f9415d82c6003c0ae518b8cee1b5a7f4c6bd0ea23fa43aa51898aba07ba8c3c5fd0e75461614385fd0c75460e053801ea30314cc394517f8dea3fea7c4c5b71f1145f637c83490e6d45ee4188f1c84870284121517986d2134a8bbc065076945d63b5900aa2e71a0483151718ad618ea8b7c6ef0e0e1c142ab85350a3945b61a4910e8b3316342cc851ca2d714ec8b4c5b10a39459e3b09096a0c71bdc83151658b421bba8b1c80706e145861048e80a2bf20343d8515d8c22183c28e515b803e45660c480eb0331455e0a48deaa2ab) (ReplayFast.packedGroup 6 0x5036191832515f1502e012852b0375502629581b6a80f0a3c7b681daa80b031409250ad8d6a42b2449c4ed018a17bc44945d98552176439754038966054c0235401828e1dfa9ffc1c704a14ff60fe92d2a58f078c96353fb9aa63e0a8a7c445229d41b6351906ca7f31fac19353f78bce096a9fac32115cd4fce058819483db01740f65347a68e007a9f8c67922954fbe01d815a911710ec44553eda69209429f5c1a315154026869900920bd051626f8144a7d311141ba83f4838b023c2cf81c523854f9e02b801ea7cb12cc22283b8a31712848c5509381aa424a13bc447025108f613b823ca7c700940dd53e1810a05440bb53df8cd615ac36a53dd888e049290bc82b0fed224e1e3843b07f121ee2e78a8c8f47023c094479fa42e032a023c37d10f6485c91e8046896f1e7c3d18815112612da82fc4df20bd4f6e1ba84ab1f5601dc1d9514f818a04a21bfc6ab099a130c8a7837f0a760fca8d5c4a523553f0e2398fc3204d4f6609e905aa183108c86053c786424f1a9ebc9b3062e2712928c09124a14f2e9e591c117614f5636590e2a7a730b48248bb2a6ef09249bb53d186d615ac89253cf8eee351284fc75b213d4f360488f42a7970ad48e0867d18554f26350868f0a3945562509154a143094c12885c521414f1e2bb86d487a317041e84fab86ce3eaa9e2c323063a2e429dfd0b7277d208e240880e828b051441153c3877e01c29e0c6770e2901d603a801e81cf10fc798407583c601d4073839500c54efe396872b0d1a3c929dec81b10494eee1df881710224ee62408f34a76f00f49b74dd59d860b5470b42c59baa384c75182c51bb94ed63fc9062a76707bc1c98563083d4ec62b1822aa75f159c0f653ad8a1e14542d1538d8a124e329d5c5150a361b349a5532f8a3614641b4932ea75308947cb822ca65b14541b3851906d24cb29d3c31b172541c62509070a74b0c3c18486c5056144b6022912ca303123425e4feb9fd646029d1c041039d0cde047822a836306bc0d88336a74306f4177527ba4f60baa9cfc2851c614e7609b82b0a7371b2c3628f24a37b1ad487a857723794e6632f86a90a121b329cbc56703d14e56056824687230e447d142c185823aa29c9c2890aee18f29c8c1bd04b5417e250905e972b4e4453a831d17294e46191831715114e3e29f81cea71b14442f8538b89260c2a9b1c49326c60c32330c6610e114e261c8807d076d4e1e28585170d514e0e02b80929fa31bd49c14ed9869e3f42769c16d1bcd39f673e8ed30c523b622a0c541007e3e0a9c2c6c90ea93b6e7408edb0c523b5a9c1c71121a54e0628685170be14dfe1df84230c02101439d537d87220ee29bdc423249d4de60738126a6ef0284066537580ee049a9b9c76306b94dc62e28256a6df150c0e751af8d6a46ba8bdd17b11194db618e86b710621f9478e830126d719ac14b82eca6d30e5420f53678dfe1cb29b2c38d1f454d8e0f1801ea2ef0dac2329176a6c305b499a535f871e15a29aec34911294d6e0de82268baf183437f874f0bae1cb29acc42317f544961db91250769038e1c680e2a2971adc8a55357895643429aad00522f94d4e83486d4a6a317fc8ef44b78e2e0f9e25b83e6a69f4d3c33c867717394d3e5d2867d18094d360de8224a6970d9c22a849aa69302ec060801ea68f12bc0a68178838b07141165345891e05e29a1c48f02f54cde249817aa64b125c22b82b106194b1e1c8806298fb023499b93248db731f424d44dd9132414c1994071889e1374407406f80de000403846d58daa11f436d504d8e7641348ef466385de0ba433182b2a1e710fc879511b8d6a1be42fd911aa39b133c0cc516f84164b1a7a5c1ff0f193b367a58ecc8daf1ad436b512189c64732852c4ed224121962998864909b1d7c42647b78a6a1eda444c6b91111129e10492aa85ff0b4c17f4451a372129a1e2c4a9214904ce228813286c70d8c1e2477986c61de20dcc4d522dd034605080d0835706ac0dc52338cca145c28986170cce1d5a575c4f515d53dc61738f7088e312ac23847538bf648cc39c46c38d8e1b0c81890170ea53e8e2298fa2882b134c0548414a0e71ad48398fdea68305fc8068a16a67f11541b384b50d7a126a99ec76726771a5c39453398ed60d7a99bc5150a1e4c9c2d148238d02208a8d6d1ad11214cd624f84df0cee208e411846a8e2322647fe8710a667111498c533186ca146c28784af08e6408c0aa86a8a65f1c2426949158df21bd448a4f03848e0942780cf011d1a1894781532d8c2a107a995c4d10e594ca635b831724eb135c93a532788924c62992c36506ce12cc1db5323818a4c860d088bc82c7111c0b1531fa512094a98ec6c909354c6e21c816386ca0da40b1531986ca0d9c04684b307654c5e2f28728a62b12b42395313896a4c4622a83670d82126a987c1a311a94c360de822ca6171a5c25a9098a6133b0417a8e56a60f06f417540e381c60f3c20c53058ebe44ca8b7c49f09f1225e21988969aaf10f443e4d519aa2355a2cbc58b0b2d1c663aa916f0ea11c4e38984b70e314c0e053823ea60312a48ce90a4870700fc29e8382a5ff2c5c5888677163126564ca81a51685228605088a0a5fb170c28e529f80a24a7a41ac1ad10694bee02c8092a5f3028411f52f78a7200f40e652f58aba07a2979c7870f81))) (q (q (ReplayFast.packedGroup 6 0x35361968cf696df27b4608828716dd35264f1828917e503ee07d80f51a912d569a78c1518061a045d143318a5e4f8a17ccd4d020a35f2138c33104e20be45aa45bf8b7e3e4c3a74eeb8b461b047e34ee79dd63c6c77386211dd13bae7758ef10c5a3bd282fc4ad09d6156281ac0e925153fae33b9037218a417a709cec51c4207d472c4e0b831206626eac34d0565371637f8fea85b7371416d8dd485af0b5c7054a0385860afa500ca01057a0b447064a019c260b1c75145df8bbe46424ffc607228d27ee25a916493cf205c8028f35090e1cd24ebc6c10615271e35786ec93473fd4890498d845e095a2c8c9fb13ce0d5c2c88a0306a2279a4b1c351033640d40ce45919346275c4ff89c7068e068c4b18591131927fea3489e693fb3cf492749f5a8e606724dbc6f9068e137614c84dd1fe516464f389b713fe407450189d703061644500833d09ce1bdc4fa876b13fa443c44c879d20a63ff419a87171fda08bc2e291fc93eb0d7c4f349b793ae060c2c88a01067a139c37b89f51406434c44c879d20a63ff4a5f833520ca40dc38b8297045e26dc33585c5243b0bb48fec13d032a27de058825693eb279c45dc35106ad16464eb94c313fe26344f3925d14061be44fd84a50d6a136c44a94c513ea13b42c8921d13ed16464f388bb085227f43b491fd0b2248d290ec9e724ba280c37c89fb094a1ad426d8895298a27d42f7842111760f1c1fc80c7017e531c19c89b720b6052c00f80ed2439531e05889e724ba280c37c90f511321e744fd84db03064f640ca54c593ce27ec217896f13f9530e4f394c18ece0d7a692cd25272e3972a5fc6f7067a060c199510f8dea443aa5ec601077e101494b54bb8bca1d9499d54b9a1461344891440d901e206c240840c8b2f06f42cb8226a8eb51d40ce54b780c207aa86cc13d21b1471e35b91c68ff31bdc3fc8714a76b1bdc14c833b2769102620488388ab31cac37486eb0ab242daa5ac07b1e8152ce29986e8a96302fc063801e8817108c927945d10710c4620586c9255e0c42a57c6bd0ea952b63a38618a95715747bd52fd88aa115c26384c925f952a62d4823a8193179c1fe409f8192027c0cc54a78026003404954a58c4a174aa51c6230ba5528629281ba85470bd4151549f8f721f1ca4ec1df000a08e2a4dd247252a0ecaa4cc4d1033d525e2598fab003e01ec1d9497f964625fc0d18a2a92ff2bb44bf525d86a24972039c0e9088201caa4ac839200a45b2a49c057241925fe4bf81a5164552460728198a1e3023425984e906ea3f542229403076605347d580bd21e1523e55181a512b952364d981a5173d522e0fb82091c791aa629a86df0d5152264cf828916d9521e00a801901dd3c3e314862f1e1d52060069480a23f109488f5485a04205e2a41c5fb08115206053944aa8ff13942738c188db3129436c5379887e4de2a3ecf73039e51ee29c83b6a8f308b4113805903dd0a8e7ba87312596140c1515477a71e095c0e55475a8e2066a81ad035092651c2a39c4b528e305fc0bd8057006a0292a37c03728db14e40e7546b88b2114c0b05469869a0d5a99bc51b00220ac40b0933706154e8e37f875b214548e617393a29d63012c01080f300d53a9e2a6862d0af52016291883506e220143da4e1fa3a601049c781cf04ae142c70bc0a7048d383e91c819e808f12ac02342bf857e383c75882c91d4d0afe15f8e1f05723b0a15fc2b7057e385aa33cebf05ea3ab2204c817200a10221adc34d06b551960ea827ea87b1afc35d851d1fca50f2a31c60d0dfe4c12a30c4b50dd53856028826703bd38067008e1503fe37daa2fc6b9060516fe2df824090fb10dc43e545d89e6135c8a2510588a6115c357440b8d921d5a204c40b0812121c88253958696075472d5351860e3e626e2cddd1bc20b5c6e251418d7a1d7c8a051c7894a471a8dbcf41010e410a2cac5950b1240c2805c765201521d634c84ad10e945e6212935090cb12c4432503f893e46da3dbc6430f6d3e9e0c381988b8317049ca4fa5860e3e947d3824689ab45e481f43f789aa0fda932c45324c93fa63af8fe8a8b7162437354598792170aa2bc6952049515625687670d2a4112a29c5e708860fe2a28c589289f0e3c1d8544d862a2f02a25c257271e0942a24c36906ca0feaa23c6f50e2d511622c8457055d1d4e39d84870ea5510e3af9096a8830c64422543f8b2e08b2431d00b0962218a814c4ad205150f62c786e8a78b4f14532831714f1157e2af86cc81c710fc07145918b22161485b54398b2250e2a1dc4d920c950e62c2851ca86f179c1fc83c9272a095a8bcc45522f14a963d592a4a86b13647ef54338bc6110c1f9543193de41244f3542f8876106e1e3841aa85b17bc397542b9e3a452c5324f1f89663c7aa14c4430ca10e061c08472a84f0f1c21b9146a84b0f1c4214393872610727f7c4ed1fdd454e8a9846aa84719f4250914b10f216048435421850a422aa0fc3930935447e2fd911f1e6950762ad85a2a837010c1d9537f89ae4dfa572c4a509aa19f457293c6a83310bc9ac50a78aee429a93ac66b24e9505e0a1846aa82b17bc0629390a13f1bfc84f502fa45e40baa09c08f229d441e2768445011e40941ba868d076a16348838598a82312ac81346c38d861d42a07d053066914f629e8f82a81b503450f832114c9) (ReplayFast.packedGroup 6 0x2d649158b792092498ea818b4ea45744044b78b82a203434c33b9100a43719b41a6835124560d7c1a187691096418437c921b21ea22642c08ffd034a26ac5748590a4570d0c41a521b834a26a241ac84b24e2069441a51bd8cda23ee47d9260a35f19b41a683510686266c4d6899d0346540c4aa899902aa3fb2842d08506ca4a4250cc1a5133923ee0d188f9834a2552425c1a5135920d6a8189988ceb060c2738195027a06847f68a568cdb2864915866d26722e02336c35114322e145b086f9237a0d345ac816511f223ec90d834309520c7487a90ad235e226444d8b4f20a63ff441887970fca3c74a2f86750cda1534273833d03061c5c19a85a910961ee441a8173027a4db2915ca1916fe28645b0834d16b20d445c2921b1fe622647fe905306861be4273833d0306448438b833516522dd42e2822f2455486e50c8351170a28645b08a19243653045c1521b8df246f450c834d06862d645c08b8302ca3fcc18e84a9113642b43f2856b28be074c1af876916fe15dc19b8af4a37b28645768a569433286490d8aed06a20d0c0d18a4f14be540c5255085895a421250cca1915da46f490d8aed06a20d0c26c81a3149e297c37b912f11321e748298ffd03060cf4a5f9037066a1c5c14b866b045e1714176813d032a02c412b8a30a37b068c52e4a19a9822bb44b78a1924c62bb41a891bd24362bb41a184a50d6e136c0d18a4f14b21be444a84210852023c89e8a52943325bca608a18a37b068c52f4a19a4362bb41a8834324c646f450c52638346296a50cc1a3143146f6252831b0346293c52f8a590df246f290dcaed069a499a6a7c4db112906b60d6854f10952cde123825682d705ac6ee81711a9d05ae0b6816b1add2cd659a8aed24c52cd657688eb05e2075459a8f192436391459b834503462cca59bc8eb15da2cd41788f1903aa2cdc4758aed166a0bc478c921b03aa505c1a58a490ec64e7c5215417966a2bb447582f11e32486c9cac1d51c89486e0ea83190636291459b876b0ec2290c52485fd272a186472ec0e9243640aa59bce5d068a28da59ac8eb15da0d0c1a88b35282e0c6418d8a45166e0d7c1a88a491fe6226482983430ece52fc4ca4b3791d62bb41a18351166a505c18c8a491fe622743e4831b148a0754178829706be1dac52182850bfa09f4117832d1c4e4b847434b35946e2cdc0b294410fca226c444912f2a022cd2a0bc35115da505ca738a48a82f0d0c47581d515da0bc435c8ff311361f9417e830302ca403411f9417148a542c96f8199099612c49cb550b83aa38a41968e42a82f23ac0ea86b906863fcc44d87e506062bb40b2908910620bc48538a4314825404a0b8a3f08a612ac9cb833d1c8554261038e3caa0f414ca5f5189844a4624116550592de2652a80d5011329540e0c186f906721372a80c96f1311102621485fb081153fe2ce8656948f1ae45238ff2a6ff0d2c9bf54fd8332133c81554fb87720ed41bc8faa9e3705042708f1aa02b07d473d42a98d1e0aa277fc3491dfd103e20786189687133c1f94a478fd240524cacb43132a291a80ac16505324052a7cd3e30dd92656576899488ef055423b54f7893253323a9d005102e17ec2168752a9eb024479550fb8bf6208c87d51c5a38a448288dc8872241208e88d882311314e1635c873a95d7050c57552b386a64e128f3c1a50b213d1e22c91e68fe71ae437c8f470fe61cf28eac30d03a609fa797c4ed1e5d45ae1af89888b071afc2c186ee9e433c840488f451e85195632b916b0ca940f60b294409fb313ac22992910d2a40f43748fd906ca14dc02186bf0d763c5c28e90b72565425e28986cb05620c2a788c09d1e210b7e33e831705bd1c661a891d50e32425aa79cea3204237729a7c027269d165635e84b10b2a1bbaa78ce49041638c2a77c44507f153b67198db304e63982a75d2e1272e13248994e279c4e38be719832d1c5d4216948869509d6354c8425057a0ae0bf2a74c1e925c21b1c7db4f19a5be06721bec4ab2046409c1be8f18a9cf068c5a254e58342263a3cac79502e5538e3d581aaa9c3068c5224f5589d61bfc7aa54df8d12405a959c5b30e4d3d762a6857b25663d72a6ec82f0c053ea60178fa8854704b415141e1809a153410281e0a9b7022c79554d98cd648ba8adc14b22b5535e7b18476a2731d6489c51d78ed2475aa6ac1a114d9534e89184d1222543b630090eca9a31be439c4409881206e2a67c7e52111505e25290dd8cee1ad486e4ca999aa334c17a8ca8979333643878ce485531c041544a83828611a24e5c9cb1506068c5e4415789c2505a023c157008d40a634e9028a99b1684a4e54cba0de409aa64c4eb09a5404625a90109397272c5e45067a0ce0652042c08502f9531e25a934093972bb44e554bd896243429edc4d7084652f209ad4c5099e13142228fd527d243c409a8f17017a4f6c83754c5899e1314222837901860fd2a61c3490c021be439e511589da17bc88a549d89620ee2923c3eb248d51ce2088618a83b14e4a0e52398a8648e29f1c49b073e05fa9a7c52306e1493e08292bca46b153c2d58275293920de7ba87bd1eba140441b51918a6617c28b2c4e906ea0fca887cefb1ce209d472c50c78cfa41c2333c66709a5431614194649f8f052c7f64f9384a2262278dc67d064641c26bec577218d)) (q (ReplayFast.packedGroup 6 0x43b20c0c36516e5058e1a1816326e6250a0b1c34911f9056600b827311720564203816309b6068c46b925d084623a435a81811191101e0c184a50346238c37b833d08e6235c1df842326f6102c41c8481102e401420380d52516233468f8ff30ec623a2239c3650192231a0acc017034a068c4514011895613ac1b28011003a11cc0ac902289bb1ad40c04017a64e005a0c0c4a50df24d7200bc2730a3600740c088bd002e250c41582b3121613745a8482ba8d209ca0c0c1a5030209cc0b6836506d222dc00b88c51056230e276943290572d74461859125ae440200bc01b002e2d320c0c4b304e605b445c8181117a060c63e84a517a2230c26286f72662102c2278590830312cc45c83bf04e605b42798c7d17a213140c09331034a250449a84e50dee19dc227882b112240da5e8d1cf17a12d361a88b4c98fb09cc0b6925d27560d345a84bfda66212bc26291d117a3404c9d5493b927619dc4a74b8b926e19dc4a34b89885610a445f4b87896644c463e4b7d89664c720acc6a302b12dee37b84f3077e47125b9c8f10193111c06280c896bb13a49984b5b88aa0d9c257931c96a7110c2f3916484e709cc5ad4af5863626ae33b918b20d240da139c91d02da09cc4d54a198a32145430b94d2935731f4987427396a622d413988d501163d024d4c1431fd51e6e1a9949921451d4e2f7933c89bb03c445c85190036145400b83f701ae180430e80ef03de1e6a0b6c4dd02da1d4c47481a312851d4e80e84dd0ea505b626e816d0ea74c3c48e4273834624720b6cb650e66137445c85190a2a180430e816d04e603543a984b126211d4e30083490a36007428a8017056623340f786b9298622743e48753135239041968e569353097473a82f51cfd1d4e28c801b048e0a043a98e6484e7146400d82470a36007428a801725160acc46681ef0f3609cc7328e2d0ea70bd4735427384e6098471c416d8e66145428c861d1172137430083490ea6004400e834d13563b240ad816d1bd91d4e3a986b92986226482980170a2a07bc30083492982068c4a0833d261252fa3a9c1a31215137645c84f306ca146428d801d0036145400b84b515da2bd417882b316ba286480e934b0d66137445e88c503061be41a387530e7a1fcc44c88ab13521644227849f101e07bc077861d0f36100444a4b6587ee0d5a3a9d01d118a22e430083f716a113765ae901d003a146c57a82f105662bb445c85190036145400b875316a213740f780ef0c3a035c3cd8601034a250a3cdcdb71b760bd46d5475396ba3fb409e901d14322bd445c81a5127a250c37c834703063fcc3a988990f36221c82994c112820cf419a8717032a23c44fbc22f0b8a27da5b1ce5b05ea3b2216bc2bf16c60b5c5004b63857e0b345004b5d95da2d6e45a8b53834a24725a8c01b002e2d36077819c95eb2bd4989890a95eb2bb457a4b298ec252ba57ad313034a22b250cc4db09ce138450c4a5b867a4482496c429125a253c52d8183067a5174890847913f9296e37c86f7129d291e37c85fb0e7128661b28941252224d24d6c35320fd26ae256931093531a7423bc4af08ed24be111946e91b3127c7fd48b991b222e40d2892e91b324bc0d18aed11b12686061899b810604a24ccc4c5265526165fe85ff16e525c6267819a909713ac81146758d821b243ba433185a20cc2336c631021e0a522acc3eb01950fde47d85590cda0d341a8834307ee2d645b08b85134a2e0435c86f70306139c19e90cf11321e748298ffd0cea0cd438b80b1045e4dc459443f78cda0d44425866d09ba497c2ac8343069a19b450c86f709b213c447d81a51152266c4d48ff30346540c0c1833d235e226444f8955133216442c08ffd10823fb47e38151089e448438b813d296a20ac4c289a10b8a007c1de80bf07ed23ee2ac870b09ba0d4436788658eda0d7a41ac1551fa915662ac886512e219b41a68351068623ec824883516b22d849318b84906b20d450c497189ba19b41a6835106862d945c18b8d13562e1c5e886f9094a10d46a748658ab219b41a68351068621945b28b8317122e344d58b5d034e29747f681552a062d4a432c66d069a0d441a1886516c62e044d48b5b1716069c52d904916a121963b3869525220d946a9905e8ab31374336927f0cda0d442ac89ad034a2e122acc66d069a0d0c4b88a470ab22d944d58b5d236a2df22acc66d069a2bd42ac8b4d29822d6a2acc421086a10bc45489a913421d9c99e869709da12c44328558969b2d347f994c116c52d3644f8841037253045bd4af58cda0d341a18af516922d1c5a68999236b1be435c849f23692bd61a6866d068646f40d295031335291e4b88b8329822e024b8c34d06861ad4911897103462d645b08ff302ca0c7452386f91136465c8568b4f0f2e1f94335856b0aee517c1808af503a6436614b822b21b20bb24b8d2230cda25c44ce81a516c1488e25284a116f125c6336897123ce2de24b8c34321ee226c418866d069a488c4cd8955214e464c4b85223868643dc44d8831069a488c270922aa44710d4911522b868643dc44f8841113620c41a684f924472d6452b90a723262bd25a8d50316a1486e04e92232419137626e8b61237b19b450c44dda37a4ce41a683510686486c5ac8b8517021be40c1922b16f2499c5c1833d09ba41845a752678686) (ReplayFast.packedGroup 6 0xe0c7538cca96e707d40db81f508a614c42958cc519960e0c2458c5e96bb0ad415c944519792d4622c82b2969b00cc22a8459013a4f9a59bcc9702de3142541cc8f02de312a50cc3e11a4d280e284850b0c290f7e1ef8d2a85ff12cc0488ffe85b71c4c38b867709c6305a16bc2db14320bfc6e382d11bd10afe16b8a01057d0b5e50182d694330b6c17f82c9059a37222dac1db1ed616d24ffc5ab04ea4b4c7b5823893cf0084084c10900d526a63ba87730dc61cba4d0c13702b523f655188f7834227a2454c8f71152004407483f7033922a647e81a51151259e04e8119082201740774805804e20124abc09d2901237e01888de929f1d94842494d888a26823f9c3470fe5252e2518a828b7f1b242df4949862e471a4a3c07726f1251622c93249277092c7c44331841a0cc249cc119248d055e2518156926f0f344ff492d8a5a3ea2354c65f0d5124ae26d947e87a34cb400840ad815a0f4243ac4e910e924a698d801090c745d443145d989da1762493c16526d9245e2519176922b12848a9491389e64eea2ebc75b0bad243e22a932e921b03149fb490789be45ca480c08f245123fe03e92c691f713a49f448f59f0207ba479c55d04423f32477c4430ed6400a474c033229923862d480971006202c3de885f04760cf42ea48df8a62457c0d548dd87ee0d5246bd2190705233e2958f129193098404c92e28daf068446441a7834e28140d08ad0834f069c0d28966834f069c36b48cd95b6068c61948c983462822463c8c71372068c4ab48c7834a53521c0c4e90701080e10188c71e5a08541098d60918f080c6ae8e31042e3922101c203118e07f40ff8d70918f080c6b382051cf5080e0fd8203040235aa45ec6e3117322f445c8e0103f6080c70248bd917a53c4103820f1c6922f66fb8df5042a37ea45cc1f303f2405245bd25312ca2b442198ab0909306944a9482b8a564aaa39ac96d23d2256236bc1a3140917ce259808702f1143e28781a11f7d143e7de895088ef07cc07f828b0fa21eac3bd8f1309f63852139c28d1eda07720c0c50d21ad005e13185ab065a08da008c011002e24420b6c6770dad005e00b86cf002205b45c3827282db00440b64017802e00444884017802e06040088917203a24320c0c017030211dc45c801108462434287840529822452287c60111e9135e21184d708fa121c27c912b1e6911de008890e880b135c1df840513ce1cd441c847d09f111ce25883b0880f12c41db418183020044139c1a5115d0606008933302db068c467401b89d24c5200bc913002305b4008893f0302230400d816d002224fc139801724ba253437c88b912020d249ed933312550606008816d034a24fa00bc16d002209cc45c8017128a24fc0d188e117fa252c0c186f706ca24e4227849f081624ac0d288c1019223ca00dc1a311c1005e0b6801112960cf427381831172005c00d8b5d127e24ac8908b7b112211e4420924a803705b4008926b11c1005e0b68011117224fc4a5833d0306139c49c844f16f624ac37b85190036127c21484f910763ff438b88f30b8a069446080c5166d004645c82730022129426d8017085213e441c900502b2060420381a324ba23a2203c1810022136c45c84a5002e10a427c883b1ffa101c23990370cee068c46d44079172004400b818109b6129421484f910763ff42038473067a44840d188d6880f10a420384738346238a203c4e909b6129427c883b1ffa1bdc19e81a3034a1c5c46388a30b8a0314a2441819172004400b84db094a10a427c8839200a056441d8ffd02da0604203894f125a40dc5ae893a880f22ec139418184e6497445c8011002e136c252842909f220e4802815915da0694462416389660d941b383b1076602449d641598df2443200bc01109b622e41398017094a05640b18181113e210427c842126322e220c0d25d12921ad4a6188fe82c7005c0b1801082b3005c45c801102da251c0c0892902b225240b1894716ba24dc880834911fd060637b8183094a0d949bd840b1076113c7fe8937287640dc0d189070cd611dc46f4159802e00440ac81638346237a0acc017128e0cf437b801102da28645ae89cb126e2e2c35b93351092069409e831b117e44dc4774011802e22e449e816302b2250419e84e70dee00440c18017127a05b445c84f3030224d45ae8927084a4eec88d418182b2250419e84e70022060c00b893d1172113c33b8b7b206e249c447886b030105660088017127a09cc45c836524ba250c20386f9221a24d444d84af209213ac4189023120a19ac9e38158880f138422780110306005c49e88b909e6250c37c85fb221a226444e880f10d60efc4938181a66622f42168d7d02b3464c4764011802e24f413988b906ca23742548159030249744a186f9221a22642c08011126a055c33588f1264644520c0c8b904e6005c0ac88dd128226a449a84e926420d941b485190a1e11141f983f5018a17ca0b1c5ff11f905660c18519127a143c49383bf084a13940ac894324ba25042f8833d0b9e345c5bd415989e61be487d401784e622e4279801702b223740c181a1117a060449383bf02c649744a186f90d6a004449a80711132530c47e416392820cf437b84e5077e060c279836502c6406c4a190d31132414c7fe880f066a1c5c2408d0d19ae343c47d826107b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa64757827b1c7d349e37f8d2692071bfc4818d2796aa1aac29b8ccb067a1344693819a9207240c38286ff09a2130c687814d02a65234a48900e9abb12b46b04ccb9996357480e8b969abb332c6ae901d17ad358629a86990dcd357629b833f199606940d18d5d203a332a6aec4d10992274c54591232922536c0cd84b5176a2c149d787411cb207545af4ccb8a6e139c26886f31b562f645cb8679067e1c54446883117ae12949f8912317691fd618a8cc68a6f13448e784d11996357437f8bdb067235c46b087050e0e1bcc26492b3055a2f0414c8eaf20660d0c3a48f2916e209ec3fa8e3f0fca353c17e84b5062e305229ac5370a6a408a6b8cd711aba1bfc6d58bdb06721bfc5ed870509a2448c1568bc1289a331a6d5c4d1239d35c637f84d1239e2aa26b5c1a512d535863a590329abb13440cd86ff06a22e926a7c56711e934c615d8dea9a4f1d0477e4d1785323aca664ccc91ca5285e50b81789a1f12bc7e14d0d89ce060c833903699a33dcc8114ccf83462a42666cf991cb1332e3a0819a84f709ec13a8db51c2e398a664c2111bf1331e14c8ea2943305748ab43df87be28646984cc58dee060c90b83349987125c18541dd84d20772660c26f051d32fe68c8193193d32f607b929e9977132c0cc4ca7993e35042328d2a96a309a45a84ca58e1e34e2646c4c708a612fc89683a107f12d760ff8b5c98ef132c0cf4c5f83f6085465a4c498ac607ac009861a87bf0f741ef4bd18822191ca56418d832206325c4c21d1f992d460fd82f503bb153c0ee418d831a325a598c21525a92c0e3878c5091e7098c95041cd84c64b220afc45708b20ac2014c029194a114c22c848f198a00f45a88b31198a07340148ca502be2d4465f81bd198232ec25f84c905ce093c3978ccf19961c3c1708b0311e6332410a8bd0839b00a46528b51198a00f42298459091e0734598c17f02b507360e68029194a057c5a892f1043a2cc20e6cb51197e2e240e64b5196a23232581ccbd197e32ec24b8ca7061a07ec5814b89997600a465292f111d608546644b319992329c65f8029194a125c24782e705c2333c3768cbd061a1b4417a8b30965706cc13481fd1f1915f60fd82f515fd09ce247817e82bf115c22c82b10afa09cc62f8029194a125c186815f189200dc10e947684e732f40148ca5092e00f4139830d1712087ca36457d88ae11641588cbd0afa317c65f8273189200a4652803d165651b46614b2b998232ec1398c49005232945c4821f194e0bd40888b2a971300a46528afd88a6125424783b707720fac8964273997633040148ca503a2332c01e892f169a332463b862f171232fc10a8afd043a329c2a6826705ea09ca57eccbb199208540148ca526de2bf22bec15f189233042be8cc682bf01946608029194a057c663c1931919057e2298459091e01040bf815e998701940148ca5092a123c7b983b697130adc65f4b2b805232942298459091e0adc59589af037e44c40af8a6102de32320e6c029194a010424a848f1ec651ec0e64b878c9617c25aec54d1c292d460c78cc08f6300e429e44558a4a07e42a6857a864f044403541b384d24ff2084c55708a900a665f81b30212329c5a88cbb040e1ec42ae80290f5a1ea43f787cf170e0a2c1938c7704de333422a825311d623cc6248b5d02e22e2222ac45708aa14cc8b443278aba3e5c7bd82f104420c9c0b88c48970f32ec5c38c770222042c6248b4d18bd2e1e07e810318920eb466340299976081c5a881b5036e00a42958cca8f6332ec1038b510366332429281b70f521f3c3d88ccb04a618bc4758295045a03fc63b8b4d19891ec665d820716a2332429281b70f521f3c0848ca7170e31246628b4d18ee03fc14a828b0c3e18a41358ccd19a2330c2b187b0998b33040c88c5e8053114c0188029198a0e0c62f4b87999232ec0d98065045a2e1a63ec5b10c2d2ff60b8832697a3333c24b848f19921bb45c5c6d112fd2d7665d8c5f040e2d4424587af0f1231240b88b5c971331240128cbb040e2d445c58ccb28161ebc5c487890092019a5c5c02516a2114c1c18cc50a6206ec3d7878900dd2e2610381b3036a1eb43f7832705e246225c3c02516a2081c0da87af0f120424653916f16e633349578c7696e7012c07e806a96bb32ec62f8c49020e01ba57eccc9092e123c66786ed0da22bf25a8c457056a0b3c15c8c8d273a32f24a2c03b28d504260e98109056a25145ae410983ea114c5b987af0f120424298852b0a4a33146658cc907060ea462f8c4900520134082806a8213042417a8cbd08ae0bc45a8447784ce11da084cb8718be2dcc0848cc500621ebc3c487a71eea07d40e981b317162e24624804d2596076c2a78ccd17a231dc1338cba97a331245e88cbb1892132c1128bfd0822191430c9123022225d25fec495091e0eca5e8c0f100d52e2665d8bd103b601445c44bd184ce2e225c5ccc90a9a43ac965805118922e265a68c76970f064466047b18b623dfa2bec03528d504263d787890afa317c08487b1074631223d8c02903ea013492741098afa317c01481f5198e317c3d887ff0f5e1e240848cc90a9a15ec3198cba82130ea4624804d021115f63d887ff0f5e1e240fa857d198e2e1c66483a918920094026817100d915f622983a107d633242a0854d199e1b442be4b8788a6) (ReplayFast.packedGroup 6 0x2246fb4c2fa8d220a41e98a250d9e1d4c6178c2d056a2b1c5e38c2b03063fcc1a3833d09ce226444d879d20a63ff43f294bf066a40dc38b8297053a19ac2e582eb05da1a140de813d10de2c7c0ca87bd207a4b92414c3d3144a51a44149153958e30b494c8bc690530f4c5128baa85a73b146f58d3105a63d7c77e477f8b8a4b421c4c4b90dfa1dfc0b383891051403e00682469f233ddc3284e49827a3812720c0c51c8209da512d1e715da289270fce1f1f4d390622385e71c820322617c6f90dee30ba51fc4db15922b3c8b683491132227c1a69053108228fc22884f9034a10a40ce859101d22aea51fc9d7052e52fc7c88acc944b28940d19469154128968b78aaf1c92454451288bb0346114426d8a5514fe2b3c5648345237e1be444a81a50852454c2c84a25a3b6068c512876114aa28fc8078acd06a248fa51fc76122e9289626d8a6b034629545678ac9068a45b444c90531ffa28fc3a98acd067a52fc90782970cd60bac17681bd24ee28940f3908d83aa41a61428e32a01f13b437f908c9c9339248a84a6b94d641a2724d16f155e479c80787631c9245da807d1db034625bc0c18a55159a2b3c1a486f7067a45dc7f985e7018a22648078256a0d3068c5674e49888e179c06480c504ae39248345177834628fa8bad17514d7068c53f91e914d545d60d18c25159d45ce02f9304a2df453466751699d0222e28b0c443012253328afc5390a861bb2063c0c727fd427630090fc817b02f484e515787d6096a8a9d047157545460d18aa0984b0d443a84c1783462b32557cc17184a2abc8a6c1a515da1642895c0e12421446e1a68f90a2231d7c7f48750984b068c60b4b8d869a48525bbcb77184a17fc5c64b778bfa2dda411c159077e208a886c25111d50e4e3058392a1f722e41018037271d2e9601e946c972f2e5c19e8ba49d733f943944ba381d2415c2208ba31c23049c01981249b4f09741308da69bf318346edc0e908823cc25d1c0e9003e4734900465fa81a2e8a168c65f0d990b1e1638ea91c220b4475c4d319bb60adc6984ddb9d660b2c6ed42c79bf238641638edca1f34b7c96e811ea1db01342a691eaa1d739bc1378daea0af0da482b41ed843e15740f650d7906e1f32740d0eb21ae4ba48768e8103e63932876c1f52a1143ae70c8e09042607ec6ac92e91bfd437e86b8e191c12084c6ac50d7a1ae35cc1038d6ca1af08348b0509b81be1e443e9460389f613f4301509786722cca842c4eb0e021a34395505786ce415c008507f89e64f0a834c1231eee194a833c4cd082e42da715c2671c55417e22994c8a0af110420c5033896a160c7f2943d28c13eee0ba946b0935349e00a800b02c1027e01988e9013d08fe11f9303015702ac0cc4b8f81de48341e58d26969316c431f8fba968f2e3c5a48347168d2e3e1a4834b171d405e2d0822ca02b0034934500f845e503a0e5c0370395400e25a90449f8709ec78b91c89f7f14e42d14fbd8aba3f347a04fa9827a4daa7cac6c9061e3e26a6992af03393e0602b8fd701dd3dfe2b38fcc9cb70064940466189d2062405f83cb1cb6134c2f785dd0cc13ce60758f389edb48e449786e89ed7144c7ca4f3789da50b2796c041273a14340e74ec983061fe2753d1fb033a4e9484b8f7a8ea31af402f87509ceb13a425690229cd711142f783fc9ccb035c87649a39fe60cf44d149f593ea066a573c31715cd398e0a4846a9cb713a48a84e498ec639061d486569c73002c0e191889c6b12ac041844924dd38b607481249c2b186c12946b1811e1ac2343c6871bd9381693681769c031d6c98b4dfb87ee066a6fcc2b9057a38926fbc15d13420baa6fac415033d37b625894429b93523c0d188fc9b77015c208811b1b5536de171936e8ba718842e94db58a5200ac1b848518c4221426d5c0a701dd2bfe50f8aff063a2c5a3c1c0670f064b4a108c52504223c4a6b8cb4d032e16e26b0c4ed07f1357e274906a9abb12b424d4d4f89d2437a693c4ed07e9345e25883b2999703f413088c923320a3a228c4512372127c2518ad2828b128c0a2405f9176017a664cb3524f92e463828707202e484a5abc0311ef127f6189874985321d223a5c00b22211d261a281d520ad1d0606283f88b2b4d4c81b4537885e27f4890405f80be1d04819405f8e96017c3a4853716ae16545de8595121212d435e87050e0e1bcc26484c311b22eec6ae909b0a392d5e3a5853719960cf438282f105322d2e1568eb28b2b4c4c2ca4af99992357a3a5c05f0e9212d429b8ccb067a1c1438384d109925234891819b29224034a6d82ad17221d2c1238af9275e2d2c0ea8e2b1cae098c71347498e9213445ab912314f12d5e3a484d116ad343e2e78c0896af068c8918bbc8feb0d14528474999962d5c38282f1055a14dc19e87f50e821d2414c833d1d560d140d18a508feb1c1417882ad0a6e332c19e8d1716ad1d263fa8aa280bf017c3a48b5794ca068c5cf474996ae017c38284d1055a0bc43a44b5780be14dc665833d09a21d2414c87f51d460c5c5534903829205045504749a24629e40d18bbc84f7003487c405f9a4e130c37f87051a1e054c0a6939d095e4cc4481853719960cf438384d1099a13242619123033606643a0874b0e923cdc6a78e1700be09ec0d28b57201e27b25abc949221e2d5a13dcbbd16d6)) (q (ReplayFast.packedGroup 6 0x54c1c0502da03244fa7f8d1e914d92f1e5e38be69fb712b434e94ca959718045654fbd93962eb482a8be296eb2dd45e181d51635106620c80109f6f3d7c9174fa9895a1a5484c4f898d823f6a781c5dd1e053cbe22294509e4340148674e6189e645125d1cfa71745300e60182ea9c8312cc9284db382a2071c1744d7d893216748b08f20982f45649248c17003d354e5e78b2703aa2e12246c59b0962355a1c5c009108e059c1c5848c999f33549cb8e30985f26e44e491e913b130b609e8fec98572fdc1864c29818a4452613ca0b12864d02612c2211f79305e65d805a980f382c00f43fd8bda0ff41fc83772211300e84882e897ef126c2b394b697c30d5490a4bc7a3d22ec23c8c79101b92eee7d9808f29ed2eae8d8846a9723055c56b449186a62ca40ce8f8901d200442484b798c1a41e22f6c5ed256d2da6a748e588b2714242c99478810b05440424b3d8cd6055a0acc30b02b208b2594c6c906a60c3a58fc6c906a61d52498c55724763df23aac75512621d5a567cfb70bb6413a566cdb3205a3982055c61b1eee02aa565c0d721892b2612993b704ad2b1e99f884c94d7144c5354abba06244ca53fcd131a2a18b468c4a6b8a2e185a52ac5ef210528fe074942e944b002c0df80812311222e074888a91b7236c0448c008adf0efc21284e50bfa13d40c1916d0df215ba46dc08911b6300a4b1c1d52112429a49ac353033912468988491226e022c80693e1029648549b1801f060e24ce072806292631bfc3bb48db8112236c6038bff144a12949258839200a2da48b68bd491b7236c447808917fe479c51284a5249620f44188839102e1bfc04489311776429c8c98b1092630d4c889819d0bee035407491e117ed22562128a5b0bfe225246dc089180a2ffc51284a5249620ec7fe8a5b17a9208e37c84f5104522564898886911f02248a8886f81122ffa414c0c104b5206e3bb94b88dab0f342e145558aee508225bc59d037a51e20ecd24104a502262aa808912de12da044c6d503b22abc04484e5096e406ca348aed0b2202d40c18c2b185a2f1c19e834723d23fcc5d588990f3a414c7fe8195297e3ea481b4753a62627d2383d507113112de25b8c270dab1b548f344b7896e1556044914d17c112de04481d9155e1b542c884b729821c1c21981a5185230bc5e38ff3113a21ac5bc85fd1afa1552383d25d034a30b225bc1d9155e1b542c88089096e07640448aaf0b2206946158935134646dc5e344b7834a10cc05a818309ca30b46158935203a473c19e85cf14b630a40c38189096e223c0ca886b027a38149c98b1e8dab2bb404445cb894a14da2b7c899113a203c40d93b8881b13d41df8601252e2264206889c85b71ae49bf408985b6333c3a9808905b653042b786d50b9629aa36ac761184915be56688db03b22abc2b78acf0b9629fc4d193391591172e8c68a3f14a915be35e876106a23fc436a8b290e0e15bc24e85ca8ea7068c16dc08929820b6a2fcc4c1099a1caa16dcbe101120b6c2fc46d586a23fa22fccbc7185617e499c8c268bf324d40ec8aaf134630b43b085f885b702246158be105b6463461342db867a2b1c0ec8aaf2242221c40b81a10daa1642044c089199e1d4c04482db12de305a3a9c08908a2076455787531592492c41c900511762b3c8b68a548ea7068c0444159854e4842044c2db17c230ac044896f184d02260ec8aaf18522b1c044815d175605041918753185a454c8ec90350daa307440d889d02b11d4e3ae8de281132cf492e8c2d28d2022216dc2db199e0d7c16d81d9155e138c22881a50dee16443a9876328d2068c46d8acb14fe2b3c8d3834714aa22549ed8421157603a44a380e31f4e384400f475388a215be19e853703462b2216dc1d9126a2b1c5f08c2903061bdc19e87530ade1d8c61690ff175651a45e38ff3068e2cf444c889b20a63ff43f281a1066a0b6c2c8822f0b8a094c0e381bd242a2c7c81e83f68adf1d4c19e8c29158e24d40ec8aaf09c61c2c2288c270eda173c8908887111a205c41881a10b221b549268bc7063a0f14853856f0ad62c7c0e1808104591d4e19e8c29158e0d6c5e3831d1d891c668dd903c8dab40d49458b79183a03548bc46c387ee27d22fcc6bd0e3110e621c8f2f1aa6419a2e5c6bd22ce1bbc2ab901883b307641e98a2517c115be8dc86b7279647ca0ecc56f03b20f4c5128c27185a060c37c835f0ed21dac6158c29067a139c35a8b65069245f444c8b3d0f3a414c7fe85e7297e0cd481b8297045e19ac90e93ca8b8f04f49f9456f83b20f4c5128c270ade1d8c49a89628adf0f4c5128ac703b2309c3b18b3d1c82476214ecb910d8507660ec83d3144a2cf20ecc3d3144a20a4a3481d911762f1c614861f185a3fcc44d88310fca219427685ef185a2f1c14e8555a3262c7a14ec31b214e15dc36a847f0cd6211439784d11bf507661e98a2528d22f1c0ec901d185907663678183126624c41e984f50df23fcc35c91e9068e226444e8bab0f3a414c7fe875318560cf427394bf206e1c5c19a8297053a19ac2e585c705d60bb434281bd027a21bc58f81950a0e025c2fc81d90ade1554240838706c6203a617c935236d20a645d83d3144a30b41e98a25105251a46178089958e30a42288bc7063a4c047f99197068e15ac2bb889b0cd62c7c0de930d124e) (ReplayFast.packedGroup 6 0x410471a4c9589ce2d1461c8a0b09520c8c64a8c1b17da308c5f481830dee462c8cd9109110d2fb681a8bec992b250c13b85e7088e442c8218beda34a466c5f44963811205740a18dea90db1ad478d440f939e47a44ef43cd8dea1bdc5f64175803a05a44c48175181a2e7c60784e70dea050427a814517fe0f345f888fd238a2ef4360936516d62f5c5fc83490ade060c1df92971812103444c844901aa203c70881991e2e32521e6cc0f079a30243b98b9f181a1bd40a28bff095a114c48e81a113d203148e38bbd0d82126c5b585fd1df6186420785611ed617b46a743cd973e303437a814517fe21d4256891d204a0dd42cd844316a61a241d883c910d905d600e8c0d173e303c87f8c0a803b00740ba94c102ea00741e68b9f181e258c5de86c11c922ffc57684e1029227a45eb8f2118122dac37c818322da0a1c1a485fd113222743ce90530f92065479480f5052e4752790c6c12015392636084b508a64a4434a8a55874a1bb24b1cc0f238a2e7a330c28528c90f365518a6d0ece2864a2a8ff082eb00744db83cd28d219840448a0102ea469404484a114aa2d3c5a38b9312de2eb4828896294ab421c863881f176e4d545ac4661a8d21984500cc3917ca2ebc8f48bca8cc325bc3308bad17662d3c5cc8b47172645b444d88310fca1c9c4b1d19315f51c9e18d89628cc325bc27594030cc21c9c37c91e913962d648b684710692226444d905310623ca48c982971602073c50093c68e4f2d845db8be306960c5c444889b10621f944b19193161119865f48b85179e0c5c14c86610ed230d45768a0b050e39da330d08516950f364db801d13122e7c6078c0b0d6a2f5c1e68bff210e207c802917d16d50f365cf84eb095e114c6078bd723d22ef437c818318161ad448e8b6b069245f444c889b20a620c419a822f1c9230243ba847128064f5485b866117e215bc5fc93650d8a4e6c28e8727079a19ac82f93c70312061c589801f01da23fa330c471216e13aca0184530bde29547ea83750d1a0534330851d292e516421b86189c9313ac25784530d6a2474a01847127aa42445f884e509322fe4702840d212627a224cc43d09324d92702c601084e035c82649b7954651a47f842c7a3d2271200ec01d131226542738b4514822ccc0c189b7069a1d4c8098ea723f641040ce8fd71c922d020f1c6f71ff505d65f48bb3179e0b7c61c40a589ce3f7a00ec2c71e4241141a69013208247ec7eb8ea7033a4e940f1835d0ea61db48de801d1c0a51c4052925902ea4e2c0208fcf045a091c32482548ea70d343a94e498d9e46f4044801d1c92454a8dec4af266251c2822cc0d16d62e7c48e8c0f17ae139c37a8183069223d48de8bff1816114c25686c109360e147958fed006a016c0a69341182e007c4f48bf90312035c2068e6503322fc4210842d241a13a4a1b8c089e432a8c56b8a9315aa29b452b834911ea0d348de808915a612b44eb8297297e3b24829866b113241148b6876b15a1309e05a89b291eb45fc483847d1e42221a163d1cd1fe2309c8e08bcd17262d645db84e70692060c8de8bcb1fda3cac01a946b058e272c8b688991ffa3f7c4838a5b0cd602248128bc2858f408425a83490dea1dac16385830cd63f7c44387f1200a0cd486787390d66098c13a88f51c7947066138bc70d72139c37a91cf169e2d1c5cc917d030622643ce90531ffa0cd438b822f0b8a47045d791fd1fd947062738b990d722d3c8be88991ffa3f7c37a8b470306414c19a822f0e2e1e748e084af173217140c184e723fa05ea8e7c6f509ce47a45b0834b225e22647fe8fdf0e2e19ac33c868117ca02247f68f2b20420b1c5f185cf204a2f7a163c76b227e3db41634c2798762fa45d98bcf170a139c0c18299068a52fc76487f70cf21a043d08c39011212d47f6813d204205340ca8c27021639ca7f8cad715023fc454951cd973e47265de91c7981e47168f48bd6a37b19e47fb51bb86963fda50cca1901113fde2738ff6a18f0c5c86351b98b9e2a726f2c1431bc9454623884ab27aa45428dbc0c529dd46d60de8228a2c306f48b04ccd9df633346e050518d6a461c82890a6a363074c11351af978e2f328d3c1510be5415e00880e920ae0f427f7c0c51fdd26de5978b2d136e2cca8ccc14b054e47d2663c2ab198d465e2f3942880ff01fc9a340cf819e13a493245a39e32393a29ac5350b450bf60ea82fc84671bf41198334a317139c8324277818a09da0acd00d02b145de957830ea2eb15ac8c2516f86d6252a8b0cdf72741454e25086771755431e2708149218d454685b9088880b108c2024559807e15622e9c51f0ba53e561a98f949cd7031473542a385760a8a86ec4a121b93cb61708f2c842300941084db587c236d2474c11711d1252e270894a870312bc1c04937887a24da8a6c6090c0a1834008851c9fcb44d4302860928c600447f2401d803a4cda8a2c4b327c50a8e10082a290a3152442851039f560ee23cfc0a30f3d126624c86c5220544ce9c38616a213120c7305099a3d2284a848c5e308860f2c8b246cb8d96507a1e5c3cb1faa0dd4221814d292d285e8068a169eab1d6c7aa477f866a1dfc38b50899e4a41b2841c0e901cd41560f1830c9d93139c7645031811e221234ccad11f7a30d22c7c6bd0ebe45cca2194df095a1a642c786e68703))) (q (q (ReplayFast.packedGroup 6 0x134760420184023afa7c3cf730d4644b27bec90314c9394e2ab8f4e9c3713148a14e0d96d606944cf41618332061c0b04dd79626371e0d28978966f2cdc67d4d758b52527a6aac05d1b552be613a8d1a85770c7c70682bb1b8d0c7e15c82cf1bad07e6a06831f154d07de57c81f703f208146aa41f79c3635d40fb8e529abb114c6ae4f6785ea38ca069d36f201e2b22056c0ad01a53ca658a9489050627aa715c5391ef916fe2df8f669b5f38ac6d7825d1b5138ae1308e2a9e37089c2b194789dff00dc97d4ec9a6123aba3a7c49709921d3a760c02100d53af60c68c669d77041c6cb4ea78ef6399a728cd1d1a22119464b4dff8f7a48d26dfc1b304d23dba6b7cd6f1aea084c75e4d6f842e08546b748cfa1d6098c1308dbe90bb045477440019bfe216442e8f750f5606ac4678e510002399e13492ba9cc31ea43e780ff051d392607f897c9bff14aca524df18f0e4af26efc1111ef1279e40387871b6a279c7728ddd87423bb26a7c22129552dde07b8f4a90a33be477983d310a2147c744862f07a62ddc72c81ff0a9a353c73882438492090a5bbc21d0ac63f32428cef31df63be47448b7710a1369e0fd8ec49a9f16a412e918f293d35260f9852b294609a442c885d1eea1eac95d8001119d33065d488ea8ba752942e9852919823bca687c3eb1dca14a41e994a510b221747ba87bd100e06cc9a78e591de6157410f92f7049239c44648f7b1b8134267a28dea999b0f84660c3a11dc91f167a0884e8f2303c408c8dc10096232404c82610f221f1264ac25d1cb130be6bc8ee510ab009c2918b7310aa4b1211cc3ad174d033674480331df204749bb8e71075a03347798dc10c5e026407f8238909f3b141af81711549033677c8ef30a3e3a24317803d013a046406682491ce216a45f68e5912ce3bec32792c50a92098c225884f07fe53725f6c25d0a9a15ec3ff949e978f03f46604239a5463bec5e3828f0fa21f3442987bd047213f4280857a978f098412e8dc11cb208749574ba9840e3b125d3cef316ef085476242379eea1ef48d18235046e370400285010b56077c77d92af1cb1154e5de8b6b03aa2c4a02ac55300aa077a5b3c4111e9d2d3e5898c09050a2daa52ac9e918120a245894a199cb2099c7444a0197d22f3c1a28b8493ef097413082631999258e2db85c101a7034c1234905920a30324a1c4e3288d25066a48b0e927f17047c348f791ee2652482cd0f17e123de59f85cf16751dfe0c184e71fe60d1c44c879d20a63ff43bf819490db2a8433b8aa68e0f3fcc1a3870690472f545ec867717b51e7e0fe8dfe8e9341dc39d46818d02467c56f44839c3a0ae4756435d826e4962199c3971f450c561438283164109ee06293dc828b114c3cf401d803a051418a827b176651a45c9835d066605a47628fd9063a2eba1aecb9302ca1d9c5d7831d1732060c37c83471fe63aec44c889b07ee39dc82987e5066a0974a2f427b803a051418a946902d209ec3b38fd9143109ee2418ec509060d743b48fbd028205a46ee827b0e96068461783571cee0fdc2fe8ec10c32186c41680e91b4e399a241c32325050d7661c8323179e05045f4829929e50cce0b48962862b2e7c4c48145003a0d74607831517fe21b46058483063e2c4c19990ef17f10cce6078bff16d62f5c0c186f906924a5c44c90530b020ccc15e81568907303c18a8bff10da302c0b4815d0282378c649876517ae4a645de86c1297a30246078bf90bf618646ef431589060c7c19183151626302c5de86951f69120e22991c9090612b494886950d822952241cc0f09ea050460584a90d6a120c5f884e517ae060c37c874916d645f444c889b0f3a203c3cb8195090a342405881730eea01948fb4749877a0efc8158bf889070dd4735435d91ee007213bc425104505d60ba85fd0bf62d9a0bacbfb0c022db20b5c3c722c9051600e8175028a05ac1a68bb117661bd45968b99030624fc13b89d7052e2d3c1a48ec9066619ac829889922da2eb4185c76b227d09de5cc8183069a2ec45d986f509ce2414185928b206a0d7490a80d5169e2ea43b68081069209dc2068ba682d72ec45968bb317260d5c37a84e7120a05a41a183f7225e2e6444c889b0306414c7fe87e5297e0cd438b903d052e08bc2e28afb04ae1d2446380bb027a05ac8fa9210861705a44634145803a05d42418145187646bc360834d06160a5c0a08be703061be44a08b8306920ccc829889922da30cc3b58df11f7244fa4a0d1af127f0d347534145890600740a281748e93060c273879d20a63ff40ca833513ee1c5a0a2c14528d205040b4835726720d0c1fb87491bba39dc7de827b0e9617f4760882d0c36390c12e8e668e931bd418a8bb7139645b444c90531ffa3ca415e80a4828b05a45f486f7028a02242568b850e922f3c3fcc34d0d8241048fd8fb706151d2637b818309ce059418a8299068a1d243fc9059164e19ac3598fb2890700740ba81a10906282461b8c3b10da022449f876d18662f9c5e38bcd069a40d430c8b8316ee3bfa49fc941178e353c5e64483834224fc3b6848321fe30c45038a0117ca0d3481a8619170217f477f448389ce250c61c8a0b09520c8c5f68c2317d2060c37b918b2336221c24191a51cc22e3480994c5183524fe64a86f521fe051449f8a07011228046a7c34d171a) (ReplayFast.packedGroup 6 0x3b9401383268aa318ac2a8466987422dcc0138ee48cb3099c2818e70845b092c11645d3829e1f522d3c42708622fe229dc117292514ae551831d1779106685b86691e490d9e25686890dcd0a461b38369083109b672b825d1cdd090e29d94b28473068456b41db8bd62b3a000c0011df2076c11c8e89052207c410f821d1de635e4317826d0486366408382950fa21e1c7bb8eb11b8109b61af823900020a4410f8ef31df6152477c85a703b6193c28f8e890c5e3b1410e8d7903e2248c490891f0a5637040538b6d04da3b847d28eb3260607040de82491742366415e81071dfa27ac14a87d1108e213c32c94db10ae1ab2295cefb1d1209bc5b642918472076c000835f18923a2477c8d211df618941488b150e1a2e9a148cef91d123bec312864f0ca652ac6e0898904de09246cc80f705221f3c4198ccd0ba508e61af81db1312096c050861b1c423be4744898904b608e40f8852b1df618943c88c0916da09bc6e081a51ef227ac01281171af11e4677c8e891df6189411c81f11c4214ac000864f044235e40128dde8473076c000835f1c42312477c8e890a563bec3128239162a193c32994ab07420eb46e08ee51af203f45ab423997523a220edcef91a42000411c861f03b63a243178ef3069f087c38641db8472187c77c80011c423a2412986310c5e18944c48eed1de63bec66081f104420d646bc81db1b823e5c1a7947284730d7c11c478d8fa21eac253470d8a720a8e15192f4847339c4000823903e21c3410f821d1af226240ed82571b821e344b386570f891e367448efb0c9e098c5b642399ce23be40008e890f1a4abc6e0826111921ef43e6828d052203f40818d7904723bb23c6c70d1312095c7388ec51d1200043c68b15042a084c77992db1af11e3677d803d1d123be43278653075a35e41098d0f19961e449228dc08f1306944f6470d84a62622342c24925f119b696f8579a5c215e22eac5631fa515e64678acc843335bc7418e77043235a222ec349181d0a8e2ae92d900c23baa066c6c11ab9000e1078ebe80030d7c72c8ef9000607c40008ef30a9a147c744862f019a36645bb89891b82096c12b81bd054615ec5d08ec502160a544f587d10116214c55283230af10a8e5bb8dc11af236fc7bb8efa819b00047798ef91d1218bc72c800303e20a8c06685d50492117447480f10f1a37022eacef91d1218bc28f8e710b522fb2066c2a300023bcc77c8e890c5e396400181f11312094c6ba8dc1022e03342bdc6571b76193a151c2a30003000c2d0800083b73a2477c8e710b5232f2000ce591df2000c0f88e89000236644c4825b04ae088c6bc81070af63bec2ab81db0fa219b414a828b1dda187c1338b671b81076e7448e590002366400181f11312096c1118d790042041c0268df11d8900067448e591df2000c0f880010c3e18943188efb1dda155c1d08ee50a52076c1118d79004e17546e0811916ce479473883d304ba0dc440587d302220a2a2eac02704ce03f45b987890fa60a2a0edc3a11dca155c7448e591c4200c44c4825316ce11dc6e040019d12396477c85d51b8200041118d791d8a01342cf8c110d0a3a240f88e7104ba262414681bd0fa22e843bd831703b51a16124930280033be472c8e890baa37040f88e211312094c3428d79252a0f4c7bb8efb000235246ee46858a5600942bd8f791df6044c776806d8c8a01b22eac1f104ce175471082231af2332c07e8e7105261f443bd81b304863bea2eac2670a560a343e887ab255606ac6bc83a91dc915467c281b28a0720dc7c5445d814209247b0444b83462572151c22b000508de37f91f0819b27ac0d28c0880db155c5b34055834a23f2001ce59000601547798e8903fe3be43178fd880ab39640018e891df2369c41580030f5e1b3c7448da71df203344288eed07423b9402a8d99020e3ed494e8db480ab21447768da70af63bec1d08ee5004e14a402688eb1a3e348c5d2803d04920ad41518e711dfa09742d48cbd1b82104408c844b07a60dc44018809101620347ba87bd046e21cc42f878b293e01540ed92e30306175403685030aa2059404d84e70e1a1a1422e9180997b03f495848519b4e18c40898b21052a1f443c381a300dd03367448da7019a23aa3d7cef91d12369c3d7882b9af20eb477686311fb11ebe77c8e891b4e23ac0668e2b1df615ee3128dbe819b01347448ef91c42094c012882b0f4e1ebc7ba8789036601ac5b98efb022637042ab8b671dd9000e30f8e8900063bcc32b864f0a9a07fc2bd8dd7019a366447582571b7632f46e040cd90a203326ebce8903fe23ac1298dbb1b8235d61338f6f16b915ee30f80031de6153474481ff1bae35e477c851f0af63664083802121d915ee7448ef303fe3be428f854d0cae187c221857b01a21ffc738825d1ae90a8e91c8db71bd63b147598d3102de0bd415193f89baf35e477c851f1c42481c10849e78ffe15ea001ce891df23fec47580031af2279c32283a91dda3b941ed8dd70192023458d81a31441279e1d68652800723ac30f804d1b7e3bec3228eed02260a543e887cd0f561e1c3de882b1c42279c0358d9900060924738825d25c53fee6d38e889b5f36bca764ff1806e4dba7ecc35f16293f3e347914c9baf0d7c6eb46e5834a27aa36fc6df0dca432a7dec1a513dd2d0e2628b429f6b)) (q (ReplayFast.packedGroup 6 0x26e26c88f9067a060c26d84f1034a155c4ac888906961c1c4d18899052e257c8298ffd0466483c33582ed05d6409409e81c70112056c24f809b1f4e0ffca4341b586be1db4a3481a3036908662fe84fc836b20345b286cf09b613c41ab8343046206d419e8a9b111217f444e889f10d6210419584f9043210a40748a8e8657127c27b80890c721a74812887a843313e49258421280a2a320dacb65056a39dc1b18a9b043207c40de832b1c061fb43d4848b036e06d4297802d1a19086651781d51c664b7497a821886c739dc44485fd11323a1c7fe8f6b0c323f7c074866b1f4e49ec6ea81bd1ce64b847b34231856a29dc54481830dee0cf48b685fd19ae39dc44c8e870652414c7fe880f0c321fac474823305720ffc1188362901b28d45248a37067a2032479c1a31ad523a61a484fa91af1d647ee478da4961e32467cc25061922861a486f90e7a530c2fb8ddb1841225611c8a0a90e7179c06284471c35217e7e38c06882f131c20b4857888238b2185c66b061521460d289c313ba267433b91ba909f3fd484e44d9834a068c4ad429b81820a6a193c4d911aa0c9c1da81831132414c7fe84fb288e08bc2e28be1106f071c06082549067068c424482b810238e206fd4e101be19dc518881186923fda0facd651ab207d46b9477988562fba33fd057202119ce1a3834924e1155e0d181a512d90e2e9bd894d15710a6e224899a83630d1c1a48a4c82670a6c09940df8dea4d8406f409b9fe622642c0846906c2414c3ce889b068e1ae45d5867f0ce6113c37b81830e0e155c0ca81b109f60a6c04d802b07161de2406c4d91fe622647fe8fdf224219ac0d181a51476254c2228bbb16691e363c68a9c901724940d281a313e240445554809a0c202223f7c32521011f4e2bb93008f9f4684a0447c588a612b45fb47af81aa19823c7d02b01c613047ed478d834a13e44ae870d8852411c54f46698d3a12b444146418956190232cc1830dee139c44a4641811e24042cf83bb236917d613790c08bab0bc45288a1f1e323d649ca444b80aa112a2dfd17b206d16de0d289c483af1adc18d81d70605155e22784df101d154609e81551fd60222271c4e316f5153e37b8183102114ce22d81431ef9093626f824c8a034b0418644fd8e721cec37a86f90d722ee227dc6f90669129e4e290a712f10be617c8aa487e34f1478a43ef82d23d6418c8bbe876b2a2c7f98a7885f330441918ba081f70ed407d82f8876b044407f810b1a8d05d60ba898486f746e45544105820a042c0888d4a86633fd4a23432795160d1c53c41059ace04146c742ff8d6e435215cc5cf12850a8e216948285270dec24c428b83060d24206426b854e30aa126c4e3155d091626f8baa84833d6457f422d89be4f0206fc4df0cee128483940dda5de084204ac42f13c5000604a8e8906be35e406e80011cb24abc77d80df1de6085c3148b1481bf037404a800129563962000c0dd012a3a241af8d79000207f4579825d0459037604a8e8906be35e46e080dd01be3bcc10b8b150c523bec6248e7104c22bca06fc095000214cc06e8d21054503766bc8e891cb207f41af80951b82099c57940959d1235e4088809501ba3bb47448ef30c660d7c6bc83b513d6302400080df17f6108c9058bf281bf3bb47448ef30c660bfc4274095812a07c400080df043e3b147a98e211d120d7c6bc8e711f2609043d687a90fde1f3c145826313ee097c77d82f11dc24d4475982b917f909060128001035606d41988ee5059e3bf41f88d0881bf0374776809503e23a241af8d791cb2154477d898901be3ddc73840df809a000412e828b03be1f443e684fb0a021eac3de84a7253638841278d9881bb02540f88e8906be000406e86411df6037c779862913d604646cc92a9045b3d4c73840df812a00047a980dd012a00043208efb03e23a246bc8e7104c623cc14580050fa21e1c19340dd812a07c47448d790002396402680dd1de608a42a680df014e092c12240df9ce209740ef40dd9af239640268001012a07c474480dd1df6153c13481de81bb16c42ab92a6812b3a241af8d790002370407e80951de603747768633181227ac09183b507e2235c5f9838d26b1037604a8ef31d1235e46e080fd009607c400080df1df618a41378c2f05260fa43e887cd0f561e3c3868e710132037206fc241012a35e46e0800101be175411685be81bf158c00085b11d1203f402581f11ce2098406f83ff0c2d090604a8ef31d1235e46e080fd009607c472c82670a9a077a04acdc103e23a241af8d79012a3bec1378241043e0934776862b16d90936000826b0b6e14cc27e83ef049a17d227ece891b323e3c3e887870cd109067448dc11df609bc6bc80fd009639642a781de812b3a246bc8dc101fa012c0f8835f0002090472c821f012a3bb413590e91142048c4f589e9085e3ccc4f1426b9c423a2407e8e7104c24ac414584fd0f1902560008e891a4219642ea90e911420ffc6cc809504d63b843a6839c8cb338847448e7104c20e841458ee529c61f42120c0010b623a246bc8dc101fa012c0f882670cb21ebc12046598cb23a223d7c001049a092c0ef828b1b32388427d92a50fa11e461258f628e1b000494282111c41025604a909b1f1d037e7448e710132037c3c78f8a83bf3e340ef4551822609a42a843278742) (ReplayFast.packedGroup 6 0x112c80685e1153a4f6c54f8ddb088203a41c9861b024e36bc70881991f9a061c03a45e18bce09ec22380c504ae166c7c845938d82026c54588d501be112c8068a510b260d4c7ca94d323f63f9c90a81c30c364fb22c9c09b154a136c555877322da3e2444f8aa11082127c3c6457986a63fa22a7d05711690d6614b82fc8663131481d429d86622222140c5791b5d037e4c4809b813625bc0d1809b01be0a042a79469267206f42c98d6b0efe0d7a140c09b12de0a0404d835901be12140d18ae311c60d443b1829c890b142c0e484018bc24c7a140c09b12de0a0406f88f28503068c4108359013625bc06f84db153228b40c183f712de51a454381d50d721be41a184f126722b7c87b84dd0636226444d889d0fca1f241818485101e0ef48158ac30c020b6c2008ab7050203142f3898c90430d64a34809b12de037c0d18f190e66415c54c8a8714ba28b40d8921503aa393c06081911b0d153e06f950501350d660d18359069a153a1acc09b01be0d643b489948d03293453e8a7b0c02101222dc45b1425037e04d901b0346026c410946901be2a6c5278a770dea1ae41a590cf113216047fe9339152e2ba426c8a910c8228da06fc1a509b60d5c1a1868101be25b44b488fd12a5037e04d882106be1a04a34835707ee0d0c38580df037a164c3bfc64924f6190435346498a26145ca3c8649263d053e3bf8297027a0ba206fd05729c2292419e818309b6137487b80df1fee49f42108899011219ac383879d052e0bb409e814f032a02c4094912b0249208604d901b03460694a3484db0d0220844b6895b12d225641a388fd0a9d20861ab83f70686415ca34882b094a240454d8a1d14ee1bd487a831b1136208485688310fca2a442b590bb05fa114c335829709560bb4806939720de01dc1014901a8d20d5c1a183f71056136c19e8cc911fa28bc544831b03aa2186721866d90c219b247ec6f721ea23e611888989057136c5708a97150a3fcc44c8cc904631e748298ffd04611a0699c809b9176026a2a7ccc91091116e4ee8ff3139910e6273854e82eb187c0ba43cb83fe35d20fcc1f103f10da622d8680863f0da41e54291925220aa0ebc43920010616148921e82670614099416782ce075a17fc31d05fd0156078805485930b2418f4855842e2152473c4b11e5d0d9e35d836691cb087477f438989e60e2243dd46b1f850b4e15a82d2908b0cf466243cb87020f2a415c381212110e64948438840b0814876480d806a3eea3e7c7652065171e1a58aca8a9707c487d403b838e0bbc01d825086c720344ca409b83460d7c1b1809b0a96069a17ec31b05f9152e54a8add0ece2b6452194691396296426d84f103061be426e8ff31132226c3f2854b14520c6c4228485101e0ef48158abf05b62acc27685ef236d152ea349415037a2acc2a5851f88462afa1b1c35f03460d8a27bc453055245421b1c09b16ca13dca3483630aae1d9c57084a516ca136c43d84f9107220ec41e883f0f3a20c44358a9b102e1f84544876715c21adc15a8183068a1c9c5179415037a2ae42a58ac50a3e17fc8ef89131e6a035413384891f4e0c140478663065e171c08f454b905603a47d3866302b61a8c93d8f6b01cd147e40b88e711ca186456285ff12263cd431c863b1c0e1bec37e854b0a3e1f3a43dc429085e2b144498ab886c71d9c26d91bf06c621ec8f784a50bfa23e496b900691f310d44ad487b8ece136c0d28969094a137443d842924a606f44b084ed0bde509c1ab8f3327224c7c6b893a886c71d9c26d8363050a122c8b6889f108223e425284dd2496108421488fc91f31d9c5428a2b011e50540de9189156a251c16d8ac086c71d9c26d848b069245b444f884106c6129426e924b084210a447c905111fb23f4a0a8aad01d2482247eca211126288a47cca7b112629f21b1d16d113a21ac3b385fd06c650540478ab5261a10bc8b84363950a45b444f8841113a1f2444d87e5069246fc2fe8a2b03aa198413e80d5045e23e427c849d08fe0d8c22848f9884210bc09280c5156923361a6876709b60694451896909ba1084214925312c213b42f783c7202647ec0ce8e1b07e600fc92444f79492026ca3484f7109121ee0d2896912b22544297c34b20a113de3b38b6509b6122c5228a3509ba2cd42108429011e44f451e448ba37e17f454b8a77094a0d2c8038429085e2a3c8238a8c836b19ac2e290b48137026c46681a30136136c27b409b86be026c4ca81b50eda122c0d18a5d050e25aa245c35707ee0a140d1848b1459026e1af81a3036a1db4297887b28d2026a43dc953050e28c2297c1b528d22d941ab8285068620342978a9b145e504c55c865921de2b12297c4db043222643ce90531ffa08c42458a1c84631bd40c1833d046252fa0dac1b50a5e23323f6c13d02860bbc34e80888a5f06d426d81a309ef2b7452186f528d20d5c4e58343225e2a5444c8183067a1c1c3ce90531ffa08c67ef9447066a0a5c33585c5045e48720dac35f036a1db4479899528d2136c1ab834307ee068c5438ae315321ae42fe88891136227444f87e50f9221042588231091706f4047901684632a1c51681d50cc209f406a822f046213e40dc847f01120d8e1828453052e4e5c7134231884210bc09280c5156d06d61af81a3036a1db4a348230865741d43304231901a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a84a2b9365153a15bc54f40cd81be2aac0238a6515521bd446c8aa115160ae406683d68573037c0238a6515520cfc3b98aa5155629442fe8efb0c32104c81540df834651a402382b928d2037c0238327151229d41b180e906de1d9c7d38ae1172a1adca11808909d63ccc2558ab924ea48b21b7c04701be51a41938363153629d419c8a890532420c7b58b4a86c72a6c53a8339151204cc1a284db0c322b142ff84291df61d9c57084a5172a1adca1184f92356022441c866b0fc2205c5779025091244a455c4327864e0d6e07494fc864f011ca34813301be136ca60835b091647a453e832715090d6e5258a6314d229c4193c42909b9037e0d1835b008e037c15cc3271395037e1ad80df008e136c09982b915c62a6c5448a7506da060c37b894906c64ed44fe8ae10cd628bc2d086e88573011c1ad813309b60dec1b791e911122a6444c86f5067e3ff446c82b90e2a02249218a8c86df04cc53b81b106dd04ce0998a4c86f7011c5308a4b14c629cc5a385fd1112268c44e8a3314ce1f240628445282604943d78a1a86b7037c1ad429d8cf20cfc40840df8346011ca34835706860fdc1b7832701be0db413691e9067e2a62136ca63067a29ca06fc04701be51a41ab834307ee0dbc1368ae3153629d437b818313fa412c51787f1110e296ca098ab884db011ca34835706860fdc1b784db0bfa0a7415682ab1f36145c7b58fa71c2e09b4743429d8bfa1db41bd866d21de168430c8e871d5e3bc4317829d23da29ca1bdcec90c3203a481585c11b5d0dbe5438a7713962a24530916d11ea22640448ffd14b640dc9218a7a86db2b8c19f8a7486c70d2c1a28a9a864f29bc56e91e91529051e2fe834b16c63ad2099ca4b14be47a452740df8eda51a41b18a4281b72a2c19e8aa881b32f6419e8c1481372ed419e8bc080eb2ce400f404781364fac0d1809b089601d404d814701be011c55285e50eb6121498b868f229a11243294047828e01d437f809b008e2a9c25280db14f2037c26d878d107620f44098831214e287ca0a8a9d085e036455086a309d62bc4836845301be06f404d88d509b6258c12890a1018202eca0883bd077e48548378a9f0e8e03949b440d98136037c03a80db14f2011c55384a509b61e3441e8831214e287ca0a8a9d107620e435b842f01be06f440988170136234c468818309b613c4528836d04a6096c2e080b1064e12ec37d83e707ca17341b7902b153e17fc8bc912901b212241c38389027e04ca193c183064d0db621780df037a204c04d84db09e21714047832709760f9c85080b11ea6047a193c07120fe0ef48158a9e80eb026c225804701362aa403a833d0dee036c53c81470306037c26d8327154e12946fc8a9f14a20ed454e937b0846102c41c89130902335c40b85f4864f026c554833d0dee2a9c25280df09b62a943c68537107620f454e8ffd1062031438b90a70b8a4e4450f41478346026c06d8355028e011c06f88d5154e29e455583d70362179422585d5242a06f4414414783460c9a06dc09b27d6068c04d844b0136011c55384a509b60dec23e93a3154a1e3441c881711aa0d4c36486ff21461d5c15480df0b2619ac35087210e46457454f80db0d462a8206dc09b008e2a9c25284db0f1a20f4418883b0b0220e440b8a5111a623443ab85f70306037c227846b08ce051c09f836b0bc22a741b6917909ae102c89480d901b61b4c37d86fd23951786062897107f5164e1a986c90dfe1d5c2fb8f37153a067427bc0d501d2478454f447d86f611f402381a30306037c04d84db09e223545538aab14a2129435a86f922fa226444f844b108213dc550844f101e0ef48158a9f26f63fbc54e447d808e026c0d183d68873267c26e89f087af136c5538aab154a294425294950f190dee0d1837a876b0dd4064437b808e026c5548a8b00ea0c9c40d837b204a1a44352914d29a50dee04d8047154e129454588d5153a06944ae837b26f637e454f437b81be0cf437b84db10763ff438b85c506a64034a6992150c3620da193c09b14a2011c5548a8b00ea060c19e86f7154e136c27887711556347c26e86b5084245f444c8ffd101e1c5c1de83d70b8a459454e407581362a9c25280df09b613c44368aa1206e113c2258887112210e442088270f1a13e42338aa507aa0dac0648a9c808f068c19380750d2e037ca5d809b09b62354552837b034a1e344ae847b08fa127c55084eb251a011c90a834311ae2aac88f8a9f128e1e3a1bdd4bb154a1a5c41c883f200a21ac1da8aab0dfe1d6489a8f37267617dc54e85c5085e439c31a432780ea026c9f580df297626b40d180df0136136c46a8aa5155629448b6889f10821e3424f84f7154101d60d1809b155201d41bd809b151629e45288345067a037c26d84f10896178454e83270ebe37e468f8e89153e27dc1df8844864f026c225833d01be0c9c555437b81362a94225809b14a201d45548a8b0dee0cf426d84f10b260dec54e87170a6e19644438479153e10e41de902a8b27026c5458a7914a20d1437b8183067a037c062870d0b2608bc2e083350fee21040dc88fb1541164e1e9809b0b262a8434e928c8b27026c38680df018a1bdc19e84db037220ec7fe93710e2d15e63b983551dc101d604d8aa90b26026c54586f7067a026c54588d50af22aac528834901be) (ReplayFast.packedGroup 6 0x3fb47958035028e065c1fb805701aa4184044890f003e492405380a9013a52b40dc828b053a09544f089db0812275214ec4d304da16cc384428b84ae262c4cb8409132109b625a868b0d7653e212ac02904aa06441968c6284ab2be465741b99baa115c333414793ea145428d85191152231445f88ad056618540a341b191724432059c1e322fe2782023c0b30896068c023413583a60bfa02fc4531abd011e05984d900be011c0d8835104aa497409a80b3034a25ac4b4894912b1017e05984d9008e06c402f8ed90ec61b24059813524ba0d4412a81b908a6136c0d281a712d625a483284a51122210427c842926ae25820dcc089064e3fe444681a509b2241c4b541b18166136409a80b304da069405981b1037213ac80984d1051606c405981b909d625b4255845327aa228c023834d06fa1a3480984d1034e2124792872d119a2552145d1d7106509b60d28734837306e40d28135067202cc4b5896d12d219e47fb834912a906e60d884ad026a02cc02381a50aae47a43fc89588363022405984d9093e04d405981e3034a155c4b591e912b2446c4b486b5210e207c802917d12a904d60598047118d033630586071d7102ce0d181b9036204d453c826d154e508c55084a511aa011c06684db1516252455484eb016603a484f8aa50f1a20f441884ab08e2039ca15915d0cd640ba059c1b9036204d453c826d154e508c5508a8b12922aa4275829908a6011c1f880cd00be2a7c0598aa50eb63aa41558f9d0032061c26a40b3837206c409a8a7904da2a9ca118aa112922aa4275829903061adc25288d311a2011c1f884db0f1a10a441c883b0db246ac40984ab0a4215b43358671109648bc916928d06d633a409583bf08160f9405980b7071109b60d180cd026a06c40dc8a79051629441368fa915522a2c19f81830dee27f48778a1e851703340dc804711aa09b414e828b15490a76256858e851706e40238135019a09b47d48aa9151606c453c829903060cfc2568a9f0d7a136c1b18a9d09d20a2c14e829906861d1c9da94d91d650a765458a7923f60aac3fa8eaa85170a640c1833f00be1d5c1a193b514a219ac2ff922f1d5d09b60d881b9019a011c550849f02ba2a844818a8b0672078c55487591bd504d60d1813503722a2c13681b9154e06c425284db019a4e8c552878d107616048438aa11072205c023805f22260d4c364819d11aa17dc27b9177220e2a72136c1b911aa03341a9804700be428c0d8877715521bdc46c8aa1242a436c71a4135834603344d68353036206e40238aa901b62a2c37b88d9154212b409a80e9033e17a44eb84c51f6d04d606681b9036226b455486f711b22a840c1804700be428c3af8aa511aa2a7c1b18a9d026a448a0d8c1b9008e06c20dcc0cd2036068c06683511cba011c066835124ba095413681b923f60aac14582f309b60a7415c830b05b60d9c54a8a9724aa4ca21b3c26d008e03341a8825524ba136c0c1833906ce2b644a48ada86cf12ac1a8825523f649741b18adf062e1adc8d5866b208248b21b1c4e308f214da185c9cb150e2a1453b833f0b950bce06683511cba00440dc826d008e09548fd925d05560a2c09a819a85b72a3c561894915810a2e26d808902ba0c9c355814906d23fe46f08def1bb2223415b82f323da483c53b41b984da011c066835104aa497489190db29a640d4265828b053a06e4255837d27aa44ca15cca8d156a2adc25291ad20c906e604483271e7e06e214ec29d085e147a14ecab308522ab2145d035002253145c6426d808e0334136901b14dd09b602380cd24ba29cc1a8825514e21294465924d04da298c29b894d14cd09563b087508363068c532413386722f6a066c1a3036204cc0238a6515160ce455586f90306033416d8a9f14a218041a48739080a226454e90530bc623a44c4822f018a032412a94131ee506c60998aab15161be40238a65019a2aa446c8aa115161be416d8a9f14a218042028a9d076a2622099c1a30516011c06682db20ae0a744b784db026606c45718a9b15120db437b8183068a25244fe93b515c20c2c51741b192de06c415c8a7715322a5c2528ae685b703a48068ba285731dac099896f057206c453b8a9905b61bd446c8a8d0112111c2cd902506ea0d9c4738654836304cc15c860109b606c437c87f309fa1a04543889911b23ff4044924320c50ae653e91e9151d0a7682b828b019a25bc26d9035231a0a745718a9b15c22b145c684a520ca3cf41c5429da31a40d44b7829d05720d8c54c9255152e0cfc427943486c746341a6904112de1be41a49297113216041938e3517190c9e26d808908a20da473142b992de0d348208a5d171a1bd446c8e3501110a765298ac3151e0a74560428b808e29d426d80cd14960a2c530896f14e60d2c89788991ffa1bd41368fdf0cd628cc15c8a71045a02241938a6901d2215c05d8ba2864f29d453082db204a299a15cc04714ea136c0668a4b051629844b78a73069644bc44c826d1ffa511c2e2876b057229a4220885729fe195c5d28e8114350ae653a8a6105b623bc533428b92de29cc37a928b206a404c53180d514d20a2c5338873146503360d180cc81bf13b4445849520d5033606f8aab008e29940668a7923d22a2a066c0df019a4fac5288aa51556136c1eb916d0d82227c420878d093e)) (q (ReplayFast.packedGroup 6 0x5260bd8046828f22d442689ec81db0d54a3a40b7802202dc05486e4816f06940088183028e02a40a4828b09b6129402386cf01da13e441d879d107a20c41248339053a3ff483287dd10721fc40a888b31162278c9eb89c513de0a6435b90a722961b64335867b0ce215b423a813d032a0b7405b8f130f4e267c283834504650a7625290250cd6452c2db428b829202a40a881470d9e004446d81a51366508c4e24149808e464c26d8147094a011c00886cf0152052446d80ed09f220f4418883b1ffa12cc22993d5049241940d2897913de15dc19093c709d6267c36c866b0a6a408c1428e8d0d660cca124c011015205440d289b281db10d404a8fd5070205340764149834a02a40a881470022011c4d9814915ca464c4bc41638eee00020a8c01101521b940239193008e0a740a58151028e1b3c05484a50022136c0d280ed02c613e47f184a682c7011c14e814b02a2051c367828b0152129400884db12f215dc07684f9107e21ac124843881db10a404a816313ca03b47994163884210d4214809502c6279400f80eb1e650a2e05481470d9e0044023829d027a055414588da812b10d404a429da0b6011a145cfeb1f7909261a986c9163e3f8418792af033e13140c485f70dfe18d44c485c50e5e0b8c70a4147802202a43c480a90492051a13ac42b17f5092613a8249008e12d400881a5291a53d44bc8339138a27ac0c18e0d03960a144fe81d51c7a1bdc3ac89ee84eb0924023933f2616011c00881a51fda53d4a5a89eb13de27140a8897910be0cf496f908d1c190926023933f096a0d4ca3a4147815200440a38249047d095636084b502fe3fb48c98087101a51ac1cf90ab1855092602386c1096a00440d2817f1fda464c043880d12f251ac1c7839f1f9a30ac79688b8847f0694a4682c713e1051e054814683b31b8486541b183b2096a0b0c9f11fe627120a3c047096a00440a3869729ea52d40b08011008e0d54a3a81a50a9d058625a817f1fda00d47e393130d82220c60b885f25b214ec6d5830d05c23e4a0a3c04700220584a7a8fed0ee6051c25a835503620d1c2bc8d251c1a075495a41b1896a2424a3a41618022202a0a3c4b502fe1b0480190a91f72233a008c8bb002102ce01b819d24923e02008c047232600444b78161051606940089469008e02a4059827504aa06c422984af02f600d4810814d25ba051c00f818922b2066429d8dab289651dc45c91450d520afc4c34147895e05ec0a6845300ae016c0cc9399098a408c0a383a9117106c6a348089034a06c411f89df10a2278211fc1a5047e092414e89c1137a44044df423f834a19cc11f829d13a1095613a84b51fda1dac7b6825482c3011c8c98011008e0d7c3b590610ed20d5c1fb834301120a2c0d2946909b64b74054816104920ae403d80870966416c9d5814b0aa2007c4c0818922b2075418d8199241a360c0c88e428573284c508845b113208c44c94161834a05844ef89e1031e2142124c9cf139a44044e841818c921a9c93d416193ba278480489de802306940239193002102ce0b088aa80230a2c0239469049202a4008827501664b7403d8087096605eca3581811172152c7b98ff1039e212c85a85090a1a40540cc86cd21a203ba0c0c18124ae451214ed423213109d64b9897712ea47a44c14249808e464c00880a909b6011ca3480b320c20224145829d04ea283c4ed89cb1fe6226c3f288990b02127c1a38a0d12fa4b744d381d506360bf47218297065a06446018e290492360a13ad19325ba0d5c1a183f704ea260c4e88a13050a075418d8e3084eb127c13a807b010e416c09e814b05b60ae460342db88b646cc8c342b981aa102424f8899113e1604420846909f2492c1b5842124922e3c4f9429d808e464c05489910152011c14590610112127c008946905720a744cb42b984ea06647d3818920b6054403d801e853b011c14e905a855706446d2429d8152229c0238151029602a4830808901aa4924204898a84eb22a446288ad115e0d1c13a428b9e82011a13ac8c5117e22b44609051114909b63108e9084ab072c8b441b1836226fc19e89b083630cfc0d8423f968e27020e5d2df19764e5a0a3d2391ee6010492d40b38022219204fc45704d90046a6080471fda3cac01a8011056a51aca349021096a02a40b081b1067e02cc044814d0d86027c0cc8189003e01e402c805b056a36bc1af82470dba142c0e782be813f011ca348011015206c4059808929ea12d47f68f2b006a0ad4a358057275e05340b09021028e027a059c49f016506c62078a1482c3231445691e9115d051e4ab801e813f0ad411f809f03960afc88686df117102a657680468023530400880471fda3cac01a946915da26bc4e089bb115626c44df89a3068e3fcc36189b5113222742fe8ffd0f9253d481b92730cd6198481280d502c10046a6080471fda3cac01a801107a201ec42f4011808e53d40238f2b00ae51a4830867f1fda3f1c01a81e7028e0fdc0cb80a903621454487801109dd06c600f9249014e027430c910f032236946c682751b1502a602394691f8e3fb4795803500ae079c06a9061011212d405484bf09de09b415981b90022007c92480a7013a0a2c2f681b0802314640088615284d06e635f90e2836306e43718f71036106e693d853f211d02a602394691f8e) (ReplayFast.packedGroup 6 0x282a189d25d013d092633c832306763b0a0e0c34b1c09060610a8d7a829f0c845d783131795027e023809f029e092204fc09f29ea51a41c3835f0382027c0c0837e870f053c023824886ff22ec3b6437b8a26162c35f89c6862b24fc123403b837a0bbc16e92791bee4fbc01d8f5127210b061608de286173514697846519450bce1658df2855f01f49be407980f205fa0a7d469013e053c80e82af037a011c99c835706860fdca7a81a70b4251e42888513263e49ec2e2866b0d3a02241798713110e2244802882704322e42179c30b05e50abe1ab8047055e0d4400e414fa8d2011c04f81c1037a22ec18a8bcb079a30e45f28707067a053a18ac3150382011c45d809f06be0d5c3b6834303020df444a43159176011c0e0809f13b2011c0d0835f152606043b641c191760d9a0c0c1bd20c20d7c0e0818085bb0bbc09b82ea81a7034c98f41b9896206e2163d03d0fd2086215cca5715a202cc54041e39eee509a04fd469013d051e549837d15a502ce18d81d511120d2c29794cf1135027e04f850f013e46a402380b3013e078c0a341e994020b741a38b6083c7078c930414795ae2b54549834723d2139c7f988f914d903b61a585fd01d902ce80e809f2352027c45d804706ae02cc61c8ad3186e09141fb40b386ae0d0c16d83f70166051c0f1c6d703420914505414795ae0df456a40b3847e2f9a04fc0b30ea6027c05984b526720d5c1af876103960fdc0238b0116122c944bd8b27067a1c1c18a8f671ced027e059875303c602cc0088bcd14124ce46198289028e407461d86b91f8e12d45c181d50bfa0d2c0e58be7013e1be4159873d113a1f24717827c83c7011c059933909ce051c80e81e316b2272c5e78bb7069223e48b641e38166011c0a3901d1f8e4ce40f484b51fda072c04f82b306ae23740ea835f1c66078c0c892391b0238ec12782c6828f0b6c25a91670ec253ac15c81471c25078e45e82ea816751a4059897f008e2c24592833d09ce0d5c1a1835106fe2c9a059c04706f62f345e58bb7067a02cc1a18351179e007488088088167242c5db91fb28ea127425780891fd6078c09e8b9302ee02cc331437b808e0dec61b8be503061bdc19e84e717020d140ea89fd175e168c1a88381987223e47f9437b8636011c1c3838906f60fdc14181d507010dee504837b06a20cf4044906100390e261a1804717ce0d445f482db21ba20221c3c31b0d6e011c1c4819b033a0e2c04489ab053a2e0c0ea8386871713148de4389922212cca3a43879e3239121c0c4b3199d0dfe47e801c86fb139c47e432186424e9a1bdc9c914121adc57a4377828e3342145ca2705162b4a1b7c5611f450db62ed8f252072516a0e0c50b038210021b4c33900390d9e02382da84ef19ac5808165030613844a5836b122e30a421f8b7504ee2c721b1c01d06722eba11fcbe517d22a4c5db823f16c10cae3f08877214d0c9e00e833917650c7e00e833913710c2e19e81a115250bce4ec833d14110b761a58a0085b70ae400e42c78e1e38da15cc2af17ce0ce45d842af867e0cf45cc429d97ce2e0c1a28bcc85230684569428b95a22b5c2978a8083d307a44d2828916fd07d60fa828b29161e7a0b6c4a102d90a2e6b6948b1c1109561f4915683d30a0c1428a0483cf07a40f38513002a0aba124c6d715a9091681e834b0fd244ba11fd03d06961f9444d90d284670cfc00e41679112226c41887e523f23c720b0c2ef05da0b84a6b4151a70249ea0a4c375204a239c222868907f9051e91c8ff102ed04fe2bb831b1dad017e02f8395147103b61958888819f20d406740b793f635f489f4047834a004402380b715da274a075c4b50b364654043807b003e03ac1e79118816f069405b80a901da04fc0a38011116a26cc0a48233138905260548011008e02dc07686cf027e051c06789e3116a114c25984db27aa05244f78471274612644f28423087105260548011028e26cc09f845301da129402384db20ca2244420919326f625e44f293f5071a2df44f840cf89660a4422184e906ea409418f83f506fe2d4c0674147827e011c0aa84b3029104fe0d28151028e03b405480b70306004402384db0b2208fc4f180ed015200444e286b7016e011c26d919312f20c6c09f875b133e07545b48989031e38043359070827f271418d86b7089e22c445984a50306136c27889f102c21be41a388991136203c90290ad0b0220c43f283c107860f542ba85712176059c234866f027e500211fc44f138a22d425284b309e2110c27685e3215e27c40b086f91132226c407858110620ef48c983f9118625e41b58377217611a4335813d216a1cbc0bc819920ce14ea0a8c14701da011c05480b70306004426d81a52746129425984f10b2227c422786f90d6a267c21c917d11321604407817b027a40fc234866b06d60f5485289e2828f06940768047096602a4008859113de42e47f540ed834a02a405b8011008e27b40768591047e27140a8814728621a740aa89f105da0a5c383423f808e4a1c12a40ed815200444f68245093e22d405b804701da26cc11f81e30d0e27ba076c8b50966051c0764245893e02dc2cd8047096602a400886c122761bb480589f10cd627bc19e8c2d048908ce8f4894913e23d544f74151936627b44e2833923d227c48a0875f0d7a267c3e290c312f1))) (q (q (ReplayFast.packedGroup 6 0x43c6bf403b8c660f2a00ac4af16b64172008c015267251a4023801100ea00544b7829d17ce30dc5e686b7170600ec80d8c3b1142226c3f281a715aa4c0417f903d0ad6074c9ad8b24802351a400a933909ce011c01d801520360d5c1a1801117ca0e045e5401180760d5c1a18015203604fc0b4804700221bd41be90f5176e08fc44d8b0910621f940a44011808e005480d91a500760d5c1fb834300222fa40b2831d0dee060c19e85bf20b219ac14b82eb037a354c430413f808e00ec00a901b06ae0d0c0d38147027d05260de833b078904060de890d0c82071201dc047002a25bc80d82da802b00eca609469008e069c0808bcb15a62f940a48c391fe6226c3f2835711ba005481e8b228203069c0238149002a040461a8be315a2272c5bf8719164100560a8803b037a005422984eb0d464c1c93d85130cca51e425583a5204500560a881bd00ea005404791888203011c01d8149234a069c0a8807503d21a8c0da816709520d5c1fb8343230e226c418879702022c245808165063a4c04493856b027a12ac8128173163601942b790e1163906d656b8a01095206d20f4c3570112069c01d8451008e05248d280750686237414581b5230e226444d858110621e5c3f2815702022c24580831d26020bfc2b58276836b00446a98b2706560bfa00ac01524ee198a0b3c2b9144d0546a34803b008e05445f2925d06c505460d3804700ea05244db801d03d205448d2831d0d32059c5cc8ff30fa60d1c980889b15f604d62b587e5026a0cda0b3c31d02ca0d5c1fb834302cd069e576807482a306d45db4149a4ba00ea054c0c509d2052201dc07506be0d5c1a183f7069a0d443b68255058e0a040d38367015230cc56a8c3b179a086444c889b0b021f9481e8b25037a00ec9c8869d02a1069e140807506be0d5c1a8876d04aa0b1c1a183f7069a0c841b383130dea0b040d38899125608c45f18bdf176e173c12282d3161219ac164431398362fa461a8659184603a421f8124859306f40a89390850301d41ab835104aa0fdc14080a9186630ec5f38c190ade0d6c610428180ea0d5c1a8834d06860d7c3b68255058e02ec1b383f706420a0437a82c11132069c495823117c62f7c5db85cf048a0b4c584866b037a0b7493d82eb1e9a4e0412941a7813e069c54989a315610a06190807506ae0d441a6834306be1db412a82c706ce02c41fb813f18362fa461a831f1256060c37b833d0cb2221c4488c230fe21e840748335032a08bc3f681bd05010b1e03a835706a2415c7958327298e4a547d3425580ea0d7c1ab83510eda0d0c1fb834d018a0c9c164836704aa06f40238c3315aa30ec5e682c716490956062825520520c4a164c07506be0d5c1a8876d018a0c9c1a183f7069a0c841b38377205209540de90f909ce0b221bbc07506ae0d441a6835f0eda0314193832106ce0d0c1fb80890626137c0de90f905930b241bb82c11132226c11887e5176e40f4584437797d230d45938d53067a41a2193c07506ae0d4482b8fed298e4044a6d8e1e864302a403a431f98362fa452d8c3485932a4c56b88f905910c4e17e801924f2198a182c375088a40c212ac0c523a60bf4092927904aa1a7473a42fd9e06096a169c4e70e220b02164cad122da295a135c45904d50b0637a912f0e72272c2fe8b588077022459e803a856f0b1416482cb056e370a148c4eb277d09f6264855b216d08e61698d310581086e85b923083d30c9c5f441e3895e0dda0dac3691725069e0238a80802300445e7413f80222b5a04fc01115a101d604f94c100e9040625487ee810f07c43ae8dc5027d01d618f809f12de01d46188075063e0c4c1488075013e497418f831317ca0d8ca3490490112021c8c98b22810f497461c8bcb0d722e048b6889d10d61f2444d87e5113216041a482870bfa03b40ea80d504fa066411780d503aa07c41438281065a0c1423f84e1031e040423581b50c7101d60438075013e25bc0d3408780ea027c18f831328d249744b78c350d6a2dfc5f1917d113a1f2444d87e510620d244e591e9175a412404484a1010e464c5904087927a0bf42e390bb052e307c33594b505da36cc8ad4075a8d201d418f91dd013e25bc189831f00ea021c0f4835706860fdc1af925d03421ad48c3889b10620a1c2fe8a27152647a453681bd0436078c2b586d128f23c6c74f85110e424c7a0f1c6b5230e227443582870bfa422c31b842d116e171455e8f3303c6094a10dce7f1ed63c6c9ef927a83d3068415c408780ea027c92e831f04720c4a03ad469013e497418f831312de086c03a808723262c02043c09f12de0c4c18f925d043601d41ab83f7234a0d0c8c388990b02464c04f835707ee2c244768f41096652d48f4808702f62bec09e90490296022400f84a109c211a40c4915908d60dac0cc8b1d241a19ac2b79115163501d62bb8075115223745ac8b6128ea07a418d86f9093a42b203ac0b312162edc1a48555085a10cc7a084b3296a2f145e18087284e0e348ac8f6b0abe01d210dd25d17d22f3c5c28327056a4f4c250821b23262c9a10dc2870aee0c6c85381d510fe1eec10d80651e8105ae21b816a863f0694189d4690642004450389d9134a0d2487b889b0fca20c4189809f063e25bc50289c90e4e25ec0de919312ca4c0419dc2ff0ad646c2190c3130022) (ReplayFast.packedGroup 6 0x10165b58485080a2f5a06fc3c70876480415584ed0dfe037c223c1890179101619e8a191b810aae82382ab01921862155c0f5037203241e68047181e101477d80c5055510162fb85fb147e2fe21b2c5291f5906e607a81b884f712d41b241b981921dcc3ba844509da03241e88419084612042a283cd098e0f241ab81b9074a184c07b413f82320662087c04717fd03de09f80f70c5e043a0a3c047028e0072064c27b07ca03140528e17018a029406484470b7a19441d484048933161c9d8448b829644da05ecf47003e02f402283f4890f148c1024485808e303204fc09f15490db635d86bf06430b04140872e84fb21d434e84ad08a619a413e855b064100561b6801489031d0400a40d381a6005223fca2500290a461488014815302a400a42fd85fa0052080c101002911f6a29801487130e2400a41b18362005223cce0100290a6e14d801488eb121400a44678c8200521bfc37f002908de11b801484f709ec00a445ba2c20052228d1b50029112e8cb801486cf0d9c00a4439896e00521b1c3630029076e0ed8014886f2b2400a442ba3e20052063c0c70029108e4498014883339ac00a441396a60052064c0c90029103e85080148817445400a4335866a0052204c90d002910168a7801485d70bac00a4401a69a005216dc2db00290ff698b801485030a0400a43f78bba00521f3c5db0029093e1278014837f06fc00a41c7838e0052125c24b002902fe05f8014837b06f400a43e58bce00521ebc5eb002907260e4801484a3094400a40bb81760052060c0c100290f5679b801487a317bc00a436d8e021c7c1b6421b843600521e7d16f11090316062801486db17ac1b643cd808e0f2e07a8c088787444c1a991fb033a03a453582b11fc10f062138e05090e39921dace0b003d0e561ab86ec871f15747df40c381860b221c5cf751bfd05560aa90be84fb055413e429182aa0a4210dc155043502a60aa80a886db05541b6405f82aa017a1c4c15529610e1e0aa924881d7055407540cd82aa03321c0c1550a010a4e0aa829286ff055420c437d82aa2aea1bbc155205905660aa815880ff055403f436782aa42221b2c155142d0d8e0aa85ec83b705540ed40bd82aa02f21afc1550f9d0d660aa911086af055481c407382aa01ca1a8c15521650d360aa9210868f05547aa433b82aa4f2219bc15520210cd60aa859686570554a1c432782aa50fa190c1550bb10c7e0aa9106862705542eb42eb82aa4e6a16dc15526910b4e0aa92268593055490a42c782aa1662160c155216d0aee0aa90188573055483742b782aa216a14ec155209d0a2e0aa8f4885030554792427f82aa147200fc155003d09de86987e905fd09b60b88ebe84b71d1c501425984b60052008c8f70022241212bcdc714a90956a068b1684a712d4376424999b64324647423f808e29b2118c035283508662f2801483d30adc15d41c584a600520e0c6b9038106d6284923a834f130c901419582aa460a0b3cd631c9608346fe416181ea2e7a0aac0f5008e24720a8d4bb002903d60088014814b095c00a408784b200564c48015298226540d384e7008e03d44c780a502aa00745a28087002a059c5978ff30e0e226414b8ffd241e19ac1758f63034253d452040f5802a262407a8047166600540528155003a262499c8b3f010e0d948088a4102a251a45974151808e02945a2808706d63fcc4d18899167616044a5837502a10556023801513122ccc19e80f5a9822652043c087014b262480e8014810f011c0438161002a26243b3916a810f00544c48087008e2d14478815109c2055480889f51e561d4c7f686c31666263c1a194c1165e04f40c18ff3132a226444e833d0e0e1e747fe87c9032a029414b810b01ea19ac1758e7725e20bd4374827f0ed617f459f4155931251a44c48087008e005452081a1131e4ce459f8b4502a22cbc6648b651112226409ac58102ae19ac3584087802a26242569291132a011c5a281610d3a408c73a84c51676404c5979339167e268c5994015808e021c4c48155002a2cbc5968f2302690056023808702c205540238087165a2654023808713120d445978b410cf22ccc81b8891104e421c0a8801523f629041248f5f222d05560238b4102aa26544c48087008e0bc40b08b2d067e0c5c1a891fb198e2cca0b0c99504662cb20aac047010e2624596925d026b425c00e4087810e011c5a0408782c2059c0238b2f010e2904a72898924ba2d1459a896f02aa2cfc1a588891666226c09a930082c3059c0238b2f010e290418e86b7131226540aa835706860d445a28b3322fa060c19e8899113639dc82987e511d2097417f415596ca2622043c167010e011c5974087834e011c8c988eb063626240438151095e41240aa899502c2139c19e866b241e3b142ca88870aee401459f8ff30ec62d12043c8eb06361adc4c484a1135626540da8b3f010e429c8ce8b44836b1adc475831b135626544c481b524ba2d120dac9890d6e23ac18d89ab132a1da42ef84a11fe60d1c44d88310fca42ec3358331211e0d646fd41a7808e2cca0b3d46913110546044898881ef03dc087414987360e9c24d4147973e0ce45eb413f827e3a3474a86231d2d04fe09f862d0c4e3a6a09fc26d1d1d043e780862b0c623c2207bc6290c663c1a03ac07501ee040c6c940759b72)) (q (ReplayFast.packedGroup 6 0x33ac0fe832d16090d9610980db162a250434b85cf05110b2e6268c55189e311c196825d03f60bd42da4249899604fa01ec03d19ca018c0de80f51942092462b8f431a0e084c0b78a1e849300f469682cb084e00a4672824f1a8214a4650802f169a321c13088c90f821ef440387cd06e20f6c69983ad1a7218bc6838215051900f6165803d049203d466c84c908a612fc127872f19c21c3c602403d8596109c014803d00c6132425f83651a2203d412781bd0e5e34ac293870f0a1e0a2479388590f7a23241f98c80851327bc1448b1887e711645a684d518a6144c65843658596132c1b28c971ca224b440187bd0a12114c24a848f0b220fcc1d98d13169a040c63f43f388a61644213802900c6114c24a848f01ea093c0de81c91a3213f446480bb18fe2d341db43658a5a0b2c2138029007a018c26484bf01ea093c0de83f30e5e329c232870f0b52143c28a8b4d18ea23243e3878106ca17441ed862f19360eb464e451588b231144f780fd18ea1354645851383fa2c62287c4cb0a13116424a848f0a1604fc1d94427818e03421f9c2cb00c6031c263845308b203d41278685037a07242848b4d0a16164427e9119084e0eb41f9850da68623921f9c029092a125c1f9856925f90fce30f86471a860fcc64444278992131c22b8453092a123c1d8832b0b86190c2138d348a1701dc16d450981ea132c2298495091e0edc1d980bb09fa04fc2c844fd96220a24600430b831a319410a81fb18da4ba462e42cb86160b2c229810f81ea043a165c18d059513e665f8c6e87f70fec1f08d2d0e1e34421fdcc670e1e31c2165cc5b08ca31a210dc4cb098e116403b811b015e007a044c0f51b91018e07a808900c63fc4048808f1b91018e03184f901ea022401b80c708a6086c9c78091011e223c72882cb173614cc6138c5a8437018c27c84bf01ea123c04480370992114c24b872f043602440e7830b22be2d52185cca118e2064c68e421b811224bc2658495091e0ec401b821b0332046c9c1421b80c60294265848f011224bc01b8459271206540cc408981ea123c24a83b70a72115c22984bf043613e4031934508a602241658a65173a050c0c88c5a8437441435686e30b12086a165c30b19420b2c683430b859a0b64649408988a6394459b808883a3064c63040bb8c8a161497e4063928a03d40e8803d018e13242638457092a123c1fd83b7076651f42cf8539058e087c2d086850b860c2c08c80bb00c50c2e922845308ae1ab426484bf0e5e4d1427e84530616223a27ec43b0edd0fee24a848f125e0ec408e83fb012237221fdc495091e24bc1d8811d018e00f40659343294d0fce2d484cb097e23243e387810ba212ec07c81ff1eb9027e9a28d1919b22cdc68d8625013d031e06384f9098e12fc27e83fb018e03d424780bd02f217cc048938e818f131c25f84fd07f6092c1e880f507e6110c06381bd0a1214047f680bc8a13114c22c8497091e056c173817f075a094c3bb8ce71a42342c69d8505842a4ad2280c777031a31ca27ec459071252d41fac0f501790fce26384bf07e6093c1fa40bd8996132426384bf1b921114806819901ca02f2044c089154113e6020946a85df386471286d11c450b5e16b82dd026e0afc1e342d785de0b5c1e344f7a3f60e1c0ce44f185c24e72277cda10da2368a049ccfb1716347202dc05b0125018e24a845900c5075e246859b087a12c47ff8039129e075c9fd43518a22145c1a844e9843216743b2864e846f1d6411b4293926e114c25593650d961b14149832b1aad0f261ba9025118611c434683c904fd138e7d3834c8103020416443118dfe0c4226fd47704a1137694481c4890f009c24344db811a4f9226cc0f52199135e0ff8bec86ff0f5c1bf435186a20b04396449980ba049a1f7c0bb05710c961de80708483126430e40db84820fbc57f40d9a56a036c19280d887df0fbc5534233856a08ca031c063003d06e60dc8408897732dc65c870f195d03e626484c70976329468a407580ea363c6d880f91cf10a7e02b8194837f06fc12c41f983f2197a003c7bd0e620a7c15080070a0a08ea11ec5ab013208f226ac09d00ba007a269c04d0f6606ca262cc4309a512ee69b84d2896f0a6c16444a7808e2ef212ac04713d107e615a81f904a912960238c0a893f011c5b543079cf6188473f41e7860e079a213caaf0b2210c42138c1c893b017491044338c564ab204ac095085f10bc4f48433079510be218842f13d5025624e8275284e02545f94275885a09d44f5449d87962fc4a13842c888f187c223442d893a2fe421689e8893b10d421489e4888f50642148bee880b0f2ca0c8bf2829b053400f43c7808e05821e1c4490f450c469d183c281bf03d457940c38c7e394a055c933003d006e02382ab003602ac3a383d101860672055c2ab046e006e06f80c900362dac055893b0b62185c24085631d12325473840ab8036032418880ab0902000408b80a48623032400d80df080a43a406280a48187038430d80c30149006e06482ab0e7e1d1c22380df14d612740208045037e003c0e382b10eee09ec00d8311078d12763a382c8888f0aac21dc74703390f1e5de8b6b090a2f5c5ff8aa3068a0cf46f240df855610ec07483c72402037c24e873f0e8e067c2628446893b03a43cd93b3080912065eb833d1819) (ReplayFast.packedGroup 6 0xb9c15a84c908ae113425f870b0e5e0a04125824f0a8e00a40d7806919f6335467e8d07188233ac63283610a5a196c196809700560d043fe87fb0fb2201c43888470f7a001c15283730d0616bc2d68235025e04c423086b7097a097c12e909480d3018c00482e7099212fc397824b005206bc22b82810a8e1c2c0de82e1056a01a46728cdb19b2334c32d83610a5a0cb41a087fd0ff6211c00385ab05e232a49708ce280d31324031800905c20b9c25f872f049600a41278457050208640de80f50082031c0498069042a084c0fd8c47195e31746558cb1196a0eb40964069892e0c3401480f500d204242c4804f01b6023412b406981ea125424b848f076e0ec4376821b12f2250458b80b500d21b4463840938992018c00482e105ce12fc397824b0052093c22b8281043206f407a8497091e15742b186ed00d2085458a80930c52353416540699a2a0644636401780c606f407a800905c20b9c229849700d20c3400b8029049635046708d030136439497f8215042634dc96d8c548137005c014824b19c2018c0048d0305ce350424b82e100d20c340de80f508a6312469e809b25fe08541c78d368137005c014824b19c2018c0048d0305c201a424b830d037a03d4173848f0dda1624a558b89190a3154137821315e5005e031800905c201a417881c901ea0b9c15a80c7015e026c67d8d071a0633ac32d832d01760a84084877d1a0a1f0c00b40af99ca336c66c8cd319c2196c296832d049e001c1508c6110061df404b802b06e21f0c1ee823b19ce33742d28b868137018c00482e1092e01a40de82e700820ad4063848f0136346412780af0dda345410a8092815f08bc24b830d0996131c22c81090aba3dec057838101e5062e68e8453092e123c37681ad1a29026e6618343092e0c3417880f50082114c247809b19f233d4127818b0dda33cc0d6c21525fd062e1178497061a132c26384590212157467b8f7b0b5602bc1c081ac813703d42298459065a0b2c5ed8bd5000e09343f5815b02d20ca436786771fa234e46a08bdd02123f2c3a7406980c607240de80f500120b841738453013600a4034824f1a3235046708d0319ea0cb4165882317b62ed469b858905ea4bf497084ba8137018c0de80f500120b841258ce11a0633d404d857d196d026e24a848f25ea4b741db406980c606f407a800905c20b9c063809b00d233ec675832d25ea02ee05d8d0680d3031c031800905ce0b840de809b045e029407a8495092e123c03492f5076e0ec437692e7271a062c32582151a7506b66268c7b042632f2079cd1118ce314468d8c7f0056025c10981cd25e62dca034c0c700c6002417382e1037a026c11780a5056a339466d8cd919a6318432d802b065a06b408481ed25d64ba46718c790092312c079823d0f821f643c382a11d820c6403441ad80c6336400482e119a60cb41738ce501ea02ee2298497091e1bb4411409b81ea125c24780bb0dda05bc0c9809b19b1064e62f818b88a64ad497f8d1c82df125c24786ed08a633ec66a8d071a0233ac656832d03fe2c1c5868677161502ee11780a501ea042402783ad0176319466a8cfd1a0e33ac6568d05012e0d84296865b0b5606b43e381cc8177014c04d80bb02de317204dcca9013505be05d8cab196204b6659832d07ba2f4a05dc1fb2569014e66c8cfb18ce32bc68d8d1303f610ca027c099009e33646338caf18a2014c68d409998ca33546568c4f1a0a014e04b81fd13fd013e07a8053009e318a029c32d160a2ed465482f50426311a027ccd3189a32ac67b8107165500f660a92ff06362f02004c0bb19b2018c07a803d00123d0c05d82e3009e109c0148cd519a62a0c1968a8a809f02ec0174009817600246478cd9049e0742004c0bb19b200240148427005f0744647400980c600f405d8cd905c60ad422681af02de2d3466a8c8f187e336c6698ce118f204b40178361065a14a404c94a90f821f6440380090fb60a941b9837100a6013c17b865d08c6117c1ec818b230105be0b781c7032632620e3c4f90a520f844708db48177018c01e82e3056a116405d81c7005209245a6824f037a142c13083ad06ca325c6888c7f1a32344c017852911920f6c8b187c086cb018c01480f505c6031c1b2832d19de33d463d8cf107b6040c4f1436580c606f407a8b0513a60a0c5af4261849e03d45a6826106ca32746498c91065a0b2a1b2cb4d0a1a0c2c6778cf319ea32ac29185a90c5e135a185c0f5092a125c247832d0616320c16586da86170cb407a91a30f821f643bd87db06160b2c5ae8cac8617340417a8cb48597085458242619a2a33ec63f8d190c5e085413088c90f7a1f34146424980c600f417181c7005202ec0c68453092e318c6328ebd18b60cb407a81bd17aa2c140a1830b042a2a2c1868c6d00f64b620e3c18d084e3af40b7c18f18b502ee031818d0996132426384bf1e8602ec2138c6518b61314109816f01ea06f450f40bb80c600f4247849507660edc0e3818d18ce150c0de824f0176027c3db8d20838f13242658063007a0b8c0148f43031a131c25f81bd038e318c6328c5b098a0cb4109816f1439071e0318029038e06f407a803d05c63d0c247849507660edc2a180c708b2125c12780bb049232ec04e84d5003e0c3402482cb07e6084c1b28a1f02de327a1f9c0f5195a)))) (q (q (q (ReplayFast.packedGroup 6 0x90c12d815928f1004e0de803d005e536c062825105fa004c0068019018e2ca411383350cc6030c382927900be222a063c82d06a60a2a040c0811eee3e640de8225022e0942040c353222e0b241ac91fb0102067407492330562070c01783268183110c25583c906ea1614a2740bf808e2a8a05ec0470aa502ee0a9814c815f087c1c7409f81ea1dda04dc0c1037d0266053809d010d005639480150e55025e128896304b102566cf8d9b0c423672049c3850f25013e02782e9078d01f62d38bf080d312c4373935f0575018e0238b1280a73bbc4028ee2809f07a4162403d89ba00be2de85b1038900a60238964802f015c00f40098b7a193a003c0090e16001c0228453225a115c24b848f007a3dcc07a801707d21e441f283630052013c1d4802f24720b84376805302de1ddc0c98ce680a7114c22c856302b602343bb80951a6900be003804f0752114c01e8017070603d4004870b1d7a00bc0c68c650a0a31b2027c03d000e005c3c8802908a644b422b836307d20e0c7b980f500121c2c24a848f077204242ae85890132014c0278f4301b1013e24b82e1061a013a00bc00701ea114c89680bd000e005c1d48272802f001c00b8453225a11641c480f501362bf200bc007007a03d4004870b08a644b42a284c7092e12fc2478c8d07f211f41d1801724721bb43bb806900c60002034c45708a61a9c9e7403d80d203d401e80090e16001c229912d0a8a115c24b81bd0d5e3ecc03e822b074209cc5aa8ce51a82341c69986310b3e0be203ec4c708b212fc1d1807d07120fe2034c0f5007a0024385800708a644b42a284c708ae12fc247838307d206f423e83f706c61abc163837b045602445aa8ce51a72341c699863305f1018e3878d42807b03d4003821d008a00f49a281bd28d5005e2478179012e001a004c453000e44b42a284570012005c1d480f500d21abc35382e700c501a60038453075244b42a284c908ae125c07a806907a210ac01486e30d5a3d6c17381bd1e861edc97e85850aba027c18680db189e0fcc66a40178012001c0228453225a131c22c8495092e123c04983b9002e03d41e88d61169a1a141c480bf00520164157807b276e48e46db82b50d2e0e0406d8cfb192633ac1858cd4802f001c2298495091e024c1dc912d08b203d400b8389013701ec05e40178012001c2a2845708a61abc173912d012603d426384bf08fa3af4609802f031a005c63640938012114c003912d0746024c1738f4307e9024e00384591f42001c07a8453225a0e8c7a180bc80c73f1405e4017831a18cc635400988a6001c89684c9098e125c25f848f01261bb4004872f01ea005c57e806308fa1ddc69d8d431a8a339c368862f1879005e00b8093092e123c3768009099212fc39780f508a6001c89684c708b20e8c1fc8b4d071223fc02c807b061e026c609844b0de2195a04dc4c9097e1cbc24b848f0dda3b3406c8a7e8013002404d81bd02bd026e2298007225a0f9426483d501ea123c0498383092e1bb40048f7305c21402049c007091e002422b8453075213c40be8092812f114c049c3f5225901a6342824b191900f62298007017a44b200bc45908ae0acc004c453000e44b4264800907aa005c1f4824b07ca00a40348097007a340467d8ceb19fe0cb43198bea807b1254247800708a644b400b83e9001201a404b83b9092e1bb426483e508ae0d8c1ea80f5012602bc04d8563007a025469940af81ea06f404883f08137125c24786ed0325025e125802908a6001c896845706c60fdc1c183a902120b1c2ae804e8127125424b848f0dda0ee426d808f01b501a62298007225a005c1f2845706c613241ea80f50012011422c8495092e0c342ae81e51ee60bb403484db02b501a61448f28802f114c003912d09920f5407a8009098e125c25f848f00d2005c0498c8d29de11f43768b6f0eee34ec3688d448127125c07a8459018a0e2482a8b7113de0a0c58c406988a6001c89684c907aa03d467d8ceb012e018e07a8453000e44b42638497097e123c646847d0dda1ddc685401788a6001c89684c907aa03d400484c7092e12fc2478017191a53bc1fc847d0dda0e8c3bb8c5918e6041c4f7401788a6001c89684c907aa03d400483eb0d0a0314014801713de2f6c196811519e1005e2298007225a0fac26483d501ea002424b8d1d19da346468982bd0c62304c1e390e5037a00f2004c0070012114c89684c901ea0f5466c8cd319c2092c034400999aa171407a84c9097e1cbc0038cd919a6002404b8c8c8013339424b848f0dda337c3688c14800f031c031800905ce0b8407a8007002e024c66d8cd919a62f245fa83e118c2025e342806980d200a2049c0c700c6002417382e1000e005c04b85c5099612fc049809b042a084c0fd80f9097615745c48b0318ad026e0498007002e018c0de80f500120b8417380c708a6125c58785cf07f62c5434290e500524bfc5828d1d065a33e2049c0c700c6002417382e1037a001c00b809701ea026c3428029163203d410a821317ea02bc0498cef19e631341ed83ad19e102be688818b18a20f6c1d68d12813717145fa8b19042a084c04d8c691a52314c1d683de81370f6c1f08c6b18da0eb4621409781ea33ec67e8d0719d61c3c04980290d0a31941f08bf4812703d4034c32d17b5001e031800905c2) (ReplayFast.packedGroup 6 0x11c0d481151d0900d670e80311bce00b401080291aee3afc01f85f71dde3b9c2928549240e5282018cebf00963bbc01887a7038a00a46bb8035004200fc02b8d4f032a395409581371d5a0bd474281dd0f6a01243eb84fe8063012c77780291aee008475f803f1eea353c72a83c7006a3afc010803105ca3ab45a88e848063015c16e8030809700840148d771d7e00fc7748e1d0a4a15243139207009306dc70e403f80ae387424182cf1bce00d409b8031832a005c04340299d0a03d47748113004f001412a402581ea00144cf40219c3a36f4742826f004235dc10480251dd2100c3158bc70fa21f343d5882f0c064aaa012cdbd1d0a00846bb80fd1c3a0824012804b004e05a403387850f52008a013cdbd1d0a00846bb80fd000a09b40144023842206ac77783a11dc5008601180210c3e09640e280a11b7a3a141378e1d000a01bc777820b0ab200c4771402384b207147428dbd0bee001477481030806008c20d80f513c9008e050800523c5008612c81c501423a146de85f7000a00847748103080618ac4fc841b23c5008674285f70042008c11080c701ea009a018ce610355009e6de800501fe27aa011c02103e209640e280a11d0a36f470e80051caa014473387b50f5206ac2ac8ee280433a146de8e1d0bee00141d68eef018e082c7244019841a3afa002c019000a00841128021007e0062010c01903e200846de80271dea001472a92c30f6a1efc0188fc11cd9001607a8023004236f474280271dea09bc0028b6c804700846de80231aee012c00c81f11d0a009c77a826f01e218ac0638ee9043e38740e282591d7e009405083a101ea3b8c0b8853114a2019c89b878500f21ea40dd82b506ba120a011c019043a00fa00cc0211b7a3a140138ef504de00140118eef018e006457b40239d0a012472a8023009a35dc0108dbd1d0a009c77a826f000a2bdc3158ee9023a096401880a4809b00846de8e85004e3bd413781fd01bd01260108dbd1d0a009c77a826f000a34642ae8fcd069e35dc70e820901bd00fe0e28259014200842714031804236f474280271dea09bc9618f750f9a1a147c78d96805703d458a4027807a009c72a8563171200140108127087e186421d8ef8804f3a140108dbd004e00ac70e8477004a00c46bb803b87523b8a015c0211b7a3a1413380f1005635dc08f81fd0d0a140c736402b804e001468c8223075e38ac0ec8ef8804f3bbc74280211b7a2d747ba87cd03fe099c95f4021800a03c4742802b023604646bb80a51df200845b3806d17a2104487485471dde3b7c72a8217009a09940ef40218056046c6bb81191b2e008412c8e85000a03c468c8ef5004e031c1a78e5504da07f402682690f0500ae774802701763bbc742862b1dea3be407a800500563da407482c9013624c2015ce850b424abc75f8e5503f6018a013c3cd000b1124013800500764b649678650804f00ac77180271aee001402e8dbd00d601bc77c8eef0c8e04bc742402b804e35dc05c8eef1d0a085c0158005007603240788d191d7e00fc02480610892013c06e8e1c809f4864896403f807e4bb42248650807f00fc06881c50142007c16b8f450a82013c8588449095611b407a82a7027207e43288567056d03467b9912d05b6112409684ab04d502e6002803b25b201bc035c0270932001202cc2131d7d00ae0138005007611240158eef2956048a015c56b000a00ec0158dbd255e1942015c121004f1124013800500b200ec96c8650804f001402c803b259d006610a8ebe800b187c0788e55003235dc0028ee307523bbc742802b022e009a015ce55003235dc0028ee307520e8c3288eef1d0a07fc2a6861f01e2029494f8f771b79001672a80051dde00646bb803b01923a140ff802b1b7a045c08d8d971dd20f7407a8b0e805707fc291854d0c3e2d744f387b8800b395400c8d770c3e03c40028e1d1d0a09640f981171b7a099c96681aa800b01bc72a80191aee187c0788e85000a365c08b86851b7a36bc7368ebf03f6435c14640059dd2187c1ee802b1df2190c77a8005004707ec75f400584d202e414780051d4e1f4200cc2010076032430f80f100460062013cf4b1b79008e0268027004a008c0108ee31c3a379c6cb8f7305c2034475f8ead1cda3a1417a825d280d0066026803b0c3e03c4035878b0ffe0534777848708aa081400c8ee31c3a14840228ef71b6e519a0a6c0f11df2190c77a84d31d0901be3268ef880770f0c2cf8e850c3e03c40f882950fa21e1c429814d037a0f1c777803b1aee15fc03783231d7d00ee08e8117043a00ea0a6ce8503e2187c0788e1d038a0964050859f1dde14947bc80251aee0d3408b8fa6825f215477a409d825e2e5a01dc03b1dd100ce07a84a4802f00cc04e8016826703d412a41318c9e0f340988f0d1e16189474c41319e1e3a74310862f1d4104be19f813281bb009406e412d89264522004c0090149042676e82d91bc5041e3ad872881f352f426390f281e7011c5f840d98d1a1a7c13f403b9d0a3bbc6de803b1ca9031e7428eef0c523bd205dc62d0c663a1203cc0bb095e01e2061c2470c361f7a040c275085a0f2a02fc0f5017d00be5b5845d17ad006602687b303c1004e04081bd29b61af4017803d0026017c00c8fa90d2e26b423f845a80bf1d7c3048376803300bc9499191271a)) (q (ReplayFast.packedGroup 6 0x1a5406c81370252038209bc4ab08a64f52070cec51c32378c16a83c680c312ac91782bf047e068c0b0405b875200e42a28007225a0e8c6ad84ab073604dc1f3821901c2016c0308075025204961758fa280eb1a541ca40618266093c03a8219079a01847658ed11cf21c74390862928223b3c78b841480c3086401b405b8266093c0de805b2706018403a40e1826e092c127912d007215146ad83a3011e01dc7c384df28220ae40708124826f44b42a28039026e02240478077039e174c16d4137a25a00e42a283a3014a022404781cf0ba60a7c092412f827210a421280fc823f13bc6ca411d9b223a541f08e8a816f0a740a440a189461e54234400980121d9410c8999023e028405b813f29fd02de00487650d2e4edc01690df007a047483e40a18012086408f86970eca04bc27680b7086e4edc01680a123c6437a05bc765016e0222097c765023e1a4c1a8835f0111047e3b283fc822304443a2839c820303dc1e640ab9f5602aa07fc49508ae0b1c1dc40fb825e03f421280f081eb1bfc39740f384260602061c11f01f604ca030c35700c20bac06d40b980ee3e9c16d40699f4e0ed2031c6c1297900de09b80fd01e610d407f403580c60f340a38047006a04041e3803700661adc16f831710de2bb41a3923701be013449584a9233500d61e680470186013c0a38449017a01a4576803501b602e4096886081731d6c2ef80b880d300b41e38037029e0ce414c8e4303ce3a8a01ac59b0ebe37b435e84b129d600d434d80690a220df205cc75b043202e432940c3896e0f3200cc6c906a6045400d912309a2062485180c30032027a002c0f5000900be07a802e817b03d405e414781ea129a06dc0f501b504ee07a8146803703d400d413981ea101209bc0f5085d04be07a8446810303d4040412d81ea1202095c0f505f104a607a83f0824f03d40ba412381ea14aa090c0f5169d046e07a8552823303d43aa411581ea2c7a089c0f51ed1044607a89a8821b03d433a410b81ea16ea084c0f51625041e07a891a820703d448c40ff81ea2fca07ec0f517e103ce07a89e281e303d45fc40df81ea2a8a06ec0f517ad034e07a877081a303d43b940cf81ea1dd2066c0f506a9032607a8c0e818f03d45de407b8456080c01640559aa208a4016400980f602243b282190e5205444cc8259014a00247f882230af60662004c2190eca054402a8037018e167427480090481031e10c82590eca0544394869500f6057434983c7039e003c7af823880f70324066821902a2031c3b28729006e3fc404381d71e4201ec6d584d8819b031c25a876504321ca434a81510b0600b40bb92391a4e07ac0fa40c9818e1d9410c87290d26054412c9239039e003c13d40c784321d942ce800906bd02fe07a8047181d02ee15d888281733f3c23c40a789821334396409d8dba0d5c2a282d6813343c4067407d889e059483d894a80db03d403640798c1a534a037c0f502d23722036c4a7063a02fa035c04d067a018a033c0f5009e1bfc851802d29d202f41428e3c804b03d4012406381ea011c5eb40618a7e17c202ec2991c7d0166248831080af0efc207405588821d9410c80cd20f9014e07a816280a32b1c01b404f81ea127a026c0f50909012e07a8cd9272e02f4719404981ea015201fc109059a0bca01bc0370ebe1af48b9860522761bac2ce863f01a500ee07a807d08621de201bc037078e1d7c25684b501ea057404e89031bd500de10c8fe5020d00d66f686090c0a0aea018c5c504b100b607a806280570ea41d08128805303d407940279e9e021a012c04717f1008e25885891f5d008646d84e1122900661e881c4800b011c2538b6b068a2f5a001c0f5004e3a1401180031dea009477c8647000a47941e980291c3a071412c801900da36ec1f581f7004100a60128e8500063bd40148dbb1aee1a1475d4029804a00140018ef51df2191c8f280a507d6259c72a8e8517a23b7c736825f07a600a402980348053009474283ad022235da012c85d1d09008e07f8dbc8043237c77140198ac6259c5b380868007008c77480031b2e043407a80268007008c774802100061a147428e6d0c5600646de8103257100660018e850d0a39b413180231dd218ac01085f7004a35dc00c8eef0ca200ac10e8ebf0052395200cc0030046088c00c402580063a143428e6d04c6008c77481130049008e01180f51aee3a140888026804703d4011402987161f3459840238052395474280231cda16ac2fb83ad07463bbc0638ee30a46135a011c02900463952014c003000a346410e88e509663dfa011c0030d0a365c7428269000a042c4cf40219d0a07c40108d771d7e08540fd8eef25b63952010c0591d0900660018005006e4e0c00b84b30bee346429c8ba5073e0ea42ad814b0936526c5a181a702765164332827e800738740148021003235dc1d680031ddd008612c81c51d0a00a401080051a3203d40118e55005a005c6bb811104a900b68fd8fa5005a47d41f68f108047008c0188d7680473a140148e1d03663ec4011403180423a1412c80311dbe02640e28029000a346401683ed23c500c61a18031006b35dc8fd801680630444595402d814e065c18a40299c3a3afc01482071d0900a601080291aee3afc01f8e1d0062379c0168035009206ec298803a80933ba43d687a51da6) (ReplayFast.packedGroup 6 0xeec0b2803309521adc00283030fc61f9c40985810f3211a41b58917076e10fc24780f1015a015a00ec00d0c3e002c04f86ff0066003c2bb802d0ad600a40a386b7008e00740de906d10de009c31c8003050e0714099808f15da114406f806d03a6059478e866b0e5e42d42608e0f20560d0c0898fa501e20c0c06e8d3f1d6e0efc3f18183065e01c2013c047001a1bfc836886f001600cc2bb802d037a0ad42b9856d0ad600a40838103028e187c2e4862f0046037c78e866b0cde1cbc28384c10f4e5024044808f08a240ac0e290e91c0d008e00580330aee464c016401d813e1bfc0198047078e508c43784ab09d61cbc3358f1d00be0244576912508de416a007c00b0066011c0a3861f078a18ec02f8287024212cc8988132801b003401484e5028e02fc444889d10d6226c3f28831113216040058033016600b41a585fd0c3e003c259809102762bb440093cd026600dc087813d050e18ec25093d108d1003e01986b7008e037c036816505fe3c741e2830103a615ac00783c705860072007c089011e1142006c147017e222444d8831113216040058033016600b4023919301be3c743359025021e2bac4a5804d01120dac20c400b808e051c00580bf001a042400780ec801b051c00580bf111222641a586b90019004e0d080de801f035426c400d8b02204c05f8047001a536c04780df001e00a41828445079e043a007d0ef01e2023c2d0861f07a61394212911f077e0e14203836b1e760f8c05885c50022005412c400d801e04ca005c00b02660034007d4f5009100360058133050e12c4023804b025a1d64033400b8962011c0a3800b011a536c19b81cb01ba521405e83c706720172005c05b00163ea4054804d008e03c4014865901b9002e02380df00b603c42ff886f001610842228029001a023c2d0800f080e0e1479a81351031003e1df84e106d644b44a58825102a3cec1f180b10061003602380f1005202f40a380df02120c6400684b101ba196489c804c8017011c06f886f028613840a381650016042405e8319001e004c006d2f50019004e258949d076201941b580a0801f02f40238f9f001b39343ac812d1c85002e0a3804700b603c42ff800b01be21bc0a184a309e6023c2d094cd110a008c1c283bb06d6252c03e881f0fe2205c006801323ea003c14b82fb1f4e035406e9179297e00a411b804c8027168425886bd02ba268437780131d921d64096400f8c3e373c6e98dcd0c5a31f46e8400d811e4034055400b808e037c437814300b603c4258861f001a003c0418077070a002c2d0888529f60dac01480fb12964ef479a400b8016008c0f7800f008e037c4378143021202f418c8dcb27de01040b38c7d004d01de005802303de011c07884b1299a08c468b80bd1b9a0de4097405b8d7a011607480f8805719ac33b804d09da0f4407a4015a25a12ac2a2800700ee0e6400a8f870d1a1a54351859f0b1a0a0413f82d3052200ac342849b008a133c2e18743019d01160228077002a3e1c2cf821f0b1a44b434682810a8a09fc351869505a60a4401586851ab6016c1d083990956001c24d85b90daa01ec051810d0559028e34283090252028c07d83cc81470c247238e691d4a09c4763407ba25a12ac1cc80070216126a015d12d002a1a5403b8f870b3e15142c682910d4601146ad82d3000e00e41cc805b0956126c06786c9025244b4255802b0185005603b80450a8a356c89680151ee616842cf858d05220b0439783e70172001c1d24015a25a01142a28d5b282201dc255800705c20054397807b06da16241bf407b8e5e08640de941c802b005403b85450e061bfc38082c1065616240674015837a44b4255802d00ee0e8402285451ab600542fc83fd015e38ac1e6914701f63a4c76881fb1cbd01de89684ab008a15146ad803900ee01ec14880a30e52086405281bd079a00cc01685771dae03cc74c40a5a25a12ac0038f730ace08aa051c545225a01ec14880451ab612ac03b805b00723e1c351822b03ca158c094813104323b6c1e6407b8a8a44b40228d5b095601dc02d8007007201ec35187210e3602dc7d780d9014a028c88180db1d9a038432883cc81b712ac051910301b603860c385b881b7194407b812a814b02942de8651020102de01c807b1f0e44b42a280451ab612ac02d8007072e126c11587210d4612ac03b856501b202dc1a387430d9204a41e68e7d060e18943178ed4818704cc0a28104816f08ac38d87210956033c49b8449028a030c6aa80a480f7151489680451ab612ac03b8039016e036c39782c10aca01ea06dc3e7043202e614e80ce816f00e4022912d0a8a356c02d9411016e02e42558faf06fe0b8491740b9866644b205bc4ab00ee1cbc37f82c11f5e033c224808880ef1a541b686ec80eb049c1e640618d8e126a02dd12d095605fc01cc03900b601842a2912d1ab6412404881e280c3016c0308f45074e05ea030c05b075201841f383d704321ec422984af011a02441d1802d00ea00cc01b807705de3b441078f0480ef02dc067406180b600e404681b080b701dc02d81170171016e02d806104b101de030805b007206c2030c7b100c20e6c1d183a9024a12ac1eb83e700ea00cc3ea82190112023c03b83cd005a036c15c857701c603ec765406180720f5c6ad87b107ce016c03087211e8a))) (q (q (ReplayFast.packedGroup 6 0xf1c24593e102a900160068147000203240078003038200a422180910b3e3d941dd822a8003000c0a3800f00a200cc25980010132110c009886f0c0a508c1e380050122167c07f82af24421002002c003001e01440198001013221bc857804d028e1adc0104001802a003400080350266035c0a383ff000600a401d91df103a1f2c8c9802d000a431200ac0030bee464c00080350266000c0078147002600a405a800d01ae0ffc08d80150eb653a46c5921b1b5900560008035026600b408d8003001e051c0098029016a00341ff80d709660144019804d002a21bc2299397025a36a490d8d84802b0c6c35b80148027014401986b7215e0264026886f00260086016831b002b26ac06e40138b3e112a008c6012709003e00083cc801b00041e6800d004a051c0018e41005a07541c6843d126e12cc05f80730d720d2c0998283001e00a400880b50066166c246949d01d64b7422c8e5b093602746c5400fa84e003c2fb874880231b3c0018e41005a01cc0998283017e011c0ea838d087a24dc2598029016a004400a832b25ea115c86880132936360200acd5700724652009c21920f2446430584c1099a0b443974011805a0c6c36782830696075402680d321ba21bc22993971c79003600184b30002009421e838d284a2de44218e410982131c0169397028e075401a80290266526c18980b500d63612001c003000202fc01a80888007011c00084f5079a000c0a3805f004a059435c834b009204cc074800d009a002410c8033024612a4008889b0e761cdc2fb84b9251e10742b580928023000439983cd0432110407487e5207a00b404d80cd030900360018025009204cc07480010e660f341c9814706961ae402f8165008e08cc8978245078e226c01688310f2e1f9421c8033024609dc2548f1d078a0c040e9866b0ad64362001c05f008e031c30080010e660f3435c834b0e76226c41887e5207a00b4001804d0432002401981a11e3a0f1417f81330cd615ac0e987290372470c047801500a9002e15584088007000439983cd0006011c11983c70696180435c873b11361f9481e802d001600a470284670265002e91b80888007011c37a834b0c021ae439d889b0fca40f401688990b02000c2ce886f089e128c4a5911d06d60e140058029088611ca005ce05238604ca001c033111e0c740b64001828e187c023800b00660034000800300262bb400840138cd600ac812886e8023011c06f8165006612a403684451e3a21e444085810f32055c43784ab1faa0dd4812813d02e6019406e90bd0b7e0c7c02640038112011c06e84b3224e000a007c0d501ae3ccc012400382660a1c000800d028e002c01986b7008e187c0848577009604b419c86ff07a205841ea906d0cd6063c0104001801600cc02381470002219c43487e11062000c037805f000a464c3938108800700040058147001e0d6c2fb88691062219c40b80290066011c07880fb1e6a122423d90a7005a000c576805e8007023c434883110ce1f841e2856b008e03740028aef05fe000c0b0400f800221a44188867102e1f84014800b0066011c0a3908301e203ec2ff8f35091211ec85380dd000a00b4577808f02c22bb406f83c505fe15ac001c1d308a1000600085f70bfe009484180010bfe0094006800b008e187c0998037050e000c04480330c3e003c008863d0aee04b4016809100a5003e9b2845309560e34030847109d60a44a01874509ed000e0148133016a0a1c30f8037000217dc2ff8025071a3ce40058033008e051c437942302c2022400780030021003e259863d0ad615dc0168f1f010a4f3429e80cb1e8a047a001c133008e004c31085c5008e21bc0148133016a0a1c2fb800d0bfe00941c68f3909ca051c00580330d6e12cc00780030072478c08e400f8dfe011c019886f284605841c6861f001e107c79884c1098e133c0538111033d003e259838d001e126c22c801da34e0e1a007c0330d6e187c363800f0cd63f24010813d2799003e85a87290e8a066a001c6210b8a1bfc1c685f7076e3ffc1b591550cd61ca439784bf0982126c20f8745093a24e404a82791b11000630f8001026600dc143863b0342008c02f4001800221e42c0800d008e000c3358aed01be055c007886f01d20e3472e84530956039c3a6849a8007000443b88170052002c023861f06b603c407d91df1e6a03541c28003001e017c0cc84b30996126c085819c801f03ec0008877102e00a402380f11e6a12248ef87e1028e002c01986b7063a003c0028302801f074c05e8267011e18ec2b5822a8007035402380dd0cb2013419881988003187c000803706b603ea000c00d001600cc02381470c3e003c2b58577005a0074000800326ce1ca4275866b10de3c74a11805f02c212cc048808515da1a847c191248007187c008812d000500060058033001e15dc016856b001a011c0a3861f0b8a18e41438133011e000457680df1e3a19ac0138451025a076c2fc8563205631f2013c66b00660f1c01f8f5704561d2c416401d801600cc0078577005a15ac00681470c3e00742e28639050e04cc576808f013e0f5c1f3829d0e4a1c8437f8033008e037c0368f1d004e21bc22984ab1096409c870901f0086005443d83ef012d009e047809f07ce1c9437f802909ca00cc0239423028605840de845103a6) (ReplayFast.packedGroup 5 0x2c1e6800d0066027c00780bf0bfa43f444c90531ffa001409980dd025a00bc0c18a5b1df613eca238029003608bc2e280c5010d00160008003008e03c4005800d001e02fc019804d079a17f487e889d10d61bd444c8005050e225c014816b284e12ac1ba8b4910f9003e04f94b8801b00043608003008e03c40228047025a0004360800b079a000c0788133050e12c466c90d080170134023800301e2000403c8233078e02fc37a8293001622640068033005e43d2006c43d126e1b04258859b0176105c868400b809a1bd427380471ffa00140968012800b3ff4023886f009a00cc096822c800700040018133000a002c006800f0686011c05f860101ba1be4a6883c1113200a42c08ffd07ca0044026812d09ce004c0198089013208b443740138d82218a008c00909da1cbc06080330cd621bc250815709c211ac9ec80de801f0674005800307fe02fc3008047000a04cc0cd8fd7099e037401780ef0df253441e08899005216041f2844308262d0c437836b129652d406f400d89a2133437984c300160014001813307fe066c1a18199290e011c05f929707822264014858107ca110c23e8413034e005c437836b12963d0406f400580020ffc0018081001601d430c8133079a0a1c750810d019e001406b81a50092032409d82a30d2e094c433917480170004364800302660ffc005835322463f5c26580ef203e12cc024400b926a0002002c00307fe000402383cd0bfe04b400286c929720d4c891809f1fae067426584b1203e03ba001c04700060f34005800d009a037400780c9019e15bc07e83d109da031405394ee801f0374006804d001600cc00183ff00021b2437f801906a6016408a805f036a29ac00783c702820ce400888db02ba1ab433e8de88023114c27583911f4612ac6fa85610312061c7a78c7d003e0b6c91e8086801f0ffc001800100160454535800d009a1bfc364800f11b60dbc1b3400f80020d4c8ff800d009a000402c805f0286002c01984a907fe000c08a8a6b036a006407e83cd22f220642c083ab0cd6436c19085631651003606e870b0016000c1e685ff07fe000419e8659000a006407e400b80060f342ff83ff00020374005804d025a196400280fd06a6448ca6282c8801700044d680c915da017c00183cd0ade0d24523813b01fa226413e8697018a1604437916f0815001630c80d11df5000e001800106a612da001c047017e112400580fd09ca0a6c06e802f03061be420680d526ea01a2000c047028e0034001800101920d2c008889d0f92001401685c715da04ca002c0010006051c002813329b6022c26c900d0066039403f886f2846)) (q (ReplayFast.packedGroup 3 0x2c007813a800f04ec008800d017e0f34023800101ba45b444e886b001604cc14385fd000603c47998037230a18e42e28089232600b42bb803d0066001c0314011808e0004005800301e2003e04491990039003605f83cd008e00042fe800b02660a1c00180f11d42338c067810d2979002e001804701e2420c0008005008e000c07880e901ba0034154800b079a0e4c303847504fd00360238369078d002e0238001000603c4074802f01ba02fc2fb94d11132001400580330d8203e2005c0e90c3e02fc02380dd0df2060c21180fd09ea1b3c067800b05d64d94815832510dd002e4cc8198800b011c000804d09ce) (q (ReplayFast.packedGroup 2 0xcc437860f00120f1c843867d0b0221e49e3802d01122df4259809108ae31dc1639224801301e436489ad06a60464308860f05520cec14090b52245001e0028003008e03c405f84f50016001c00480330d6a04ec06e81830df245f444c800d01124124437844f09c2203c1de9118801b011c000800301e2) (ReplayFast.packedGroup 0 0x13c0238001000603c4002800700f21b241a989ad079a4d941c68e5d0232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29357 : (runProg 6 (evenMask 217) (s29357,get4 s29357 0) p29357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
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
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h64 h75 h78 h79 h81 h87 h88 h92 h93 h94 h100 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z4892,Z997,Z997⟩,⟨Z2000,(R Z5775 u32 32),Z2000,Z2000⟩,⟨Z2807,(R (R Z7424 u88 88) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z179,Z3863,Z179,Z179⟩,⟨Z1174,(R Z4997 u112 112),Z1174,Z1174⟩,⟨(R u43 Z2216 43),Z6142,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2965,(R (R (R Z7651 u64 64) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z362 16),(R Z4412 u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1383,(R Z5358 u112 112),Z1383,Z1383⟩,⟨(R u49 Z2495 49),(R Z6550 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3137 109),Z7833,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z618,Z4797,Z618,Z618⟩,⟨Z1775,(R (R Z5578 u87 87) u112 112),Z1775,Z1775⟩,⟨(R Z2654 u36 36),(R Z6947 u88 88),(R Z2654 u36 36),(R Z2654 u36 36)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z4944,Z1025,Z1025⟩,⟨Z2049,(R Z5845 u112 112),Z2049,Z2049⟩,⟨Z2841,(R (R Z7460 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1276,(R Z5015 u32 32),Z1276,Z1276⟩,⟨(R u43 Z2245 43),Z6226,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2990,(R (R Z7686 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z401 u80 80),(R Z4575 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1428,(R Z5408 u112 112),Z1428,Z1428⟩,⟨(R u49 Z2524 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3195⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4818 u87 87),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u100 Z1875 100),(R Z5613 u32 32),(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨(R u100 Z2674 100),Z7027,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z4961 u22 22) u112 112),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2085,(R Z5915 u92 92),Z2085,Z2085⟩,⟨Z2869,Z7519,Z2869,Z2869⟩⟩,⟨⟨Z285,Z4040,Z285,Z285⟩,⟨Z1313,Z5039,Z1313,Z1313⟩,⟨(R u109 Z2315 109),(R Z6414 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3035 107),(R (R Z7738 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4704 u112 112),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R Z5500 u22 22) u112 112),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u113 Z2556 113),Z6694,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3241⟩,⟨⟨Z922,Z4837,Z922,Z922⟩,⟨(R u45 Z1898 45),(R Z5670 u32 32),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z4979,Z1151,Z1151⟩,⟨Z2172,(R Z6054 u88 88),Z2172,Z2172⟩,⟨(R u113 Z2924 113),(R (R Z7569 u88 88) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4112,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5055,Z1341,Z1341⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6478 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3083,(R (R Z7775 u64 64) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),Z4744,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5537 u87 87) u93 93) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3297⟩,⟨⟨Z960,(R Z4858 u93 93),Z960,Z960⟩,⟨Z1962,(R (R Z5738 u93 93) u112 112),Z1962,Z1962⟩,⟨Z2773,(R Z7255 u92 92),Z2773,Z2773⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z4896 u112 112),Z1001,Z1001⟩,⟨Z2020,(R (R Z5779 u32 32) u112 112),Z2020,Z2020⟩,⟨Z2818,(R (R Z7433 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1220,Z5001,Z1220,Z1220⟩,⟨(R u43 Z2223 43),(R Z6166 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2975,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z366,(R Z4476 u32 32),Z366,Z366⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5368 u93 93) u112 112),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2506 113),(R (R Z6565 u64 64) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3153 u93 93),Z7843,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z4803 u22 22) u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u43 Z1802 43),(R Z5584 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u100 Z2662 100),Z6954,(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4948,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2057,(R Z5854 u112 112),Z2057,Z2057⟩,⟨Z2847,(R Z7491 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z233 65),(R Z3996 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1284,(R Z5019 u32 32),Z1284,Z1284⟩,⟨(R u43 Z2252 43),(R Z6354 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2994,(R (R Z7696 u64 64) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4636,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1436 u32 32),(R (R (R Z5426 u22 22) u87 87) u112 112),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u49 Z2528 49),Z6634,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R Z4823 u87 87),(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨(R u100 Z1879 100),(R Z5633 u112 112),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨(R u49 Z2688 49),(R Z7086 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1127,(R Z4965 u22 22),Z1127,Z1127⟩,⟨(R u100 Z2094 100),Z5978,(R u100 Z2094 100),(R u100 Z2094 100)⟩,⟨Z2877,(R Z7526 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z294 u78 78),(R Z4068 u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1318,Z5043,Z1318,Z1318⟩,⟨(R u109 Z2323 109),Z6430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),(R Z7745 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u14 Z478 14),Z4720,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1587,(R (R Z5510 u87 87) u93 93),Z1587,Z1587⟩,⟨(R u49 Z2576 49),(R Z6719 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3250⟩,⟨⟨Z927,(R Z4844 u112 112),Z927,Z927⟩,⟨(R u109 Z1924 109),(R Z5698 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2737,Z7200,Z2737,Z2737⟩,Z3540⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3828,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1155,Z4984,Z1155,Z1155⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z2942,(R Z7591 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5316 u22 22) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2360 109),(R Z6493 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3100 u92 92),(R Z7783 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z565,Z4748,Z565,Z565⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5545 u32 32) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R (R Z6820 u88 88) u94 94),Z2626,Z2626⟩,Z3305⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4863 u32 32) u112 112),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1981,(R (R Z5746 u93 93) u112 112),Z1981,Z1981⟩,⟨Z2777,(R Z7263 u94 94),Z2777,Z2777⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z4901,Z1005,Z1005⟩,⟨Z2032,(R Z5783 u32 32),Z2032,Z2032⟩,⟨Z2830,(R Z7443 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u100 Z187 100),Z3878,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1225 u22 22) u32 32),(R Z5006 u93 93),(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨(R u107 Z2228 107),Z6190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2982,(R Z7675 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4536 u93 93) u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1412 u75 75),(R Z5376 u32 32),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u113 Z2511 113),(R Z6574 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4809 u22 22),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z5588 u32 32),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u100 Z2666 100),(R Z6977 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R (R Z4952 u22 22) u87 87),Z1056,Z1056⟩,⟨Z2064,(R Z5863 u112 112),Z2064,Z2064⟩,⟨Z2856,(R (R Z7502 u88 88) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z247,(R Z4009 u32 32),Z247,Z247⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5031 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6374,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z2998,(R Z7703 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z423 1),(R Z4673 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1477,(R Z5451 u22 22),Z1477,Z1477⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4827 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1884 100),(R Z5645 u112 112),(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨(R u113 Z2708 113),(R (R Z7108 u88 88) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4969 u32 32) u87 87),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5994 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2889 u88 88),(R Z7532 u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4081 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R Z5047 u112 112),Z1322,Z1322⟩,⟨(R u109 Z2327 109),(R Z6446 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,(R (R Z7758 u64 64) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z499,Z4735,Z499,Z499⟩,⟨(R u79 Z1608 79),(R Z5518 u87 87),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2590 49),Z6779,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z934 u81 81),Z4848,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1939,Z5707,Z1939,Z1939⟩,⟨(R Z2756 u22 22),Z7211,(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3547⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3845,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1159,Z4988,Z1159,Z1159⟩,⟨Z2202,Z6094,Z2202,Z2202⟩,⟨Z2950,(R (R Z7604 u64 64) u94 94),Z2950,Z2950⟩⟩,⟨⟨Z353,(R (R Z4352 u22 22) u112 112),Z353,Z353⟩,⟨Z1360,(R Z5326 u22 22),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6510,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3104 u92 92),(R Z7788 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4785 u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1754 u36 36),(R (R Z5549 u32 32) u87 87),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2637,(R Z6843 u92 92),Z2637,Z2637⟩,(R Z3313 u112 112)⟩,⟨⟨Z989,(R Z4867 u32 32),Z989,Z989⟩,⟨Z1988,(R (R Z5763 u32 32) u112 112),Z1988,Z1988⟩,⟨Z2781,(R Z7271 u64 64),Z2781,Z2781⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z4938 u87 87),Z1009,Z1009⟩,⟨(R Z2044 u111 111),(R Z5830 u112 112),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2837 u87 87),(R (R Z7452 u64 64) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1255,(R Z5010 u93 93),Z1255,Z1255⟩,⟨(R u107 Z2238 107),Z6206,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,(R (R Z7681 u64 64) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z383,(R (R Z4569 u32 32) u112 112),Z383,Z383⟩,⟨Z1421,(R Z5380 u32 32),Z1421,Z1421⟩,⟨(R u113 Z2516 113),(R Z6586 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R Z4813 u87 87),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1866 100),(R (R Z5603 u93 93) u112 112),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2670 100),(R (R Z7008 u64 64) u94 94),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1065 u22 22),(R (R Z4956 u22 22) u32 32),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2078,(R Z5867 u112 112),Z2078,Z2078⟩,⟨(R Z2864 u64 64),(R Z7509 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z4024,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1309,Z5035,Z1309,Z1309⟩,⟨(R u45 Z2307 45),Z6394,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),(R Z7732 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z449 65),Z4684,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u14 Z1525 14),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z906 u22 22),(R Z4833 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u100 Z1888 100),(R Z5661 u93 93),(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨(R u113 Z2718 113),(R Z7131 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),(R Z4975 u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6026 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R Z7538 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z316,Z4096,Z316,Z316⟩,⟨Z1326,Z5051,Z1326,Z1326⟩,⟨(R u45 Z2332 45),(R (R Z6458 u88 88) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),(R Z7763 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4739,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R Z5527 u87 87) u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2603 113),(R Z6792 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3291⟩,⟨⟨Z945,(R (R Z4854 u93 93) u112 112),Z945,Z945⟩,⟨Z1949,(R (R Z5714 u32 32) u93 93),Z1949,Z1949⟩,⟨Z2768,Z7246,Z2768,Z2768⟩,Z3557⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1166,(R Z4992 u32 32),Z1166,Z1166⟩,⟨(R u43 Z2210 43),(R Z6122 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2959,(R (R Z7646 u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z357,(R (R Z4401 u87 87) u112 112),Z357,Z357⟩,⟨Z1371,(R Z5342 u32 32),Z1371,Z1371⟩,⟨(R Z2456 u64 64),Z6526,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3121 45),(R (R Z7793 u64 64) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R Z4789 u32 32),(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,⟨(R u100 Z1770 100),(R (R Z5572 u87 87) u112 112),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨Z2650,(R (R Z6855 u64 64) u94 94),Z2650,Z2650⟩,Z3321⟩,⟨⟨Z993,Z4885,Z993,Z993⟩,⟨Z1993,(R (R Z5769 u32 32) u112 112),Z1993,Z1993⟩,⟨Z2792,(R Z7402 u94 94),Z2792,Z2792⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,Z4893,Z998,Z998⟩,⟨Z2006,(R Z5776 u32 32),Z2006,Z2006⟩,⟨Z2810,(R (R Z7425 u88 88) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u100 Z180 100),Z3866,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1207,Z4998,Z1207,Z1207⟩,⟨(R u43 Z2217 43),Z6150,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2968,(R (R Z7655 u88 88) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z363,(R Z4432 u32 32),Z363,Z363⟩,⟨Z1385,Z5361,Z1385,Z1385⟩,⟨(R u49 Z2496 49),(R Z6554 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),Z7834,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4798,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1782,(R (R Z5579 u87 87) u112 112),Z1782,Z1782⟩,⟨Z2659,(R Z6949 u92 92),Z2659,Z2659⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z4945,Z1031,Z1031⟩,⟨Z2051,(R Z5846 u112 112),Z2051,Z2051⟩,⟨Z2843,(R Z7482 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z227 65),Z3976,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z5016 u32 32) u112 112),Z1278,Z1278⟩,⟨(R u43 Z2246 43),(R Z6230 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2991,(R (R Z7688 u92 92) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z402 u88 88),(R Z4576 u32 32),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1429,(R Z5409 u112 112),Z1429,Z1429⟩,⟨(R u49 Z2525 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3196⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4820 u87 87),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u100 Z1876 100),(R Z5614 u32 32),(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨Z2676,Z7032,Z2676,Z2676⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z4962 u22 22),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u100 Z2087 100),Z5954,(R u100 Z2087 100),(R u100 Z2087 100)⟩,⟨Z2871,(R (R Z7522 u92 92) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z286,Z4044,Z286,Z286⟩,⟨Z1314,Z5040,Z1314,Z1314⟩,⟨(R u109 Z2316 109),Z6418,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R (R Z7739 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4708 u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1572,(R (R Z5501 u22 22) u112 112),Z1572,Z1572⟩,⟨(R u113 Z2557 113),(R Z6698 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3242⟩,⟨⟨Z923,(R Z4838 u93 93),Z923,Z923⟩,⟨(R u45 Z1899 45),(R Z5682 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,Z7191,Z2731,Z2731⟩,Z3522⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3818,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1152,(R Z4980 u93 93),Z1152,Z1152⟩,⟨Z2173,Z6058,Z2173,Z2173⟩,⟨(R u113 Z2928 113),(R Z7579 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z330,Z4116,Z330,Z330⟩,⟨Z1342,Z5056,Z1342,Z1342⟩,⟨(R u45 Z2337 45),(R Z6482 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3089,(R Z7778 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z511 u78 78),Z4745,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5539 u87 87) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3299⟩,⟨⟨Z970,(R Z4860 u32 32),Z970,Z970⟩,⟨Z1964,(R (R Z5743 u93 93) u112 112),Z1964,Z1964⟩,⟨Z2774,(R (R Z7256 u64 64) u92 92),Z2774,Z2774⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R Z4897 u112 112),Z1002,Z1002⟩,⟨Z2021,(R (R Z5780 u32 32) u112 112),Z2021,Z2021⟩,⟨Z2819,(R Z7434 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R Z5002 u32 32) u93 93),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u43 Z2224 43),Z6178,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2976,(R Z7668 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z367 16),(R Z4496 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5370 u93 93),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z6566 u64 64) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3158,(R Z7845 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z677 14),(R Z4806 u22 22),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u43 Z1804 43),(R Z5585 u87 87),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2663,(R Z6958 u64 64),Z2663,Z2663⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4949,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2058,(R Z5855 u112 112),Z2058,Z2058⟩,⟨Z2850,(R Z7492 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5020 u32 32),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6358,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z2995,(R Z7697 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z406,Z4640,Z406,Z406⟩,⟨(R Z1439 u32 32),(R Z5431 u22 22),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u49 Z2529 49),Z6638,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4824 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1880 100),(R Z5638 u112 112),(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨(R u49 Z2694 49),Z7092,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R Z4966 u87 87),Z1128,Z1128⟩,⟨(R Z2099 u112 112),(R Z5982 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2880,(R Z7528 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R Z295 u78 78),Z4072,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1319,Z5044,Z1319,Z1319⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3045 107),(R Z7754 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z488,Z4724,Z488,Z488⟩,⟨Z1590,(R (R Z5511 u32 32) u87 87),Z1590,Z1590⟩,⟨(R u49 Z2578 49),(R Z6721 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3252⟩,⟨⟨(R Z930 u81 81),Z4845,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u109 Z1925 109),(R Z5699 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2745,(R Z7205 u92 92),Z2745,Z2745⟩,Z3543⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1156,Z4985,Z1156,Z1156⟩,⟨Z2178,Z6078,Z2178,Z2178⟩,⟨Z2946,(R Z7594 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z341 79),(R Z4256 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5317 u22 22) u32 32),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2361 109),(R Z6494 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3101 u92 92),(R Z7784 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),Z4749,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1731,(R (R (R Z5546 u32 32) u87 87) u112 112),Z1731,Z1731⟩,⟨Z2628,(R Z6824 u88 88),Z2628,Z2628⟩,Z3308⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z4864 u32 32),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1982,(R Z5748 u93 93),Z1982,Z1982⟩,⟨Z2778,(R (R Z7264 u64 64) u94 94),Z2778,Z2778⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,Z4902,Z1006,Z1006⟩,⟨Z2034,(R Z5784 u32 32),Z2034,Z2034⟩,⟨Z2834,(R (R Z7444 u92 92) u94 94),Z2834,Z2834⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R Z1226 u32 32),(R (R Z5007 u93 93) u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u107 Z2229 107),(R Z6194 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,(R (R Z7677 u64 64) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z372,(R Z4544 u93 93),Z372,Z372⟩,⟨Z1415,(R (R Z5377 u32 32) u112 112),Z1415,Z1415⟩,⟨(R u113 Z2512 113),(R Z6578 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z688 14),(R Z4810 u22 22),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u107 Z1827 107),(R Z5593 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,(R Z6995 u92 92),Z2667,Z2667⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1057,(R Z4953 u22 22),Z1057,Z1057⟩,⟨Z2065,(R Z5864 u112 112),Z2065,Z2065⟩,⟨Z2859,(R (R Z7503 u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z256 14),(R Z4011 u32 32),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5032,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6378,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z2999,(R (R Z7704 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z429,(R Z4675 u112 112),Z429,Z429⟩,⟨Z1489,(R (R (R Z5459 u22 22) u93 93) u112 112),Z1489,Z1489⟩,⟨(R u113 Z2549 113),Z6666,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3211⟩,⟨⟨Z883,(R Z4828 u32 32),Z883,Z883⟩,⟨(R u100 Z1885 100),(R Z5646 u112 112),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨(R u113 Z2712 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4972 u87 87),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6002,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u88 88),(R Z7534 u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4083 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,(R Z5048 u112 112),Z1323,Z1323⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6450 u88 88),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3073 u64 64),(R Z7759 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z500,(R Z4736 u22 22),Z500,Z500⟩,⟨(R u79 Z1617 79),(R Z5519 u87 87),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2591 49),(R Z6781 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3261 u111 111)⟩,⟨⟨Z936,(R (R Z4849 u32 32) u93 93),Z936,Z936⟩,⟨Z1943,(R (R Z5709 u32 32) u93 93),Z1943,Z1943⟩,⟨(R Z2757 u22 22),Z7212,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3550⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,⟨Z1160,Z4989,Z1160,Z1160⟩,⟨Z2203,(R Z6098 u64 64),Z2203,Z2203⟩,⟨Z2952,(R (R Z7634 u88 88) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z354,(R Z4360 u22 22),Z354,Z354⟩,⟨Z1361,(R (R Z5330 u32 32) u87 87),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6514,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R (R Z7790 u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z589,Z4786,Z589,Z589⟩,⟨(R Z1755 u36 36),(R (R Z5550 u32 32) u87 87),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2639,(R (R Z6847 u64 64) u92 92),Z2639,Z2639⟩,(R Z3314 u112 112)⟩,⟨⟨Z990,Z4876,Z990,Z990⟩,⟨Z1990,(R Z5764 u32 32),Z1990,Z1990⟩,⟨Z2782,(R Z7292 u64 64),Z2782,Z2782⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1014,Z4939,Z1014,Z1014⟩,⟨(R Z2046 u111 111),(R Z5831 u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2838 u87 87),(R Z7456 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1266,(R Z5011 u93 93),Z1266,Z1266⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),Z6210,(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2987,(R Z7682 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z386,(R (R Z4571 u32 32) u112 112),Z386,Z386⟩,⟨Z1422,(R Z5392 u112 112),Z1422,Z1422⟩,⟨(R u113 Z2518 113),(R Z6590 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3185⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R Z4814 u87 87),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1867 100),(R Z5609 u32 32),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2671 100),Z7011,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1067 u22 22),(R Z4958 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2079,(R Z5868 u112 112),Z2079,Z2079⟩,⟨(R Z2865 u64 64),(R Z7510 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z276,Z4028,Z276,Z276⟩,⟨Z1310,Z5036,Z1310,Z1310⟩,⟨(R u45 Z2309 45),(R Z6402 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R (R Z7733 u92 92) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z455 u75 75),Z4692,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1526,(R (R Z5483 u22 22) u112 112),Z1526,Z1526⟩,⟨(R u113 Z2553 113),(R Z6686 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z907,Z4834,Z907,Z907⟩,⟨(R u100 Z1889 100),(R Z5666 u32 32),(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨(R u113 Z2719 113),(R Z7134 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4976 u87 87),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,Z6034,Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z7543,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z319,Z4100,Z319,Z319⟩,⟨Z1327,Z5052,Z1327,Z1327⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6466 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7767 u64 64) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4740 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5529 u87 87),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2604 113),(R Z6794 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3292⟩,⟨⟨Z957,(R Z4855 u93 93),Z957,Z957⟩,⟨Z1955,(R (R Z5715 u32 32) u93 93),Z1955,Z1955⟩,⟨Z2769,(R Z7247 u64 64),Z2769,Z2769⟩,Z3559⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3860,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,Z4994,Z1167,Z1167⟩,⟨(R u43 Z2212 43),Z6126,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2961,(R (R Z7647 u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4403 u87 87) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1378,(R Z5347 u112 112),Z1378,Z1378⟩,⟨(R u49 Z2490 49),(R (R Z6534 u92 92) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3124 45),(R (R Z7795 u64 64) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z4794 u112 112),(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u100 Z1771 100),(R Z5574 u87 87),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R Z2651 u36 36),(R Z6877 u64 64),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3322⟩,⟨⟨Z994,(R Z4889 u112 112),Z994,Z994⟩,⟨Z1994,(R Z5770 u32 32),Z1994,Z1994⟩,⟨Z2795,Z7406,Z2795,Z2795⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z4894 u112 112),Z999,Z999⟩,⟨Z2017,(R Z5777 u32 32),Z2017,Z2017⟩,⟨Z2815,(R Z7429 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1208,Z4999,Z1208,Z1208⟩,⟨(R u43 Z2218 43),Z6154,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2970,(R (R Z7656 u88 88) u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u16 Z364 16),(R Z4452 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1386,(R (R Z5363 u32 32) u93 93),Z1386,Z1386⟩,⟨(R u49 Z2499 49),(R Z6558 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3143 109),(R Z7836 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4799 u22 22) u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1784,(R (R Z5580 u87 87) u112 112),Z1784,Z1784⟩,⟨(R u100 Z2660 100),(R Z6950 u94 94),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4946,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2052,Z5852,Z2052,Z2052⟩,⟨Z2844,(R Z7488 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1279,(R Z5017 u32 32),Z1279,Z1279⟩,⟨(R u43 Z2248 43),Z6298,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2992,(R Z7691 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4588 u32 32),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1433,(R Z5410 u112 112),Z1433,Z1433⟩,⟨(R u49 Z2526 49),(R Z6626 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3198⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4821 u87 87) u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u100 Z1877 100),(R Z5615 u32 32),(R u100 Z1877 100),(R u100 Z1877 100)⟩,⟨Z2681,(R Z7035 u64 64),Z2681,Z2681⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z4963 u22 22),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u100 Z2088 100),Z5962,(R u100 Z2088 100),(R u100 Z2088 100)⟩,⟨Z2872,(R Z7523 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z289,Z4048,Z289,Z289⟩,⟨Z1315,Z5041,Z1315,Z1315⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z475,Z4712,Z475,Z475⟩,⟨Z1583,(R (R Z5502 u22 22) u112 112),Z1583,Z1583⟩,⟨(R u113 Z2558 113),(R Z6710 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3244⟩,⟨⟨Z924,(R Z4839 u32 32),Z924,Z924⟩,⟨Z1913,(R Z5688 u112 112),Z1913,Z1913⟩,⟨Z2734,(R Z7192 u92 92),Z2734,Z2734⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1153,(R Z4981 u32 32),Z1153,Z1153⟩,⟨Z2175,(R Z6062 u92 92),Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7585,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5314 u22 22),Z1343,Z1343⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6486 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3092,(R (R Z7781 u64 64) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u43 Z522 43),(R Z4746 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5540 u87 87) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3301⟩,⟨⟨Z971,(R Z4861 u32 32),Z971,Z971⟩,⟨Z1965,(R (R Z5744 u93 93) u112 112),Z1965,Z1965⟩,⟨Z2775,(R Z7257 u94 94),Z2775,Z2775⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z4898,Z1003,Z1003⟩,⟨Z2022,(R (R Z5781 u32 32) u112 112),Z2022,Z2022⟩,⟨Z2821,(R Z7435 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u100 Z185 100),Z3876,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1223 u22 22) u32 32),(R Z5004 u93 93),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R u43 Z2225 43),Z6182,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2978,(R Z7673 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4516 u32 32) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5371 u93 93),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u113 Z2508 113),(R Z6569 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3163,(R Z7847 u64 64),Z3163,Z3163⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4807 u22 22),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z5586 u87 87),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u100 Z2664 100),(R Z6970 u64 64),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4950,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2059,(R Z5856 u112 112),Z2059,Z2059⟩,⟨Z2852,Z7498,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5029,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u107 Z2271 107),(R Z6362 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2996,(R Z7701 u94 94),Z2996,Z2996⟩⟩,⟨⟨(R u1 Z414 1),Z4648,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R (R Z5438 u22 22) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2530 49),Z6646,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4825 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1882 100),(R Z5643 u112 112),(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨(R u49 Z2699 49),(R Z7094 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R Z4967 u87 87),Z1131,Z1131⟩,⟨Z2102,Z5986,Z2102,Z2102⟩,⟨Z2883,(R (R Z7530 u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨Z296,Z4076,Z296,Z296⟩,⟨Z1320,Z5045,Z1320,Z1320⟩,⟨(R u109 Z2325 109),Z6438,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R Z7755 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z489,Z4728,Z489,Z489⟩,⟨(R u79 Z1604 79),(R Z5515 u87 87),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2579 49),(R Z6736 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3255⟩,⟨⟨(R Z932 u81 81),Z4846,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1930 109),(R Z5700 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2746,Z7209,Z2746,Z2746⟩,Z3545⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1157,(R Z4986 u112 112),Z1157,Z1157⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨Z2947,(R Z7601 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u79 Z344 79),(R Z4296 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5322 u22 22) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2363 109),(R Z6498 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u92 92),(R (R Z7786 u64 64) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z577 16),Z4750,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1748,(R (R Z5547 u32 32) u87 87),Z1748,Z1748⟩,⟨Z2633,(R (R Z6828 u64 64) u88 88),Z2633,Z2633⟩,(R Z3311 u112 112)⟩,⟨⟨(R Z986 u81 81),(R Z4865 u32 32),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1984,(R Z5751 u93 93),Z1984,Z1984⟩,⟨Z2779,Z7269,Z2779,Z2779⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,Z4903,Z1007,Z1007⟩,⟨Z2038,(R Z5786 u32 32),Z2038,Z2038⟩,⟨(R Z2835 u87 87),(R Z7448 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z5008 u93 93),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u107 Z2232 107),(R Z6197 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2984,(R Z7678 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z373 16),(R Z4548 u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1416,(R Z5378 u32 32),Z1416,Z1416⟩,⟨(R u113 Z2513 113),(R Z6582 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z696 14),(R Z4811 u22 22),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u107 Z1828 107),Z5597,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u100 Z2668 100),(R Z6997 u92 92),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1063 u22 22),(R Z4954 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2069,(R Z5865 u112 112),Z2069,Z2069⟩,⟨(R Z2861 u64 64),(R Z7507 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4012 u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R u107 Z2278 107),Z6382,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3005 43),Z7709,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4676 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R (R Z5460 u22 22) u93 93),Z1490,Z1490⟩,⟨(R u113 Z2550 113),(R Z6670 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z904 u22 22),Z4830,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u100 Z1886 100),(R (R Z5653 u32 32) u93 93),(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨(R u113 Z2713 113),(R Z7119 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z4973 u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6014,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u88 88),(R Z7535 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z300,(R Z4084 u32 32),Z300,Z300⟩,⟨Z1324,(R Z5049 u112 112),Z1324,Z1324⟩,⟨(R u45 Z2330 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3074 u64 64),(R Z7760 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z501,(R Z4737 u87 87),Z501,Z501⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5521 u87 87) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2600,(R Z6784 u94 94),Z2600,Z2600⟩,(R Z3262 u111 111)⟩,⟨⟨Z941,(R Z4852 u93 93),Z941,Z941⟩,⟨Z1944,(R (R Z5711 u32 32) u93 93),Z1944,Z1944⟩,⟨(R Z2759 u22 22),(R Z7238 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3553⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z1161,Z4990,Z1161,Z1161⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨Z2957,(R Z7640 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4380 u87 87) u93 93),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1362,(R (R Z5335 u87 87) u112 112),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6518,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7791 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z606,Z4787,Z606,Z606⟩,⟨(R u100 Z1768 100),(R (R Z5561 u87 87) u112 112),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨Z2643,(R Z6851 u94 94),Z2643,Z2643⟩,(R Z3315 u112 112)⟩,⟨⟨Z991,Z4877,Z991,Z991⟩,⟨Z1991,(R Z5766 u32 32),Z1991,Z1991⟩,⟨Z2783,(R Z7399 u88 88),Z2783,Z2783⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z4941 u93 93),Z1018,Z1018⟩,⟨(R Z2047 u111 111),(R Z5838 u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2839 u87 87),(R Z7457 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1267,(R Z5013 u32 32),Z1267,Z1267⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨Z2988,(R (R Z7684 u64 64) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z392,(R (R Z4572 u32 32) u112 112),Z392,Z392⟩,⟨Z1423,(R Z5398 u112 112),Z1423,Z1423⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6594 u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3186⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R Z4815 u87 87) u93 93),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨(R u100 Z1869 100),(R Z5611 u32 32),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2672,Z7012,Z2672,Z2672⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1068,(R Z4959 u22 22),Z1068,Z1068⟩,⟨(R u100 Z2081 100),Z5869,(R u100 Z2081 100),(R u100 Z2081 100)⟩,⟨(R Z2866 u64 64),(R (R Z7511 u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z277,(R Z4032 u112 112),Z277,Z277⟩,⟨Z1311,(R Z5037 u112 112),Z1311,Z1311⟩,⟨(R u45 Z2312 45),Z6406,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3031 107),(R (R Z7736 u92 92) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,(R Z4696 u112 112),Z459,Z459⟩,⟨(R u14 Z1529 14),(R (R Z5494 u22 22) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u113 Z2554 113),Z6690,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3237⟩,⟨⟨Z920,Z4835,Z920,Z920⟩,⟨Z1890,(R (R Z5667 u32 32) u112 112),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7141 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,(R Z4977 u87 87),Z1149,Z1149⟩,⟨Z2169,Z6046,Z2169,Z2169⟩,⟨(R u49 Z2911 49),(R Z7545 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4104 u112 112),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1328,Z5053,Z1328,Z1328⟩,⟨(R u45 Z2334 45),(R Z6470 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,(R (R Z7768 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R Z508 u78 78),(R Z4741 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5530 u87 87),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2605 113),(R Z6796 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3294⟩,⟨⟨Z958,(R Z4856 u93 93),Z958,Z958⟩,⟨Z1956,(R (R Z5716 u32 32) u93 93),Z1956,Z1956⟩,⟨Z2770,(R (R Z7248 u92 92) u94 94),Z2770,Z2770⟩,Z3564⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3861,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1170,Z4995,Z1170,Z1170⟩,⟨(R u43 Z2213 43),(R Z6130 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,(R (R Z7648 u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z359,(R (R Z4404 u87 87) u112 112),Z359,Z359⟩,⟨Z1381,Z5349,Z1381,Z1381⟩,⟨(R u49 Z2491 49),(R Z6542 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3125 45),(R (R Z7796 u64 64) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4795,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨(R u100 Z1772 100),(R Z5575 u87 87),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R Z2652 u36 36),(R Z6889 u88 88),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3324⟩,⟨⟨Z995,Z4890,Z995,Z995⟩,⟨Z1995,(R Z5773 u32 32),Z1995,Z1995⟩,⟨Z2796,Z7408,Z2796,Z2796⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1000,(R Z4895 u112 112),Z1000,Z1000⟩,⟨Z2018,(R Z5778 u32 32),Z2018,Z2018⟩,⟨Z2816,(R Z7431 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1211,Z5000,Z1211,Z1211⟩,⟨(R u43 Z2222 43),Z6162,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2973,(R (R Z7657 u88 88) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z365,Z4456,Z365,Z365⟩,⟨Z1397,(R Z5367 u93 93),Z1397,Z1397⟩,⟨(R u49 Z2505 49),(R Z6562 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3145 109),Z7837,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4800 u22 22),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u43 Z1801 43),(R Z5582 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2661,Z6951,Z2661,Z2661⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4947 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2053,(R Z5853 u112 112),Z2053,Z2053⟩,⟨Z2846,(R Z7489 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),(R Z3992 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5018 u32 32),Z1283,Z1283⟩,⟨(R u43 Z2249 43),Z6350,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,(R Z7695 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4632 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1434 u32 32),(R Z5411 u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u49 Z2527 49),Z6630,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3205⟩,⟨⟨(R u16 Z795 16),(R Z4822 u87 87),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u100 Z1878 100),(R Z5627 u112 112),(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨(R u49 Z2682 49),(R Z7085 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3488⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z4964 u22 22),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2091,Z5974,Z2091,Z2091⟩,⟨Z2874,(R Z7525 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z292,(R Z4064 u22 22),Z292,Z292⟩,⟨Z1316,(R Z5042 u112 112),Z1316,Z1316⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),(R Z7742 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u14 Z477 14),Z4716,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1585,(R Z5509 u87 87),Z1585,Z1585⟩,⟨Z2575,Z6713,Z2575,Z2575⟩,Z3246⟩,⟨⟨Z926,Z4843,Z926,Z926⟩,⟨(R u109 Z1918 109),(R Z5693 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2736,(R Z7193 u94 94),Z2736,Z2736⟩,Z3525⟩⟩,⟨⟨⟨Z162,Z3826,Z162,Z162⟩,⟨Z1154,Z4983,Z1154,Z1154⟩,⟨Z2176,(R Z6066 u94 94),Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z333,Z4119,Z333,Z333⟩,⟨Z1353,(R Z5315 u22 22),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6490 u64 64) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3099,(R Z7782 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u43 Z532 43),Z4747,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5544 u32 32) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3303⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z4862 u32 32),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1967,(R (R Z5745 u93 93) u112 112),Z1967,Z1967⟩,⟨Z2776,(R Z7261 u94 94),Z2776,Z2776⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4900,Z1004,Z1004⟩,⟨Z2028,(R (R Z5782 u32 32) u112 112),Z2028,Z2028⟩,⟨Z2827,Z7442,Z2827,Z2827⟩⟩,⟨⟨(R u100 Z186 100),Z3877,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1224 u22 22),(R Z5005 u93 93),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R u107 Z2226 107),(R Z6186 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2979,(R Z7674 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z369,(R Z4524 u93 93),Z369,Z369⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5374 u32 32),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u113 Z2509 113),(R Z6573 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,(R Z7850 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z4808 u22 22) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z5587 u93 93),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨Z2665,(R (R Z6972 u88 88) u92 92),Z2665,Z2665⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z4951,Z1042,Z1042⟩,⟨Z2063,Z5862,Z2063,Z2063⟩,⟨Z2853,(R Z7501 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z244,(R Z4008 u93 93),Z244,Z244⟩,⟨(R Z1304 u81 81),Z5030,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u107 Z2272 107),(R Z6366 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2997,(R Z7702 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),(R Z4656 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1473,(R (R Z5449 u22 22) u112 112),Z1473,Z1473⟩,⟨(R u49 Z2531 49),(R Z6650 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4826,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1883 100),(R Z5644 u112 112),(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨(R u49 Z2700 49),(R Z7098 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z4968 u87 87) u93 93),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5990 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u88 88),(R Z7531 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4080 u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,Z5046,Z1321,Z1321⟩,⟨(R u109 Z2326 109),Z6442,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R Z7756 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z495,Z4732,Z495,Z495⟩,⟨Z1605,(R (R Z5516 u87 87) u112 112),Z1605,Z1605⟩,⟨(R u49 Z2588 49),(R Z6755 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z933 u81 81),Z4847,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u109 Z1931 109),(R Z5701 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,Z7210,Z2748,Z2748⟩,Z3546⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3842,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1158,Z4987,Z1158,Z1158⟩,⟨Z2201,Z6086,Z2201,Z2201⟩,⟨Z2949,(R Z7602 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z349 u87 87),Z4300,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5324 u22 22),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6506,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3103 u92 92),(R Z7787 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z579,(R Z4784 u22 22),Z579,Z579⟩,⟨Z1749,(R (R Z5548 u32 32) u87 87),Z1749,Z1749⟩,⟨Z2635,(R (R Z6839 u92 92) u94 94),Z2635,Z2635⟩,Z3312⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z4866 u32 32),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1985,(R Z5761 u32 32),Z1985,Z1985⟩,⟨Z2780,Z7270,Z2780,Z2780⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z4937 u22 22),Z1008,Z1008⟩,⟨(R Z2043 u111 111),(R Z5823 u112 112),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2836 u87 87),(R Z7451 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5009 u93 93),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6198 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2985,(R Z7679 u88 88),Z2985,Z2985⟩⟩,⟨⟨Z380,(R Z4552 u93 93),Z380,Z380⟩,⟨Z1417,(R Z5379 u32 32),Z1417,Z1417⟩,⟨(R u113 Z2515 113),(R Z6585 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u79 Z764 79),(R Z4812 u22 22),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u100 Z1864 100),(R (R Z5598 u32 32) u93 93),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2669,(R Z7005 u94 94),Z2669,Z2669⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1064 u22 22),(R (R Z4955 u22 22) u93 93),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u100 Z2076 100),(R Z5866 u112 112),(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨(R Z2862 u64 64),(R Z7508 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z4020,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1308,Z5034,Z1308,Z1308⟩,⟨(R u45 Z2300 45),Z6386,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),Z7727,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z5463 u22 22) u93 93),Z1492,Z1492⟩,⟨(R u113 Z2551 113),Z6674,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z905 u22 22),Z4832,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u100 Z1887 100),(R (R Z5658 u93 93) u112 112),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨(R u113 Z2714 113),Z7125,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4974 u87 87) u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6022,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u88 88),(R Z7536 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z310,Z4092,Z310,Z310⟩,⟨Z1325,(R Z5050 u112 112),Z1325,Z1325⟩,⟨(R u45 Z2331 45),(R (R Z6457 u88 88) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3075 u64 64),(R (R Z7762 u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z505,Z4738,Z505,Z505⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R Z5522 u32 32) u87 87),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z944,(R Z4853 u93 93),Z944,Z944⟩,⟨Z1946,(R (R (R Z5712 u32 32) u93 93) u112 112),Z1946,Z1946⟩,⟨Z2762,(R Z7239 u94 94),Z2762,Z2762⟩,Z3555⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3858,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1164,(R Z4991 u93 93),Z1164,Z1164⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z2958,(R (R (R Z7643 u88 88) u92 92) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z356,(R (R Z4384 u32 32) u87 87),Z356,Z356⟩,⟨Z1364,(R Z5336 u87 87),Z1364,Z1364⟩,⟨(R u16 Z2453 16),Z6522,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u45 Z3115 45),(R Z7792 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R Z4788 u93 93),(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R u100 Z1769 100),(R Z5570 u87 87),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨Z2646,(R Z6852 u94 94),Z2646,Z2646⟩,(R Z3316 u112 112)⟩,⟨⟨Z992,Z4883,Z992,Z992⟩,⟨Z1992,(R Z5768 u32 32),Z1992,Z1992⟩,⟨Z2787,(R Z7401 u92 92),Z2787,Z2787⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3707,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1019,(R Z4942 u32 32),Z1019,Z1019⟩,⟨(R Z2048 u111 111),(R Z5843 u112 112),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2840,(R Z7459 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1275,(R Z5014 u32 32),Z1275,Z1275⟩,⟨(R u43 Z2243 43),Z6218,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R Z7685 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4573 u32 32),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1427,(R Z5403 u112 112),Z1427,Z1427⟩,⟨(R u49 Z2523 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3189⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R Z4816 u32 32) u87 87),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨(R u100 Z1873 100),(R (R Z5612 u32 32) u112 112),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u100 Z2673 100),Z7013,(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R Z4960 u22 22),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R u100 Z2082 100),(R Z5907 u88 88),(R u100 Z2082 100),(R u100 Z2082 100)⟩,⟨Z2867,(R Z7513 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z283,Z4036,Z283,Z283⟩,⟨Z1312,Z5038,Z1312,Z1312⟩,⟨(R u109 Z2314 109),(R Z6410 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),(R (R Z7737 u92 92) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4700 u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1538 14),(R (R Z5499 u22 22) u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2555 113),Z6691,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3239⟩,⟨⟨Z921,Z4836,Z921,Z921⟩,⟨(R u45 Z1892 45),(R Z5669 u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7142 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1150,(R Z4978 u87 87),Z1150,Z1150⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z7556 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z323,Z4108,Z323,Z323⟩,⟨Z1330,Z5054,Z1330,Z1330⟩,⟨(R u45 Z2335 45),(R Z6474 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R Z7772 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z509,Z4743,Z509,Z509⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R Z5532 u32 32) u87 87) u93 93),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2612 113),(R Z6797 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3295⟩,⟨⟨Z959,(R Z4857 u93 93),Z959,Z959⟩,⟨Z1959,(R (R Z5727 u93 93) u112 112),Z1959,Z1959⟩,⟨Z2771,(R Z7254 u92 92),Z2771,Z2771⟩,Z3569⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,⟨Z1173,Z4996,Z1173,Z1173⟩,⟨(R u43 Z2214 43),(R Z6134 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,(R (R Z7649 u88 88) u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z361 16),(R Z4408 u87 87),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1382,(R Z5353 u32 32),Z1382,Z1382⟩,⟨(R u49 Z2492 49),(R Z6546 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3134 109),(R Z7816 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z4796,(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨Z1774,(R (R Z5577 u87 87) u112 112),Z1774,Z1774⟩,⟨(R Z2653 u36 36),(R Z6891 u92 92),(R Z2653 u36 36),(R Z2653 u36 36)⟩,Z3325⟩,⟨⟨Z996,Z4891,Z996,Z996⟩,⟨Z1996,(R (R Z5774 u32 32) u112 112),Z1996,Z1996⟩,⟨Z2797,(R Z7410 u64 64),Z2797,Z2797⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29357 ok29357)
