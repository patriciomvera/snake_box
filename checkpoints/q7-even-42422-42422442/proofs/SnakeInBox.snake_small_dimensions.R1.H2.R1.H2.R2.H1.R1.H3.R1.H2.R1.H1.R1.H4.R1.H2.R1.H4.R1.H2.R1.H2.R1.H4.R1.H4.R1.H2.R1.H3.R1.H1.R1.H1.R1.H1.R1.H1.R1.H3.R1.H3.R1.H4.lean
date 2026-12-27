import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319460940) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 13825900622) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241820749) (lf 8560081975002093977638) (lf 6241820749) (lf 6241820749)) (lf 2056427)) (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (node (lf 12819341491) (lf 1144052852273938508) (lf 12819341491) (lf 12819341491)) (lf 15638241445) (lf 3227941)) (node (node (lf 117108257235077) (lf 109956263641116) (lf 117108257235077) (lf 117108257235077)) (node (lf 128107132035209) (lf 1062937482385784844) (lf 128107132035209) (lf 128107132035209)) (lf 62129722466349) (lf 3309923)) (node (node (lf 1351843) (lf 8855392005370522796062) (lf 1351843) (lf 1351843)) (node (lf 8117540287063797563540) (lf 882798996190953514) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2007157) (lf 10939367452))) (node (node (node (lf 1597587) (lf 1117015860944044067) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 116562057658446) (lf 130304007577741) (lf 130304007577741)) (node (lf 2089183) (lf 1062952877964492848) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 94567463469188) (lf 8855337958876459368472) (lf 94567463469188) (lf 94567463469188)) (node (lf 138551150149804) (lf 14966669354) (lf 138551150149804) (lf 138551150149804)) (lf 1908841) (lf 3277107)) (node (node (lf 10671546503) (lf 1135039055815114780) (lf 10671546503) (lf 10671546503)) (node (lf 100344827939109294114947084) (lf 12617613324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135039063399366828) (lf 3195253)) (node (node (lf 127004935774343) (lf 123156577386536) (lf 127004935774343) (lf 127004935774343)) (node (lf 2023635) (lf 103366039699506) (lf 2023635) (lf 2023635)) (lf 139104933028053) (lf 927831144039825438))) (node (node (node (lf 13221601413) (lf 6198817661073102192664) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 139654620758136) (lf 16174686377) (lf 16174686377)) (node (lf 876645) (lf 114362363281476) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 11879587983) (lf 9298239960631389061144) (lf 11879587983) (lf 11879587983)) (node (lf 1614019) (lf 792721504474628104) (lf 1614019) (lf 1614019)) (lf 136904835915945) (lf 3260741)) (node (node (lf 2080595987) (lf 7822194193255813709854) (lf 2080595987) (lf 2080595987)) (node (lf 62127843434573) (lf 103364831641620) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788341966) (lf 3506557)) (node (node (lf 26940786647049) (lf 9150666016837537234984) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973286937) (lf 1062953976402378814) (lf 5973286937) (lf 5973286937)) (lf 8523800679) (lf 1008913530458210348))) (node (node (node (lf 9740205152082650513412) (lf 9150341748868272947224) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098977826827436180) (lf 1144037462735044704) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1990819) (lf 3375385)) (node (node (lf 1204243) (lf 94563100622876) (lf 1204243) (lf 1204243)) (node (lf 13893181639) (lf 12617580552) (lf 13893181639) (lf 13893181639)) (lf 7315742795) (lf 3539285)) (node (node (lf 10551960982613777367054) (lf 98966650322974) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15101206729) (lf 1098968479770247204) (lf 15101206729) (lf 15101206729)) (lf 13577312605488242360368) (lf 10201096216)) (node (node (lf 128104984289445) (lf 1080962878159061036) (lf 128104984289445) (lf 128104984289445)) (node (lf 1007691) (lf 91270471270436) (lf 1007691) (lf 1007691)) (lf 1121531563521933528) (lf 16107724912)))) (node (node (node (node (lf 1106053) (lf 138551552344140) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 16644472952) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755165) (lf 11140530214) (lf 6241755165) (lf 6241755165)) (lf 1711436586065756252)) (node (node (lf 11476787339) (lf 139648178307096) (lf 11476787339) (lf 11476787339)) (node (lf 12819194011) (lf 9298167936022699835476) (lf 12819194011) (lf 12819194011)) (lf 16443547845) (lf 3211559)) (node (node (lf 954846693886673028) (lf 116553870311452) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8560262138234951729288) (lf 738667308461096972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627) (lf 3309929)) (node (node (lf 10773096719422698307588) (lf 9298167906335885885470) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 729159) (lf 1098971778305130538) (lf 729159) (lf 729159)) (lf 68727597867093) (lf 116561319460892))) (node (node (node (lf 1409359877) (lf 1144052856904466556) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12986944728738600517712) (lf 1540152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942)) (node (node (lf 1216014781350232070) (lf 1143997876692156440) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8523341855) (lf 1827004) (lf 8523341855) (lf 8523341855)) (lf 62129453998121) (lf 3506487)) (node (node (lf 10330428896601853558792) (lf 92369580261406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100948774286038799349235726) (lf 747685508603494414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799) (lf 3375481)) (node (node (lf 126455045701766) (lf 139649252048936) (lf 126455045701766) (lf 126455045701766)) (node (lf 1630359) (lf 12617777208) (lf 1630359) (lf 1630359)) (lf 136905641074869) (lf 98967322124328))) (node (node (node (lf 1105927) (lf 7379409281792660979736) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 116560312827980) (lf 12148170899) (lf 12148170899)) (node (lf 1892581) (lf 8707908152260916215888) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 14026907785) (lf 900806791724777500) (lf 14026907785) (lf 14026907785)) (node (lf 46734412161093) (lf 936836692550746120) (lf 46734412161093) (lf 46734412161093)) (lf 136904835899561) (lf 3408201)) (node (node (lf 1302683) (lf 9371720695450234617886) (lf 1302683) (lf 1302683)) (node (lf 62127843418185) (lf 10738630676) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946257) (lf 3408255)) (node (node (lf 57727112224777) (lf 12081004588) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711885013) (lf 1044949473497514064) (lf 16711885013) (lf 16711885013)) (lf 16712130791) (lf 13423370312))) (node (node (node (lf 10268778631) (lf 810742501127585816) (lf 10268778631) (lf 10268778631)) (node (lf 11437512784544570687526) (lf 1144024264971223112) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 7852597349) (lf 3522841)) (node (node (lf 10403094675) (lf 1144008871808172060) (lf 10403094675) (lf 10403094675)) (node (lf 8486430125394151096454) (lf 720657313635139596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3440987)) (node (node (lf 8191210140627843104910) (lf 1080962877219536926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 696403) (lf 801732003874881574) (lf 696403) (lf 696403)) (lf 132507192074449) (lf 107212584878104)) (node (node (lf 1044931881915957384) (lf 9150485875051465343020) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1810635) (lf 8707628904894762926116) (lf 1810635) (lf 1810635)) (lf 8523849851) (lf 16912769148)))) (node (node (node (node (lf 1597573) (lf 1008922875703066708) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 16980353237) (lf 8707655929791062081578) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836)) (node (node (lf 42333143932939) (lf 954862087250280472) (lf 42333143932939) (lf 42333143932939)) (node (lf 1126004373065187482) (lf 9372063005305799114848) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 7047274535) (lf 3244331)) (node (node (lf 1237015) (lf 139646433067036) (lf 1237015) (lf 1237015)) (node (lf 1053955576127045770) (lf 765688906225369100) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507057823917) (lf 3162479)) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 778263) (lf 103365905481776) (lf 778263) (lf 778263)) (lf 13724936101522781798484) (lf 139651063988252))) (node (node (node (lf 4630618117) (lf 98966247276568) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 123709890896033) (lf 936856487249707076) (lf 123709890896033) (lf 123709890896033)) (lf 9408965512754617893054)) (node (node (lf 927828394254614662) (lf 8855392002071987912728) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228325425) (lf 15839518828) (lf 4228325425) (lf 4228325425)) (lf 108807456308923179341512744) (lf 3440961)) (node (node (lf 720660063086346376) (lf 7600815249972386922526) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 131405532717199) (lf 1098966279539032078) (lf 131405532717199) (lf 131405532717199)) (lf 132507192058063) (lf 3506553)) (node (node (lf 22542605918217) (lf 1144013272673927208) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510288981) (lf 1310776) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513108) (lf 11544059948))) (node (node (node (lf 4764852231) (lf 8855148807692109463576) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 954876382780489806) (lf 99517816152213) (lf 99517816152213)) (lf 1876131) (lf 3195149)) (node (node (lf 11879587977) (lf 1134993975837704220) (lf 11879587977) (lf 11879587977)) (node (lf 97926681115943859833552900) (lf 738665109437841416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835670185) (lf 3359055)) (node (node (lf 10478164980977407000588) (lf 113260301500446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12396716473473078755400) (lf 747687708834709540) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129856716849) (lf 3539327)) (node (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101272217) (lf 15570567272) (lf 15101272217) (lf 15101272217)) (lf 2039929) (lf 14228676692))) (node (node (node (lf 92919001325701) (lf 8264916047727113371672) (lf 92919001325701) (lf 92919001325701)) (node (lf 466985) (lf 9371900862525073948744) (lf 466985) (lf 466985)) (lf 7315693637) (lf 3359007)) (node (node (lf 15944596496403) (lf 13825064988) (lf 15944596496403) (lf 15944596496403)) (node (lf 44535120437257) (lf 792721504743063564) (lf 44535120437257) (lf 44535120437257)) (lf 16846282987) (lf 3440993)) (node (node (lf 123705863954585) (lf 7822320294045380313118) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728659) (lf 1044926383753330726) (lf 1728659) (lf 1728659)) (lf 1085498367919587504) (lf 1144003925751349272)) (node (node (lf 10994736873683535806474) (lf 9150539918246993887276) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663131) (lf 8707655926492527198244) (lf 1663131) (lf 1663131)) (lf 17114833147) (lf 17047249022)))) (node (node (node (node (lf 1204363) (lf 1135023667417153620) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 14227767372) (lf 130303739125901) (lf 130303739125901)) (node (lf 1040479) (lf 103365904629808) (lf 1040479) (lf 1040479)) (lf 9335178535360133824700)) (node (node (lf 9887797121271134789642) (lf 1135006072345427992) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12685058221) (lf 14966439950) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 3244337)) (node (node (lf 10268893331) (lf 1135020364117164060) (lf 10268893331) (lf 10268893331)) (node (lf 59928820162573) (lf 846773496364531724) (lf 59928820162573) (lf 59928820162573)) (lf 9298240007368016167084) (lf 3457393)) (node (node (lf 8412490009117514285188) (lf 810742502201327656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1827033) (lf 1071953479075741744) (lf 1827033) (lf 1827033)) (lf 136905641320629) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 954846689523630104) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660481064) (lf 136355548954736) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1013431976714764448) (lf 15839232108) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391)) (node (node (lf 14026924173) (lf 8855446045267516456984) (lf 14026924173) (lf 14026924173)) (node (lf 175926021652528) (lf 720657313366704136) (lf 175926021652528) (lf 175926021652528)) (lf 136905372803303) (lf 3547567)) (node (node (lf 972865490711134344) (lf 9150341752166807830558) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8781650092016033906830) (lf 765699907515662356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372026984762366017742) (lf 3375485)) (node (node (lf 57727649128487) (lf 1144006672785178664) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510288969) (lf 127555966599272) (lf 6510288969) (lf 6510288969)) (lf 2023543) (lf 107213927055404))) (node (node (node (lf 13356032135) (lf 810740302104297496) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460773) (lf 1144030865665278036) (lf 134702859460773) (lf 134702859460773)) (lf 1990891) (lf 3162383)) (node (node (lf 792721504878035080) (lf 927833887449874460) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 8412670170696942895236) (lf 792708304966385672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579047833768) (lf 3244369)) (node (node (lf 1302559) (lf 136350046027806) (lf 1302559) (lf 1302559)) (node (lf 132506252353743) (lf 103365100175396) (lf 132506252353743) (lf 132506252353743)) (lf 62129454063665) (lf 107212584484888)) (node (node (lf 97318121824393) (lf 138550008840236) (lf 97318121824393) (lf 97318121824393)) (node (lf 761931) (lf 16375873652) (lf 761931) (lf 761931)) (lf 13872496543862660726840) (lf 15033983072))) (node (node (node (lf 13490266249) (lf 109961363914776) (lf 13490266249) (lf 13490266249)) (node (lf 8120639513) (lf 1144027563506122828) (lf 8120639513) (lf 8120639513)) (lf 6778560549) (lf 3490079)) (node (node (lf 10182981044251920580612) (lf 16643981340) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99135754527527676485877768) (lf 855771899526365196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941613) (lf 3539297)) (node (node (lf 303139) (lf 1116979577060163614) (lf 303139) (lf 303139)) (node (lf 102762089264516544363790356) (lf 792727003643379754) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664) (lf 94568939094044)) (node (node (lf 1053936882281627786) (lf 9371954890327439704108) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510321749) (lf 11006312484) (lf 6510321749) (lf 6510321749)) (lf 17114816755) (lf 1135017068199903304))))) (node (node (node (node (node (lf 90117) (lf 123158389325900) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 14228553812) (lf 24741897609229) (lf 24741897609229)) (node (lf 8389369941) (lf 96768163708966) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (node (lf 12819341483) (lf 8855392031758801862734) (lf 12819341483) (lf 12819341483)) (lf 16443613413) (lf 3309861)) (node (node (lf 117110136316053) (lf 1080973869248479260) (lf 117110136316053) (lf 117110136316053)) (node (lf 8560262142083443769540) (lf 1098966279404814348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792233005) (lf 3178857)) (node (node (lf 1368227) (lf 9298113863140357341214) (lf 1368227) (lf 1368227)) (node (lf 9003002018649834406036) (lf 936842191719497770) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867123) (lf 13086851100))) (node (node (node (lf 7158066364012550996100) (lf 1117015860944044099) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 123159127523406) (lf 103915460010125) (lf 103915460010125)) (node (lf 1826975) (lf 12617908272) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 1171471) (lf 9298059816646293913624) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 14966718512) (lf 1564735) (lf 1564735)) (lf 66528037642343) (lf 3309875)) (node (node (lf 711652314142883974) (lf 1144046255204073500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1695823) (lf 107761535320076) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 3277173)) (node (node (lf 92370185240710) (lf 131952670539816) (lf 92370185240710) (lf 92370185240710)) (node (lf 2023647) (lf 936846589766008882) (lf 2023647) (lf 2023647)) (lf 139104933028021) (lf 1008895937332641822))) (node (node (node (lf 11074183301) (lf 6346391613663047041048) (lf 11074183301) (lf 11074183301)) (node (lf 131953275011240) (lf 139654889193596) (lf 131953275011240) (lf 131953275011240)) (node (lf 876647) (lf 127556503011396) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 14027071631) (lf 9372026936926361485336) (lf 14027071631) (lf 14027071631)) (node (lf 1630403) (lf 801728703729385480) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3293509)) (node (node (lf 2080595979) (lf 8264916051025648255006) (lf 2080595979) (lf 2080595979)) (node (lf 53331750412361) (lf 1044923084413141012) (lf 53331750412361) (lf 53331750412361)) (lf 1144045712696983758) (lf 3539325)) (node (node (lf 57727649128485) (lf 9372026945722454507560) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120901657) (lf 936856485370658884) (lf 8120901657) (lf 8120901657)) (lf 1040503) (lf 1597620))) (node (node (node (lf 79791760605869319544422404) (lf 9297915701458217795608) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9002857884217955877012) (lf 1135039059573309552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8929278100447367282850) (lf 3408153)) (node (node (lf 3422724115) (lf 927836086473162780) (lf 3422724115) (lf 3422724115)) (node (lf 15503794375) (lf 8707718961494147710984) (lf 15503794375) (lf 15503794375)) (lf 7315742763) (lf 3359063)) (node (node (lf 105014166282391) (lf 927840489888661534) (lf 105014166282391) (lf 105014166282391)) (node (lf 16174948553) (lf 11007164452) (lf 16174948553) (lf 16174948553)) (lf 132507192107241) (lf 13087473688)) (node (node (lf 128104447385737) (lf 1116991675178090540) (lf 128104447385737) (lf 128104447385737)) (node (lf 614427) (lf 6494019616045590200356) (lf 614427) (lf 614427)) (lf 136905708339416) (lf 16644333688)))) (node (node (node (node (lf 1138821) (lf 139648916504652) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 16912908412) (lf 59926672416805) (lf 59926672416805)) (node (lf 8389369885) (lf 12617826342) (lf 8389369885) (lf 8389369885)) (lf 1711436586065690716)) (node (node (lf 13624270987) (lf 900818891721736216) (lf 13624270987) (lf 13624270987)) (node (lf 16845889707) (lf 9371954912317672259668) (lf 16845889707) (lf 16845889707)) (lf 16443547813) (lf 3326247)) (node (node (lf 954862087250813074) (lf 131948912148508) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8560262142083443769480) (lf 846766899294666764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057873069) (lf 3342697)) (node (node (lf 88255274378863047984037892) (lf 9371954882630858309662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 974937) (lf 11409817642) (lf 974937) (lf 974937)) (lf 66528306045013) (lf 138546786885660))) (node (node (node (lf 2483101701) (lf 711652306021744664) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 136353669906516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1585320401457348696) (lf 15570108472) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 10671480971) (lf 7822347312344609701912) (lf 10671480971) (lf 10671480971)) (node (lf 8523341855) (lf 14966833214) (lf 8523341855) (lf 8523341855)) (lf 66527500509225) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 810740302506950686) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100949364644900102929465358) (lf 765699907113009166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503521126143666995278) (lf 3408249)) (node (node (lf 1384489) (lf 900818892795478056) (lf 1384489) (lf 1384489)) (node (lf 2023575) (lf 114359947362360) (lf 2023575) (lf 2023575)) (lf 139104664461525) (lf 107213658619944))) (node (node (node (lf 1006706695) (lf 711652309108768792) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 123157382692940) (lf 16308936883) (lf 16308936883)) (node (lf 1925349) (lf 130855843250256) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 11879587981) (lf 86866519113756) (lf 11879587981) (lf 11879587981)) (node (lf 55530505183301) (lf 1044923083607834632) (lf 55530505183301) (lf 55530505183301)) (lf 136905372803273) (lf 3424585)) (node (node (lf 1269907) (lf 12080889886) (lf 1269907) (lf 1269907)) (node (lf 62128917192781) (lf 9932570644) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946225) (lf 3441023)) (node (node (lf 31339370061833) (lf 109962706092076) (lf 31339370061833) (lf 31339370061833)) (node (lf 14564368537) (lf 13959954512) (lf 14564368537) (lf 14564368537)) (lf 17114783987) (lf 1597516))) (node (node (node (lf 11342520455) (lf 7379472332187444281368) (lf 11342520455) (lf 11342520455)) (node (lf 11437512784544570687510) (lf 8855365006862502707272) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 7047258181) (lf 3375389)) (node (node (lf 12013707411) (lf 1474588) (lf 12013707411) (lf 12013707411)) (node (lf 1646665) (lf 738678309214519308) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 1116991674238566430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1745107) (lf 91270202982438) (lf 1745107) (lf 1745107)) (lf 132507192074417) (lf 927831143637172248)) (node (node (lf 1044931881915941000) (lf 1008900880974053420) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 2056413) (lf 792723698129174564) (lf 2056413) (lf 2056413)) (lf 8389615723) (lf 16912449603)))) (node (node (node (node (lf 1138823) (lf 1008922871206674499) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 136352864600136) (lf 130304007577771) (lf 130304007577771)) (node (lf 138553499295956) (lf 1062942977796014122) (lf 138553499295956) (lf 138553499295956)) (lf 1139548161054703804)) (node (node (lf 42334217805837) (lf 1008905282778824728) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065121946) (lf 9372081019704308629600) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7449927719) (lf 3309867)) (node (node (lf 2080579607) (lf 954876376337989660) (lf 2080579607) (lf 2080579607)) (node (lf 59928551710733) (lf 846770197829599244) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091565) (lf 3285391)) (node (node (lf 99517413499013) (lf 9298275992726942973982) (lf 99517413499013) (lf 99517413499013)) (node (lf 974919) (lf 936845490254381104) (lf 974919) (lf 974919)) (lf 13724936103172250566740) (lf 756694358199435294))) (node (node (node (lf 2483200005) (lf 900803493189877784) (lf 2483200005) (lf 2483200005)) (node (lf 3288703017) (lf 136354475212896) (lf 3288703017) (lf 3288703017)) (node (lf 123709622460577) (lf 13154877508) (lf 123709622460577) (lf 123709622460577)) (lf 3162371)) (node (node (lf 9597722761) (lf 9150539907251877609496) (lf 9597722761) (lf 9597722761)) (node (lf 175926021652528) (lf 16376389748) (lf 175926021652528) (lf 175926021652528)) (lf 108807751456828358694338600) (lf 3473729)) (node (node (lf 7969714099905612644488) (lf 7822176178857304195102) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8781650092566125297862) (lf 12617629710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735759) (lf 3539321)) (node (node (lf 57727112241189) (lf 9298059825442386935848) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973385289) (lf 104466222415934) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618382004) (lf 13087637548))) (node (node (node (lf 11208302727) (lf 9297870665461944008728) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 1008922876843917396) (lf 134702322573477) (lf 134702322573477)) (lf 1925351) (lf 3244301)) (node (node (lf 14027071625) (lf 11274616860) (lf 14027071625) (lf 14027071625)) (node (lf 1026937276696404162) (lf 90169080578056) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9150666052579048063176) (lf 3440975)) (node (node (lf 1279072873654468628) (lf 116558836432926) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 123709085573321) (lf 765702107344224292) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695761) (lf 1597475)) (node (node (lf 97318121824421) (lf 123156845821996) (lf 97318121824421) (lf 97318121824421)) (node (lf 16711885001) (lf 1099008062188847212) (lf 16711885001) (lf 16711885001)) (lf 66528306077753) (lf 15033172003))) (node (node (node (lf 110511187370117) (lf 9150359763266782461976) (lf 110511187370117) (lf 110511187370117)) (node (lf 466969) (lf 9371954905720602493000) (lf 466969) (lf 466969)) (lf 7315693605) (lf 3408159)) (node (node (lf 15944596496389) (lf 14227767324) (lf 15944596496389) (lf 15944596496389)) (node (lf 57729259970569) (lf 801728703997820940) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819) (lf 3473761)) (node (node (lf 15100813471) (lf 9298059819944828796958) (lf 15100813471) (lf 15100813471)) (node (lf 1744981) (lf 1062940782262845478) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088) (lf 1144021517937393688)) (node (node (lf 1342130965958639626) (lf 9371900847131911159852) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 2056347) (lf 96768029491236) (lf 2056347) (lf 2056347)) (lf 16980599027) (lf 138550546030716)))) (node (node (node (node (lf 1335435) (lf 1144030862041055267) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 15033172044) (lf 103915728511141) (lf 103915728511141)) (node (lf 778271) (lf 1044931877552980016) (lf 778271) (lf 778271)) (lf 1139544861982818492)) (node (node (lf 9887797121271134789636) (lf 1144013271600185368) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16980091061) (lf 1728672) (lf 16980091061) (lf 16980091061)) (lf 16040911015) (lf 3309873)) (node (node (lf 10671562903) (lf 1080980466318344220) (lf 10671562903) (lf 10671562903)) (node (lf 59928551661581) (lf 8707655913298387664908) (lf 59928551661581) (lf 59928551661581)) (lf 1080994218402152620) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 12080971816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777863) (lf 1098975076840013872) (lf 1777863) (lf 1777863)) (lf 139104664576213) (lf 98966986539038))) (node (node (node (lf 13221568645) (lf 1080947480969052184) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 138554572243056) (lf 11879686313) (lf 11879686313)) (node (lf 1013431976714698912) (lf 15973449838) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293443)) (node (node (lf 10805698697) (lf 9150593950447406153752) (lf 10805698697) (lf 10805698697)) (node (lf 21475295280) (lf 738678308946083848) (lf 21475295280) (lf 21475295280)) (lf 132506789404873) (lf 3178821)) (node (node (lf 972865490711117960) (lf 9297915704756752678942) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1712209) (lf 792721505279934484) (lf 1712209) (lf 1712209)) (lf 1144046262788374758) (lf 3391869)) (node (node (lf 57728185999399) (lf 8265096200508301541416) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120967257) (lf 129754989854828) (lf 8120967257) (lf 8120967257)) (lf 8523817079) (lf 954857689941966892))) (node (node (node (lf 1122313) (lf 7379454317788934766616) (lf 1122313) (lf 1122313)) (node (lf 134702859460757) (lf 1080987067951743072) (lf 134702859460757) (lf 134702859460757)) (lf 1925315) (lf 3293455)) (node (node (lf 936845489046913160) (lf 954855485616750620) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1026937276495052932) (lf 8560081958509419560968) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9150666052578913616040) (lf 3391829)) (node (node (lf 10551960965571011592206) (lf 138549069316126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15101206735) (lf 855774099891798052) (lf 15101206735) (lf 15101206735)) (lf 13577312605488510992464) (lf 734173610880778264)) (node (node (lf 128104984289447) (lf 139649520484396) (lf 128104984289447) (lf 128104984289447)) (node (lf 1007709) (lf 6494001601647080685604) (lf 1007709) (lf 1007709)) (lf 1121531563521933528) (lf 16107044899))) (node (node (node (lf 110512261243017) (lf 10201169944) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 1117015860944044108) (lf 3825541145) (lf 3825541145)) (lf 15906709733) (lf 3522847)) (node (node (lf 99516071190675) (lf 16912449564) (lf 99516071190675) (lf 99516071190675)) (node (lf 128107132035269) (lf 882793497290637324) (lf 128107132035269) (lf 128107132035269)) (lf 62129722662989) (lf 3162467)) (node (node (lf 319523) (lf 1144001175227039774) (lf 319523) (lf 319523)) (node (lf 102762974726248130400632852) (lf 801734202898137130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219) (lf 1597468)) (node (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 6510321741) (lf 1062952877159186468) (lf 6510321741) (lf 6510321741)) (lf 17114816747) (lf 1144024267454660680))))) (node (node (node (node (node (lf 90119) (lf 131954482479180) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 15033860192) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241820701) (lf 103365233541158) (lf 6241820701) (lf 6241820701)) (lf 68727732084845)) (node (node (lf 9597722763) (lf 136349643374616) (lf 9597722763) (lf 9597722763)) (node (lf 12819341467) (lf 8855446078252865290324) (lf 12819341467) (lf 12819341467)) (lf 15906676933) (lf 3326245)) (node (node (lf 117110136283269) (lf 1135017065582231580) (lf 117110136283269) (lf 117110136283269)) (node (lf 7969930299079227113608) (lf 6272631652368769122316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110016824881924623630630956) (lf 3211625)) (node (node (lf 1400995) (lf 9371900839435329765406) (lf 1400995) (lf 1400995)) (node (lf 9002984002601856041108) (lf 1044928582776586282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306159701) (lf 113260637044764))) (node (node (node (lf 1089541) (lf 1144037463741677664) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 138552290541646) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843297) (lf 127555160834096) (lf 1843297) (lf 1843297)) (lf 14093884494345342271550)) (node (node (lf 43432789794827) (lf 9371846792941266337816) (lf 43432789794827) (lf 43432789794827)) (node (lf 516127) (lf 1826872) (lf 516127) (lf 516127)) (lf 66528037642313) (lf 3359031)) (node (node (lf 1253401) (lf 1135043453861691420) (lf 1253401) (lf 1253401)) (node (lf 61028331806735) (lf 130851279847436) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574827) (lf 3309941)) (node (node (lf 126455112851618) (lf 136350717116456) (lf 126455112851618) (lf 126455112851618)) (node (lf 1826967) (lf 1044932980823097394) (lf 1826967) (lf 1826967)) (lf 136905641205973) (lf 1144003926154002462))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 954873084245606472) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 129755526299716) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 10805682313) (lf 9372080980121890029592) (lf 10805682313) (lf 10805682313)) (node (lf 1663171) (lf 87970057486344) (lf 1663171) (lf 1663171)) (lf 132506789388489) (lf 3342661)) (node (node (lf 10671579283) (lf 8855211861385427648542) (lf 10671579283) (lf 10671579283)) (node (lf 62127843434569) (lf 1062937482922655764) (lf 62127843434569) (lf 62127843434569)) (lf 1974385) (lf 3359103)) (node (node (lf 31338833158153) (lf 9298275998224501112872) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101272277) (lf 1062957274937262148) (lf 15101272277) (lf 15101272277)) (lf 16712130803) (lf 13422362659))) (node (node (node (lf 9740205152083657170950) (lf 9371702677753190219800) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1098981675319459988) (lf 1144046258828066928) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876069) (lf 3424537)) (node (node (lf 3422740499) (lf 954857684640038940) (lf 3422740499) (lf 3422740499)) (node (lf 13490512007) (lf 7674728314962298044424) (lf 13490512007) (lf 13490512007)) (lf 7449960523) (lf 3424599)) (node (node (lf 8191075032088930599054) (lf 954862087652933662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16175079633) (lf 765703206855852070) (lf 16175079633) (lf 16175079633)) (lf 132507192107217) (lf 900809545872900120)) (node (node (lf 792726454291169416) (lf 1144013272942362668) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1007643) (lf 765702100364902436) (lf 1007643) (lf 1007643)) (lf 136905574121688) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 139651063988300) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 17047126142) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101305045) (lf 792726996664057898) (lf 15101305045) (lf 15101305045)) (lf 1711436585663037532)) (node (node (lf 13624500363) (lf 98966247669784) (lf 13624500363) (lf 13624500363)) (node (lf 855787295240175770) (lf 9372026969911710318676) (lf 855787295240175770) (lf 855787295240175770)) (lf 15369543845) (lf 3162411)) (node (node (lf 954862087049461892) (lf 136347495530524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8560262142083443753096) (lf 8707601870102859120652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639725) (lf 3178861)) (node (node (lf 10773348921001831055364) (lf 9150666011339979096094) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 729111) (lf 801737501433020464) (lf 729111) (lf 729111)) (lf 13724936103172250681444) (lf 138546787147804))) (node (node (node (lf 4630585349) (lf 774702701744455704) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 138552693194836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1585320401457348688) (lf 15838576696) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555359906676926)) (node (node (lf 10671480967) (lf 9371873814539030609944) (lf 10671480967) (lf 10671480967)) (node (lf 17114325151) (lf 1099000917779185732) (lf 17114325151) (lf 17114325151)) (lf 108807751488355205487820872) (lf 3375425)) (node (node (lf 10330573028832560988168) (lf 7379454321087469649950) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100949364644900102929432590) (lf 792721504877281294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735787) (lf 3424633)) (node (node (lf 26940786663461) (lf 1008905283852566568) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798002143725928598) (lf 127554087092280) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461493) (lf 1080956280485314600))) (node (node (node (lf 2617319431) (lf 7822131139562495524888) (lf 2617319431) (lf 2617319431)) (node (lf 1089970077883973778) (lf 138550545711180) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990885) (lf 3326217)) (node (node (lf 14027071629) (lf 927828389891653660) (lf 14027071629) (lf 14027071629)) (node (lf 97926681079912863791333380) (lf 1062937482117349384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803241) (lf 3457353)) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 62128917192777) (lf 12617678868) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489) (lf 3473791)) (node (node (lf 57728186064937) (lf 11543347244) (lf 57728186064937) (lf 57728186064937)) (node (lf 15101272265) (lf 1062977066146562152) (lf 15101272265) (lf 15101272265)) (lf 17114783975) (lf 13826023502))) (node (node (node (lf 10268778629) (lf 774702703892070424) (lf 10268778629) (lf 10268778629)) (node (lf 11437512781245633052694) (lf 8855392028460266979400) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 7047258149) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 13422362652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259987013) (lf 747685508469276684) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 3375457)) (node (node (lf 8191210140077751713934) (lf 1135006072748081182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 103365234393126) (lf 1728707) (lf 1728707)) (lf 132507057856721) (lf 954870333587488792)) (node (node (lf 1342096881098178570) (lf 8265096202707324796972) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1810587) (lf 846773497975144484) (lf 1810587) (lf 1810587)) (lf 8523833459) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 1008922877850550356) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 138551887888456) (lf 95119232770189) (lf 95119232770189)) (node (lf 794719) (lf 1062952877561839658) (lf 794719) (lf 794719)) (lf 1139548161054572732)) (node (node (lf 9887652997285959254020) (lf 1080962876816883736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1126003272882405530) (lf 14966390792) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 6912794663) (lf 3178801)) (node (node (lf 204823) (lf 1080977167783411740) (lf 204823) (lf 204823)) (node (lf 59928820162629) (lf 8707628891700623392780) (lf 59928820162629) (lf 59928820162629)) (lf 139104127590573) (lf 3342703)) (node (node (lf 6641602578041397330052) (lf 9372080983420424912926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 974871) (lf 1044931881311469616) (lf 974871) (lf 974871)) (lf 139104933028083) (lf 10603487262))) (node (node (node (lf 4630683653) (lf 83567984214040) (lf 4630683653) (lf 4630683653)) (node (lf 7583703085) (lf 138553498501216) (lf 7583703085) (lf 7583703085)) (node (lf 1013431976714764496) (lf 13960183888) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227907)) (node (node (lf 10805698701) (lf 9298113859841822457880) (lf 10805698701) (lf 10805698701)) (node (lf 21475344440) (lf 720652915320127496) (lf 21475344440) (lf 21475344440)) (lf 108807751488355205487591464) (lf 3506497)) (node (node (lf 972865490711134356) (lf 8264898036627138740254) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8191291231262545068174) (lf 738678309751390228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773485263) (lf 3187075)) (node (node (lf 31339370061863) (lf 9371846801737359360040) (lf 31339370061863) (lf 31339370061863)) (node (lf 8120901717) (lf 107764757299268) (lf 8120901717) (lf 8120901717)) (lf 9298262528114529304756) (lf 98967590559788))) (node (node (node (lf 11208351879) (lf 9371657641756916432920) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1080980470881976404) (lf 134702322573461) (lf 134702322573461)) (lf 1892547) (lf 3293453)) (node (node (lf 14027202697) (lf 900812289282998300) (lf 14027202697) (lf 14027202697)) (node (lf 954873085387358340) (lf 747672308692598792) (lf 954873085387358340) (lf 954873085387358340)) (lf 9150666052579048063144) (lf 3457359)) (node (node (lf 1279072873654468620) (lf 123155906297886) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 132505178595529) (lf 792723705108496420) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695729) (lf 139651063988259)) (node (node (lf 92919941079177) (lf 131952938975276) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270233) (lf 15839002732) (lf 14564270233) (lf 14564270233)) (lf 13872496543863466164312) (lf 15033720928))) (node (node (node (lf 11342651529) (lf 9371720692151699734552) (lf 11342651529) (lf 11342651529)) (node (lf 991289) (lf 9298239987019668127816) (lf 991289) (lf 991289)) (lf 7852564549) (lf 3440927)) (node (node (lf 46731190542357) (lf 15033171996) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874249) (lf 87970325921804) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787) (lf 3490145)) (node (node (lf 15100813465) (lf 9371846796239801221150) (lf 15100813465) (lf 15100813465)) (node (lf 64327135043605) (lf 1098969579281874982) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896) (lf 89620801110044)) (node (node (lf 11611234443) (lf 8855446056262632734764) (lf 11611234443) (lf 11611234443)) (node (lf 9224371956932425629850) (lf 1044925280483213348) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980599019) (lf 109964249628744)))) (node (node (node (node (lf 1597579) (lf 1144030862041055299) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 16643981388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843423) (lf 1062946276330897456) (lf 1843423) (lf 1843423)) (lf 2089087)) (node (node (lf 11610988683) (lf 7822320290746845429784) (lf 11610988683) (lf 11610988683)) (node (lf 16980091053) (lf 1826976) (lf 16980091053) (lf 16980091053)) (lf 16577781927) (lf 3162419)) (node (node (lf 10268893319) (lf 1144030862041055260) (lf 10268893319) (lf 10268893319)) (node (lf 100344827939109294114947140) (lf 882808890453426188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1135039063399415980) (lf 3506545)) (node (node (lf 8412526040113556504708) (lf 11274911784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2023641) (lf 11812470832) (lf 2023641) (lf 2023641)) (lf 139104664576181) (lf 900809546275553310))) (node (node (node (lf 10000375941) (lf 1134990677302804504) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (node (lf 1013431976446263456) (lf 16376103028) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3318163)) (node (node (lf 11879440521) (lf 9298167903037351002136) (lf 11879440521) (lf 11879440521)) (node (lf 1597507) (lf 747685508200841224) (lf 1597507) (lf 1597507)) (lf 132506789404841) (lf 3195205)) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 44535523156041) (lf 801728704534691860) (lf 44535523156041) (lf 44535523156041)) (lf 1080995317913796814) (lf 3416479)) (node (node (lf 57727112241161) (lf 9371900844932887904296) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288921) (lf 134153036365940) (lf 6510288921) (lf 6510288921)) (lf 991351) (lf 954870334929666092))) (node (node (node (lf 40134926082057) (lf 7822176175558769311768) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322458773) (lf 1117015864970772576) (lf 134702322458773) (lf 134702322458773)) (lf 1925283) (lf 3277077)) (node (node (lf 936845490254889096) (lf 11543085084) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 5302198343) (lf 96766150443016) (lf 5302198343) (lf 5302198343)) (lf 1925227) (lf 3424597)) (node (node (lf 10551960982613777399830) (lf 139648580960286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16174948559) (lf 936838893184614436) (lf 16174948559) (lf 16174948559)) (lf 13577312605488510992432) (lf 10200834072)) (node (node (lf 128104447402121) (lf 954862088592457772) (lf 128104447402121) (lf 128104447402121)) (node (lf 761883) (lf 747687701855387684) (lf 761883) (lf 761883)) (lf 136905708437736) (lf 16107462768))) (node (node (node (lf 7379454317793297612932) (lf 113259898847256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 1135030259721961548) (lf 8120639529) (lf 8120639529)) (lf 16443580645) (lf 3178789)) (node (node (lf 117108257235091) (lf 17046683676) (lf 117108257235091) (lf 117108257235091)) (node (lf 114912455598217) (lf 936836692819181580) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930637) (lf 3195235)) (node (node (lf 352291) (lf 7822347315643144585246) (lf 352291) (lf 352291)) (node (lf 134704470204565) (lf 93469226237994) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515) (lf 13087703068)) (node (node (lf 26941055131685) (lf 13423247432) (lf 26941055131685) (lf 26941055131685)) (node (lf 8389402717) (lf 12617809956) (lf 8389402717) (lf 8389402717)) (lf 2089211) (lf 1144024269602144328))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 16107602032) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389369933) (lf 1044926379994841126) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756268)) (node (node (lf 11476770955) (lf 138548666662936) (lf 11476770955) (lf 11476770955)) (node (lf 12819259563) (lf 9150593983432754987092) (lf 12819259563) (lf 12819259563)) (lf 15906676901) (lf 3162407)) (node (node (lf 810731505810817156) (lf 113254932774940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8560226109437932765320) (lf 6493992581253686394892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110016382146554406048989228) (lf 3228009)) (node (node (lf 1466531) (lf 9150593953745941037086) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 1062942981286101034) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867109) (lf 116559171977244))) (node (node (node (lf 872488965) (lf 1135039058432458864) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 123159530176596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12986944728738600517712) (lf 107764756545592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 43432789794823) (lf 1134990677303197720) (lf 43432789794823) (lf 43432789794823)) (node (lf 1040447) (lf 1728700) (lf 1040447) (lf 1040447)) (lf 66528037642281) (lf 3424567)) (node (node (lf 31337759285257) (lf 1144052852273938460) (lf 31337759285257) (lf 31337759285257)) (node (lf 100949364644900102929465414) (lf 720657313769357326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826572574823) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 138549740404776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 2023623) (lf 1062947379332612146) (lf 2023623) (lf 2023623)) (lf 136905641205941) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 810734804546076696) (lf 13221798021) (lf 13221798021)) (node (lf 1378164161560985618) (lf 1080973873812209736) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 106994141370981130044981282) (lf 130855037943876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 11879424137) (lf 10603446300) (lf 11879424137) (lf 11879424137)) (node (lf 1613893) (lf 103364831543304) (lf 1613893) (lf 1613893)) (lf 132506789388457) (lf 3375433)) (node (node (lf 10671579275) (lf 9150359766565317345310) (lf 10671579275) (lf 10671579275)) (node (lf 53331750395977) (lf 1098966279941685268) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281) (lf 3383707)) (node (node (lf 57728185999397) (lf 9372080988917983051816) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564368585) (lf 13154648132) (lf 14564368585) (lf 14564368585)) (lf 17114800375) (lf 13422362691))) (node (node (node (lf 9740205152083657170948) (lf 94568200896536) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825623079) (lf 1144052855897833596) (lf 3825623079) (lf 3825623079)) (lf 7315726437) (lf 3490073)) (node (node (lf 3422773267) (lf 1080958476085461020) (lf 3422773267) (lf 3422773267)) (node (lf 15503843527) (lf 129751499767816) (lf 15503843527) (lf 15503843527)) (lf 7449960491) (lf 3391835)) (node (node (lf 8191210140627843104918) (lf 1008905283181477918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1080987069898670280) (lf 792724804620124198) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107185) (lf 89620398833688)) (node (node (lf 1044931881915957412) (lf 8855337969871575646252) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 104576584825608356753915930) (lf 846770199440212004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056315) (lf 16912449571)))) (node (node (node (node (lf 1335429) (lf 1008922871206674467) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 116561655005256) (lf 59926403915789) (lf 59926403915789)) (node (lf 16980386013) (lf 846773498377797674) (lf 16980386013) (lf 16980386013)) (lf 139104664527037)) (node (node (lf 1155085) (lf 927840489486008344) (lf 1155085) (lf 1155085)) (node (lf 1126004373065187498) (lf 9298276029010826690656) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7449944167) (lf 3195179)) (node (node (lf 954862087250813060) (lf 138546787221532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5302231115) (lf 6494019602851450667020) (lf 5302231115) (lf 5302231115)) (lf 139104396091621) (lf 3342701)) (node (node (lf 10773348923200854310916) (lf 9298239963929923944478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 974931) (lf 96767761121328) (lf 974931) (lf 974931)) (lf 13724918087124272316500) (lf 138551552344092))) (node (node (node (lf 2483134469) (lf 10200776728) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1585320401457315920) (lf 12752224318) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148553160883421374)) (node (node (lf 13892837519) (lf 8265096191712208519192) (lf 13892837519) (lf 13892837519)) (node (lf 17047216286) (lf 15571083368) (lf 17047216286) (lf 17047216286)) (lf 108807751488355205487820840) (lf 3408193)) (node (node (lf 10330573028832560971784) (lf 756691603917439006) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 131405666967695) (lf 87970460139534) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735783) (lf 3449251)) (node (node (lf 31338833174565) (lf 1080962877890625576) (lf 31338833174565) (lf 31338833174565)) (node (lf 1777753) (lf 129753110380600) (lf 1777753) (lf 1777753)) (lf 139104664330421) (lf 1116985077504344104))) (node (node (node (lf 2617368583) (lf 8264852997332330070040) (lf 2617368583) (lf 2617368583)) (node (lf 103915996995749) (lf 139650057355340) (lf 103915996995749) (lf 103915996995749)) (lf 1876163) (lf 3178765)) (node (node (lf 14027202701) (lf 1080950779503951900) (lf 14027202701) (lf 14027202701)) (node (lf 97926681115941660810297348) (lf 1098966279136378888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789159081) (lf 3391821)) (node (node (lf 1279038238836817932) (lf 10603823134) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12396716465226540220488) (lf 130851816718356) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 62129856913457) (lf 3506559)) (node (node (lf 57727649128457) (lf 113261241024556) (lf 57727649128457) (lf 57727649128457)) (node (lf 16711950553) (lf 1099005863165591656) (lf 16711950553) (lf 16711950553)) (lf 1144050661371822310) (lf 14228414548))) (node (node (node (lf 11342520453) (lf 7822194189957278826520) (lf 11342520453) (lf 11342520453)) (node (lf 11437512784544570589206) (lf 9298113886230101524552) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 7852630117) (lf 3440925)) (node (node (lf 1220629) (lf 622620) (lf 1220629) (lf 1220629)) (node (lf 57729796874309) (lf 765699906978791436) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059) (lf 3408225)) (node (node (lf 10805829785) (lf 1144013272002838558) (lf 10805829785) (lf 10805829785)) (node (lf 1990867) (lf 936839992696242214) (lf 1990867) (lf 1990867)) (lf 132507057856689) (lf 1135014318682636312)) (node (node (lf 10994736873683535806474) (lf 8855392013067104190508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2056395) (lf 8560081973902582349860) (lf 2056395) (lf 2056395)) (lf 8523833451) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 1135023665269669972) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 13825065036) (lf 130303739125925) (lf 130303739125925)) (node (lf 778319) (lf 12617859114) (lf 778319) (lf 778319)) (lf 1139548160517701820)) (node (node (lf 9887797112474035109892) (lf 1116991673835913240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1126004372394033306) (lf 14966423564) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16040927463) (lf 3211569)) (node (node (lf 253975) (lf 1117005965339246620) (lf 253975) (lf 253975)) (node (lf 44535388872717) (lf 792710503989641228) (lf 44535388872717) (lf 44535388872717)) (lf 1135039063399416036) (lf 3375473)) (node (node (lf 8412526040113757855906) (lf 94569274638376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 103367511432038938879508502) (lf 1062946279820984368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641320661) (lf 10603749406))) (node (node (node (lf 4630814725) (lf 927825091356753944) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 139653010145376) (lf 7583703081) (lf 7583703081)) (node (lf 8302034753247350751392) (lf 15570796648) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260675)) (node (node (lf 11879440525) (lf 9371900836136794882072) (lf 11879440525) (lf 11879440525)) (node (lf 21475344432) (lf 720654014831771656) (lf 21475344432) (lf 21475344432)) (lf 108807751488355205353373736) (lf 3522881)) (node (node (lf 972861642219094152) (lf 8855193846986918133790) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8781650092566125265038) (lf 747685509006147604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773452495) (lf 3219847)) (node (node (lf 26940786663433) (lf 1008898681950797864) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973385241) (lf 114361827065936) (lf 5973385241) (lf 5973385241)) (lf 9298276040562678857908) (lf 107214464712748))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (node (lf 103915996881045) (lf 1135023666410520660) (lf 103915996881045) (lf 103915996881045)) (lf 1892515) (lf 3326221)) (node (node (lf 14027202721) (lf 92364077334556) (lf 14027202721) (lf 14027202721)) (node (lf 1026930679425286276) (lf 846767998537875464) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8855486620552901755048) (lf 3211601)) (node (node (lf 1279072873654419468) (lf 131951999451166) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14027448521) (lf 90170691354660) (lf 14027448521) (lf 14027448521)) (lf 62129722499121) (lf 89620398440472)) (node (node (lf 128104447402149) (lf 136350985551916) (lf 128104447402149) (lf 128104447402149)) (node (lf 16711884953) (lf 15973220462) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466033208) (lf 15033172035))) (node (node (node (lf 13490135177) (lf 12080840728) (lf 13490135177) (lf 13490135177)) (node (lf 8120639529) (lf 9372081006510169096264) (lf 8120639529) (lf 8120639529)) (lf 7852564517) (lf 3473695)) (node (node (lf 10182728842672787832836) (lf 16107044892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99135754527527676485877828) (lf 103364831576076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 3514795)) (node (node (lf 123156108132504) (lf 1080950779504328734) (lf 123156108132504) (lf 123156108132504)) (node (lf 102762974726248130400632900) (lf 11141382182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440) (lf 92369915805724)) (node (node (lf 15772000427) (lf 9150593961442522431532) (lf 15772000427) (lf 15772000427)) (node (lf 1810525) (lf 1062939679261130788) (lf 1810525) (lf 1810525)) (lf 2072827) (lf 927851487487967304)))) (node (node (node (node (lf 1335443) (lf 1144030866671910996) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 17046683724) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827023) (lf 11811618864) (lf 1827023) (lf 1827023)) (lf 14093884496544902529118)) (node (node (lf 11610988677) (lf 8265042148516679974936) (lf 11610988677) (lf 11610988677)) (node (lf 139100905971885) (lf 14966620196) (lf 139100905971885) (lf 139100905971885)) (lf 15503777959) (lf 3195187)) (node (node (lf 10671546515) (lf 1117024657037197340) (lf 10671546515) (lf 10671546515)) (node (lf 100344237589254090412032012) (lf 1062952875548573708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598572) (lf 3178869)) (node (node (lf 10847144904496058220550) (lf 116559507521576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1777815) (lf 97867272749106) (lf 1777815) (lf 1777815)) (lf 139104933028069) (lf 89620801486878))) (node (node (node (lf 11074117765) (lf 1143997876691763224) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 138555109113976) (lf 16174686381) (lf 16174686381)) (node (lf 843877) (lf 8707746012778725933118) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 14026924169) (lf 9371954879332323426328) (lf 14026924169) (lf 14026924169)) (node (lf 565315) (lf 765699906710355976) (lf 565315) (lf 565315)) (lf 136904835915977) (lf 3227973)) (node (node (lf 2080612379) (lf 810742501530239006) (lf 2080612379) (lf 2080612379)) (node (lf 53331750412365) (lf 87970862792724) (lf 53331750412365) (lf 53331750412365)) (lf 1144046262788374734) (lf 3441021)) (node (node (lf 31339370061861) (lf 9371954888128416448552) (lf 31339370061861) (lf 31339370061861)) (node (lf 8120901705) (lf 1540256) (lf 8120901705) (lf 8120901705)) (lf 8523800691) (lf 1008900885470511148))) (node (node (node (lf 9740061028098481635332) (lf 8855193843688383250456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1098981675319574692) (lf 1135030263480287328) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1990851) (lf 3293461)) (node (node (lf 936845490254872712) (lf 98967589584924) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 6912860231) (lf 9127264264) (lf 6912860231) (lf 6912860231)) (lf 7449976939) (lf 3473749)) (node (node (lf 10551960982613777399822) (lf 900818892124389406) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 132506252353737) (lf 1062939682751217700) (lf 132506252353737) (lf 132506252353737)) (lf 13577312605488510795824) (lf 10939990040)) (node (node (lf 97318121808009) (lf 1008905284121002028) (lf 97318121808009) (lf 97318121808009)) (node (lf 1007699) (lf 8560036937906308562980) (lf 1007699) (lf 1007699)) (lf 136905708437720) (lf 16107044931))) (node (node (node (lf 1006739467) (lf 116558433779736) (lf 1006739467) (lf 1006739467)) (node (lf 8120639513) (lf 1144037459110920268) (lf 8120639513) (lf 8120639513)) (lf 15638241477) (lf 3195173)) (node (node (lf 99516071190661) (lf 139650057355292) (lf 99516071190661) (lf 99516071190661)) (node (lf 128106595131529) (lf 1044923083876270092) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930605) (lf 3260771)) (node (node (lf 417827) (lf 8265096195010743402526) (lf 417827) (lf 417827)) (node (lf 9003002018649834406084) (lf 103365502828586) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9224480056519836713138) (lf 109962102112284)) (node (node (lf 26941055131661) (lf 1474636) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510321693) (lf 792724797640802342) (lf 6510321693) (lf 6510321693)) (lf 2056435) (lf 113262784528460))))))
set_option maxRecDepth 524288 in
private def p20216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a46ab4d7f8ce21d140ae83e50c4135f639e872a9af7101407a811319cd0a3e147815c9af30f2c09a4d5d884235726bbc15d1aeb332415c4d73998e0ada6b8c07718e535be20e82689adb12d4395406980da01a40114d6b8b7633a266cc41507760ff466c4d698e8e1a926b3c72b0bad359668187288dc71d1c37183969ac7172c2e684629ac3343415c4cff87ca33fa35cc41d06be0f3421a46b78d721ada6afc74d0dab1c6c36a4d5d8be218aa651c5af1945356e07a812a9a6f106c1558d369ab30eec1ff842a9aaf1884682842a84d30d9421d40e584d209bc07282469aab108c1568c5a9aa7040c1c14d51877e353e25285d89a9b0dbc1fa4d4b8932135a6a4c4c308c614242fa86109a8f12040cb4d378bd234dc6284d4588220e0a6a1c7470e8a340267ec3ff19f9346e35686b50e8e1bdc33886f51a360572654c36b1951350667e81130df2057433dc6b90cf51a9e39786a69a7f0ffc1de8cfd025634f63788d3b8e5e199269cc5c90b8a118a69bc13b19fd332e665815c9a6b1cf439d860a9a6717a467c4d31881e17dc30a4d2f8d5a1ad43a386f70ce21bd40ae83dd085533e61538cf91a01331e66387449a3b10641ff8d1c9a27344c33845fb865e14f22fcc5fb0bf2118a696c0190141342e1b785f90afd197e1b5865e8cf319e468582b69a5710842fe82ad0c6134a605783349a4f0dac1c14d2587fa105435686ed0e720adc21685570c15348e1218b8e86ff0dac1bf4d218dee1bd268fc4e90ac632c268ec3bd1a1e10aa660c13f022633040ae4c6598ca04aa66bc4c319ad179624b847b0bc9346e1c6842a9a3316642d384628b3f171c21085950b3e17c468c46dd81ea0da436e4d198c52345e296852f08c534561eb813499c310646704d138e8e1bb2670c42b0dda1d1c338874519c133ce20c8cf299c7102c6714147828e02ac0b24ce7876e0da46734d1198aa343e15a8d0d8dea342e37b86b49a130f4c26585e29a0f17a462a8cff1a0b1bb4681c7470e89340620c85c3054e188267fc4190b860aac3104ce38552338a67ec3bd085533ee3108cf98e8a1d1c67bc6ad056933d6154841b19e70ff46628ce90e760e2c39e86ef085533c62e182a719d133be20e8cdc99db0b841854ceb8e7a1cea364c6db0e7a1b2225bc36907620dec25b8c5499d310642f48cc50c421cec39e874899cf0dec0958ce58db61cf43314ce3883217a4662873b0e7a19cc3a48ce182ba0e543104cdf8ce21d1c376842a99bb0f3c66846dd86f61b74397866f02a5336e24b862899b318242158c6f98de1cea66bc5c7084212e423185fb0a5a18a266ac5950b3e118a669c6f70cf119b639e866c99a3103c21c4ccf8dea1bdc3984ccd854a3174665c2b5199319c4663c7470d5933162f48608998704fc62e8cc182a619c43a3866a997f046c62d4521883a148265ec5c7197716a465cc3c90bbd062e01b818a996f09fc1e1812c8d0f021c643449f80c21a1c39a8644893b127c24e83ac996b00f405046678e621bdc3334cb388f61352658c47b0a3526661388998995f139c0f74cad8932076c38743ef87360e741f74cab892e14ea0f7c08303dd32a62068382994f0f4c26885e0994b02240fc4ca388221852361c2bf06360b422a3c6eb0d8514162a3850499430b940114681857e0dd4167418f82f207f404181ed0d221c9c340818e8e4b01fc04a45e58ac6135a2eec5dd073a1792383c7270e0d1c8602480228ca31cdc32846338c66001a386c7210e6e1c1234ec2bf08ea0dd416846698302010c12b819c8c871cd434e463d8c8619a230dc63d0e49141626f848f0a0a111c38687350df5184e30983eb0c350b6e16082da80b301641d64c9f8d821c8e38987228c73038c2bd86c10c721974391858f04f203e264ec181007e088c0ca468d8d1a1cd435d470f80aa069a320c6410e1d326e39a86868afb1c3428344ed89d613b41fa424d8302122c2be819d001a093264cc6890d1f1cdc347460f89de07e228cc60f0a311a8631c86a0992f324c3274c958582011c24682d68cbf0f241c2463d8c7a197a649c7350d193246277851a991f1a2434fc7370d3d19563758654991b194c35fc7270d7d322e0c08047091a0662644c7270d01321e27a81f88a4310341e284368a3b14742258520990b05f4027819e99071d1c3384c8188fe134a63fc4850c2131261a484a5189131f60268491033d31ee15c84338e5a1cbc35843ef883a10cc31483ef06651b3638d86cc98f310741e68361086d136e4af896b094a25a226cc4db0892136263bc41d079e10e219bc41f066d31d627a853c8c030a542ffc6010bfe118a630cc6102da0c360a38022860f0c341cd830689e313cc27883f498e70f5409c44b78dde12d639e86da887f12dc21f84b498e31b74397866e98df1cf43774c6d879a10741a98c6707d210d2635c103026d0e461ca83910c4131a620e8353066f0b8419b4c6785c210741a983348a8317f4316453f8a82114c29f4c658ce21d1c33043f387ae04e2147c621027719e437b874e826304ec1cf8130851b0a3c1f9828c98c7123c273852a98c3047c0a2816c98bf11f42694c5d883604fc62b45158a1a14542314c5b8292059a62cc3c304f2175a62bc2a518a1315620a83b107f210aa629c273112d314608b815c884f0ef42134c4f81d60932626c1790315) (ReplayFast.packedGroup 6 0x315e20d8c56997f108466d486f87aa21ba657c423197d32962108cd08d3b00d434e470f82fa32ba343c185194915fe0c1870e84a70614343424d84a609322a0c4210a8106760c0819c833706040cd42d385820b4a16cc2c105b10dc61b7857e81db0dc407641978302065a0ccc181033106560c081948353060c0d4443b883a10ea21cc41d087110de20e8436886b107421a41a78306069a0d2c1830349068e0c181a2870f0dac1c3438186d60e021c2c36b07090c46162831085ab0b0416a42d785820b5a19ac41f066910f620e843c85d30b0c17441f9830a07e2199c41f06650ce620f83388c6310843184629884218a2316c4210c59313e0c38c4e82d7108c0b541658846059262dc42318b5059e211816682d3108c0b4462b884218aa317c4210c5d354e2f88d909a17172c6854cad830632b26a4c11902651bde2ef85dd0dee17146a4416d884605b26a3c2e106ae0c2a6a2c51d09fa2f52213c3bd082a04b469e84269a530f4c691c4cb0bb5336e2e68cda99fb14246b14ce1836e301266fc135027203f403441478846051a66ec13f1a6d331e24084d6984b171c2ef85e30b32335a56dc6c905ed27ee20a8cfc93eb02ac056802293e7046c6aa442b882a10aa4f8c73b0c1127ae20d811302b927a60c08d4693cb03bc69349e3998e0aca2fac5f50be6118a365c72f0d9527866cd85dc90e7143c43946658cca1cbc35882b493bb168c6c5438387060bda134c40f04d121ce284846290df046c0b78077026521ae20786b890d3096c09a47478bb21ca43a2c74708321d1431047b7999e17623dac5a30bbd1ece670838d07160a3a3d8c5a30bb909a620e817304d11b6e21182e106ae34a2363c2770d4b16f42ec44d9879636921c1c6d10d8d0de61b483788487265c2fb86a50706103c3db8243079e365c4368d9909b2363436d87b1054636444f247b1822604fc4ee46db8f6e0e0c121840f1b2e21a226cc9971b3204fc15489e1046e348c4ee42438db6265c3db886b0706103c3d887b5079a13643d989e913f612a41218c1a8f671b6c1c1840f0f6e1ec43da83cd04861eca3dac41d132e10e421a80d701a60d8426c87b310e627a44fd805d09522b6a3d9c4d9132e21ac3da47b19b1a265a36dc9970f6e1a941c1840f083a21b41ce83c50db621ac2fb89c9053618542c0859d0b5a21bc31487b10f66345a437c8751af627ca36dc383081e1edc436899710d61b6a436c41d06ca10d2435c27d04f621ca36dc383078a0ebc20786b90f6e1a942fb899713c60a6c30a858113d616ec6c285d710d621bc436872b06d21014164873d0db60dda4f5c8731af627c24f3c0f519cd278e4cb88691b0a278a4efc41d02ea33724eec41b1aed26661ca85d890e319b435747b787060f4420e840f02ea10e23dac7b513ce12ac60d47b5894e3092338c17518f10e0e352813f132e36843da87b710e209ec0898c5d0ce21d1c330866b13320ebc1db89ed06d616844f58409070526666ad812b13da03bc3e0c3c91a891ede3da8da10f6e0ec41de886f10d210446cb47bb854a369a3dac6a51b4204fc20d899707ae1ed43df87c113be0a6c2d18d8b13ea09c462b82a5046e35d23dacda10f6e0ec43528cdf07fe0f5c09f87bb0f6a277420d82a51a3626623daccdf07ae15143da89dd9b52354c2e389f28f7736843db83b1132e1a941c6838b19be0ffc1eb813f08360aa468d8d7f0e8e19ac3dd89991aa627bc3dec2710f7926664cb899913c21ef611b82b88f77337c1eb8da907420e0c4ee87bd0f760a6c6c54da987ae177a66fc5a30b4227723dbc6a507fe04fc66f47b58bee1ed43db89e113ca10842e38d910c5236546d485da9b57171c2ef4cdf8836337c62b4da98ac60a043094da19b42274a6c2c2a90b7609f420d8113078636146bf463b800e1bac31d4da19b42275a6d3c3ff027e350620d8d409b4b16bc6a94c87830a321a6d1c11302553686352841b1ab2367e3768d9d8e8e19c462e4d9b8ac6184a691c11310cd0e0e208838301de054a628c41b05563142352c6a51a4624f26ccc27b10d11b463a386d09b2f17dc14d85a30c29348e4cb827102e6103c20e8269132e3634691460f881e10740b883d1087104be0c2860e825304bc1c681289b2b171c2cf85db1a16335a6c9c3e507b6054a6c0c12b1afb34ec3584d4586d63512352c6a50536272238dc2a705691c6638d87189ac30e7c1d585de8def172425c85da8d4b3604352893c8deb10546b046a593a617dc156814905220a4c35285f71b22275a352c2451b2610546ac86f10e5e199437a86f70e621bb43a386a5132e09f41dd88670b7a35f42ec4d93830e10840a482ad023605b404481f909ea15026c8c4210b8e18aa6c0c9db1b0224f26c5c6131b16177a6a2c5a11a89363611b89d49b0336344e9899704e2360c1538d809b1b36344e94d8f876e356a6c6c149132e09c46c64d5386d610446a94d898236108c0b78165027204d40558d889b1b0a8c6c082a30236108c0b78165015e0ffc4e782b508321ad437b86f5085a0cfc4e64d8b8a1e142469c4d8981f601a26c3c6f50dee1ad415d4d858e8e1ab43948661057217640e7812c9b07108c0b78cbe9b0334744334d619ac235626bec11504da06f40964ccb8836332a39dcd7d0e750a3e20c828e9adb35b42eb4cfb883233ea6abc41507fa)) (q (ReplayFast.packedGroup 6 0x19b40a74ccf999e1762740c3bb094e1edc2154e7f83be06526f5c487032d055e24d8dea829f053c1ee81569cfb0fec2144dad9b5a12c273dc45508b614f273cc1a90b9a126c3184d599c4a10aa155c6fd1a760aaa136c3bb069a35646a7417f82f605fc136432186421bba73bc3fd085131461e1812a93eb0f14206843885570f0c1558cd089e30f8419342ab89e204aa09dc2ab02763142186c363099e0c2a0b5c3c7061505a60fc84f509de15d208fc11f13ea047c0b5816902420c3273ac06f00d6008a721c03f1c85337e66f8d8e9ce712c437586849ce30e7c1d483089a27344c6ad4e5180f239420b3c5c31aad047e0a2811f02cd14de29b82cc9b0b05146c24e6f8bae1cec3064e6d80c239ae32587089cd3045420a4e67867e0cae187832a98fb0d2418782dd18f9399607a83b7027e3192731c35b087539861da83bf113935b62c48d6c9cbf0f341b0843c9cbb03d45a449e7880a04544f34e5b827e27aa72cc3cd06be10f26b6cd6d06ed395e64486529cab140c3054e51899e0d8c1834b139ca22c4c72a8c0e962707f41048b129cab080c58c4e5197da39445f34c1583fa082c60a4e53840a3082728c1ff1615393e0218e4d89160672725c079060d2a1e1dd8a8698cb044c63289ea9c930f6c2154e478c4a34166828428950f0ed41e188ae913f0ec41db83b3113d22ce45983bd150d0c8636783209c8b170c5a5cb4b0851390e24382250339390608a812a9c7f0b241bc4e3d8bae333e66784289c77020c0f64e3986b210ea097c219025d1a5e1da85890806372a347c68f0d2d38de17083550615054e1ff81529c6b0a9408b872d056938ce711830299fb18ac31685cb19fa345c718c5ad0c252d2e3a286ec821f12e42ee410b81ea2d2a006c10f001a042a717c0f5082938b62c485d69c570f4c26583029c53335c2ee4e27893206a2003c6c5000d389667f86ec9c4700ec16d4e21858a0fd270fc3f90851387629983329a27344c62a413b82761892618c2c91861386e1d5816c9c33125c23e84629c2f17e43144e1589ee02340fc4e13807e0672708c48309d2118a148c5fd0521383e64682cc9c1b13442f14e0b89fa2382704c1c1183d14de36286848a6b14dc29a84629c0f121416b42f9894a0efc2dd8419061e0b7429483270da61b5417c874d07be187a628c13f18a1381609f815c9bfb0ba41d646cb8592311217cc6cb072e0be40888dfc9c0712241694e018e6237fe690842a9bfb016c09c4dfb85c20cca304c66d19d618220a9c13f02a537e6690842c99fb143c67e4df780820b526fac4cd0f6137ce16e8d1a9be30f5c6f7c4cd0bc536461fc83b1068e0b246c84ded899a17726f5c055035137a62e98bae9bcf12ac3634de58bee0a6c30c457d8dd215f26f1c5c70bc5378603a81309bbf17c46eec5c70c51376e1cd83a9026d37662e18d8c899313242314dd787ae04da6eac48d05b5374e08d81389ba30cfc68d4d3d89d2146a66fcd3d19bd373e08a82791b1d373636a874d0c49372e6b6837a9b93010416b4d5f864e357c30f4dc78c7a1d0a6e2c4d109920b5a6e1c2ad1b8317f43154dbf8e9604541cb412999ca04a26dec3e50c4133fe6418d0319fe314239bc3c50e6d36ee2f48db98b76187a333cdb10cce1a926dbc14902d91b2636483769b6b022464349e58b761882278c58113c90cc6278833106211a9613c86a49b670b8419a4db1822a09e40964daf8b76355a6d6c6e50e09369601d82d4810b02140504da1879e10f26cdc3cf0869056e1ff842b027e1bb4641815a9b3301e41e984d11a8d36461bc84b50dde10a256dc40105922b6c1bc4d8d8bd218826c5c14902c918266c986088b6f122416b45b38b6e11342d94d67876e1624201837b19ce12d41ca8d669b0b047c0764d7f893606a26bdc5f10c59330620480f51b1e0b246604d778c761b9a6bac47f05ad266669d86fd078626646c74715817601bc38a4d3f9a7e17526accccf085d34fe1c982f69a5f17c43144d1b861e0c9a66fc3ff19b5331602282d6998333941bc4c7d8a520c9a635c47f05a518d631a865298c3160439ec0ef07091cde20684348e6b0f2c66f472f87ae309220ac4151a7d1cb620a8d2e8e4f106c66046dd880a1b7238dc4151a351c562118c60896f0fe425b471384ea1c6a0c5c47903151c462058cc48e1710546ac41ef82f607ba361c4710d851c060de8c7c8dff0f2c635415f8836057a217c415085d091e0bf8246833f05ec0cf41ed82fa07b20f8c17d03e107ce0be81f2859b0afc16642cf857e0b3a168c2bf05a10ca620b832886f70da41bd437786d20dda216c4150859188620c862082b7106c0ad416188360582311c4190c45187e20c861e8c4f1064313432d882e0cb2193c417064d0cae20b832a831b05e40c6418982f2062231ac7270c69192639386488dcb1cdc37246bd8e6e1af233fc7370cfd0e5e39783968dfb1cbc396463f8e7a18fa367c73d0d9d1aae35587148dd71aac38546c58d561b1232dc6eb0cb5192e375864a8cbb1c4c32e46e98e6a1ba2319c7350c651bee39a87108cb31cd432c44478dfe111a374c6fb088d1b9e38084468dcb1bf422343e78dd20f9a31fc6e707cd0e5e3728396800f18fc00346378c6e001a31ac635000d356e08b815d8836057266dc3bd08531054214462588321892668c5bd18b1) (q (ReplayFast.packedGroup 6 0x1a9466884c9196e09ac137857b01c63c72791c17b009a127a790ca31046a274a78fca31046e268278ec247191e05ea69ac6af07ca34d234fc6890d3e091a318c5cd0c61392e1ab8e4a9e3701e418541a9807e06a226ac44f08aa1352229c44908a5173e22a845f0b9e1e2271ec4550586116c1628e3c9b970ed46e54f199a0618926eac0471ba93a3e74782d29e2f010c0cd4f158bae1ca46418d031b7a27aa789c0ef1e23064413240578346069402b849c8b6f0f1465485b706f93c3e0f581e50932317a143c28704513c362a284a7135535d617d8d749e1714745ea445388a6145a783c8b7059222925d7cf07175d3c26112851c9d7b122c10e8ebc9e0f2d140938acc9e0b087c28e405383ce014c0f54e959d2a189273ec33f1cf906a6245819a80a7014c0d44f03878604b42ec805b1e0312840f446b38e321aca77fc23510cd3bf61e6835319d93bee11b8235132d3bd66418d031de93be61548ccb07ca33ea77bc4fd0c0d3bd615489e507ca27aa6a4c3c304fe1762659c19103c91e26161836d07591b261e580fd1a910466659847b1dcd03b6124811901d913ee185830508fe0b6a17bc7870f12008a033c6c905ed01960818de080030194000806685970d2427d82cb06393bce2dd82a919d136ce1ab8db2928b13f4281894487e3106468186e307be27921cdc35b086e0e6c1cf833507e20592778c4011c7d3bbe1ff8d589d0316f47404d4f8772353a333c3c30ccd2b6e1d98ada953b13bc54e4a6b869629aa758c1c11d61394e0fe8e5291672a1c45946a587861a926d8c3c31b61338e09f8ce29dbb108476e42d989120b62776c5e91a013a8602b8ea0842b021c10a4e7f807239fa730c3c31cc1062e1e78daa82f305e40c546c380621b0a1bec3c506f9393e12e8e4e9dd7103c6cd4d0b8bee0a6c65147b38496342a2fcc2751999172e2f482a90f650cc62e685cb0bf2345c316408b87ea022c1984ee382de046c09c814700d13b8618783289dbb0db416183d70b8e0eb276dc5a30c253b5e03a84d69dab0f14206837e9ce30b1422d82c308aa0d6c7384ed185820b0c22a844f079a0d84181830500f21352738c53b066538f629d83389c57077c0cc4e1f87f638f26a0c363155d31467388c7298630e540ae428985120fd2609cc1d1826082c6064c1d83fa081460e47ff8bee0fd23fbc7ff067e0d1c3fb47ff8ffe0d0c3fa4ab187f60cfc18783211c3d2abe16082c300ee0f541824aad86ba2a92555c33d18612a9616282c31c392a8e289829f0c252a8616082c31c552a7e0f08ec4953b084c28d4a998b460f5c6d546dd901a1ff4164881e899309fc628425f8532064412f43819d3e145c275862886fb10341c042d986fa0b62260c4c1099118361db86dc8c0f181c1ed860c952b0f44652470187b60f946a0451980820e9624282da8163002400580b087331fa43f6846280bf017c554418f830e061414a412f810e04ba02fc05f031e032c54e418f8a32063c5588eda831f017c1d28aa505062a745518a9f15423b5c06280b507321bfc54a8a9904b600ac556818e8a33146402f8edd153a2a8c5558aaf1dae031414183991542095c0f58a9f03fa265a0bdc17b0e013b3600780a09d0b00fc7424aad88ca11e423b8aad00820b6a762c4811d7b00fc0cc4399874a0e64770813480bf017c2108423055e2aaa02fc05f153a14640608a98956715ec123405f953a3b1402f4ab19dba0e941cc8257152e04da557cee315452a5e24081e3007206620eec1dd1da9017e54b805f154b2aac28ccecd1545017e0688aa91d7a2a940178edd152a07140258ed100be191c33f8eb5031a083c101846508da11dc5588aa1155e2acc277856f0a313b4620e84231da13af654f841d074a108c1cc8ebc9dd3192c3414ee788a6146a772c65901513aae0ff8eaa9dc72a940e68aae9dc3031409b470f8cfa324c3874edf89c607c276ec29915513b6e76b8a9c9db314a4512449b8936069202ac0550345318e1928c629daf107421181769dab014c24c81a69caf395c04a4ed387fe0ee46ac4ed1824a05da760c04d1d813b3e04181f09d9b0ac45524ecb89ce07c2764c54f091e12c2763c04f1d813b162108423055d3b0e027819e9d83124c0cf4ebf809e12440cf4ebd84ae04dc0bb4e1f8762387a75dc5c30762355a75cc4b11d6f1bac345457f893615fa75ac02f031110e61e884389d670f5c2f1409780620b3464680969d6307f4757c02b18993ab627782130d0d39ce2478e729d5702047534e7388da39cc75445fb89d2126c2b285fa9d5300bc62642d7992a0b5c01d81ea9d4f139c11c868f03e13a9603086c50c993a8e04081f086530b741a183289d430eac6bf862894d70cfc1a38a6a9d3f13a428b4531879210442d0837e85cf14c417383329d3b11ec24185da9cef0ee473b4e9b877210ba282c4670a093a661ae823f0ae53a5e02a8e789d2b1d343a786d51a420c9c1c48428820314a463e85c31b9901b61e5806d020204ca749cd0f0855308658c8bed041e308217fc03b08fe0bfc16b4e9189de121c10b851a842b085401f80a09bd7085c6f54e8f890a122430949ab935e12944d54e8d98462ff41048b209d1704547174e8981ae2efa71ec3bb069638f2743c01d00220282742c48703313a0613b8e8098ff122c0cb45ab882216ac63f837e9d07) (ReplayFast.packedGroup 6 0x15ec07c861b0b210b4607c865d05a1242657082f318650fe61fc83fb07fe242249bc93b126e13f44974ee98302060c0f24edb9dd205e253ec409081629f2667c3bb199d3a5e1dd815a86430c3c19f84fd064210b263cc17318f139e64d0823313a5291e01c89ab8902066a255cf0d135612ac523425d84ba3c5a730c04b004e018272cc46709220bd42a984b09c3711ac0bd82cd0d7a1a2258cc4790cfe0632585cb191615022e0458e1a824339e474b812102d91d162f482a9027e19e415b83950e8937f62e485c508c633547b54c218a66377a5fac1c31d512c7e5f58bf503722f7258ccb191842082458f4b19841e082c58c4b0b97f62c2c6104c53893a37f238ec27518a509be2e1826e87130a7c76d43278e2e1c743688d21085a10bc1ec8389064d373678388a881d303a408343a982e2046c6c5439b815e0e6c0b983e907da0cd41d481649ae71bc42dd8115054e132262dc5fd0c512a5601384670636273e17982cc8d9b0a9c6b98eec8c6f0a9408b83bf827e19e216cc9cd06ca35bc29089d913a2162472c8bd911ba272c07a82c916920b645e343838706276c1df840d081e3dec4e843bf93aa0e0c4ed89cd18f2272c1a484a50d9a219c1df89cf06b618da1dfc3bf069216ec20c82dd072e373408881130546316c49e46cd98f2272c1e882f9086e0d6c4e7438393aa273436689d9152a32942f8840f13ea397c730839d087627444e5862906760d6c25282c90a46273c6f982dd07051b364ea86cd13ea2742366c9cd0b121b3472f89ca9ef727646b2c589076a359231bc9cb139a148431b89d09dc70d946d04d899b1205147714df18b8e37c27bcc4ef0d0d3dde1ff842a99b3162466c4d658bae35947764f0b939a13f42a286031e1505861548d03190605827bac3fd08590e6e0b9839a9e370d8c78d4ef187663bc2155c27905550be61a082f88b970ff42e54cc1876e330225fc4bf0bb531be1fe8c6e9ee70aa42948622851f045c147439199fe3dca0b0c15f02c20f941c847458e8a1ab2311cc831a06188c31283e5186139266818d248e5b0aa435686b50e5a340c6908e4907212c2e1068b0a9ee71bb42164f718bd2182a7b7c27105711aa6354858c9c6b0ef41398e34898313047b6c23b03d50a3e2e1828e9ed7130c2ee4f69822605827b3c27f113538861b68e209e333c643764f65894a156a637cc6f0c15197632e86c09ec713fc3054d4d8d7a1c122ffc4630bfe35327b0c4cf191538761ae8e1c9ebf03b40344dcd8a52373468d4f5d8942156a1bdc0f506f53d6e07a81529eb3003c00f81069abf0a7c7884c7d81ea36421cbc34918fa14a418782dd0da6357c1ef8396870f349c1c383c719290cc6198862a9eaf2d8c0d68b769e9733ec7a582b49eab08ec5ce4c5f997e3c7462f861085b3011416c4f53846a0ada7a8c20f172d3bfe77f88829c030d347004f4f869a10ba700c6ed1d351aae355868a9ba30b7474d86ed0da237426ffcdff0d691d1e2dd87470bb20f6c70047478b761d1a07dc6af057503b607d80ec82970eec0a54f4d822e0a940b0414b8d5a1ad46818d2102953d2e357866d1b2535be2078d6e9e930a6c5df4d5d994a0e746ae4f47836e3b027a2c29b17513d0e1588b90894f129c11b8560851b061c0c2828c8e53315c39486748f6f0fac31542778b7a09dc3db4f418c521ecc68b4f3f890a120c1bf4f1b874e0e742678f1a81bf01d412080de95b70d2456d4f3d832208ec0f24e2d876a38b26f3c3bf1bcd3cee1da8f358b12175a796c2b710e321c40aa414b9c922792076c14b01d93ca614c89969adb09d45d8405180a2221a647c075047604e4398c1eb03ca0474713407180e203fc09846e9846e269a354c6e90e3d067e204809302a901462fc8051009f0eec79986f90d6e1bc437e86ed1ad2320c2de8275054a045c354873118ae09bc2ec82b902c2160c0a0804f092206e41238c8f033d1ca60898f2880a3014447a469797b22f442e98bb088370f4479640519e6a049479d85f90b12100c1da8369083616f413a82a5022e175c6b686970e520afc01a8c831ad21b8c62b816102fe014279dc9f50bf223ca6becd7d05753ce611a82ba9e6b3cd479bc27f17613cd62fc882e8cf319e40ae4ef587de14cc1ac83e907d60ccc1d386289be70cf46f94cd385321472380c3bb055216ec0898ef50e021bb479a828e8d5316f408b826b0d5234846698f368e63175c39487311906348479bcc571e6b0f742154f3387fa10aa6d1c27f1b453cc6203860b07c20c722b8c2310ae13cbe11b82ba9e5b0d9421e46cd86921b32795c8eb01ea21da794c5bd054a1322793c3bb04ea38d278ac2c91e291b3620082c9094a1b32792c191045d3c561da840106ed39be0c881ea9cab121416946cd877e1b3271fc5bd1cdd16b62038e548b3b16b42ce84629a7f0d6439b46df811e089a366c3770dbe12d4366872b1a7d13de27b83108c6f0b2431b4ca9878a32a2170c3cd05c20d4c1824ca18586328256dc401094a38fc56d84b507261cac6a84efd8b763be2719c35305c20f347198efc98d719443234bc98d620ae25e1c27f078616ec1548f148c6f2f0c6358bc887df14cc1ac8e3907de10d207bc1fd17f901460288141028618dc32e80f68baf16f413a85d69e3b11ec2694cb784ea1a9e08b8cca899309fc37e8d3b0d4e)))) (q (q (ReplayFast.packedGroup 6 0x7ec246819d08cb099c5bd824f16fd088e57d8b530d86088c57d8b53095e07845c281d316ca12442458467035613e45bf8abf05e600b41638b7d03f60b3c1268b890c72174c021846509662bbc382869d8d7a0062167c25704b22ce45c482cf0d0112be111848b157e2bec5a984f903f6322c5c08471005a12bc5c284811c623b140cc8af715de010c12c831b16722e24167869c895f2bec5a981fb095e010c0ca825716fd12be2458abf15f62d4c0fd8c8b17020bcc0168471044613e459c84af15ee2bbc54a82cf0c732ce455f8b7d0262049c44542cf84b22e241ba82ce895f322c5c08471007e3af40ca8b8906ea1a045bf82cf849e2dec31c8b7c8447122c55f8afb16a613e40fd8b9716f23e0c01f8b7f059e088c6458195170a2e0412b82f3039e2ce45be8131024e216a167c1fb15f62d4c27c8b971f0600fc5bc8b7f1f0a2e24237848b157e06ac257866904ae12042468b8517020bcc2aa80190a8e1c246f4843e803300b417982cf06e6043400c8cb4895f2bec5a9848b157e2ce425786c3992a2e02257c029035607ec57d8b5309f22e5c7c1803f16fe3e145c4846f06ea12bc362864d16fa049c31c800116f60bcc1278b850902384a257c02903f62bec5a984f9172e3e0c01f8b7f1f0a2e2423786810d3a0bcc2818b85090206745be824f024e03e45bd448b95f62d4c27c81fb00722a5c5c2846709162e5c5bc8f830aaa2dfc7c28b890d8606ac0ea8b6516fa12442e984af0e06326c76180b316551b0e0fd80391f0a2e245cb8f83152e2e1464581951702093c12b8b7b16722df42bd80350ba6152417780c91705122e57d8b5303f62a5c5c2846709f239fc715848b091a2e245c080c715ee2bbc12782570d85076e0ed8d4a9567038c5594afb840a2e2a566cb57040a2df2126c1fb18fe393c2458e4d1c2606ac012804700722bec5cb8acd1c62074c7368b87168a2f145e98baf16e605f404082bf009a018c322863301c609345d34e6d840e2ce45c08b8516fa2d941798a95024e0134362864d00c52bee0d581fb15d23e0c5808afb156a38c40e9847115fe2bb457a82f30922013409380630c8e19345ddc6bd0dd60b3428084b095ef2eec57b4cb18ade32c2361cb3916f62df41ba80310c721b0a566cacd040e2afa715c0391c552ef601d8e0688cb07ec727866904ae11942438bbc979b3adc2594bbd83f638c40138043177a06540d581d31a36081c5e68bd316e612440268e6d0965346e5c38b8517022d9454a82f30922346a5e9cbcd05e62f125dec1fb00863e245e98bbb090e06640f08ba91772174c5de4bd38cd212042438bd29f1307ec1038f89171219a42408b851bd3174c5be4bd397a637a45e64bbb97763e261038b7e9f0f3e1c57781fd15d53e1e10481ff16a53e1612c8e4c972f2e5c106820716f12e5e5c381ff172d3e0e5788b0104022bba1f9c07507e539962de84c89acf05d46b64a7981ea359a534ca69068629e2155c1150555188e15486228e9b2d9c5aa81b115810f8615283d984e63992194c3bb06860f6419486d10daa1bb43a6842907b627921ecc3bb0b760f841ec8b4a9f0303d41bc4f7f8552369a78ccf1913f53df62e38dc09ef7067c1f285ac9ed710141bd4f63881e365a653c5c7194d3d0e2e38dc29e1710441fa45cb827e172a729cd750bb91886335866d1a061bbc310838b0855362e08d816f1b1535ae1eb8d889a8b04fc15481550cd6320c6818e05072a363213ec70b04fa361a0a2c11b02de051c0a280689a6301d409b44f389e60c425e4cd3b1791349e23f85da9a1f0f4c185425d891609723dbc5c70f6e31da4e7c46b139d31ce0a485fd055a0a4a0f7cc9b1926321422181ee8c6316ec31241a5834a126c3184c158a26327a607c47b0a2d2fee20185891ad509ee03d8c72825309ec07a805d02512fb668789fa97c703bc65449d5853634c24e9c187030a0a5a4d1c233134510e621c8b54939b081c5f1443996f2080c57842d993a610e4433817505b1272e1ca8cca8873274c46e82d902e624f421c89d7079e272409f8273054a315c732867513a234ec39b840d0b520d8469389cb01de1ca61e08d6288730b6446e8173127a0e0e09f872885b30e0c16c8ee313ad0b661c1843905b2219a1c1c9cd0706275a4e6c9d5139a33bc6a289d88873106c4ea8439081e3c2c4ec4be797ce30547298c0e97cf2fb45fd820117cd38c60f089e88a1f143c7184f1782de27ca786c171087938361eb8e0c9d530ffc6614d4d805211a41798375059e346e6a684b28437086c73f461f88e6083c75443938da2340c68d83930c3d27be28184fd13dd3c1e2058f6293bb0f5c4ee43898a260e226d7c3bb1b5d3b6e6ff82b69b7b17a4767472d8d5a1cb438d8d03071636f2095c11504f204aa767c27319f139062dd827f19f5327e2fb829d0c2d2ece5d98f431751163e23a858e89c7138c7674593862a0bc4166443d87a210f22c7c3750d02327c2c9454986ea1a0464f858e869f1524192834e9c2f2ba407c8af296b3085c54b447796b22e440d68b6c831b11dc019818c8d2700b476d80608cb702a432d86928e4f0aa43934d6384e6390232ec1731cbd186e2998d631c2d16461b083cd086905960ba8438828b02fc0a28164825304a4778439b86b60e6a08ec11d02de02b40b2422384463b1207cc0e306ea) (ReplayFast.packedGroup 6 0x9cc5d845499a0619b4278cd931a0112e612084cd0af112ce36a8df2895f0ab46ae44ad9cca1ac2246c71d1761122e2f88c5e889b0b741a2852909e236e2222c1af183510fe7b58f81087b11d435443ef86ca14821c2c10307090e9e1e78dee874718d404a4393868213f42f48f710a520e4c39c435f876a162471f403d807a34b4084435584fe29e2168c58b0b0a36b2167c1731dc509361e786b906be132c684840d0bba0e9c126426786b603e2128c42505b109361818d0f0912388a02cc05918a5019e1d982c9067a0b74033422384e6279a10dc13f0c19081e0078f590b6d07ce1648c2683bf172425c85e283b315e4708857681d32b6456a81ad15a1018e208836b0a6216843e085dd19720b0423f80451eb20e8c2e485c501d2118c2fa806283ab10441e485a10ded074601689ce834f005c01081230f11067660381c317fd06560ba8ee282fb0d546fd40f982ea10f2071c3650e6d03861f7853307d63772031c4ed0c21011e1758e551555010e27485670a3500d623f8dc8804b154c2e982f503a210fa003c083064a196c0f9400195f62d8c0038bc7008600041008afb173a011c0fd848d033a093c645820703a6009401a80cf15ea2bcc1338aec806b2eac5d1826716dd00960fd8c8b03a607842468047033a093c07081fb1916074c2468e2b008e067412781ab1f0a19a41038553004a07642568b3716ea2da417a843f0e06190c5594025835600d45628025158500d601a8e588087001c000820109f207ec57b8bb517222ea42468c8b1c56384c0d581e103a62b1c5dc8b6d009a033c5db82f51cb21c243258267174209445a081270052018a01ac703193605ea00cc491037a12c475b8c84800f2bec5b18035000e2efc0008207040207ec0218b9515fe00643348257089a32740e98c4f01c32dc45d68267174900660fd803f1f0a2f3c5d6802d00b60b1c5a18131024e0dd40708ba5049e1a5c00c40e186ea11c40704043806a00b45df84710002081c10084f903f6120433480f91f062bd45748e31024e09641278b0315e60dd470b80e3008503e60fd84810cd200b4238803f1d8a384c7c281e1049e2e3c59d8b9b171a049c1ba80e181c603e4021c50305a100d60038001040e08040fd84af006a2b0455a8a9f159500d60fd8a97172a031c57f402584ce076200cc8970cbe2242003c00705de0bcc00082070032009455a80d515f9009606380cf1591006600382ef05e60004103820115e22b040648b92800f2efc000820704022bec0fd8025000e2d54578803f193a3e1412b8b9b167603845c74007804a2efc00084af040e07ec0038019032a086c0cb8009156a11240d3804315d9006612b825915d22c0c0708af4800f128423882c7057e05f464e8ebd04ae093c06380b7019e04c40ea83070032020c5628bab167e2e7c016804b0b26038c003401980322d1c567812703a2216a00cc5d3006a2ae459e857b003107565988b27165e03862e98034808706f40214025977e00041038afb01c2009401681d503be2bac0638aba83bf07540ec8491035611c4103820103f6077c7c28ac504462b3c64285d3179907560d58471040e08040fd8b5515823e140ea824d17362d9c5c785d309222f3464240e1977e0004103820115f607ec1678445092203845aa8af116ce00fc0ea8f85171e122c56040e1859e12442228bbf0002081c57d81fb03b203840e98b6b15da00fc7c2801916e9038657d80010402081c5df82cf096612440ec804b010611140d5847102fa2bac56680e10b26033c5ae40e1857e1aec36286330c9a03840318125024e2cd401e810704b600645b044b389662d8c2488548896711140fd8b5515e2093401f82231f0a2e3c245c01917350b3e0d58bbf08e20004103820115f607ec24582cf16aa2bc4126803f04463e145c78b9b0ba635342598b3b0e0a095c34e42cf89160b3c0008207095e15260e98aed016e2ca2257cafb16c5122e0d5848b177e0004103820115f6321425787090c9615240ec8555809601822a4c00104022e72257c1ab08e207ec25984af16aa2bc401f8f85171e174c5cd44af96c612b60e98b6b15da174c01f8f8516e907660ec8abd03a62aea0ecc1d903be2d42245c4710d122eec34542cf8356010c000820704022bec111824d03be031c575424d95e202cc596422395822ad405b8ab680871244179802d08e2386c0bd85011d7100d601a847108ca163c2a4854709fe111438484ac8033174c238802d03a2006416685030a021634386843e80331b042a387230e12163427f843e80032df40008b8108e2088c1758afb16a607ec00c8b7f059e06540cb80430072120459c8abf18a22e140e8812710b100665bf81ab00022e04238822305d62bec5a984f903f60b3c00c824d1c62086c0e98b89170a2afc5b285d30922346c2598d4d15de1c1459c803f0d39006657d8b5300022e04238822305d60b3c0d584f903f62e5c5bc8f83007e3e145c48e1309022e142aa85d3087e1c1435e84651672006403c8abe88cb00d434042cf859e095c01a8b3880032bec5a981fb091a011c645819d16fa000455f81d508ca2d92000cb7d15f62d4c02381fb00022e247c28b7e80032bec5a981fb091a322c0d5822305d6122c5b281d303ae2de45c285550ba62dfc21f86690e122ce432581270001122e57d8b53008e)) (q (ReplayFast.packedGroup 6 0x1f2c76884d318921f22340c017058a0b0c70e87e109fa1f2a334c2c1187e0b1400b82c3066a36cc3e482f315c6034c5e0463585521cb2019c0331631071e1dd8746806f00dc0e3462d88163dc2033c40100cd179e1db8f808b2711c42c945b184122fd2271c20109c516162e386348ae30edc7b5446588ea11922a1c3ff14f914e62078e388a6f38f400b45199ce2005a282c21d153d13de1128e84811b023427b4473954a005a222caad002d106e2fe8f40872f10641cb43f1876a2b6a1d1c5bb07e10cb61dc8f4e861b01e41864327913603d447f41c788f214dc0bc416b808214640b58e068377082c1068aea81d31d3407481bb16a103a60db81b501d106ee0df8b6a833b06741938b1f036a06ec5f7419d865a06740df81c718010cb65ee8bdb039a2f7a193c1ad0366111218fc4731d5d01ce1ea807302650c3e03a8dd684fb05d420d40a5846609f200bc0a5002e17e43bd42f7881e3052095c2a50b7a045c193813d18ae19d420784c902ca1d8a00bc017014a1e6418782f7022205cc1968149064e1744160801108be00842278bc713ea042409585b116922f641ba87ed063e1db2196c79905ee0cae1d58dc2863f16ec1538eed09921d2a17bc79905ee05cc6aa42f7814a17443cc84230b9e0f14187879902920c9c17b80a4861f1e6421180a50ba2046c187801707a2173a00bc0170fb10c3e78b8798857b1b4c3a5844c803b16f408a86e2802f1e6400b87f1057a0c7400b80a50846174418783c7003a046c2e7430f857a005c21180a50ba20c3c08d83cb0b9d0c3e15e831d061e1f2218ec4110d2d0c3e3e680a506863a6c3768d030da2113437c86b70de21bf43778ceb0b76005c22d84550a861dec4e787630fc20ffc7b8827f1a920aec27c84a10ae10af615e86810bce1a5c3f687d119b2029215ec42508260cac1fb8017014a1f3415e87cb0f9a02941dd8e7d0df21adc38942bd8c060eec15e8755103e20343c8830f067e39f437686ef0de21b4436786fd1a7616f413a85d71b9e17642c2877307aa1b743fe831f063a37cc04985048657005c05283bb084617443e6832b103e203473e86f11a761e442e7811b1b9e1dca195c017014a1f341dd84230ba20cac3c18e7d0b9e046c6b9875886571f4438586f11a76108c2e885cf0236373c3b142f7803a04ae40f88290f220d543b9401d88b6117c22a844f073236f43b140178bfa1a041fb80a507760b0421586ed0de21b4437e8d3b0746005c195812b0bae1d64334877c802f17f434083f7014a0eec21583a30de21bf419680110042007400b878f1e760bda1d1c3a31e2e1d8a1d1c3a30bfa1a041fb80a5077610ac3788d3b0dfa1bb436882c10fa20cac095ccd118c204aa195c2ad02920e741cf83c71a5605b429180a306550e8e2fe868107ee02941dd842b0de234ec6e785fd0d020fdc05283bb08561bc437e832d1e2e3cd43b7432d8bfa1a041fb82ad029202941dd87cd1b8618b41d5852302da028c21586ed0da2399c2fe868107ee02941dd842b0de234ec20887831002373c78b876886571f343fb832b065a0b743fa43218b1216ec39d8710814b0294190879886f70edc2028673096a1a741bd4327883a0b141b6840f0ffd0c8619387e506421fc43bd845b08be11542278c5d0cf61d447768399081e365c3e143218fca0c9c1e7841d08b611542e38c5b034e065429e40a784e635f46b140a5814a1f943e680a706420e8c1938cef059e1f843f683df880e0e4a1d1c173064f02943ec4321864205cc40143218fb218741678cef100a202454a82a70ea21adc6de87690f7a1b02053c7f11e861f92052c7e5014a029c7a187f0814f1f9405287cb0f9a0cfc1fd830f054e170c74a85c3054e0cfc1fd84170a520c841de811508522d2c37683df0dc60b74053432186120ee419f83fb08521bb43688ee10146362c3b143098ec61f846a087c8814f29e43e440a58f961f9435c87e106121e6436a85c70f9a39ec31782a30fda13f419f83fb061e0af421683210dda1bbc37c8c830d9e1adc523831d0ea600c47a98f4d18ae029c052814107450c263f0845b08aa14e43f887cd0a5210943e6833f05820b0c1938bd7188e312c06980cd06ce2c941e9831b1eba0c2235cc7990fca2adc55a87f10fca1ae43fb8ab90fea0fec1c84ab98d721fdc7128e9a956f1f2c35c87f70f9a148c6e886b90f911b161dc8df30da21b1255ac5c718b52ace3e58aab85921f2254aceed101929e635c87e0948f04fc6ad44d581ea358a182cd031dd90c0e1ea82c105860c0c182807b09a9273e22d845f08aa113c1cc485b82de216608d8d708e771cec71647ab84fe30a23c4c2c1002200841be8ed50b5e041a391cd6d0fc91c360b78de08e07305c611820118711bde1be8e4f1da91b5673d8dde8d8b1bb473e46c382ea37821f9c16f07e51b060b883f30f551af608d8edc82c7171c0b1865e8d77103c1e7886c8d730d8c55046a98582207c29888288d3b16040c541639aa6058c67746978bee1a020d3cdc3034d1a2e1538166870b16a41c246818846052471046698b020e161e583848cbf10741e787888cb7078c5234639881e10d231ac3cf0bb518ce51c8cef1475184647688ef059223ca306cb17161207f458845f5820635e22e9cf33071636322dbc1bf1805163e0f28e2703d50fce08d83f28b17) (q (ReplayFast.packedGroup 6 0x72c0da8ad303ba2f8229dc33317f22fcc0e58ad286670ccc56f81bf15b90cce0e28e0881ef305c07b8c2285870b0c1628333002d14e669c8d28866b120423141bb83760cd2290c4bd08c5141e528833f1491138644b84cb1115120620885f30b361852003c4e7000d08261618209002d0e3e00d8ecc821f168c08741ff83fe2c821aec36b1e150cd64cb8b9d16ee0cd40dc89e917a10cd67ab8b9c84130d7419a410d801e007c086420184020822107c3d703be33546fe8da884130e3c5f541bb841e06ec5af82091601083e5aa8f5115e107f60fe820e88df13a42b18caa841f1204237820f139911be5838205161d08066098be504022fda1c7cc1d1819097612e865b0bb90dc62fe8cbe8673092c1b84313855236342df85c1071e17a420c840b027e338c3a283391a8a19cc675863f0c5a1384237820d062615f219cc13f0671138e69b89be866317f419843d587aa351a1abc3570a790be617c895089bf102466144d39b26182a254c17319dd129e2cf83d2893f0a9c722429f853e3c4a248c235134512060fe8bf11822080c58d447d880617a413f85bb0b1227c4716441f856e1ab435a81f99a0634842e9414d83f238540a683f4874309c420f408b8742022a239c24311bd0f4e1e985c71a45117e205860888ab3b546628ca8889f31c4778443987ae1ed2095c2ad025510be23880310599107e139827510c1100623681c9189906c602681b100c10fde2248ee6837b06f41fb416d810206c4101816c87f716541b843f7804e3c8a1d9c48103c2135a1d2c1d70afd05ee026817b05ea00a424f43998402138c347823886ff22cc54383b1076e22ea1bbc3c906ee16942ed437788fe11f41bf436f8dda3dda1b6c27317d90d660bb8bbe86a7171c1e7818b08fa178a1a7c2271626276219cc2a918623632196c2a714790c262a584df0636141a181c1b91d7d0b861b7836d1c3106760f3819d132d07b60ff8081192607b201dc03b074906ce23681b3092212c2148c56709d214f20b0c31502c10a2e2498ec70d5614aa0fec1fd041208340ff8be883fb0a2c58681fd16290a2e100820b16090a2628a8c9e834f0f5403d8cec82db139c7608c9903e1058e145828882c3164c17886bf0db20d3a075c0eb0211057e637842e82b718340ad8beb03fe2f920adc2090406303209ecf87087104ae0a48290820f0b4c7018d268043005c008835d00421f64008810702561f9455087c9068e1f2a095c107002211cc3f882c5002e0b0c19a80210fb215143e58347061202bc3808798820f004423987f100421f6400b82c3058a0cd405187cb07f6041c3f283bb08521bb40b080af0f31041e008845f089e116c22a810707321f2c160853115421f445558c40820f004423987f100421f6400b82c3058a0ccc29181070fca2a843e48e77060a1bb2083c3fd077634146dd40218022041c00b83591b3610343e8877b07ee008477a87f102ea0e6c3b1879901ea1c9a083c021002e004416282c306b20cd421282c1020e34fc43587cb0fa21f24164812b0f86160455180b505b21dec0498b228257005c00881071a7e1f443f283b506b21f2c43587c9059210041bb84b50e56103c21a83d10ec63bd43f885bb18b1041e00b80111dea1fc43f285bb05860b141ac83330a46113c3f68dbb0e921d2c25a86fd02561f442c483b50baa1f2c25081071c661f22095c0171a7e0042083c5891e29008600b82c3058a00441ac83330a463bd43f8844f1b4214e429087e50fda1f442dd8dbb076a162420187490e9612d437e83770baa12847198ab280231f2c0b6815b002e00843e480110fa20d6c39b4021802e0b041628c6701760b82008c7e100221fb427e844f08b6145c16086ca8023057c0ad8017083e0b0420785f11c4204f400885c71dd6058c2988d530cbe0d4c3cc87d1054604443e48401076605741648673096a1a741bb401182b605b43f08455089e1f9400887d1020e18e41e68020820f05b43f280110fa2056c3f0801708aa113c1a980218f92134c25282c9034d00460ad82c10022008476a837d0b5e041c0b8812b0f31069e1608c4282db056c00b816d081e398a0b6c16d0fc21fb427e815b002e0d6c34b416d82b6005c1ad8da082bf14640adc7e1002e0b1422d82c308aa1f640ad853b0a6e1fc419980a3015e0d5c3cc87c902c238020adc7d9002e069c05180af0f32056c00b81a7015e1e6405187d902da1f8416282c30ef604fc19687e50e461c2c74b80c30dda1bc4379839506660c0c64186fd0e32148c3e4815f069a12946a882b10ac10cb654c87c2834f1dec3f087d902da069c3cc82c5002e36cc3e48d9f0659069e3ec8017058a36cc3e487cb0ef63c5c3b1831d18fa1f420b6c7ed089e116c3f087d9002e0b1416181a70f3202bc36d8339066a1f24291833b0d020ee473b87cb0a2e1bc43798d3b0e32156c2af81491b160ab4369816d0ec619a41798111056204b20d3c7cb089e116c3f087d90fda1ae43e4834d1cee1bcc38c86ed1906005c20f82c5058613f428b86c10672148c253855b0fca12a42e387a70da60b2417987d115ce0f2403a81a68da713f41608c448d83028c7a646b9802e0b141ab8db3155e028c0adc763077a044c0ad877a894f1f8425387a7002e0b042ad8f650942392c3e446978fca1f8400b82c3058a0ccc22a844f1d3e) (ReplayFast.packedGroup 6 0x8b2009c2a1032e03840098253161503a62e38eb31be22ad42b1856b088a1cbc0c0818501c20a64009838f03f903861148be70025019e02c80e90252098407083cf0316378c2c084a109c2223c033888c84c303d41db818b0b0215c4370863d1ac504a61e785c7025221b41f5862b054609841bd8e5a825304a4130c0e1002e0f3c126818b1bc630942c084a10ed61d9c03387648253171c6e180e1002e0f3c2e3824d074e30943ce879302521e7a10dc2a503cf09c468840e981d2079c1b9800d02b205dc72e887683cf03a47a1810986e600340bb8e5d108d03a602c80e90212160455a852d0a5e111468c821b0ebd04261b987b3088a042471441878a66005a074c0e900b1060e0c181810482079a084c187001e007c0c0810904c10dc655a8533002e17f42e3829b0b46365c28783ed031e106a133c3b1076e213a074cab50a66005c2e38dc10546370c0bb852f0a5a342444f80e90bba34643ad815381ea17aa074c5c71a122ad429980170a5e14b46e184c3099a15ac24d80e91a32106a074c015001e06043c9807d01d101660a9805904aa0dcc2e385fd0c5211244ef85c70bfa18a41eb818b0bc616d41b8845904cd1126224844b04cf099c29e4353846e24a212ac5c707ae178c1a9818b02ea03e40b2835b07d60fb43148cbf0b3e04c434b825518ea0a5209bc2711359016609b845f00b1130609f866488bf054c78b83b1080a10ac3768c8318ba255a09bc15300b23c5c26883b1080a10ac37c86b70b8e37041518f530bfa1bb464183d708be178c2c085a7197e12dc2cf80ef026e3a8478b84c11e7a0efa268c3b1080a10ac3768c8318ba252a22fcf170762101421586f30e321be435b86ef0cda1bb4641845f09831a3c62e892888bf171c1eb85e109423c5c03a84d10f66171c22f82b7054618bc2918561069a18dc4a6445f804208c411a83bf0532097c0c8818704ca130407781f70dbe053a1dfcc5d12790166502815307ae171c2ef85a70bc61ae42fe8cbf0b3e01642e38dc1054610e41df863713110efe15b86af07ae177c2c0845f01de04dc08883bf12a901662e38c5b0bfa0f5c2ef85990b4e10841188f1f1e4200843ea8e0d19660a6429a8ea1154e016235cc3d70d7a1ace3ea8d888d3f0a9408b86788d3b0f3c6f1469784b6062a347c2711e5d054e7a181528d030edc07a82731ac6134c3318d3b09f213fc33686b1029e0aec0478a0505b208c478f862d85323c92269c0f5076e10146b186630cda33ac269415382a618b443d4665854a344a316c3e1129d054e31681528cb7168c0c5462d8c5a211432d8f6310ed196e09f8d530546344c440462d81ea0f8408a8273082a33044aa894d06c23baa2f5c2730cca358a0a9c15312b6211407a83b7080a17ac6c9895709fa358c6e3860a8bd719bc2c3cd3b1ac5054e0a983e1110e220462e867319d6062c44185838b023bda2afc2a31ef906b667586cf09fa157a0a9c373076206b4377866d02a60d2c4ab8f5b1105054e1b983b1035a1bbc3368153108a255c2c1895a82a70dcc1d881ad0dde33ac367866d1eb6220c0a988868abf157c77b458381ea13f46c9815e82a713f477b81530abf0dd47984383945621fc2af83828afb0bdc128455f945621fc2c184270abe289c38586f90d6e1bc469d86fd055a17f413f814905760484352857d1b61160e213855f145e289c6b9870a8abf128c1348a2f091b36f45164465853633f2213ca2904db28ac2138d6704d909ee0b889f284db109c513870b0dda320c1ff85bd04ea3a0462e826d133e254c507811b02de09ea213c87f1456109c2328383011616f408a8a2f054e13243a586310736196a045c5f7081e022a1c1c38312a5109e514887f145616f413981151432102423285f7144e27ec1a58e81084e333c79386f10df235cc264805b09421adc1518f3912a60524517899f13a2048411d81e888cb28ac43f8a29145a119413f855f0b0605cc5df848d053218b22c1cccd1b7a26122afc27f199a254c251c173065511962328a270826156c2af4465881609fc1e185bd0a8e28644fd834b1c3e09b466784fd0dde161c2c184a302be19b43678ceb0bd217ac6c98f311036207423245479b7a2a2a232c6e70a8e1192334c1cf0d8d197e1a5834714d91756266819100a515e64bf85d5151114460c88c8e86830cfc1a08a84898b144426285788cb728bc5108529145118fe2e38e9d070118b650c851d13de2f52306cceb0cda3dea304ca7119ba29ba2f9ccdd116d175666e8a8a8ba702bc00b445d88ba008a2dbc817103235aa2cfc0771dad069e54184d1034d16566fc86b48aff1f3c68c412f825e03da1cfc3ab073e13342f0457d8462016c25081cf03d2267a2afc9fb0dda320c62e895282c70a9c13983bd02c50ce613983388abb17b40db869f1d810ce615383bd056a157476742b99a720fa41f582e71a320ce4231416382c60ae42aec3db1bfd0cae1958d548ab717f4045c14908460ab46e1808b0a81152e265807707a90fe6359855c82c7340413989e2811b02340b1433383fa0b62162ced9148504ce1e88171023604ca104c03f135507265708bfd039230da0d6c3f90855004e0d689968013002400980a083ff17dc14a41dd858a08220dacc23035f07fc60b41ad836a0ccc0ee81af183e06b460441af835e16da0dacbf917e6))))) (q (q (q (ReplayFast.packedGroup 6 0x29ca0a9c00b06fe054c4438eed0e9e348462a888082a704546de82731c5e28d2045c27304e22192008c08b0022054c7b18a0682a7022c008800b13be3bac1ad853f1ec628341b9800d1e562d3c2948a0082a302bc6c5401182a228c4503800b147a0ec420280111ab2255a008c08b00221f740a98d6b1105054e3ed87df001628f4301815282a30544143800b141a0e3e50283b1080a35644a54287850e054450282af18aa1be435b87bd07e6266a157c2a31b0505461c7800b01160a1c1bc83e718aa1bb46418011082a0a6c00582af051a315437c86b70dde19b43768d0319060ec4202841b077e0a9c14d8d591a021ef41f281511251106e62a86f90d6e0a9c7a9441598ba25721fdc3fb1b150e3e04585f7053605240c7838f050d0fee2e98d6a87cf022c143800b07ce10141fd413b8b8604ea1fdc379053628dc00887d512aa04fc1548cff0d5a19ac3de8f531342054416c43e7850e1f541c7c0111ad50a1e143887700160a1c506808b0c060e3a143c08b0c06002c202837f071e0a1c440834b10f50a1e1538881050e0ec411a8eda850f0a9c2e185a30c061d743b0888110ce0ec462a849f1c8e1be42f785ed0a4e1adc14387bd01de357c42b438f81ea09cc08a84150fae1f4c0a9437f911203d41398115082a28da073c49501cd0d264a484c113f10b16162834886f721544bd80ab12e90de62fb85c504960fea1a4c8bf09822152162c3e104e63a2c4c540e78af60edc20c840506d210fc2c685ef0e3e189c32184e5048e039c1f3415388320da408a83b70b8608b433086e3054e09cc6b4826f092a088c135857b0cc612d4681840502a6340214fc6ad07ca350a14bc2a7045a09cc5e4428798aa1bbc25a83b1096e10f41bc4267854e06b409f83e11a2622f2130cdbd19ba099c09e425f84e224ea09cc27119f1042e54088c5015629da045c13904be05d4005808b1486098467f86ad0c660a9c3de8f531416042c4d342618a320984413898f1ad6298a130c26112b5042e08589d884c305d41e7839b07520fcc29f82c50dd22e6405e8dd284bf002c0458a431476002c09c825f035a0f84443425f8b860a9c1cd82c50c4a1d2c69d8887045b0edc26a41ad854e098442940ab822a09cc660408b8272002c202808b19ba17a41e78eed19f206b43a4827102ea33ac7b8822d015624dc4b489770a222512055c1750a320f3c1d483f31ba602ac4d787ad1ebd08b62f484251e0e13f416c89ff021626720d6c5e91b7a0a9c7768cf119f21d243a8858104e233ac35b8f71056e13e41188eff035a214444a885f02e60a640c8825f050e2eca0d6c4fd10f5022e00581ad045a10146618ccd01de09c4361808b138508b600583e1111106b60d6851912ba28343f78d6a835b06b4461832d04c106b650f84fd09a622220cecdbd108d022e0ba84050c6e330c11b80ef0d8604c44dc807701160d244da4139801604e20a9c5ef087d04e609c8153080a0abc0c2819d055230bc14c81ad076235620d6c13f1e421a7a0cec13f0cca28da0c2c13f030a0aa46898d3714bd06163328a6082a704e44ae82a70b8625541d88d5712b504f642788550d16214a09cc139027a360c6c5816f054602bc29f815314b6299475d8a6282a70a8c5eb82c5140a3aec506413d845a054c09e8c55022a1bb444d8305113104f609e889b1132224c1538eba827b09cc1308e2f054e298209cc1ad07ae0fcc08d8d8b02de03b402a80ab015e216409c8017016602f40348bbf08a2115c0c081850532135c09e819c835b08b40a983b118aa1bb43788d031a7613544438eed1111054e0a981ac845b0cb413088c1045a22e2130c0f5076e17aa0a9c26102a60edc45e41ad835a2a4c76788bc82a7098454988bd054e054a130c5e9117e134c3028222845b0ec40b38d1104e6230a0d6c6811101022e09f840518ae330c0d686728017022c0058a0884530a7c51c410b87a205d4288408b845208b4085808b07a2002c13e81750a22098414b898c85c309c4666426184c20a7e11b89a4852f333413889c0845308b4045827d045a022c005840504f608a451c42618c6e2562114c17512b204fc661869f01de378477d41a184663dba0a8c191047601d4659858f034214541178229011e07dc0a8859d053d08b6005810b0413101451983b108561bb464181a998ba25620c3c1a9030e35ea0cdc2331349042e78b808b8016022c44b800b01161c741b9800d0215022e00588850116002c1f089588117022c005819b1dea0ab400b85fd0292274c0d48a3f01ea0edc6b186630cda09cc08a819709a6053c18d8a1c8117066c0458209046203d41db80a68413002c51f800b01ea0edc13989e71ac6134c3318d3b09f218143368ceb0d6228e40a78f070d1e023c4eb862d1349066e005819b110908062428306835317f4232419b81ea002c1b9837f080a28cc21585870de1065e2028d8f19ca179a094c32b0182019a074c29918e50386156854080cf370c15683ab1b6d01661568149052d002e02c806704fa01640058066802708a4104822c801703a42fe8ddd0a5e14b42998f7d1be2171c21083731b523acc26185630ad6002c0c0818508c203842da829d08e61ea4138820080170dcc759856b0ac6130c6d48017041e0b8400980170826023409482850bfe0c44005809d033608aa094c2290352) (ReplayFast.packedGroup 6 0xfec43f81330b46286413982a71a3a203c4098815022a170c2fb81490536063c2048ecf056a3d2c1f285ed0d5a1abc07780f301e235a4336826b033e0554122824713da02441318d8503fe1a8c0c981f50e4218ea099ca03091a04cc2db88b482670a9c50c84090c3a17a40998eed027218840b387490e9e0ee46758d210c1610b418c833f029e03bc0ef811b02de34520efc8ab10ba366444e4133902220546b58547115d015e02b8133028b05cc4fa413380163d0c517405780163d0c02b86030d5204cc51740fd81fa046c0b78147084605242fb8151023a0fd422e831082672834045c5f702920a6c0c78423082205241b587c10a6201142d083c906f2379470384ed1e7e34e425f846280af3d0c0058133141a108c517836b079216a40988a37143e222452189fb0df21adc3788d3b0dde0ef430689db0532051402b808b022a0aec09689a902bf06dc6054145899a0a1c2f041339e86002c517815f146e150c50f8149079204cc08d816f02a204740a3806d002e0ae400f80fd0d9221bc0a28a6b179504ce09981e681cf0d2c073842c826727ec1de86ef0cda1b3c6758a650266299a0afc00b1e86150c517815f03be287a073c6ef0cda1b3c67580e683bf04c42d483c903be079e08688c283bf27ec3778ceb0d9e19b41de827317da0cb407d8a4282bf3d0c51b415394421b1450741338b0603ea098c11b02de040c68a410d869610b4377866d0d9e33ac44380e79dee160427e80e70c1503ee1a584fd02be039e7988d93058e1cf206fc2330c1a03ea06ec2731cd1014e1e485a11b5500461ff89fb08560ee4452400b821a039c06f800b00a60f44008817502660d946b780dd026104ce0088133045218da099c05302ea10146f080ef198504c66668cdd04e2271206fc0e700222564029839b002e0f4400887e31b1103762888075048201c406f808501b901a60ba811b028e0e6c00b806881cf002c00888851b7a039a087c173167d01a6034802301fe04ca029c053021b0044504405380a60044104405380a6002c62a86ef0cda1bb46818011054e0ce46808d111b2609c4077888502de046c076815102621c340a380170f5e01a2029c0111465002e008800b148100460088053032a054c086810f071d07662e58a0a835b01dc1b18d0e821f014c008819502a600440868053035a33740878185830a28d209ac23f099a04d20d6c40503423154377866d0dda340c0c282a71a2206b42c08cf312b506b60c28eed1a02097c6c9839f01de0c3a0d0c185054e26246ec8cf11a6609c43a486cd0b0224d43368ceb04620e7c1878f7101de13e40a7808f041a18b44a1415380a60434008800b02a628340c2c5f70b4610e43d8829b1b2e130c4f0861307da14242b6818f058634e20a9c95d02a606540c24153832a257409f81530cca2a4a0a9c95d02a606841d88d9f1e65068617089be82a704fc2028c5d198619cc077866d19d60554047830f073e1604303863709f20834118862d069104d603a8e6e8213317466481a0815736f44c4405380220434005805301561aec0bb8f4906e600340bb81091cba224c087c3b11ddd02ae05583e10ee21dcc44d85a3021e0a6c1bc88730c2502ae42a87a5026a1094055810880a7002c008810d00a6054c0d683e119ba06ee1708862835b06b46998dbd034709c4420415382a604d40c1c13f054a022c3534135931609341bd405380a6002c0868153084a04d20a9c4250589014e008800b00a60044266810d080a0a9c09a83cf1bda0e9c0ef81830b0216e42e28ce9044613343b783650482076209ac00b04c2099a029c4cd06e604d453083cf1bda0e9c0ef83650b8a090425c85b5090e014a09aca371bda16642d384cd079e077c1b28183047a12e4120851f08b60762086c01102a6079c15f814906e60fcc6c58151023a068c00b83f302de046c1eb81351ba6043412e80bd016602fc10785090aea06ec27a822a857f1ec42d185f702920a6c4f08613031e15b416189dc83cf004416781e6853f0a9c796829f056d0ae63f7802100450a1e2e4823d847a17520f3c153001605446c182a305720fcc14381e7141634cc75d813683cf29840f389b0850f005c0b7811b07ae362468a828710b603bc1d88d910ff6059c3fc42b98572293c5258ebb14990ae600b83d71b120a1c4038ebb10150a1e00b83d70d65054e00882cf02a505fe227814e827317a409c40e788320edc1b48223022a08b413985c3054e065c33086631a761b8c15f84751ad2340c25a826f02fe039c13541538022054c00582b9050e220462a86ed1a061bbc33682e71e563154377866d0dda340c27842e7829217dc1b985a30536143c0c786130a1230f4278837518660b0429c82d2850f0a1c1bf8c54850f054c00580110572281400885a3071237b4121833901ea0a1c4db822d054e34ec35881a085730ae444d8a3705720c9c50f8115045a09cc0cb8cdf0cc60c5c74142b9829217dc1b985a307120a6c1bc8ded1b2e143c309818f04860fa427c8509015622fc3b988a910e634e40498ab11a5222b47478dcd05ce2c740668bb481570e242d18ded04860a6c30985090a1e101407a83b701560dfc21482b9050f024c0a782870cdd0ae619d85a30536184c284850f1b2e203469c82b91a5229a21bfc6f1050f34ec11640ab904a29fc69c80ab1a52)) (q (ReplayFast.packedGroup 6 0x277c00f4053827e27ac33b8a450966294200fc00b00ae004400d801f14323bac1ad840f0b222604426897112fa04541e08053130a170c1cb40538cb6259200dc01100ae002c00d895300a628b4170840b19ba330c4de80ef0d85014e12a8a028037002c00f801a808b05542f988b4803f055443f401b80ae002c4a9401180ae004400d801f0f8203bc0228ea90b4202ac26c8ded00a61f04077896f12560a9c2e182711e9501163e080ef0b4202ac26c8ded00a604dc02282a501f61f040778cc3081229fa055cd0b00c5011629882c10f46075200fc0110036002c02b801f008a058c4b280ab07fe296477783910772141c2a58a4481570f5c2e38d531bbe30846f8852d0a5e005c3e78cd51b2a129c2ed82810bca184a022ca05003f0e246fa8243003e28641b88045027e067c6ce866a808b286404983ff126608cc14f8984803f25fc4dd82a50211006e02b80110016006c00f80ab01ba04d44b487c101de1e6c2fb8531008a0b042d08411079203f411b8235125624fc14e8dc50c32178479f8122826b014c4ae40ab8156259a07dc13f13963d2a055c05314c20a943e080ef027e330c1ed828e803f006c00f896514320ffc07d8a54803f281400dc01b0156007a091c50d1a7102ae05580dd8f8203bc75440ab8f8203bc26c80dd1089007e00f801b07fe28640558135024628a209ac981130a24cc1a582a70b2a1ef2055c01b003e28641ff8953054a369c0558123151a0e4419d8341034e197a091c3ff143203ee1a58d9f085902ae45b88b106960e4200fc5c719762a640bb8d530546006c1ff8a19003e02ac09f83ff1b4e1c6c45887bd10b902ae4c08933109a0d2c3de8d0d19b5007e50c8a9907fe168c6538dab0cbe0ebc21486ed190631742c5884c8037289c4aa84d902a5004602b801b01f60044055801f03b2281200fc01f141904362058cc28157015c4a58011803616a402b80fb003e004408183850a8604340558135192a0994091813905c2271c76989b28273172c62e82e10ce626e43068f28824704d4091899504be25cc15383b91d2504d603b84cb1bb606b2091c95d1dda170c09c82a70e9e355c4978d21077210b4496833f00ee132c1ea89308157007c08681230155022e2d4808a8247061409f82e109c5043608183c9029e34c2055c5430342262a008c01b00ae03ec00f80ab021a004409181350f7606ea09ac5cb0305048e78d8cba802300443dd88c51da6228a008c5cb1b3e0042086c01f021a265419c8852821b043400f8135024609cc0d14135803e0a9c4ae410d803e32ec78d813503fe007c65d8f1b026a04341398122826b21241dc813c82472fb46998854821b007c65d8f1b048205dc1518bb305320a9c00889490dde18344bd40ab80ae006c07d801f0156077c09f8ccd04e634dc45f40ab909e02ac4c5401f997a007c0868a051be20ffc09f8f7d054611141e4871b056a378c6d5859719ae09c43d4410d997a252a00fcab50a5e14cc22285c708420f241b58dab0b2e169468b8015003e048c1d68d0905d103ee00d80fb021a281c1e48a0b13fe039e1ff80e6821b281407dc01b0b52022c09a83ff00ae05dc07d810d04121eec46288c1054e04ec31a83911ea61ef42a889d91eaa218a104c13f07fe172c5df8e3511860a9438d8f53053221d2086c10d10a607fe0788994821b05dc5df82990b16214442a8843046a1b3207dc057026a006c07d85a91c6a043462e8ccd190609c4376885f1eee329c1dc88a0821b38d41ff83c9021a21ea07dc95b0b5203ea0f3c6f90d6e0aec1a9895681f721144ab83c913f61bbc3368ceb0d9e0ef407d894e826b006c2d481350116054a0efc1551179054e0aa888081173584045413580ae255200dc0570016006c09a8a5312ca295c2e58a591432171c55a85230a6634240a9416392ca38d444841358016006c02b816314a9006e005805703be017c09a85c70bfa111431582a303ce28643e7872f02ee104c55a852f0a5a14cc29185c70bfa18ac54d8bbf050a0fd4279801b1a320f4c0a941e792fe204409f81170e5e332c13988ae826b077c2bc81e707ae28641ff8135198631740778c830dda3ddc21683b90676182403b84cb1bb60c2a09ac983130a3bb409c87491266183409a894083cf079c71a88b70b9622d20f3c84d01e226120efca2902c728645168a2702c6254a0b3ccd317a9058e1a58d9f1ee905561398ccc8267170c15382731e9504c620685a919523b540828e531b3503f615380fd056d022e2d48103070a375c17f85dc80af002c02b808b02e612a416789f507362864516840914520e4c5104091854e0402045c05700160244099808a81fb1ab42a486ae811704c404587c10a6201141b58411063a03f2045c131011621da098c13102aa0fcc0a88017023605bc0a381630fe61cd20b1c1390f521cd20aac87702630554098816304e2215c65d8887054e17a477681671a060ee469288791e36220a0b1cd33110d05560aa889307e605bc657813705460ad43568d031dda28d20aac131110103c64fd86f11a761bb46818d69077a170c1538273022a058c06e826f1a023c64135812d01e21572099c057067204ca045c31d0115053e1d58cba8267002c02b80910b860a9c1398dbd1e9603bc3e08a3481e733ec15a839507163602048ca03026617dc0a4829b031e) (q (ReplayFast.packedGroup 6 0x19841164045803600440318d6f02ea0e0c1348545081e215402280f5143e015c0bf4069855a061a031c06900c633740058d670552006c00880fd070501b600580f504fe101409e83b50b760a9c14b8dcf022a01b4330863d0746065c3a58d690e663404318826f0bb217bc2a7848f037204c2031c06302760f444ad87e9141600846c4413b80c601a430e813b12b628ec1cd81730a7e3b645eb413b803600441c1840500160ed403180690b7615144ad87e70fd6221c1cd80f504fe28946e582a7052e373c08a806d0cc218f41d1874b1ad21ccc16e82df13ca09bc35285ef03720b42098c2ed05a1018e005806900360044031842704ea04c2031c13b0016006c6b2895306ca0f440ba843707da04743e78063140504ee00d800b002235941c1410b98f6379a07ec3d9110d01a60058d67021604fc07e8069054a045c0ae86751a76221c00583b501ea368a085c10b01fa04ea085c0fd00d2265432e810a8277128c4ad40fd81ce04ec03480fd0016053c13d827d04ea01944a784fd12ad053e2518844829b09d415a82af12b904f667383951b9504ee09d80690036002c008858912ba0f4408d817117b22efc43485b2827701a452180fd111101a600d8011084e09f41c1406381da01a202bca1f1322024c2be401f8a52158438b86d11a06113200dc063003e342c00d401f803e10342c8401f8276002c43b827f003e015c4a5401f801621dc13f820701c6006c3c483c5081a00445068ca5091610d406b80d31856007c255413b827604f41cd8a0113fa02444ff413d881a156c506413b81c6281a09cc2bd10f904de15a843318b104d6249852a826700b40b041318642002a095c54d18c5048e37a800a821b00ac2004109863610ba07ec355001503be016859281cf17e400540df88da16c2056c0411ae902ae385800a80231744008406d822a1322032c40306bd00761e1801c8037006c4fa405984ea2ea202bc00b078604fc5e182a90b022f8c6324053864a0a2a00dc0e302ea006a022c59112e9006e0b9804502e6002c2fc8845001617e4205840d078a0aac337873f129e255c77b84fd00350116443840d078a002c155867518ba256a00dc60b0b022f8c6c9400b8036002a00fc5fd078a16ac22a859b081a0dac20e82d703d607a437b8ea1093a0a2200dc01f0036014c022805300b2006c0ba80110c6e08a40328a0880a701640088155110901160ba83ee803f051400dc0111412006c005805700a6011400f823f00da00444ac82e1134901b608183cb0159014e02284d9003e02ac06f801100da066c0088637132624e4029897881bf01dc08183cb1bb60c32055c0110352284c64183b906dd01b6008894705c2265a02bc05f008a004402b861d00160f2c0a4811b01da05bc0a3811d00da173c07340578022290478b8044801700440058a2a80a709c406f404580222214022801100a6015c0558f7f12d502ae055805780ae014c00880451efe256202bc053008a002c0088383003e15144118821130e04fc08982a91c0a19cc33d866d0ea20c4c54784110b5e37942898a7b033e27da029c0ef00a501160088885008a108c00f81490212015c2fb800b00220e0c208836b0b5e0a6c6f285090a26053414982a301f90426005801107061044077801f15220a9c1398a5d0b5e37942898a7b13ee10240498ecf056a0f94438404581de01140088a911b7a2a3a07dc2ad0bfa05244e98445053203a409581f503ee09241258e7501f503be077801b00222214082c9fb04e6361a077c105002203bc152895881df00443f280ee820b006c07ec01106da2212077c5fd05620a8c118801b0022007c0a48121110a0ef44fd81150de234ec504812d00b603bc4eb80e9053207dc095824b01f633844d240fb93a607a4263852081df17f40a489d30462004411989a503d2131c19840e78fc6008a06ece491dd9007e00f80568157004452e401f803e02ac00d40ad9a62064403a87308157004451c80110016109c26c83cb147e039c50e40598022256200fc011110a006c00f89fb0dda320c00881a8803f007c02bc0111411014e0088a40803f004400f801b110a011600880f11481007e2fe832b1b86019c07085cd015a02bc06080b5017614f463a84e918e603a402c824f0a76163c0fe8996803728cc008c00b00ae004400d819500a6038c35d801f0c3a0112029c0e3145e037405583cf10da0fac0718a191dea157c2228ddd0a4614b4297857f049a014c43f40dd81c6062c51740ab81c6254a00fc84d1b7a260a00dc0110036007c031c40d02c9007e008801b003e02ac03180dd01de298c62e867b0ea23bb453240ef81ba10341b5841d0b8e3df463b83770e6e16441ad80cd01ae0e0404680fd01de043407d8a7481fb10941be8c9504560cca06ec0dd141633740aa889a81bb10341b5841d0b8e3df463b83770e6e16441ad80cd01ae0e0422a8581011a037450a80fb01de0df464a822b05420d3a07dcc5d0cea34ec39484df114d037662e867319d63bdc0aa888c8157006c0988010803f004400d801f0262018a00fc057003e25a400f801b0022015c055896f081a16442e38f7d06ee0a8c22a858112b6211413982b50d5e33ac77b8960815706744b6401f80ae004400d801f0b5232a4077895d0266211200fc5a91952041476a85851aea1cda00dc0110036) (ReplayFast.packedGroup 6 0x741288501121d007627f8e0a803714740fd8e91090e305c74f80811876025464b8eca8023096412b8386801b032c5df400b8016003400d8125002205dc79b40118046011405586f90d6e1bc400d800b04fe05240238bed05760a8c00885fd13a6048400f81870039007e0108231003e124200ec0110bfa006c005827f008e2fb41518149024202ac37c86b7057608c405286f11a761bf437786a51b62128402d81e9134e18344ce4011808e0524055801b001609fc5f682a30de234ec02f801d024a004402885f705360a4c70a835d1b9e0e0a028c0ab00361bbc19c80671485011e0a480ab0de234ec37e801d0036002c02382ad0bfa04843528db1020a016c2508231039e07a44cb4047803a006c07889da808b008c028861d00be007400d800b078604940068011029217f40228a35008e0a6c7908c73014e385407a835d070501160068051004201540a482ad0bfa048400e801b001601641188e79003e19bc39f8f7b1435007e0a489d3078609fc37e8d3b003e011478040598036002c13f800d05761abc3068a1a80a3006c005800d146e0a9c0284055803a0b62011c00b0036049402c802300aa003402b405582920ab42fe8121003602ac37c86b70de234ec37e800b04fe0aec02a8231014a266c2de81151e05015600e89c880a3045413f84ad0569007600e801b00160a643d5404580b601bc035812d023e044438a401d803a011400d80ab0de234ec0058db100b60f0c37e801f09421bb46418c5d0bfa1be435b827f17da0aec4a582a3046219a40a4899b024207a200ec04500b2006c006800b01ce01444aa82ad029217f400e8121025203ea028c27f12aa268415682990bfa06940948c05183206dc0dc8666808b006c005827f18520a64011c05900360ce4506401f8b7a09d42ec401b804602ac3768c8318ba0114028801b00aa008c05586f90d6e1bc437e800b0776007c4ab85bd04ea3ce42ec8d4f127a12844a6819100f63db202ac01f001609d401181e701550116031805500a2007c02282a312ba01a414d828d030d01a6005827500a2008c05586f10dfa1bbc675866d00160eec00f801b12b616f42eb8e2d0b02254c081894f1ef624f414c8f10808b008c05586f90d6e0114005405580aa018e01180ab0df21adc389800a80ab014401180ab0df21adc37886fd00160eec00f801b04ea25742fe82b505760a8c0d28929014a379c3638669127a25340dc829900ee2b5a028c05500a2008a02ac01f1295008e073800d12aa007e00d801f001609d405586f90d6e360c15182b4803f018c00d801f001a0a9c0fd800b0c3a046c0a4805901da05bc0a38055023a1f54011827501fe01c40398e791342042c508401f80c6007c00d4055802e02bc0ee8536803f0164005811b001a0524076802105b21f5414c816f028e05446c5811d144601a401189a100aa03fc0c9886f08ee2844118823f003e28c2034c07500e2008c3df823b1dd1018e00d806301561be435b800b02b23c5c0a640678c1a287a031c01b001a3c5c51b4059801a2812023ca370faa28d40348a0480370034031800b00360a9c023814b0e25006e00d80590016011c05586f90d6e09d479c4059801a006c4408889110602ac37782ad029217f44e98059030e21da02cc8870c1a21ea00dc8670016006c02c804701561bb468182a70c6209d4091854f038d018e0bb8d6d0015016602380ab0de21bf43768d031ad2002c1dd801b0b760a9c6d789e50c6217bc2f685231106221c3ae87610a2608fc13a85d702461764250848f08d215cc74c84470dca0d8c43e86a10d1221e4194830301c9006e006801b0a8a222443b8299003a0d62028cd9f0155006e00d8051053a00340ac817700b2002a028c00b001a05640bb805080af05dc6b64047801a2202022c2750569006e43b88890036214400ec0671b86038407480af0b9a07dc29e401b908a08fc2fe8299001a002c0088149055a048407d83a11832301442b888103720eec13b870a801b039c031840f00360f440ba843706b619c4005801d001a01144a682f9129d006e0068045108a00742a28011003609b400680450f2e1e54036401d803a09f4006804512ad00760068045008e255c00d801107060034022806310d6212400e895e808f006c0088383001a0114005804710a209fc031800d008a25a420782230b02379414d82eb003625dc72a81f2808f0bac00d801107060034022806305ee094402382c9012605fc07a884705363a3c6194047803600441c1800d008a018c4b0801d10950116031860f00c6103c63c8047008a006c00883830f8e1f140364047808a018c2078c7910f1007e1a2801e808b006c00883830016011c13f80f50736011402b84a507e2266415e8a1680af1f6c3ef806c808f0e6c022800b110609d42dd8d510dfa04e200fc4a5003d01161348062803b088c2c089d4801b018c207816500160074006804500c6103c2c880110916006c213884504fe088c2c08c2b13aa136a022c95d001b05cc03184af0036004400e8427001a002c031827502e63d12006c01b001600341938f67021d007600d801100c635bc0ba838306ca18e41ce8269008a17c477a84451a5e14bc296801d10d6103c4ea829b0b3a185c3cf87a1008e1e7200ecef5003600441c1836900c621ac005884712be258c20b82dd003a)))) (q (q (ReplayFast.packedGroup 6 0x193407b86eb1d92094c61d409997fa308c23d856d015a146c69e8c3309de30ec23c8c1701ee1c3c7584097839a30a2016cc95003630cc0168ea501dd024e7a386ab0269017e61a801b006f1554009402597fa2b8401b8c3300be2b84015831f0d061a1432586eb012611fc2448c37187a0094614409395c237241758061009602dc599403797fa2b84178831500be00da047c2390d321a543838c9303e2110422184b0800b009c32a8004811b009c3928c6b0aa901fe5908ae1090a0bac03f808997fa2b840fd82030086305c61d84ef1d5a2a746588b330a8a30dc0e4846d091e398473584b080ff2c840108bfd004e02543298c890c92043461b807f166632b40d88c0a80ff2ff4590805f1cc100163258095000a0182038cb21186a01c40fd81b5152e3a4461b8577006636d403f8b3280e30c5c018807101361104235864f186e324c5ac8ea3182d01ee06f80778d06195439280bf166501c601883171c1e026a037c1cf0e0e192476480610aaa30ec0268b330bf6302a036c2eb00d630e4243818100620b1c61a8307062e026c329864f0d7e324c166844108ea30f47518c1709de3a4410b851f0976133c3dc859d1bd501ae018820d06360424646809a80d3087c01082c705d630d418380650ade078471884751e0a04642d18c3c80cb0c5c04b40498062002402486530c9e1afc6498065186e11ac17782cc80cb158c5ac8c3b182e0204765405997fa05e40df8c28807b020401880490066193c61b8c93007a3b2c61d40498012026a023c0d3177d00f624b81e3198d00ee61a8027000e109410684710636026c329864f0cae1afc32c864103a20c2461b8c3b0ad20d9c191832f1666012c03f80a8806b073c7558c1709de0bcc2358ec90e0a1c2433f864b01be39845fe8b33042e1a1a019c2ef062e11ac04b4021810201fc0238c16803f12146e4401b85ea0bc461b80351865004e59980b5177d00360688bbe80130c6418b8c39177a30ca003c8f5003615141b2827d0e6e30d40068e5f003e032c06280b518462b84599804b0026002401e8b4d0042305c0038c3b1afe302c0db817b073230dc2b18c388043003472f801f018a2b8400d83650e6e09f4009803d169a00a405a8b330196308c1758087042a02845fe8041038230cc2aa80330c8d004e0068e5f003e02d400d81dd018a2b840658c230b220fac1f6818f079a0d9461a8737098a027c04e82db09f630cc728830705c6328401080490c020924009401f801a397c175801b06ca30d439b85451642007c0688079017600ec6118b3306a2235c03f86d70466194404c401f9642006c1b28ae1004e007c02c8c2301b6019460b81af00d90196044816880b3003472f801b06ca30d439b824101822ccc63688ef06320c5c61c8c330ace15bc6ea8c3b03920c9446c401f96422b84013800d0b220fa432e82eb00360d9461a87370a8a07ec11f84c501b6007c619831706a2026c32886d6803f0f346ea82db045e02c477a817d08de38da006c00d15c2019c00f4021843223bc18a8c38803f006c1b2801e801b0034611801b06ca30d439b827d00422c846fb8c3305e2240441983151872012401e8b4d024e30a2024c365186a0bc42a281fb0432089460b8bfd03821a4c0248005009a3a9c6058d7f1875008600d8365186a1cdc032805912020bd41788c371866131c169400d80360d940068ae1018e007e0358b20801b006c120836500ca0034590401b803e308c00d80210b22397c1b08079081a031461a8b210076242c11b88d68043006c0108b2100cf03145df40218036007c611802101a627d46d28068804330d402c8071121630e42ac8551186e01bc61d401b803e308c570806705d60f342c88e5f06c218e41f583ed081a05d461a802103f6006c05a809f166631b427d804b05c60b9403b8c17052a38ec00380eb0d2230ec5a686491afe00a40af855480ef086463a8c391876155c1928914803730d45708c231642009c0388c3900ee006c0fb822680ef145c607820080e30c642ab890a80cf2b840338b21003e308c0388073819a2efa038c737186a37dc61982f1120615642a88557186e30ec61c806f88f6125c78e84e91dd6145a033c01f011e019c010840f0bee185430b8251090632440da406795c2009c00f8c2303f6019c60b806d810202540f6864e80cf01ac047801f00da030c4fa88ef00ce3954034406d86b6007c5538aa901b205cc218808d185e0a94463406b80b223ba00fc06b01a2035406389f51cbe368461a8b21003e35b4486406b95c201ac2c88e5f06c2103c06080cb186a00845998c6d1642012c47783191872084c2298c170522001c61d406b80d6008420785f70c2a09440b2861709062a7460b806d17fa080c59080cb019e10ea036c3f715c2325472783b318522d3461b8127121220ca035cae103f601ac59080cb019e02dc04f8211044227d461a8b3305aa305c61c8c33010603bc3468ede80d708ec5708e8900cb03e402c8901106a017446b403b80ca0c5c61c803b186501a63088c3280cf023c61c822f06360152032c319063630d417e8c3280c70c64477405f838a30a202cc737003e30d202acc951865014659981ef1815007e18c8317003d011e7568b32808b140c032402384f220ba010c51d003a30e200fcc391caa30ca00ec01d11ce242c2818920803b) (ReplayFast.packedGroup 6 0x10e00588c880833dc42018a18807f3b540f581e505f61264640403d801608d446e403b822e00de27f82351ea600dc33c403980163b3c417403787ba34d201ac00b11d500c601880338736002c1ef88f080530aa4089800b0f1a1e2c77c8ccb056a0e2c2df85c107ba0f8c1f2814102861ab435786b101e6320c7b986230d9e34ec7b489190a46149409680a3009600a46348d77120a0b2c4874031801623ba00dc171003500be16e84190b8636fc776402d88fa23ca015c00b1aca20e2013c00b118d009600588fc8027002c2f480131c81008613f800b124e23440898efc803f002c47c401b87a2374a00cc00b11f5004e15488c6801b002c4174009801623b2003c00b123d001600588f68007002c001800d0009000e0028003000e121c01c8009002601e40cc4013800e006400d800300120bac5908c23002630dc61a855903f6085c60b8081012e023a004c0191642006c61a8013186e001c0028c95001230cc17789008033006c0098007000a000c27b80790031006e02380048027001c002800316b22a5c17f8c1703f608946198b21002630d403882eb009200f2009c003000e001454b822516420bfc619803106020092003cc23000a000c5fe8007186a004c5908e8d005e006c61982ff177a30dc175855901be070c73986830d0a30ec32a86eb0e4a06cc59981571815006e5fe802f062e026c3298c8900b1006661a8c37000a000c5de8c3305de23b2009c0670009001e5fe8c23000a03245908e8d005e001c180807b186d001e5fe800500060324590802f1d1a308c5de8c3300ee0162002c00315c20014003821f00262c8400c8c35006a0bac0348c33191607840e98c37037a302a009c487043e010c61d821509ee14140678c17016e06ac0e98c37186a139c5998c0b0a9a014a003c00515c2000c5fe8019186a001c5908021002630dc00d82eb00fe30cc23c806480272b8400c8c35000e2c84002800300422ff417a8033002630cc2428088803715bc23d81db153a302c60b816d1876347c11d85e4800f006461a8ae117fa00ac0028003044202dc599804b00360bac0038c3703920c1c0308041090a191405080430df6021c61d812b182d001e5998c350006001c2b78d1f18760cdc19289070696245200dc003000a006461a8ae1000e006c480834b120615bc12081c911a900667448004802700ac72b810c800b2b8400180071846006400f8b21002630d401a8027186e0c1c0e78559058237541e38ced06160b8c0028037005a13bc0d74005806a0bac0fd80050075009e00f80130006308c06d8027007e3de40d7403f802630d46118003004e347c61d855115c2006400f8b21006a01b44738f611865009e5708019003e2c840098c35006a308c0138003090e06040fd8217007e01b460b864f1866020464982c11baa3b2c61d8563092e3a7c2408514806b3254619831705e22402009cae11846007c59080270032000c01a82eb009a30dc0e783631d2206d4009404d9642000c2b68e91182e06d404080950c9e324c7518ecb09ba30ec24b8356806b2b84611801f1642009c0018019090e32546198025186e2424235806f0ca600fc04f8c3b0a9e00d201fc1fb042e02540408c16804b2c840018007084a15b47488367182e06d404080950c9e324c7658c3b0bca0cbc0d581d700a1007e00c8c2315c2000c10a8225007e390c27b8c171d0e0214599801f00e630d4012830702d63754171803709d213ac2bb8ca31e1100de2438181066a147a016c8e1067e238a012cd1f03ae30ec605855109ce0c94049401f95c201cc00f8c348033308c5708bfd03820064175802516423a3400286831d69009657080191846000c09782eb17fa070401581890d06192c01b401995c2308c5fe81c1003230d40128b211d1a036c0168c3705ea037c0028682805b3a345908c2317fa0704003802d120200141a5803b8d3608e2016c00308f607040158007068e0d0c1a682f10f021e0c46b809b11c2241c4858c330ca6142c28980af097a13346628c890c36243c465890d169a063448883fd1de5009600c8c3515c2007e00d88ec8033001c2128003003e3a345908ae118462ff40e0802b0032062200fcae118462ff40e0801f017230cc599804b004a30dc484809d03f61a4a012c04b003e30cc6118bfd038215b404c836703f608641918179182e19f40418ee48007000c61c8b21005a3a240018b2118720094016c06318690096012804715c1009619d8003164230e4611820d004a00b4175806b18660bec61b81cf0027004c0468b32805b000c5908c3900760152012cb21004e30e4611820d17fa070430f80198d0619543928b330027030c5df40039872000c06780b7018e30d45998ae10026085410e8505182e30dc233855305ea006460581d3191630cc18383151201004e5708bfd004a07ec1028c17010e321c0508c3b008204cc619400380ce308c61c8ae100be085460b8073186a155c0018c37039e0e64009400398462b8400181cb1851000e61c8c2315c2017c10a8c170e0601cc61a855707322ccc05283a518160134016823905d61a6434a8649192601840018ede814b30e46118c350aae15d447b405f95c2308c61c8bfd00560704105831f0d06192c039805f05d600da04fc5651a7902765fe846d15c2012c61181c1005630cc48485550d26)) (q (ReplayFast.packedGroup 5 0x92003c0070116315448d4005801e0054005801d003e00146f8808b088a1cbc3c3877504361dda002c01d00160a6400288d113b200bc11a82a50d3e0adc1ee86b51a4210b41a5890e800b009c152800507fa002c01e8edb071a00dc46e401f802a002c7be82a311f6002c41783bd1e661be435b8273056900767a18015802a002c010401b82de046c2fa40158032007c00a801d13e6006a00ec01502de006e007800b009e231a007c00b001d005600585fd002a0ab40a48121001e0ff409483bb08561bc437c86fd1a761adc4178023057636c4352823300b612840f488d2802b003402b401384ae07aa007c8f5001b002c475829b0532003c72f8013001a005434e8da106b631dc1f58ddd0f6e32fc1e7863f003a0a0c29e844b09ae062c12c825b1bc220bc5d780c901aa011a00ac00f002600546b6800711de13f40b340159ada2492009c00f002609f40144013801a31dc34e8da107d615a46ee400f8536003a008c2350009003e00680110d3a003c2e382991efa316c00e82a30a461284002803d07f20ada008c175001e0a6428e801d00261cdc206801101ae034c1b0801b0029004e0ba8012802b0e84616400f91de003477a801702ea0d94071802b00520f3c2e3869d184a041c2668015001e1dfc3c387850eee1d5c03e82c9067a0174572402b801a00ac014c0e30027004c477829911f6007c152802911ca20b42c4804a80530a9401487430d6e008c15a402b89961a72014c5ad07ca32da009c013118e0cac006401382e6009a006c00b001a00ac47f400d801a004c775835b079e12a44ef840f10da1644015802d054e00a467b402d84e620c2014c2a7005a33fc014402d99fe232a015c00d1ec6004a014c8cf00860404466401391fa00d414c801302ea09f428e801d17a9004e01a8013054e0a640158029107a20ec415803b105900a614c802b003a004c4778029080e3dc41828738805324844688273005100ae14c801311de038c015883d105620b467f85030e720102015cdbd11f5004e006865d02e60b3c4fa802d0736004c48c890501222482009c39b005600cc009891a805b0034167890f0062242a015c83707be20ea010c29911b9006e787803e801b002c01a88f91ace008400d800c8043359c00d829b0041006e0a2802b1e1a0ea405f801a80570124301804d053200ac41f88e9123a09fc022402b805a00aa026c00b121e243441a891108fa2862025c27f0b7a04da006c00d004900be005892080270edc1b48915120600bc491400d8bd2002c0068013105500361548e41001900b6005802c8043008441e4049853623ea023c1fd04a101062f485ad0081) (q (ReplayFast.packedGroup 3 0x42f480070012002c154841f1b5e004411985ad11f233d42c0800b001a235c03a839f0dfd0036154841f046233d42c0800b1a0e236c03a84cd073e004c18740098012009a000c00900160084006817707fa009c154841f00223dc4105820d00020a0c57c821516b5002600280250532005442d8d831b1605441518283002e006400d800b0bd20ff400483b9093e0d0c48b8bfb122500660b7800b07ae0fcc6b58dd303021de43bb80bd016609c40ad40158bd200e2008c73903f21d02003c00f0032005400e85e91a021d4435b874f1a420a9c19c800b10760a64473800704ea0044159401d854e17a406e4015800a) (ReplayFast.packedGroup 0 0x600d414d800b11f6003c00280250532000400588dc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20216 : (runProg 6 (evenMask 217) (s20216,get4 s20216 0) p20216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h30 h32 h64 h72 h78 h87 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4628 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,(R (R (R Z5514 u23 23) u26 26) u87 87),Z1099,Z1099⟩,⟨(R u45 Z2334 45),Z7507,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z200 1),(R (R Z4974 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1493 93),(R Z5837 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3491⟩,⟨⟨Z500,(R (R Z5157 u78 78) u102 102),Z500,Z500⟩,⟨Z1882,(R Z6928 u16 16),Z1882,Z1882⟩,Z2750,Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5299,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2203,(R Z7325 u16 16),Z2203,Z2203⟩,Z2946,(R (R Z4158 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R (R Z5566 u23 23) u87 87),Z1137,Z1137⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7656 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5025,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,Z2628,Z3559⟩,⟨⟨(R u107 Z556 107),(R Z5188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1967,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1967,Z1967⟩,(R Z2786 u102 102),Z3843⟩,⟨⟨Z972,(R (R Z5335 u23 23) u87 87),Z972,Z972⟩,⟨(R u107 Z2233 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2984,Z4226⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4921,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1246 72),(R (R Z5585 u23 23) u87 87),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u49 Z2491 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3328⟩,⟨⟨(R u72 Z387 72),Z5052,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6767 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2663,Z3637⟩,⟨⟨(R u45 Z631 45),Z5216,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2052,(R (R Z7179 u16 16) u30 30),Z2052,Z2052⟩,(R Z2838 u87 87),Z3878⟩,⟨⟨Z1001,Z5412,Z1001,Z1001⟩,⟨(R u43 Z2251 43),(R Z7373 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3016 43),Z4352⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4949,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1357 u92 92),(R Z5646 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2519 113),Z3432⟩,⟨⟨Z406,(R (R Z5094 u78 78) u102 102),Z406,Z406⟩,⟨(R u107 Z1815 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2687 49),Z3715⟩,⟨⟨(R Z749 u16 16),(R (R Z5239 u26 26) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u72 Z2093 72),(R Z7305 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2865 u64 64),(R (R Z4067 u23 23) u87 87)⟩,⟨⟨Z1028,(R Z5439 u26 26),Z1028,Z1028⟩,⟨(R u45 Z2309 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3102 u92 92),(R (R Z4408 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4644 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R (R Z5518 u23 23) u26 26) u87 87),Z1107,Z1107⟩,⟨(R u45 Z2338 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4978 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1506 93),Z5855,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2556 113),Z3500⟩,⟨⟨(R Z507 u78 78),(R (R Z5166 u78 78) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1887,(R Z6936 u92 92),Z1887,Z1887⟩,Z2762,Z3799⟩,⟨⟨(R Z904 u26 26),Z5305,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u43 Z2212 43),(R Z7330 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2958,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R (R Z5573 u23 23) u87 87),Z1143,Z1143⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5035 u102 102),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u32 Z1582 32),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2647,Z3578⟩,⟨⟨(R Z586 u16 16),(R (R Z5194 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2018,(R Z7054 u16 16),Z2018,Z2018⟩,Z2795,Z3858⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5339 u23 23) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z2239 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2988,(R Z4262 u26 26)⟩⟩,⟨⟨⟨Z88,Z4928,Z88,Z88⟩,⟨(R u93 Z1286 93),(R (R Z5626 u26 26) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2506 113),Z7833,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R u72 Z392 72),(R Z5064 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1742,(R Z6773 u16 16),Z1742,Z1742⟩,Z2669,Z3653⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5221,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2061,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2061,Z2061⟩,Z2843,Z3882⟩,⟨⟨Z1005,(R (R (R Z5418 u23 23) u26 26) u87 87),Z1005,Z1005⟩,⟨(R u107 Z2271 107),(R Z7383 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3033 107),(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4953 u26 26),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1382 27),(R Z5795 u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u49 Z2524 49),Z3439⟩,⟨⟨(R u65 Z437 65),(R Z5101 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1833,(R Z6901 u16 16),Z1833,Z1833⟩,(R u113 Z2708 113),Z3737⟩,⟨⟨Z774,(R Z5243 u26 26),Z774,Z774⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7309 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2872,(R Z4092 u102 102)⟩,⟨⟨(R Z1040 u92 92),Z5478,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z2315 109),Z7419,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45),(R (R Z4414 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R (R Z5554 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u109 Z2361 109),Z7574,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z256,(R Z4985 u26 26),Z256,Z256⟩,⟨(R u93 Z1515 93),Z5867,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2579 49),Z3521⟩,⟨⟨Z512,(R (R Z5171 u78 78) u102 102),Z512,Z512⟩,⟨(R Z1939 u102 102),(R Z6961 u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2773,Z3818⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨(R u43 Z2221 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2971 u26 26),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4908 u26 26) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R (R Z5577 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2476,(R Z7776 u30 30),Z2476,Z2476⟩,Z3263⟩,⟨⟨(R Z352 u87 87),Z5043,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u32 Z1630 32),(R (R Z6700 u64 64) u128 128),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2651,Z3616⟩,⟨⟨(R Z612 u92 92),Z5201,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2038,(R Z7066 u16 16),Z2038,Z2038⟩,Z2819,Z3863⟩,⟨⟨Z992,(R Z5351 u26 26),Z992,Z992⟩,⟨(R u43 Z2243 43),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2993,(R (R Z4314 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4933,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R Z5632 u26 26),Z1341,Z1341⟩,(R u113 Z2510 113),Z3373⟩,⟨⟨(R u72 Z396 72),(R Z5071 u78 78),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1756,(R Z6783 u92 92),Z1756,Z1756⟩,Z2674,Z3680⟩,⟨⟨(R Z693 u16 16),(R (R Z5228 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z2075 u8 8),(R Z7293 u16 16),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2850,Z3886⟩,⟨⟨Z1009,(R (R Z5425 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u107 Z2275 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3052,(R (R Z4400 u23 23) u87 87)⟩⟩,⟨⟨⟨Z181,Z4961,Z181,Z181⟩,⟨(R u32 (R u27 Z1418 27) 32),Z5806,(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,(R u49 Z2528 49),Z3460⟩,⟨⟨Z460,(R (R (R Z5108 u23 23) u78 78) u87 87),Z460,Z460⟩,⟨Z1850,(R Z6920 u16 16),Z1850,Z1850⟩,(R u113 Z2718 113),Z3760⟩,⟨⟨Z810,Z5279,Z810,Z810⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128),Z4118⟩,⟨⟨(R Z1067 u29 29),Z5496,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z2326 109),Z7430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109),(R (R Z4420 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R (R (R Z5560 u23 23) u87 87) u102 102),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7643 u30 30) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3209⟩,⟨⟨(R Z271 u8 8),(R Z4989 u26 26),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u93 Z1550 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u113 Z2605 113),Z3547⟩,⟨⟨(R u107 Z542 107),(R Z5176 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1959,(R Z6973 u30 30),Z1959,Z1959⟩,Z2782,Z3829⟩,⟨⟨Z932,(R Z5314 u26 26),Z932,Z932⟩,⟨(R u107 Z2227 107),(R Z7340 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2976,(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4915 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5581 u23 23) u87 87),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R Z2484 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3324⟩,⟨⟨(R u72 Z383 72),Z5047,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),(R Z6748 u16 16),(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,Z2659,Z3620⟩,⟨⟨(R Z616 u92 92),Z5205,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2048,(R Z7175 u16 16),Z2048,Z2048⟩,Z2834,Z3873⟩,⟨⟨Z996,(R Z5396 u102 102),Z996,Z996⟩,⟨(R u43 Z2247 43),(R (R Z7365 u16 16) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999,(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4939 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1351,(R Z5642 u26 26),Z1351,Z1351⟩,(R u113 Z2515 113),Z3382⟩,⟨⟨(R u72 Z400 72),(R Z5081 u78 78),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1781,(R Z6819 u92 92),Z1781,Z1781⟩,Z2679,Z3691⟩,⟨⟨Z724,(R (R Z5232 u23 23) u87 87),Z724,Z724⟩,⟨Z2083,(R (R Z7298 u16 16) u30 30),Z2083,Z2083⟩,Z2859,(R Z4052 u78 78)⟩,⟨⟨Z1021,(R (R Z5429 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u45 Z2299 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64),(R (R Z4404 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4970 u23 23) u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1423 27),(R Z5822 u102 102),(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R u49 Z2532 49),Z3465⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1862,(R Z6924 u16 16),Z1862,Z1862⟩,Z2734,Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5289 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2177,(R Z7320 u16 16),Z2177,Z2177⟩,(R Z2892 u128 128),(R Z4130 u78 78)⟩,⟨⟨(R Z1091 u87 87),Z5502,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z2330 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4632 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R (R (R Z5515 u23 23) u26 26) u87 87),Z1101,Z1101⟩,⟨(R u45 Z2335 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨(R u1 Z206 1),(R (R Z4975 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1494 93),Z5839,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2553 113),Z3495⟩,⟨⟨Z501,(R Z5161 u78 78),Z501,Z501⟩,⟨Z1884,(R Z6930 u16 16),Z1884,Z1884⟩,Z2754,Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5301,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2204,(R Z7326 u16 16),Z2204,Z2204⟩,Z2947,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4699,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,(R (R Z5567 u23 23) u87 87),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z300,Z5027,Z300,Z300⟩,⟨Z1572,(R (R Z6492 u64 64) u128 128),Z1572,Z1572⟩,Z2633,Z3560⟩,⟨⟨(R Z559 u91 91),(R Z5189 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1996,(R (R Z7021 u64 64) u128 128),Z1996,Z1996⟩,Z2787,Z3847⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5336 u23 23) u87 87),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z2236 107),(R Z7347 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2985,Z4234⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4922,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R Z5586 u23 23) u87 87),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u49 Z2495 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3339⟩,⟨⟨(R u72 Z388 72),Z5053,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6768 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2665,Z3639⟩,⟨⟨(R u45 Z633 45),Z5217,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2054,(R Z7183 u16 16),Z2054,Z2054⟩,(R Z2839 u87 87),Z3879⟩,⟨⟨Z1002,Z5414,Z1002,Z1002⟩,⟨(R u43 Z2252 43),(R Z7377 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 (R u27 Z3018 27) 43),(R (R (R Z4372 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨Z165,Z4950,Z165,Z165⟩,⟨Z1358,(R Z5648 u26 26),Z1358,Z1358⟩,(R u113 Z2521 113),Z3433⟩,⟨⟨(R u1 Z414 1),(R Z5095 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1818 107),Z6859,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2688 49),Z3716⟩,⟨⟨Z756,(R Z5240 u26 26),Z756,Z756⟩,⟨(R u72 Z2094 72),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2867,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z1031,(R Z5440 u26 26),Z1031,Z1031⟩,⟨(R u45 Z2310 45),Z7411,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3103 u92 92) u128 128),(R (R Z4410 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4646 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R (R (R Z5519 u23 23) u26 26) u87 87),Z1108,Z1108⟩,⟨(R u45 Z2339 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4982 u26 26),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1507 93),Z5856,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2557 113),Z3506⟩,⟨⟨(R Z508 u78 78),(R (R Z5168 u78 78) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1888,(R Z6937 u30 30),Z1888,Z1888⟩,Z2764,Z3800⟩,⟨⟨Z906,Z5306,Z906,Z906⟩,⟨(R u43 Z2213 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2960,(R Z4181 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4904 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R (R Z5574 u23 23) u87 87),Z1144,Z1144⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u72 Z328 72),Z5036,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1591 27),(R (R Z6628 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2648,Z3613⟩,⟨⟨(R Z588 u16 16),(R Z5195 u26 26),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2020,(R Z7055 u16 16),Z2020,Z2020⟩,(R Z2810 u23 23),Z3859⟩,⟨⟨Z989,(R Z5343 u26 26),Z989,Z989⟩,⟨(R u107 Z2240 107),(R (R Z7356 u16 16) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989,(R Z4284 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4929 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R (R Z5627 u26 26) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2507 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u72 Z393 72),(R (R Z5065 u78 78) u102 102),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1743,(R Z6774 u16 16),Z1743,Z1743⟩,Z2671,Z3654⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5222 u23 23) u26 26) u87 87),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2063,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2063,Z2063⟩,Z2844,Z3883⟩,⟨⟨Z1006,(R (R Z5422 u23 23) u87 87),Z1006,Z1006⟩,⟨(R u107 Z2272 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3037 107),(R (R (R Z4392 u23 23) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4957,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1383 27),Z5798,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u49 Z2525 49),Z3451⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1837,(R Z6917 u16 16),Z1837,Z1837⟩,(R u113 Z2712 113),Z3756⟩,⟨⟨Z775,(R Z5244 u26 26),Z775,Z775⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7310 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2873,Z4094⟩,⟨⟨(R Z1041 u92 92),(R Z5483 u102 102),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7424 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3113 45),(R (R Z4415 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R (R Z5556 u23 23) u87 87),Z1125,Z1125⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7593 u92 92),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3206 u128 128)⟩,⟨⟨Z267,(R Z4986 u26 26),Z267,Z267⟩,⟨(R u93 Z1516 93),Z5868,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2588 49),Z3524⟩,⟨⟨(R u43 Z519 43),(R Z5172 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1953,(R Z6962 u30 30),Z1953,Z1953⟩,Z2775,Z3823⟩,⟨⟨Z926,Z5310,Z926,Z926⟩,⟨(R u43 Z2222 43),(R Z7337 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2972 u26 26),Z4190⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4912 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1212 32),(R (R Z5578 u23 23) u87 87),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2479,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2479,Z2479⟩,Z3317⟩,⟨⟨(R u72 Z380 72),Z5044,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u32 (R Z1647 u30 30) 32) u64 64),(R (R Z6712 u64 64) u128 128),(R (R u32 (R Z1647 u30 30) 32) u64 64),(R (R u32 (R Z1647 u30 30) 32) u64 64)⟩,Z2652,Z3617⟩,⟨⟨Z613,Z5202,Z613,Z613⟩,⟨Z2043,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2043,Z2043⟩,Z2821,Z3864⟩,⟨⟨Z993,Z5388,Z993,Z993⟩,⟨(R u43 Z2244 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2995,(R (R Z4316 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4935,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,(R Z5638 u26 26),Z1342,Z1342⟩,(R u113 Z2511 113),Z3375⟩,⟨⟨(R u72 Z397 72),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1778 u102 102),(R (R Z6792 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2675,Z3683⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5229 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2080,(R Z7294 u16 16),Z2080,Z2080⟩,Z2852,(R (R Z3918 u23 23) u87 87)⟩,⟨⟨Z1016,(R (R Z5426 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u107 Z2276 107),(R Z7393 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3067,(R (R Z4401 u23 23) u87 87)⟩⟩,⟨⟨⟨Z182,Z4963,Z182,Z182⟩,⟨(R u32 (R u27 Z1419 27) 32),Z5810,(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,(R u49 Z2529 49),Z3462⟩,⟨⟨Z470,(R (R (R Z5109 u23 23) u78 78) u87 87),Z470,Z470⟩,⟨Z1853,(R Z6921 u16 16),Z1853,Z1853⟩,(R u113 Z2719 113),Z3761⟩,⟨⟨(R u72 Z812 72),Z5283,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2155,(R Z7316 u16 16),Z2155,Z2155⟩,Z2889,Z4120⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5498,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u109 Z2327 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109),(R Z4462 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R (R (R Z5561 u23 23) u87 87) u102 102),Z1132,Z1132⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7647 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z273 u8 8),(R Z4990 u26 26),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1552 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u113 Z2614 113),Z3550⟩,⟨⟨(R u107 Z545 107),(R Z5179 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1962,Z6978,Z1962,Z1962⟩,(R Z2783 u102 102),Z3830⟩,⟨⟨Z933,(R (R (R Z5327 u23 23) u26 26) u87 87),Z933,Z933⟩,⟨(R u107 Z2228 107),(R Z7341 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2978,(R Z4202 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4917 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1239 72),(R (R Z5582 u23 23) u87 87),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2485 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3325⟩,⟨⟨(R u72 Z384 72),Z5048,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R Z6764 u16 16),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64)⟩,Z2660,Z3632⟩,⟨⟨(R Z617 u92 92),Z5206,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z2049,(R Z7176 u16 16),Z2049,Z2049⟩,(R Z2835 u87 87),Z3874⟩,⟨⟨Z998,Z5403,Z998,Z998⟩,⟨(R u43 Z2248 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3005 43),Z4346⟩⟩,⟨⟨⟨Z141,Z4943,Z141,Z141⟩,⟨Z1352,(R Z5643 u26 26),Z1352,Z1352⟩,(R u113 Z2516 113),Z3388⟩,⟨⟨(R u72 Z402 72),(R Z5082 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1782 u102 102),Z6824,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2680,Z3708⟩,⟨⟨(R Z746 u16 16),(R (R Z5233 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u72 Z2084 72),(R Z7299 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R Z2861 u64 64),Z4054⟩,⟨⟨Z1022,(R (R Z5430 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u45 Z2300 45),Z7399,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3099 u128 128),(R (R Z4405 u23 23) u87 87)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4971 u23 23) u87 87) u102 102),Z187,Z187⟩,⟨(R u32 Z1430 32),(R Z5829 u102 102),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2549 113),Z3467⟩,⟨⟨Z488,(R (R (R Z5113 u23 23) u78 78) u87 87),Z488,Z488⟩,⟨Z1875,(R Z6925 u16 16),Z1875,Z1875⟩,Z2746,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5291 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2178,(R Z7321 u16 16),Z2178,Z2178⟩,(R u49 Z2902 49),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z1095,Z5503,Z1095,Z1095⟩,⟨(R u45 Z2331 45),(R Z7457 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3145 109),Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4636 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,(R (R (R Z5516 u23 23) u26 26) u87 87),Z1102,Z1102⟩,⟨(R u45 Z2336 45),(R (R Z7522 u30 30) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3163⟩,⟨⟨(R u65 Z221 65),(R (R Z4976 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),Z5853,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2554 113),Z3496⟩,⟨⟨Z505,(R Z5163 u78 78),Z505,Z505⟩,⟨Z1885,Z6933,Z1885,Z1885⟩,Z2756,Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2205,(R Z7327 u16 16),Z2205,Z2205⟩,Z2949,(R Z4162 u78 78)⟩⟩,⟨⟨⟨Z35,Z4708,Z35,Z35⟩,⟨Z1140,(R (R Z5570 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2435,(R (R Z7681 u64 64) u128 128),Z2435,Z2435⟩,(R Z3236 u64 64)⟩,⟨⟨Z315,Z5028,Z315,Z315⟩,⟨(R u32 (R u27 Z1578 27) 32),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,Z2645,Z3572⟩,⟨⟨Z565,(R Z5190 u78 78),Z565,Z565⟩,⟨Z2006,(R (R Z7035 u64 64) u128 128),Z2006,Z2006⟩,Z2789,Z3848⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5337 u23 23) u87 87),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z2237 107),(R Z7348 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2986,Z4250⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4923 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R Z5619 u26 26),Z1254,Z1254⟩,⟨(R u49 Z2496 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨(R u72 Z390 72),Z5056,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6769 u16 16) u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2666,Z3641⟩,⟨⟨(R u109 Z657 109),Z5218,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2055,(R Z7184 u16 16),Z2055,Z2055⟩,Z2840,Z3880⟩,⟨⟨Z1003,Z5415,Z1003,Z1003⟩,⟨(R u107 Z2269 107),(R Z7379 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3028 107),(R (R Z4385 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4951,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1359 u92 92),(R Z5649 u26 26),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2522,Z3434⟩,⟨⟨(R u1 Z420 1),(R Z5096 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u107 Z1819 107),Z6863,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2693 49),Z3719⟩,⟨⟨Z772,(R Z5241 u26 26),Z772,Z772⟩,⟨(R u72 Z2095 72),(R Z7307 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2869,Z4086⟩,⟨⟨(R Z1036 u92 92),(R Z5442 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u45 Z2311 45),(R Z7413 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3104 u92 92) u128 128),(R (R Z4412 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4648 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1111,(R (R (R Z5520 u23 23) u26 26) u87 87),Z1111,Z1111⟩,⟨(R u109 Z2356 109),(R Z7568 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4983 u26 26) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1513 93),Z5859,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2558 113),Z3517⟩,⟨⟨(R Z510 u78 78),(R (R Z5169 u78 78) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1889,Z6942,Z1889,Z1889⟩,Z2769,Z3810⟩,⟨⟨(R Z907 u26 26),Z5307,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z2214 43),(R Z7332 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2968 u26 26),(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4906 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R (R Z5575 u23 23) u87 87),Z1145,Z1145⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u72 Z331 72),Z5041,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1614 93),Z6648,(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2649,Z3614⟩,⟨⟨(R Z590 u16 16),Z5199,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2021,(R Z7056 u16 16),Z2021,Z2021⟩,Z2815,Z3860⟩,⟨⟨Z990,(R Z5347 u26 26),Z990,Z990⟩,⟨(R u107 Z2241 107),(R (R Z7357 u16 16) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2990,Z4298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4931,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u91 91),(R (R Z5630 u26 26) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2508 113),Z3359⟩,⟨⟨(R u72 Z394 72),(R Z5066 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1754,(R Z6775 u16 16),Z1754,Z1754⟩,Z2672,Z3656⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5226 u23 23) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2066,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2066,Z2066⟩,Z2846,Z3884⟩,⟨⟨Z1007,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1007,Z1007⟩,⟨(R u107 Z2273 107),(R Z7388 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3042 107),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4958 u102 102),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1384 27),Z5803,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u49 Z2526 49),Z3452⟩,⟨⟨Z455,(R (R (R Z5106 u23 23) u78 78) u87 87),Z455,Z455⟩,⟨Z1840,(R Z6918 u16 16),Z1840,Z1840⟩,(R u113 Z2713 113),Z3758⟩,⟨⟨Z776,(R Z5245 u26 26),Z776,Z776⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7311 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2878,Z4100⟩,⟨⟨(R (R Z1063 u23 23) u29 29),Z5494,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 Z2317 109),(R Z7425 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3117 45),(R (R Z4416 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R (R Z5557 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7601 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z268 u8 8),(R Z4987 u26 26),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1517 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2591 49),Z3545⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5174 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1955,Z6967,Z1955,Z1955⟩,Z2778,Z3825⟩,⟨⟨Z930,Z5312,Z930,Z930⟩,⟨(R u43 Z2224 43),(R Z7338 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2973,(R (R Z4197 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4913 u78 78) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1216 32),(R (R Z5579 u23 23) u87 87),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2482 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3321⟩,⟨⟨(R u72 Z381 72),Z5045,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R Z6715 u16 16),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,Z2653,Z3618⟩,⟨⟨(R Z614 u92 92),Z5203,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2044,(R Z7173 u16 16),Z2044,Z2044⟩,Z2827,Z3866⟩,⟨⟨Z994,Z5389,Z994,Z994⟩,⟨(R u43 Z2245 43),(R (R Z7363 u16 16) u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2997,(R Z4318 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4936,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R Z5639 u26 26),Z1343,Z1343⟩,(R u113 Z2513 113),Z3378⟩,⟨⟨(R u72 Z398 72),(R Z5079 u78 78),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1779 u102 102),(R Z6796 u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2676,Z3684⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5230 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2081,(R Z7295 u16 16),Z2081,Z2081⟩,Z2853,Z3970⟩,⟨⟨Z1018,(R (R Z5427 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u107 Z2277 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3073 u64 64),(R (R Z4402 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4965,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u32 (R u27 Z1420 27) 32),Z5812,(R u32 (R u27 Z1420 27) 32),(R u32 (R u27 Z1420 27) 32)⟩,(R u49 Z2530 49),Z3463⟩,⟨⟨Z472,(R (R (R Z5110 u23 23) u78 78) u87 87),Z472,Z472⟩,⟨Z1856,(R (R Z6922 u16 16) u92 92),Z1856,Z1856⟩,(R u113 Z2720 113),Z3762⟩,⟨⟨(R u72 Z821 72),Z5284,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z2175,(R Z7318 u16 16),Z2175,Z2175⟩,(R Z2890 u128 128),(R Z4122 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z5499,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2328 109),(R Z7448 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3139 109),(R Z4592 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R (R (R Z5563 u23 23) u87 87) u102 102),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7648 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3211⟩,⟨⟨(R u72 Z276 72),Z5023,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1554 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2616 113),Z3553⟩,⟨⟨(R u107 Z547 107),(R Z5182 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1964,(R Z7002 u30 30),Z1964,Z1964⟩,(R Z2784 u102 102),Z3831⟩,⟨⟨Z934,(R (R (R Z5332 u23 23) u87 87) u102 102),Z934,Z934⟩,⟨(R u107 Z2229 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2979,Z4218⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4919 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1240,(R (R Z5583 u23 23) u87 87),Z1240,Z1240⟩,⟨(R Z2486 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3326⟩,⟨⟨(R u72 Z385 72),Z5049,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1678,(R Z6765 u16 16),Z1678,Z1678⟩,Z2661,Z3633⟩,⟨⟨Z618,(R (R Z5208 u23 23) u87 87),Z618,Z618⟩,⟨Z2050,(R Z7177 u16 16),Z2050,Z2050⟩,(R Z2836 u87 87),Z3875⟩,⟨⟨Z999,Z5407,Z999,Z999⟩,⟨(R u43 Z2249 43),(R (R Z7368 u16 16) u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 (R u27 Z3009 27) 43),Z4348⟩⟩,⟨⟨⟨Z161,Z4946,Z161,Z161⟩,⟨Z1353,(R Z5644 u26 26),Z1353,Z1353⟩,(R u113 Z2517 113),Z3417⟩,⟨⟨(R u72 Z404 72),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u43 Z1789 43),(R (R Z6828 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2681,Z3710⟩,⟨⟨(R Z747 u16 16),(R (R Z5234 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u72 Z2085 72),(R Z7301 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2862 u64 64),(R (R Z4065 u23 23) u87 87)⟩,⟨⟨Z1025,(R Z5437 u26 26),Z1025,Z1025⟩,⟨(R u45 Z2301 45),(R Z7401 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3100 u92 92) u128 128),(R (R Z4406 u23 23) u87 87)⟩⟩,⟨⟨⟨Z191,(R (R Z4972 u23 23) u87 87),Z191,Z191⟩,⟨(R u32 Z1431 32),(R Z5830 u102 102),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2550 113),Z3488⟩,⟨⟨Z489,(R (R (R Z5114 u23 23) u78 78) u87 87),Z489,Z489⟩,⟨Z1876,(R Z6926 u16 16),Z1876,Z1876⟩,Z2748,Z3767⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5292,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2201,(R (R Z7322 u16 16) u92 92),Z2201,Z2201⟩,(R u113 Z2928 113),(R (R Z4140 u26 26) u78 78)⟩,⟨⟨Z1096,(R (R (R Z5512 u23 23) u26 26) u87 87),Z1096,Z1096⟩,⟨(R u45 Z2332 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109),Z4620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4642 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R (R Z5517 u23 23) u26 26) u87 87),Z1105,Z1105⟩,⟨(R u45 Z2337 45),(R Z7526 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4977 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1503 93),Z5854,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2555 113),Z3498⟩,⟨⟨(R Z506 u78 78),(R (R Z5165 u78 78) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1886,Z6934,Z1886,Z1886⟩,Z2757,Z3795⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5304,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2206,(R Z7328 u16 16),Z2206,Z2206⟩,Z2957,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4714,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,(R (R Z5572 u23 23) u87 87),Z1142,Z1142⟩,⟨(R Z2456 u64 64),(R (R Z7734 u30 30) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩,⟨⟨Z318,(R Z5034 u102 102),Z318,Z318⟩,⟨(R u32 (R u27 Z1579 27) 32),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,Z2646,Z3575⟩,⟨⟨Z579,(R Z5192 u78 78),Z579,Z579⟩,⟨Z2017,(R Z7037 u16 16),Z2017,Z2017⟩,Z2792,Z3854⟩,⟨⟨(R Z985 u87 87),(R (R Z5338 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z2238 107),(R Z7349 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2987,(R (R Z4260 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4924 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5621 u26 26),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u49 Z2505 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R u72 Z391 72),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1731,(R (R Z6770 u16 16) u30 30),Z1731,Z1731⟩,Z2667,Z3652⟩,⟨⟨(R u109 Z659 109),Z5219,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2060,(R Z7186 u16 16),Z2060,Z2060⟩,Z2841,Z3881⟩,⟨⟨Z1004,Z5417,Z1004,Z1004⟩,⟨(R u107 Z2270 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3031 107),(R (R Z4387 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4952 u23 23) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1362 27),(R Z5652 u26 26),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u49 Z2523 49),Z3437⟩,⟨⟨(R u1 Z423 1),(R Z5098 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u107 Z1827 107),(R (R Z6880 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49),Z3735⟩,⟨⟨Z773,(R Z5242 u26 26),Z773,Z773⟩,⟨(R Z2096 u102 102),(R Z7308 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2870,(R Z4090 u102 102)⟩,⟨⟨(R Z1037 u92 92),Z5477,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7414 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3105,(R (R Z4413 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4673,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5553 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u109 Z2358 109),(R Z7569 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3202⟩,⟨⟨Z247,(R Z4984 u26 26),Z247,Z247⟩,⟨(R u93 Z1514 93),Z5866,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2576 49),Z3519⟩,⟨⟨(R Z511 u78 78),(R (R Z5170 u78 78) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u45 Z1892 45),Z6959,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2771,Z3817⟩,⟨⟨(R Z908 u26 26),Z5308,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u43 Z2217 43),(R (R Z7333 u16 16) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2970 u26 26),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R (R Z5576 u23 23) u87 87),Z1147,Z1147⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z335 72),Z5042,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R Z6688 u64 64) u128 128),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,Z2650,Z3615⟩,⟨⟨(R Z591 u16 16),(R Z5200 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z2032,(R (R Z7058 u16 16) u92 92),Z2032,Z2032⟩,Z2818,Z3861⟩,⟨⟨Z991,(R Z5348 u26 26),Z991,Z991⟩,⟨Z2242,(R (R Z7358 u16 16) u92 92),Z2242,Z2242⟩,Z2991,Z4302⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4932,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1338,(R (R Z5631 u26 26) u102 102),Z1338,Z1338⟩,(R u113 Z2509 113),Z3372⟩,⟨⟨(R u72 Z395 72),(R Z5069 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1755,(R Z6777 u16 16),Z1755,Z1755⟩,Z2673,Z3672⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5227 u23 23) u87 87) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z2072 u8 8),(R (R Z7291 u64 64) u128 128),(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2847,Z3885⟩,⟨⟨Z1008,(R (R Z5424 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u107 Z2274 107),(R Z7390 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3047 u91 91),(R (R Z4398 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4960,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u27 Z1385 27),Z5805,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u49 Z2527 49),Z3454⟩,⟨⟨Z459,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z459,Z459⟩,⟨Z1849,(R Z6919 u16 16),Z1849,Z1849⟩,(R u113 Z2714 113),Z3759⟩,⟨⟨(R u72 Z808 72),(R Z5246 u26 26),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2879,Z4116⟩,⟨⟨(R Z1065 u23 23),Z5495,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z2325 109),Z7429,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45),(R (R Z4418 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R (R (R Z5559 u23 23) u87 87) u102 102),Z1128,Z1128⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z269 u8 8),(R Z4988 u26 26),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1518 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2602 113),Z3546⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5175 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1956,(R Z6972 u92 92),Z1956,Z1956⟩,(R Z2781 u102 102),Z3826⟩,⟨⟨Z931,(R (R Z5313 u23 23) u87 87),Z931,Z931⟩,⟨(R u43 Z2225 43),(R Z7339 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2975,(R (R Z4199 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4914 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),(R (R Z5580 u23 23) u87 87),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2483,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2483,Z2483⟩,Z3323⟩,⟨⟨(R u72 Z382 72),Z5046,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R Z6732 u16 16),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩,Z2654,Z3619⟩,⟨⟨(R Z615 u92 92),Z5204,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2047,(R Z7174 u16 16),Z2047,Z2047⟩,Z2830,Z3868⟩,⟨⟨Z995,(R Z5392 u102 102),Z995,Z995⟩,⟨(R u43 Z2246 43),(R (R Z7364 u16 16) u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2998,(R Z4320 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4938 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1350,(R Z5641 u26 26),Z1350,Z1350⟩,(R u113 Z2514 113),Z3380⟩,⟨⟨(R u72 Z399 72),(R (R Z5080 u78 78) u102 102),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R Z1780 u102 102),(R Z6797 u30 30),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2677,Z3690⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5231 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u72 Z2082 72),(R (R Z7297 u16 16) u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2856,(R Z4050 u78 78)⟩,⟨⟨Z1019,(R (R Z5428 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u107 Z2278 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3075 u64 64),(R (R Z4403 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4966 u23 23) u26 26) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1422 27),Z5816,(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u49 Z2531 49),Z3464⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1858,(R (R Z6923 u16 16) u30 30),Z1858,Z1858⟩,(R u113 Z2726 113),Z3763⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5288 u102 102),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2176,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R Z2891 u128 128),(R Z4126 u78 78)⟩,⟨⟨(R u93 Z1077 93),Z5500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2329,(R Z7449 u92 92),Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R (R Z5565 u23 23) u87 87) u102 102),Z1134,Z1134⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u72 Z285 72),Z5024,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1563,(R (R Z6348 u64 64) u128 128),Z1563,Z1563⟩,(R u113 Z2617 113),Z3555⟩,⟨⟨(R u107 Z551 107),(R Z5187 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1965,(R Z7005 u30 30),Z1965,Z1965⟩,(R Z2785 u102 102),Z3842⟩,⟨⟨(R Z959 u23 23),(R (R Z5334 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z2230 107),(R (R Z7343 u16 16) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983,(R Z4222 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4920 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1243 72),(R (R Z5584 u23 23) u87 87),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u49 Z2490 49),Z7799,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨(R u72 Z386 72),Z5050,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6766 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2662,Z3635⟩,⟨⟨(R u45 Z622 45),(R Z5209 u26 26),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2051,(R (R Z7178 u16 16) u92 92),Z2051,Z2051⟩,(R Z2837 u87 87),Z3876⟩,⟨⟨Z1000,Z5411,Z1000,Z1000⟩,⟨(R u43 Z2250 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3011 43),Z4350⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4948,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1355 u92 92),(R Z5645 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2518 113),Z3418⟩,⟨⟨(R u72 Z405 72),(R (R Z5089 u26 26) u78 78),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u43 Z1801 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2682 49),Z3712⟩,⟨⟨(R Z748 u16 16),(R Z5238 u26 26),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2092,(R Z7303 u16 16),Z2092,Z2092⟩,(R Z2864 u64 64),(R (R Z4066 u23 23) u87 87)⟩,⟨⟨Z1027,(R Z5438 u26 26),Z1027,Z1027⟩,⟨(R u45 Z2307 45),Z7406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3101 u92 92) u128 128),(R (R Z4407 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4973 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1432 32),(R Z5831 u102 102),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2551 113),Z3489⟩,⟨⟨Z499,(R (R Z5126 u26 26) u78 78),Z499,Z499⟩,⟨Z1879,(R Z6927 u16 16),Z1879,Z1879⟩,Z2749,Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5298,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2202,(R (R Z7323 u16 16) u30 30),Z2202,Z2202⟩,Z2942,(R Z4154 u78 78)⟩,⟨⟨Z1098,(R (R (R (R Z5513 u23 23) u26 26) u87 87) u102 102),Z1098,Z1098⟩,⟨(R u45 Z2333 45),(R Z7502 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4624 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20216 ok20216)
