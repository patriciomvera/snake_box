import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s41150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 747685509006147604) (lf 57349)) (node (lf 10671579275) (lf 107214464319540) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 900806791724777500) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305041) (lf 13825441870) (lf 15101305041) (lf 15101305041))) (node (node (lf 79790579942186610048679940) (lf 3244351) (lf 1098971778305130538) (lf 79790579942186610048679940)) (node (lf 15503515783) (lf 139651063988348) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871749) (lf 113258019799068) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161833) (lf 8855392028460266979400) (lf 7584161833) (lf 7584161833))) (node (node (lf 43432789794823) (lf 3506535) (lf 828753594659766310) (lf 43432789794823)) (node (lf 7583703081) (lf 123154966773776) (lf 7583703081) (lf 7583703081)) (node (lf 114912724066449) (lf 8855392005370522796062) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 1062965521945559082) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074117) (lf 878304192119652376) (lf 46730922074117) (lf 46730922074117)) (node (lf 67624193450035) (lf 7084360455804573614104) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385241) (lf 139650057355316) (lf 5973385241) (lf 5973385241)) (node (lf 139654554599654) (lf 720657313635139596) (lf 139654554599654) (lf 139654554599654)))) (node (node (node (lf 1597579) (lf 3424537) (lf 8707601874500905631764) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 92367298560028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 8855301948771138011194) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 3293509) (lf 882806692772347960) (lf 110512261111941)) (node (lf 31338833158153) (lf 711647907975233552) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 9371702681051725103134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 1144027563506499662) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3252619) (lf 8707691958588081111082) (lf 113810124955783)) (node (lf 102816485367955) (lf 9371810759746200797200) (lf 102816485367955) (lf 102816485367955)) (node (lf 679955) (lf 8855247895680004816936) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 1044957721847988286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087250813074) (lf 1144021517937393688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1573050) (lf 10201563160) (lf 1573050) (lf 1573050)) (node (lf 680011) (lf 7600977391653600460852) (lf 680011) (lf 680011)) (node (lf 8523833403) (lf 936836692819181580) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 8707691946493453205524) (lf 10000343173)) (node (lf 123708011454609) (lf 918836583665713187) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455598217) (lf 15033171996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 8855446063959214129210) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3440975) (lf 1071986464424575084) (lf 9597722763)) (node (lf 1044928033423917192) (lf 6862900443329807499280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523156041) (lf 131951999451166) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 122606553661476) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 1062950674377408560) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 810731499300290584) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 9371783751342576058408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 1062937482117349384) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 139646432731164) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 864774699660869656) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 109963645616186) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 6567806579146423091212) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 1044925284241702948) (lf 10134560903)) (node (lf 99517145063557) (lf 109964250021960) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 1080969471201902620) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 8855365002464456196160) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3473755) (lf 1098968476816900132) (lf 42333143965709)) (node (lf 7315267597) (lf 756683910557270032) (lf 7315267597) (lf 7315267597)) (node (lf 62128917192777) (lf 864777998195752990) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957302001868) (lf 122606552743972) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 936836693155233932) (lf 13087408144) (lf 8707746009480191049784) (lf 936836693155233932)) (node (lf 35737953542169) (lf 7379409281792660979736) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777863) (lf 927833890537193512) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 936823494652854280) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280490633) (lf 13087604776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581241) (lf 927825094444171288) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 112163608428616) (lf 14832804045) (lf 14832804045)) (node (lf 16107962560) (lf 7010591487311040937996) (lf 16107962560) (lf 16107962560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 828750302298963988) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 12886237248) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182341) (lf 1008893184392282140) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 14228095060) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 107762877497392) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 6641512492847125954576) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 1144030862041055260) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1144024264971616328) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956875) (lf 3342697) (lf 1098969576328527910) (lf 9731956875)) (node (lf 35737416572945) (lf 7084387473004291375120) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353737) (lf 1008893186271871006) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 122607894986800) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 900809545872900120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325107) (lf 8264952076524132401176) (lf 12819325107) (lf 12819325107)) (node (lf 729161) (lf 9371783757939645825076) (lf 729161) (lf 729161)) (node (lf 7852597305) (lf 6567707499954620760076) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3375389) (lf 6789167512429386874900) (lf 1089541)) (node (lf 8191210140627843104910) (lf 16107044899) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 927840484519739420) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 8265042167208377647162) (lf 1925283) (lf 1925283))) (node (node (lf 110512261243017) (lf 3424585) (lf 1071957877122252856) (lf 110512261243017)) (node (lf 57728186064937) (lf 837748699420655632) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 7527082316872943042590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 1144030862041382996) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3449251) (lf 8707746001783609655338) (lf 1187857)) (node (lf 1089970077883973778) (lf 8265060158517142978576) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 105564391079976) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 6272523563778688778248) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 286748) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 7527109335172172431384) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 9371864822732938641460) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 1098966279404814348) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 8781587009179482718228) (lf 11074117765)) (node (lf 1008911880453030032) (lf 1080966176089964602) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560226109437932765320) (lf 864793387331960860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 7527172407557188288576) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 3375445) (lf 6789149506826970382372) (lf 10403045515)) (node (lf 10994736881380117200906) (lf 7600770206279531741200) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412361) (lf 7379535385880762466334) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389533805) (lf 14966587440) (lf 8389533805) (lf 8389533805))) (node (node (lf 79724190736521) (lf 3441023) (lf 1062953972912341040) (lf 79724190736521)) (node (lf 12148170901) (lf 900803493189877784) (lf 12148170901) (lf 12148170901)) (node (lf 974937) (lf 8855301938875533361192) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 738665108900970504) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 10940039198) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 8265042148516679974936) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 123157785346106) (lf 6510321749) (lf 6510321749)) (node (lf 17114783983) (lf 8707628891700623392780) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 91270202916902) (lf 11208351879)) (node (lf 810740302977712260) (lf 112161125793868) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 954873077803057180) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 954868682440998976) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167620109) (lf 3408225) (lf 7010591500505180471332) (lf 5167620109)) (node (lf 1351139265060569100) (lf 7527082309176361648144) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 114912858317001) (lf 8265042151815214858270) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 1044957720103157796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 4362543145) (lf 8855148807692109463576) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 1008898683830009896) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 7674674271766769500168) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822190145161576596) (lf 12080021539) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 954846692208443416) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 131954818023496) (lf 1040479) (lf 1040479)) (node (lf 3219847) (lf 7674728317161321299980) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 1062937482922655764) (lf 1335429)) (node (lf 1279072873654468620) (lf 13422362691) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172895966150788) (lf 11274616860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 139653010145376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3473729) (lf 130852622024752) (lf 92919001325703)) (node (lf 26940786663433) (lf 7379382255796850196496) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 139646433460252) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 1008918475039309900) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431687) (lf 3342703) (lf 828755793683021866) (lf 113809185431687)) (node (lf 11216124835161333628944) (lf 8855274904083629555728) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8855446076609906966728) (lf 1144001175227432990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 127558314950704) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550758555) (lf 102264782405656) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 7822284277342989189172) (lf 14564368585) (lf 14564368585)) (node (lf 1693418338862694456) (lf 738678309214519308) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 801722100888240148) (lf 4630585349)) (node (lf 106113677910169) (lf 1015843) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877828) (lf 98964368424988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 7600977394952135344186) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 3375437) (lf 1062957274937262148) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 954842291477118992) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 9371756724247253647390) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 950373879711924232) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 3187075) (lf 828760191729549360) (lf 26939175854089)) (node (lf 31339638579237) (lf 8265069165716397735952) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 116559507521576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 7674485120582419595272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563219) (lf 112163272884252) (lf 2080563219) (lf 2080563219)) (node (lf 1432179870104240158) (lf 8855274908481676066840) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1810643) (lf 8855392017465150701620) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 6789140486433576091660) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 747687708834709540) (lf 13221798021)) (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 954865381221548060) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 8855337980866691924032) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3490133) (lf 6789167521225479897124) (lf 13624500363)) (node (lf 3288686629) (lf 9371657637358869921808) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412305) (lf 8264979101420431556638) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389501005) (lf 116011228725310) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059465) (lf 1597475) (lf 1098992666072973360) (lf 114908697059465)) (node (lf 12416622741) (lf 1008889885857382424) (lf 12416622741) (lf 12416622741)) (node (lf 679959) (lf 8265042157312772997160) (lf 679959) (lf 679959)) (node (lf 8389566579) (lf 747672308155727880) (lf 8389566579) (lf 8389566579))) (node (node (lf 84628054252196339615170568) (lf 837756396606275614) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 175926223028280) (lf 7600977376260437671960) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 109964048269376) (lf 6241820749) (lf 6241820749)) (node (lf 17114734785) (lf 855760899175481356) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 93469226172458) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 1008922877850550356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 954875276826345500) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 1144019866925105216) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 3514795) (lf 9002839860469435924516) (lf 918813498284261508)) (node (lf 16040386703) (lf 810727106085814288) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 8265060166213724373022) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 1004403883113906214) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013723795) (lf 107212584484888) (lf 8707746012778725933118) (lf 12013723795)) (node (lf 106115288703145) (lf 92369177608216) (lf 106115288703145) (lf 106115288703145)) (node (lf 2023623) (lf 105565196386356) (lf 2023623) (lf 2023623)) (node (lf 1103514964915290292) (lf 7674728314962298044424) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 918833290969448500) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1080947481775046680) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 116561923440716) (lf 2089183) (lf 2089183)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 738671705970737172) (lf 1335431)) (node (lf 10551960965571011592206) (lf 13825761358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 918826688060915740) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 7379562422871689527354) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3178821) (lf 936846589766008882) (lf 92918464454789)) (node (lf 57727112241161) (lf 8264825971336519286800) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 7600815249972386922526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1049465172316979368) (lf 1144026463994871884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480971) (lf 3457393) (lf 1098971775351783466) (lf 10671480971)) (node (lf 11289920815357093109794) (lf 7527136352371890192400) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8855446076609906933904) (lf 7527082322370501181480) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913489) (lf 1004407182856798264) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136316053) (lf 1080971123154092056) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227823600260169882) (lf 113259898847256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 7527172400960118521908) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 801728703997820940) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 6789203541226405904404) (lf 2483200005)) (node (lf 123708011454623) (lf 17046683683) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 13422362652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 9371864826031473524794) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3490125) (lf 1098992669026058320) (lf 1006739467)) (node (lf 128105521160357) (lf 1143993478645252112) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 112160789856286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 950352989393338382) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 3416479) (lf 855785088431358000) (lf 44531361882121)) (node (lf 64324987412517) (lf 1080943083728535568) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 139649252048936) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 765699906710355976) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893319) (lf 123158389325852) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405471) (lf 7527136356769936703512) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 1080962874937835572) (lf 1826971) (lf 1826971)) (node (lf 1711436585663037532) (lf 9002749775282748817420) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 828752502127525924) (lf 2617319431)) (node (lf 1466531) (lf 1144019869408149568) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 1144016568389681180) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 8855355995265201438784) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946263563) (lf 3424599) (lf 828752495148138532) (lf 1946263563)) (node (lf 7315218469) (lf 7084306408210998558736) (lf 7315218469) (lf 7315218469)) (node (lf 44535388905489) (lf 7379562407478526738462) (lf 44535388905489) (lf 44535388905489)) (node (lf 131957302051044) (lf 129757338665068) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114909770817673) (lf 810737552788455440) (lf 8707691962986127622194) (lf 114909770817673)) (node (lf 16443154581) (lf 6641539518842936737816) (lf 16443154581) (lf 16443154581)) (node (lf 974871) (lf 8855355982071061905448) (lf 974871) (lf 974871)) (node (lf 8389566517) (lf 7674611221371986198536) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462613) (lf 954849988058832926) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575609) (lf 918817895189413912) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 123158187999296) (lf 6241755165) (lf 6241755165)) (node (lf 17047617728) (lf 1098955282677366796) (lf 17047617728) (lf 17047617728)))) (node (node (node (lf 13745036271621) (lf 3359035) (lf 936842191719497770) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 123158389555296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114897932) (lf 1144026463994478620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274569) (lf 7822347338732888768584) (lf 7047274569) (lf 7047274569))) (node (node (lf 112159850864772) (lf 3228003) (lf 8707908128071660404772) (lf 112159850864772)) (node (lf 130854635782286) (lf 109960827043856) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573265) (lf 8265069173412979130398) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 950360687853895722) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509587) (lf 10939990040) (lf 8707908145663846449220) (lf 46731190509587)) (node (lf 105565532881064) (lf 7822176175558769311768) (lf 105565532881064) (lf 105565532881064)) (node (lf 1777753) (lf 116560312827956) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 9002947931467330224136) (lf 1040503) (lf 1040503))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 810734797835190300) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 139651667968076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 936836692953399310) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 765699907515662356) (lf 155653)) (node (lf 12550660251) (lf 1144021519816441908) (lf 12550660251) (lf 12550660251)) (node (lf 125907571875973) (lf 918821190502694940) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101304993) (lf 139651802185806) (lf 15101304993) (lf 15101304993))) (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 97867272699952) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 684626310076760080) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1144027563506122780) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 954873080487510088) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 855775192826642470) (lf 9961376916589078724614)) (node (lf 4362477585) (lf 131951059927056) (lf 4362477585) (lf 4362477585)) (node (lf 132506252353741) (lf 954849990743326750) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 1071972721200316458) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801155093) (lf 864774695634100248) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 7379508360984463310872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288969) (lf 7600896326860307644468) (lf 6510288969) (lf 6510288969)) (node (lf 7986913385) (lf 6051198665889813790732) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335443) (lf 3473689) (lf 9002749779680795328532) (lf 1335443)) (node (lf 87421577519247) (lf 14228676692) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 1144006672784883740) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 864793391358541882) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3342661) (lf 936849888300892216) (lf 92919001391241)) (node (lf 57728185999397) (lf 756683904920027152) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 98966650126366) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 1008922873085821012) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3375481) (lf 8560145027595900534826) (lf 13892706439)) (node (lf 133603213615283) (lf 7600959357463881646096) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 810740300225347624) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 1062977069569114216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230218758660702340) (lf 107212987154460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1523892) (lf 139648178307096) (lf 1523892) (lf 1523892)) (node (lf 1007699) (lf 7822338320538517733428) (lf 1007699) (lf 1007699)) (node (lf 17114816755) (lf 1044923083876270092) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 9002839851673342902292) (lf 11074084997)) (node (lf 864779649745617040) (lf 918836583665786938) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595131529) (lf 16107044892) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1080966173472718906) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3457359) (lf 1099008062188847212) (lf 10403029131)) (node (lf 1044936279962468488) (lf 7084261372214724771856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412365) (lf 10604216350) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501035) (lf 116009886548010) (lf 8389501035) (lf 8389501035))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 1071957873766367280) (lf 10035389090457605750796)) (node (lf 64324987297813) (lf 10200776728) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7379562412976084877352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 1071944681372106760) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 139646432993308) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 9371810764144247308312) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 112162668904506) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 6789167508031340363788) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 1062939682751217700) (lf 11208302727)) (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551710789) (lf 105561438289948) (lf 59928551710789) (lf 59928551710789)) (node (lf 108203214782563847118569510) (lf 927847084676726848) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5167521805) (lf 3490139) (lf 6789203550022498926628) (lf 5167521805)) (node (lf 7315169293) (lf 9371702673355143708688) (lf 7315169293) (lf 7315169293)) (node (lf 53331750363153) (lf 9371810767442782191646) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 950357388916310052) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 878307490117713936) (lf 8560226100085774745656) (lf 936836693155233928)) (node (lf 4362543157) (lf 7526983234382605828120) (lf 4362543157) (lf 4362543157)) (node (lf 2023641) (lf 8265096200508301541416) (lf 2023641) (lf 2023641)) (node (lf 112434676543674628493180980) (lf 1044909887320358920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715631349897) (lf 954855490918711336) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581217) (lf 9371873814539030609944) (lf 1581217) (lf 1581217)) (node (lf 123160135106764) (lf 113263120072776) (lf 123160135106764) (lf 123160135106764)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 855771900063236116) (lf 1106053)) (node (lf 1279038238836817932) (lf 13087801408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7822338331541218279556) (lf 1080950779503951900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 139652204838996) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3375425) (lf 114359947362352) (lf 84122371432583)) (node (lf 22542605918217) (lf 83572547584016) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 1080987063388209180) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 9371873843126332932172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113809185431691) (lf 3211631) (lf 8560118003799113007142) (lf 113809185431691)) (node (lf 62126769446953) (lf 7379535378184181071888) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085524113) (lf 9371954882630858309662) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 122608297689136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980840614172431630340) (lf 900827138058944536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819325099) (lf 8855247886883911794712) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 7379562419573154644020) (lf 5973286937) (lf 5973286937)) (node (lf 7852466233) (lf 6789068428839538032652) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 872488965) (lf 3391773) (lf 8560054943508725055508) (lf 872488965)) (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 954862082686615580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 8855337977568157040698) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3457353) (lf 1098979474886524984) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 864770297587531792) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 7822230222052832739358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 1080987064193646688) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 3473785) (lf 8707908131370195288106) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 8855355968876922372112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 109962437656616) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 7674476113383164837896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910035) (lf 1335324) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956091) (lf 7600896311467144855576) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 8855364995867386429492) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 6272631652368769122316) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 9002947938064399990804) (lf 13221601413)) (node (lf 303139) (lf 1144016570873266234) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 900822184887795740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 7600959383852160712768) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3391829) (lf 8560036937906308562980) (lf 11476787339)) (node (lf 12550758539) (lf 8264852992934283558928) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 7527109338470707314718) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194637) (lf 122607493185586) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520417992845) (lf 3473791) (lf 1062957271447273520) (lf 88520417992845)) (node (lf 16443154611) (lf 918817891967795224) (lf 16443154611) (lf 16443154611)) (node (lf 729111) (lf 864783495753891880) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 6789140484234552836104) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 10603749406) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 8855337958876459368472) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 131953878499386) (lf 6510321741) (lf 6510321741)) (node (lf 17114783935) (lf 9002776796880513089548) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 801732003874881574) (lf 13355835527)) (node (lf 1026919682362613922) (lf 112163273277516) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 59928820162573) (lf 1080973869248479260) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 9371900858127027437632) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3440993) (lf 7674674287159932289060) (lf 112709673787531)) (node (lf 11476983951) (lf 7600869285471334072336) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 8855337962174994251806) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 1098994318561935396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 9003056044246666379320) (lf 10134659219)) (node (lf 4362543129) (lf 711652312329994264) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 1080956277868068904) (lf 1728663) (lf 1728663)) (node (lf 134706416615604) (lf 8560117987306438590472) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7969822186296669536392) (lf 12080930868) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 9371900836136794882072) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 13422788680) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 8707745985290935238668) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1071944682177413140) (lf 1597573)) (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 837761893560287260) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 16107143280) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 3506497) (lf 134151156957232) (lf 110511187370119)) (node (lf 57727649128487) (lf 7526956208386795044880) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 92369580261406) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461640) (lf 9371954907919625748556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671497359) (lf 3375473) (lf 855777391849898026) (lf 10671497359)) (node (lf 1466419) (lf 837748703850086416) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 98967321215016) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 129756532932656) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 1008895936929988632) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845856939) (lf 105563317338136) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 8855301945472603127860) (lf 14564368537) (lf 14564368537)) (node (lf 1693418338057388088) (lf 747685508469276684) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 828743699055116308) (lf 1409392645)) (node (lf 123705863954585) (lf 1335420) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 1144013269854748700) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 8265060181606887161914) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 1098986071956291652) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 1008885487810871312) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532684431) (lf 102265185058846) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 1004417075240370184) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3219847) (lf 936846584397054000) (lf 44531361898505)) (node (lf 31339638579221) (lf 927820696397660176) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 123156577386536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 7674512142180183867400) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080563207) (lf 116559171977244) (lf 2080563207) (lf 2080563207)) (node (lf 1432213955031851066) (lf 837753101896597528) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1810635) (lf 954862085371232308) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756268) (lf 7010501415318493364236) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 765702107344224292) (lf 7231862348606289805445)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 1008908577555300380) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 900825486912454720) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 8707628904894762926116) (lf 7453250302387237781643)) (node (lf 3288686605) (lf 6641584550441164013584) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434513) (lf 8855274911780210950174) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873101) (lf 107762877620292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520417976457) (lf 734170311808974864) (lf 1062977062656868400) (lf 88520417976457)) (node (lf 16443187381) (lf 1080947480969052184) (lf 16443187381) (lf 16443187381)) (node (lf 778263) (lf 900812292772921384) (lf 778263) (lf 778263)) (node (lf 68727329415221) (lf 6789149491433807593480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330573028832560988168) (lf 900809546275553310) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028272) (lf 7822338305145354944536) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369941) (lf 112163071557696) (lf 8389369941) (lf 8389369941)) (node (lf 17114603713) (lf 882782497342357516) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1122313) (lf 3178809) (lf 801734202898137130) (lf 1122313)) (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 100344827885064449117683724) (lf 1008918473160097820) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 8855355999663247949896) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 3539297) (lf 7674728330355460833316) (lf 918813498284261508)) (node (lf 104465014505614) (lf 9371756716550672252944) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178595529) (lf 8855355976573503766558) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 93464058789930) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 8707800055974254477374) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 6862945483724127797272) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630359) (lf 109963242962996) (lf 1630359) (lf 1630359)) (node (lf 134705476960436) (lf 8560226073697495678984) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 2080612379) (lf 927840490224205876) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 9372026936926361485336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 123158993305676) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 765699907113009166) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 6567779561946705330196) (lf 1597575)) (node (lf 10551960982613777399830) (lf 13826023502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 954855485616750620) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 7527136375461634375738) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 3195205) (lf 1062947379332612146) (lf 110510650499205)) (node (lf 31339370061861) (lf 8855121781696298680336) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707800064226900869260) (lf 7822176178857304195102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992019110232232) (lf 8855392031758801862734) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 113810124955787) (lf 3482023) (lf 8707664936990316838954) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 7600923328666862616592) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 696403) (lf 7600869298665473605672) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 936849883133509688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 89620399226904) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953542837) (lf 116558433779736) (lf 12953542837) (lf 12953542837)) (node (lf 761931) (lf 8855337974269622157364) (lf 761931) (lf 761931)) (node (lf 8389615731) (lf 828750301762093068) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 8707664924895688933396) (lf 4630683653)) (node (lf 106113677861009) (lf 17046986878) (lf 106113677861009) (lf 106113677861009)) (node (lf 110514274869385) (lf 13690830876) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 8265069188806141919290) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 3539277) (lf 1062977066146562152) (lf 2885787659)) (node (lf 128104447385737) (lf 6198817656675055681552) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 113260301500446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 950349691261059092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 3441021) (lf 882806686598234160) (lf 44533509398541)) (node (lf 64324987412501) (lf 9372026932528314974224) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 7527109343968265453608) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 87970057420808) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 131954482479132) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 7600923333064909127704) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 9372026952319524274228) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 6272640659568023879692) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 855774099891798052) (lf 2617368583)) (node (lf 1351717) (lf 1144021520621748288) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 900825483422728220) (lf 15772278987) (lf 15772278987)) (node (lf 15369543845) (lf 918839885421969472) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 3473751) (lf 855774093315014692) (lf 42333143932939)) (node (lf 7315218445) (lf 7527028265980833103888) (lf 7315218445) (lf 7315218445)) (node (lf 62128917192781) (lf 7527136360068471586846) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 134151156957267) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 720655664502898824) (lf 9663963152) (lf 9002839868166017318962) (lf 720655664502898824)) (node (lf 134702322458773) (lf 86871619387416) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 918826691282436136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852564565) (lf 8707628889501600137224) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094462601) (lf 11274616867) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 9371864807339775852568) (lf 1581247) (lf 1581247)) (node (lf 8389369885) (lf 131954281152576) (lf 8389369885) (lf 8389369885)) (node (lf 17047486656) (lf 6789203536828359393292) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 1044928582776586282) (lf 40133852274697)) (node (lf 10847144904496058220550) (lf 1144037463741677664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 954876376337989660) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161893) (lf 927851482723237960) (lf 7584161893) (lf 7584161893))) (node (node (lf 1171471) (lf 3260771) (lf 9003074047650059616292) (lf 1171471)) (node (lf 130854635749518) (lf 112159850332176) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178595473) (lf 8855364983772758523934) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 950367284923760682) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15944596496389) (lf 10201096216) (lf 9003056057440805912656) (lf 15944596496389)) (node (lf 105565532881048) (lf 8264898033328603856920) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 123157382692916) (lf 6510288981) (lf 6510288981)) (node (lf 974951) (lf 8707908112678497615880) (lf 974951) (lf 974951))) (node (node (lf 2080595987) (lf 1080962877555081268) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 10603446300) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 116562057658446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3482023) (lf 1044923084010487822) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 87970862727188) (lf 286725)) (node (lf 12550627475) (lf 12483584058) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 927828389891653660) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272225) (lf 123159530176596) (lf 15101272225) (lf 15101272225))) (node (node (lf 79791760605869319544422404) (lf 3309887) (lf 101165807632432) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 5829855753602429288464) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 1080980466318344220) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807456308923179341512744) (lf 9371900862525073948744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 882796790993518630) (lf 9961593089371192508422)) (node (lf 7583834161) (lf 9664692240) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556881) (lf 9371900839435329765406) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 1098994318964588586) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190509573) (lf 864780748853870616) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 7527082313574408159256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794713) (lf 8855274923874838855732) (lf 794713) (lf 794713)) (node (lf 7986913337) (lf 6272559594774731063308) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3490073) (lf 747678905225494548) (lf 1597587)) (node (lf 8191075032088930599054) (lf 15033720928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 12080021532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 9371810782835944980538) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3375433) (lf 1044936279357980728) (lf 110511187435657)) (node (lf 57727112224777) (lf 810727101253779472) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 7084360459103108497438) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 9371954912317672259668) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 3408249) (lf 7674728333653995716650) (lf 13892837519)) (node (lf 837768498751226002) (lf 900799098633388048) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728707) (lf 9371756729744811786280) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 1071986467847127148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087049461892) (lf 98966985670684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1573044) (lf 7084387477402337886232) (lf 1573044) (lf 1573044)) (node (lf 679963) (lf 8855355988668131672116) (lf 679963) (lf 679963)) (node (lf 17114816747) (lf 1062937482385784844) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 9002893894868871446548) (lf 13221568645)) (node (lf 1008911880453079192) (lf 1008908582051905594) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443769540) (lf 1015836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 9372026955618059157562) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3490127) (lf 1099009161700474990) (lf 11476770955)) (node (lf 1044936279962452104) (lf 7379409277394614468624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843434573) (lf 139648580960286) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742797) (lf 122606956314666) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 1098979471933243440) (lf 10035389090457605750792)) (node (lf 12416622771) (lf 837753097467166744) (lf 12416622771) (lf 12416622771)) (node (lf 729171) (lf 7527136365566029725736) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 1098966279136378888) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 139651063988252) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325179) (lf 7527172385566955733016) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 113262180548666) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 7231889365801174908940) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3260721) (lf 1098968479770247204) (lf 13355786375)) (node (lf 125905424130181) (lf 1008918479804039244) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551710733) (lf 1144019866924613660) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 8265096213702441074752) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946263557) (lf 3318163) (lf 8707664933691781955620) (lf 1946263557)) (node (lf 1351139265060618276) (lf 98965710602256) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 62127843385361) (lf 7600959365160463040542) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929871) (lf 1004403882979688484) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936836693155217544) (lf 900827137522073616) (lf 8707800052675719594040) (lf 936836693155217544)) (node (lf 3825639465) (lf 7600770210677578252312) (lf 3825639465) (lf 3825639465)) (node (lf 1777815) (lf 9371900844932887904296) (lf 1777815) (lf 1777815)) (node (lf 134706483601589) (lf 1098953083654111240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6789122479188201341064) (lf 954870334661230632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 565315) (lf 8265096191712208519192) (lf 565315) (lf 565315)) (node (lf 794719) (lf 116561655005256) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 9002839847275296391180) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 882793497827508244) (lf 1138821)) (node (lf 10478164980977407000588) (lf 13422362659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 86869740339228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 131956428636256) (lf 876647) (lf 876647))) (node (node (lf 92918464454791) (lf 3408193) (lf 127554087092272) (lf 92918464454791)) (node (lf 57727112241189) (lf 6862873421732043227152) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 131949717749788) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 9371900864724097204300) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365063) (lf 3244399) (lf 9002839861568947552294) (lf 87420906365063)) (node (lf 62125695639569) (lf 7527109330774125920272) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178546321) (lf 1080950780309930014) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 116011630624816) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 918817891967852568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824107) (lf 810731504132325400) (lf 12550824107) (lf 12550824107)) (node (lf 729113) (lf 7527136372163099492404) (lf 729113) (lf 729113)) (node (lf 1693418338862825560) (lf 8707529812508821061644) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 8707628896098669903892) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1008905279020367900) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 900822188377571386) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 882809991307231294) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 900799095143366672) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 8855247890182446678046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1144046255204171888) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3506553) (lf 9003056036550084984874) (lf 26939175854093)) (node (lf 1089973376418857106) (lf 918813497142902800) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 112161460944936) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 8707493781512778776584) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080579607) (lf 1597468) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 7822257240352062128152) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 927840487606960180) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052310303654074) (lf 738667307924226060) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 9003056024455457079316) (lf 11074183301)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 918836583665713180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 7822320312737077985344) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3424597) (lf 765702099828031524) (lf 13624270987)) (node (lf 15772115115) (lf 8855148803294062952464) (lf 15772115115) (lf 15772115115)) (node (lf 44535523123217) (lf 7600896314765679738910) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792429645) (lf 101165807853624) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114908697059469) (lf 3506559) (lf 1044949469739221040) (lf 114908697059469)) (node (lf 134702322573477) (lf 927825091356753944) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 7527172394363048755240) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 7674584199774221926408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 13087522846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 900803496679899160) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 12483264570) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 801717702841729036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 828753601639153702) (lf 11208417415)) (node (lf 1026913085091496068) (lf 1144026468625399884) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 109959484866588) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 8855446067257749012544) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3473761) (lf 8560118002699601379364) (lf 112709673787525)) (node (lf 16040419495) (lf 8264952072126085890064) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 900806795214782494) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291535) (lf 950352991003951142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 89619862355984) (lf 8781713129760258621496) (lf 10403094675)) (node (lf 3825541145) (lf 9371657641756916432920) (lf 3825541145) (lf 3825541145)) (node (lf 1827015) (lf 1144006672785571880) (lf 1827015) (lf 1827015)) (node (lf 134706416484532) (lf 9002839845076273135624) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7969822190145161576584) (lf 12080144436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 8855446045267516456984) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 139651399532616) (lf 1843423) (lf 1843423)) (node (lf 3252619) (lf 8707800028486463782924) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1098966279941685268) (lf 1138823)) (node (lf 1279072873654419468) (lf 13691543628) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 864783491727163420) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 139654083887216) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 3522881) (lf 828760198708920370) (lf 110512261111943)) (node (lf 31338833174537) (lf 7600743184681767469072) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 7084306415907579953182) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110461608) (lf 1080976069077368908) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 113810124972175) (lf 3408241) (lf 882798990016774186) (lf 113810124972175)) (node (lf 63225878454323) (lf 9371783738148436525072) (lf 63225878454323) (lf 63225878454323)) (node (lf 8855378520966094717072) (lf 7084360464600666636328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 134154579509296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 109961363914776) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 864790092823658548) (lf 15101272265) (lf 15101272265)) (node (lf 1693417238545760312) (lf 765699906978791436) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 1062930883168043028) (lf 2483134469)) (node (lf 106113677910161) (lf 1015875) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527523827993837576) (lf 12482723868) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 8855355991966666555450) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 3440973) (lf 1044949473497514064) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 1080943082922541072) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 105563719991326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 950352989259120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 3375485) (lf 1062947375842476080) (lf 44533509398543)) (node (lf 64325255864371) (lf 9371873810140984098832) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 131952670539816) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 738678308946083848) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268893331) (lf 116561319460892) (lf 10268893331) (lf 10268893331)) (node (lf 1432213954964701214) (lf 9371783742546483036184) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 2056413) (lf 9371900851529957670964) (lf 2056413) (lf 2056413)) (node (lf 1711436586065756252) (lf 7674584201973245181964) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1105927) (lf 3326247) (lf 90170691289124) (lf 1105927)) (node (lf 1368227) (lf 105564056027200) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 1080966172666970140) (lf 13893214411) (lf 13893214411)) (node (lf 15906676901) (lf 9371846814931498893376) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3359063) (lf 9002776810074652622884) (lf 1155085)) (node (lf 7315267627) (lf 92368640737296) (lf 7315267627) (lf 7315267627)) (node (lf 53331750395977) (lf 837756400431480862) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 114359947386960) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 1099005860212703280) (lf 114908697043081)) (node (lf 12148056213) (lf 83571205439512) (lf 12148056213) (lf 12148056213)) (node (lf 974919) (lf 7600977385056530694184) (lf 974919) (lf 974919)) (node (lf 8389566565) (lf 7674593206973476683784) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330573028832560971784) (lf 918823944785068062) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 8265060162915189489688) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 113262583201856) (lf 6241820701) (lf 6241820701)) (node (lf 16175079617) (lf 936825693676109836) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 828755800662409258) (lf 13745036271623)) (node (lf 1324080283297005574) (lf 116561319788628) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827939109294114947084) (lf 1080976068271767580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 918844283468480584) (lf 1908841) (lf 1908841))) (node (node (lf 112159850864778) (lf 3162467) (lf 8560172045895129923620) (lf 112159850864778)) (node (lf 130854635782310) (lf 102264245534736) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858284177) (lf 918821193724297246) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541540430) (lf 116009885630506) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1220629) (lf 878300893584719896) (lf 8707908142365311565886) (lf 1220629)) (node (lf 101716973658265) (lf 7084306412609045069848) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023575) (lf 112162266251316) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 8707800026287440527368) (lf 2023543) (lf 2023543))) (node (node (lf 1946378259) (lf 954870335466537012) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 1143997876692549656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 131955086458956) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 87970460073998) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 6789140490831622602772) (lf 1204363)) (node (lf 10551960982613777399822) (lf 14227767331) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 1008898681950502940) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 7600923351756606799930) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3227973) (lf 1098976176351641650) (lf 92919001325701)) (node (lf 26940786647049) (lf 684626316519211024) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 8855193846986918133790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992018976014504) (lf 1080977168588996686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13892706443) (lf 3506545) (lf 9002812842170206535722) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 8855301925681393827856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 680003) (lf 7822230227550390878248) (lf 680003) (lf 680003)) (node (lf 62129856716849) (lf 1044957721445335096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 107212585271320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12886425780) (lf 123155503644696) (lf 12886425780) (lf 12886425780)) (node (lf 1007709) (lf 900818889842688052) (lf 1007709) (lf 1007709)) (node (lf 8389615723) (lf 855771899526365196) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 9002812830075578630164) (lf 4630814725)) (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595147913) (lf 13825064988) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 8855364999165921312826) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3359055) (lf 1071984265401319528) (lf 2885804043)) (node (lf 828755251310133384) (lf 6641539514444890226704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 116558836432926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 950352989795991572) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 3473789) (lf 936849882931986480) (lf 44533509398537)) (node (lf 31339638464533) (lf 1143993478646038544) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 8855274917277769089064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 828750301493657608) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671546503) (lf 10939760668) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 7822284261949826400280) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1144013269855338548) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 8707610877302113878028) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 882795697656070180) (lf 4764852231)) (node (lf 3557105701) (lf 918844288233209928) (lf 3557105701) (lf 3557105701)) (node (lf 13893197963) (lf 918839882200645660) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 9371864829330008408128) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559941) (lf 3359067) (lf 1044925280483147812) (lf 15944059559941)) (node (lf 3288637453) (lf 8264898028930557345808) (lf 3288637453) (lf 3288637453)) (node (lf 53331750395921) (lf 7822284265248361283614) (lf 53331750395921) (lf 53331750395921)) (node (lf 131957302051020) (lf 1004393987374891044) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7674566190327676371080) (lf 10939924496) (lf 9003074055346641010738) (lf 7674566190327676371080)) (node (lf 9002839869819446395028) (lf 6862900447727854010392) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777875) (lf 7822347321140702724136) (lf 1777875) (lf 1777875)) (node (lf 7852433461) (lf 801715503818473480) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954912905) (lf 11275624488) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575609) (lf 8265069170114444247064) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 12885917760) (lf 15101305045) (lf 15101305045)) (node (lf 139654084690112) (lf 8707664920497642422284) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 1062942981286101034) (lf 40134926016521)) (node (lf 11342766215) (lf 131954482577520) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323595) (lf 1008919572671741980) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454227529) (lf 9371873840927309676616) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43432789811215) (lf 3309923) (lf 765703199339659302) (lf 43432789811215)) (node (lf 4362477609) (lf 113259361976336) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 927828392979054622) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 950373881993625642) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 13087473688) (lf 9003074085033454960744) (lf 29139004497941)) (node (lf 1531963) (lf 8855193843688383250456) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 131953475846196) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 720654015100207116) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 1080971125033140276) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 837756396002066460) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 123159127523406) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 1098966279539032078) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 801728704534691860) (lf 155655)) (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 954849988058529820) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 131955623329876) (lf 15101206689) (lf 15101206689))) (node (node (lf 79791760605869320014209030) (lf 3326271) (lf 104464342564912) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 6198790635077291409424) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 116556554731548) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 1080973870054113352) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365067) (lf 3309929) (lf 1044926379994775590) (lf 87420906365067)) (node (lf 7583703057) (lf 139647641436176) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 8855446048566051340318) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485263) (lf 101160640249904) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 878307490654584856) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 7600869289869380583448) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288921) (lf 837768495059386420) (lf 6510288921) (lf 6510288921)) (node (lf 7986815033) (lf 666609713886167052) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 765693303735009300) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 15033983072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 900818886352863260) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 7600959380553625829434) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3408201) (lf 1062950677867495480) (lf 110512261177481)) (node (lf 31339370061833) (lf 9663905808) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197523471) (lf 7379508364282998194206) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960491) (lf 1080980467123880020) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 8560172049193664806954) (lf 7600770206283894702214)) (node (lf 1089973376486105250) (lf 9371846788543219826704) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1990867) (lf 102265856147496) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 720652915320127496) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087250813060) (lf 107214463729692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 7379535382582227583000) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 918833288352202804) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 1071944681640542220) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 8560226080294565445652) (lf 10000375941)) (node (lf 1008911880453079184) (lf 1008913531397734458) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7969930299079227113608) (lf 17046683676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1144016568390221882) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3539279) (lf 747687701318516772) (lf 13624254603)) (node (lf 1400875) (lf 7526983229984559317008) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 7084387480700872769566) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930637) (lf 10738098224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389090457605734408) (lf 3408255) (lf 1044939574134423600) (lf 10035389090457605734408)) (node (lf 12148170917) (lf 864774695634042904) (lf 12148170917) (lf 12148170917)) (node (lf 729159) (lf 7822284270745919422504) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 6125057697579801018376) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 10603487262) (lf 31337759301641) (lf 31337759301641)) (node (lf 140200551866527) (lf 7822320290746845429784) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 116560715481146) (lf 1810525) (lf 1810525)) (node (lf 17114816759) (lf 8560054939110678544396) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 765703206855852070) (lf 10134610055)) (node (lf 125906229436549) (lf 1080976073842098252) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 927851479636181020) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 8855392024062220468288) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3375457) (lf 9002812838871671652388) (lf 42333143932933)) (node (lf 1351139265060618252) (lf 7084360451406527102992) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62128917192721) (lf 7822320294045380313118) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897103) (lf 950367284521107492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 918841536031588368) (lf 9002947957855609290808) (lf 1543675923)) (node (lf 3825639449) (lf 8264852997332330070040) (lf 3825639449) (lf 3825639449)) (node (lf 1728711) (lf 8855446054063609479208) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 7674647250169005228040) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7969714099905612644488) (lf 1008898686447255592) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 614467) (lf 8855392002071987912728) (lf 614467) (lf 614467)) (node (lf 778319) (lf 123158724870216) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 8707718963693170966540) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 1044923084413141012) (lf 1204357)) (node (lf 1279072873654468628) (lf 13423108168) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 1144001175226662940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 15033401440) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3440961) (lf 129753110380592) (lf 110510650499207)) (node (lf 31339370061863) (lf 7084234350616960499728) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 1144046255204073500) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 8855446073854818779212) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956871) (lf 3285391) (lf 801734195516145706) (lf 9731956871)) (node (lf 62126769446929) (lf 8264979093723850162192) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 9372026940224896368670) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 114354779979824) (lf 17114718415) (lf 17114718415))) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824091) (lf 9371756720948718764056) (lf 12550824091) (lf 12550824091)) (node (lf 15101272277) (lf 7600923348458071916596) (lf 15101272277) (lf 15101272277)) (node (lf 1693418338862825528) (lf 9002677717688710758412) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 9002776801278559600660) (lf 2483101701)) (node (lf 88521357598865) (lf 16107724912) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874249) (lf 1080962874132037660) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 9371846811632964010042) (lf 1597603) (lf 1597603))) (node (node (lf 7379454313395251101828) (lf 3539273) (lf 1062953976402378814) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 927820693310242832) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 810734802667208734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 950352988990685192) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3539321) (lf 9003074050948594499626) (lf 44531361898509)) (node (lf 1482805) (lf 9371864802941729341456) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 113260972589096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 720654014831771656) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910023) (lf 109964249595932) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705567) (lf 8264979098121896673304) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 9371873829932193398836) (lf 1827037) (lf 1827037)) (node (lf 68727732084845) (lf 6567779557548658819084) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 9003074038853966594068) (lf 13221666949)) (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 927843783054671900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 8265042170506912530496) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3473749) (lf 6567806592340562624548) (lf 11476885643)) (node (lf 1053944578863022218) (lf 711647914283483152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192783) (lf 7822257243650597011486) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 122607895838776) (lf 8389501029) (lf 8389501029))) (node (node (lf 88520417992841) (lf 3539327) (lf 1062963868517138480) (lf 88520417992841)) (node (lf 12416622757) (lf 954846689523630104) (lf 12416622757) (lf 12416622757)) (node (lf 974931) (lf 7822320299542938452008) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 8560027915313891016712) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 837756396002107422) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 9371846792941266337816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321693) (lf 139650460008506) (lf 6510321693) (lf 6510321693)) (node (lf 17114734817) (lf 828739301008605196) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 1062940782262845478) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 1008922875703066708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947140) (lf 1144024264971190300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1080969472007602240) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174300680324) (lf 3490145) (lf 8707691955289546227748) (lf 79174300680324)) (node (lf 16040419471) (lf 8855247882485865283600) (lf 16040419471) (lf 16040419471)) (node (lf 114912858316945) (lf 9371846796239801221150) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584177088541573222) (lf 122606686961702) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013707411) (lf 107212048400400) (lf 9003074058645175894072) (lf 12013707411)) (node (lf 11511056563710483300376) (lf 6641584554839210524696) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2023647) (lf 102266661453876) (lf 2023647) (lf 2023647)) (node (lf 1103514964915290292) (lf 7674701293364533772296) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7969822190145161560200) (lf 13087703092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 1008889887736987672) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 113263388508236) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 6272631656766815633428) (lf 1204359)) (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 900812289282998300) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 17046683772) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3547567) (lf 855781796473192498) (lf 84122371432581)) (node (lf 57728185999399) (lf 7822104113566684741648) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 7379454321087469649950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 9372026965513663807564) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892722831) (lf 3441009) (lf 1062942977795948586) (lf 13892722831)) (node (lf 11289668610479358230546) (lf 7379562399781945344016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609906966672) (lf 7379508369780556333096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946225) (lf 1098994319501459506) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235077) (lf 1080953530968047640) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 112160387203096) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272217) (lf 9371810779537410097204) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 87970325856268) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 1098959680723877908) (lf 4630618117)) (node (lf 123705863954577) (lf 1597564) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877768) (lf 12885426204) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 918836586887086138) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3457357) (lf 1062963872007028816) (lf 1138699)) (node (lf 101716168319113) (lf 79173158928400) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 109961766567966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 1062965519932293132) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 3391869) (lf 1098976173398310960) (lf 26939175837705)) (node (lf 29140480991253) (lf 1008885489690476560) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 11275305000) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194321) (lf 747685508200841224) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671562903) (lf 123156241842204) (lf 10671562903) (lf 10671562903)) (node (lf 12953575611) (lf 7379562404179991855128) (lf 12953575611) (lf 12953575611)) (node (lf 1810587) (lf 1008905280899776564) (lf 1810587) (lf 1810587)) (node (lf 1711436586065690716) (lf 8707601870102859120652) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 801730904363253796) (lf 1006706695)) (node (lf 1400995) (lf 107215269625920) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 102262903357468) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 7600977398250670227520) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 3408215) (lf 801730896981262372) (lf 15944059559947)) (node (lf 2885984269) (lf 6862945479326081286160) (lf 2885984269) (lf 2885984269)) (node (lf 62127843418185) (lf 9371783745845017919518) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 127554087092307) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 114909770817677) (lf 107212047613968) (lf 1099008059235991600) (lf 114909770817677)) (node (lf 16443154597) (lf 1143997876691763224) (lf 16443154597) (lf 16443154597)) (node (lf 581655) (lf 8265060171711282511912) (lf 581655) (lf 581655)) (node (lf 8389566549) (lf 8560036922513145774088) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 954849988058570782) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926222979120) (lf 8855355973274968883224) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369933) (lf 116561118134336) (lf 8389369933) (lf 8389369933)) (node (lf 17047617760) (lf 1062926485121531916) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 40133852209159) (lf 3309881) (lf 882798996190953514) (lf 40133852209159)) (node (lf 1324114368224616482) (lf 1144030866671910996) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 100344827939107644646129676) (lf 112158508154908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161895) (lf 9371864833728054919240) (lf 7584161895) (lf 7584161895))) (node (node (lf 112159649513604) (lf 3195235) (lf 9002947946860493013028) (lf 112159649513604)) (node (lf 130853293572238) (lf 105562780467216) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353743) (lf 9371864810638310735902) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 950357389318963242) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944596496403) (lf 10200834072) (lf 8707800059272789360708) (lf 15944596496403)) (node (lf 106115288604825) (lf 7379454317788934766616) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 113261777895476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 974963) (lf 8781587002582412951560) (lf 974963) (lf 974963))) (node (node (lf 1946378251) (lf 1008905283517022260) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 756691601501437980) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 13691224140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 828750301896310798) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 7674584206371291693076) (lf 1335435)) (node (lf 10551960982613777367054) (lf 14228414548) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 1080956277062172700) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 7822284280641524072506) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3260741) (lf 855785095008075832) (lf 110511187370117)) (node (lf 57727649128485) (lf 9371630615761105649680) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 756691607138664478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 9372026966613175435342) (lf 1925227) (lf 1925227))) (node (node (lf 10671480967) (lf 3309941) (lf 8560118005998136262698) (lf 10671480967)) (node (lf 11289920815357025861650) (lf 864770301614358544) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942163) (lf 8264952085320225423400) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 1062965522885083192) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 1144003925751349272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12886425780) (lf 131951596797976) (lf 12886425780) (lf 12886425780)) (node (lf 761883) (lf 9371846808334429126708) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 882793497290637324) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 123708011454617) (lf 864793393975787578) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035269) (lf 14227767324) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 927843786141843514) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033287691) (lf 3408207) (lf 1099005863165591656) (lf 5033287691)) (node (lf 1044936279962468516) (lf 86871082516496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1712209) (lf 123155906297886) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 116008409235476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035244958226898321416) (lf 3506557) (lf 1044936275599491120) (lf 10035244958226898321416)) (node (lf 64325255864357) (lf 711652306021744664) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 837761897989619752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 1044923083607834632) (lf 16175145169) (lf 16175145169))) (node (node (lf 711652314142883974) (lf 13087244316) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114341567) (lf 8855301930079440338968) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 105565599039546) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 765688905688498188) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 936838893184614436) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634004080183119200394) (lf 954868679756480540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 8265069192104676802624) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3391835) (lf 1062939679261065252) (lf 1946296333)) (node (lf 7315267621) (lf 8855193839290336739344) (lf 7315267621) (lf 7315267621)) (node (lf 62127843418129) (lf 8855301933377975222302) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307833233612) (lf 950352990869733412) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936828446616682632) (lf 9664225296) (lf 8707718987882426777656) (lf 936828446616682632)) (node (lf 1515577) (lf 7084261376612771282968) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 8855364989270316662824) (lf 1827033) (lf 1827033)) (node (lf 68727329300533) (lf 828737101985349640) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101715094446217) (lf 11274838056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 8855364980474223640600) (lf 12953526433) (lf 12953526433)) (node (lf 15101305037) (lf 139650862661696) (lf 15101305037) (lf 15101305037)) (node (lf 139654084690112) (lf 9002812825677532119052) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 40134926082057) (lf 3162431) (lf 1071950180540858410) (lf 40134926082057)) (node (lf 15503532199) (lf 139648916504700) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 1080977167783411740) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161865) (lf 8265096218100487585864) (lf 7584161865) (lf 7584161865))) (node (node (lf 43432789794827) (lf 3342691) (lf 8707628905994274553894) (lf 43432789794827)) (node (lf 3288670225) (lf 116557896908816) (lf 3288670225) (lf 3288670225)) (node (lf 132505178579145) (lf 9371873817837565493278) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1044951123436044330) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 837759151089598488) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 98966247473176) (lf 34638576115755) (lf 34638576115755)) (node (lf 729173) (lf 12080611380) (lf 729173) (lf 729173)) (node (lf 17114783975) (lf 9002650696090946486284) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 98966986260532) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 864777994168942620) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 131955220676686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 738678309751390228) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p41150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c1ab831f1ef107be248848303de1adc35a85c5230a0e44798891e863f118406288ff050a09947b082531d623acc35287e51ee2124424181ef0d6e1ad42e2918507220c7c1888f3187960e8218fc1690e8a094418f4481891e3ccc132825309023cac024827106ae0d1c7bc8f670dc211842498f710d4a1f92370c04904a609c41ab8f79069e3da4370873910d31e247b9441187d2124c20847e587ca190c29683f68903123c79988ff050a09947b0825305a63d6435784811ef20d5c13892090db247e416787131ece0df412881690fca04b479882ef05d63ddc7aa866123dd1f962478f3302d209441ab88ff050a09947b083a507960c448f88860891f094c026835504e112067b082d31eb2094c35786f104ca3ac475987e504e20d1c7b3874510d23dc436f848f0902478c0f780cb1e6204b40b49180a3c7123c24085c4a303094435788ff050a09947b083930db20e8438983cb123f0c4418fc31f10c121a61f288688fcb3d841698f5904ca094c006805123f20b3c7b88f6706fa0f94321852d04a21d140b4831d10ce1f9440b8899031a03a41fb48ff84ca3d8412991e71ee20f9447f826d04d600a4024804d1e563ccc16982e11eb23dd48fc86af06ae3d9c7bc88698dbe190c296886891ff479c7b883e504ca3d8431986550cb23dd47bc82e105aa3cac7ac8049062a03141aa83471e663d9c07b852d007621a623086a507ed213e40b884b9262219a3ffc1d30ff31ffc41347f58fea247a035c06b0aed1fa61f484108fcf01bc2bb46a582d21d141288899063f1f94433831a862b094c024826884cb09941978f6104a61f9a132c7e904ca0df41978253062a3da49028f67063e3de41a087f8863f094c8f14315865e3d8412983150cb209c40248f2b063e0b4c7ac431f84a61fa4132837d065e196413880491e5600347b082cf0d5e481a18acf79062a47dc7b3431585723dcc31b82af1eaa197c14287e904ca0cbc129831506763ccc02682710caa196c7ba8f7107ca212c7ac86a5063d212e19791810fd209941be825324120b3a3fccf33009a05bc138861706551fb6498884a8fd309447b3824f23f909961978f6104a609943f3c26b04d219540248f7505c23caa3a1c6650d2909968fb8f6704ca48147b446c58fda213a350c6110ff223fa132c32f1ec2094c13291f51eb1099615c8f73055e3d5432f91f71ece0a1419782530d8a3ddc13282710c66195432d86591eea3dc47bc86a107ca1d1418fc61123da23da132c32f05723dcc1578f550cbe47dc7b3828504ca0134799833b02d23de43b582770e8621443f8831e8d8b0cbc1578f5523ee3d9c142825305de3cc402d8275109621343f287e911321f9c43488f70d8a09c4014804900a201347958f711e6602e41f2816900111b1615c8f73055e3d5432f91f71ece18cc32a865b0cb23dd47b88f7907ca1d14308831f0eba1b1400183f6a4133d84129800d018a09c47958655240f0b847ba5205865e094c19983351e663de4026865904e1480e1f5806b096619b4210520185aa0e347ac51ff8d561ab42e251f7a3ee47f67ac832f04a647f430a8617071a0cac00e82cea3fb0cbc8fdc25304e20034007838d0656189416751f980923cac0068f6104a60b847ba91e9871a47a28fbc32f1ec2094c8fac2d305aa3cac7ba80490caa09c28f9c2530e961964138800f065121b60b483168fe31fc443651f18fca219c18b51ef862e21a48f6c7e9109a09da8f5c3e900a2196c20651e98d5e0b3a42bc24d04ed206e0c587f58fea206a250c93110ad0c6613b8319109a24cc434444f84a20a5c22780070635126e25085b309352276490889ca3cf094c028865b04d921164908844a3cb1ae406882cea3c719643a5832b001e09c247cc7ed11f218428f0c5dd0b1e182236ec6dd0c2a1b8213cc24f00b609e28efc945106947761b4836b16e1476e1b68b92a3b301642274ceb85860af43278692992f192c3b447fd8ef21e4c3fdc3d5124e24a4447469d8d3a325c3408cea83a324ac49687fb0ffa22ac41284370aae07428ebc92b23ab246c45551d38bda16542858608993b2d8433f8b688d3b1a0c33f8c9c8d371a74309869aa3a317b4291858f0aed3d3e14982871e9d469e2f684eb08aa12da391c5ef234d1c7e38f87250e4645a238fd13f0e3e45028e7c7ab0f5218c28e6d195045a472e1008026889f197c13d4449889e158422446b387d214e432b84108d631acc35885c4a3931d1c3b551c78b3207aa8e2c59903d9470e47491c19272232a8dfc20101a546f62ea8531041a46ee4668929105946e641591b7927223a28dace0d0d8e383a8d9c45308e146c622e84bca35f17c42bb87c70b8923163fe88c4a35b0dd40cc81ea8aa715642a987bea35717bc20c845509d212da8d4c5ed09e2469e20c84baa34b10648d1c5ed09e212da8d0cf511ebe0a5c7b1519f906a251440e519d8bd607f43d0821d23371efc8ccc83d11e225328cbc1f9070507be37882cf072617120f2c1ef0aca0792378c391019e0b3a353c65d0d4e1bc28cac1bb03fe08b28c9c64b0d2546461b183d0a31f0c3c26f80e1028546361018226a317079c0f480a306f146262f2857b0b9217ea8c3c5cb09ba11c28c2cf771eea1c5c7b051838b96179426e85870bed031e06180c70b8946063148615009a09c28bfc16f0651) (ReplayFast.packedGroup 6 0x23c444983d6a5ff01cc22652fd86120f5a97dc79f0ef24ba297cc17f041d3dce2f58f728a7f148c29f52f78256084297acf6125e71e44968d2d1126d3da61d481ad07a23da490d52f1824a1c3c8d452efa43a2232976c5db02fa49f492381cea5d71e84974c3af233717a48cd52e78b1a176c28d817f0eae14cc972d2b10f21488e2f49222a5c71e6496f52c38a3605fc96152e18336064c01352df8eb24aa296ec67f086d4b6e0fc927ca5b3038410652d788aa171296ac7030fc14a2e2f285cd0f324a2a465c5d311954b4e0c385d50eba47da968c93912494b3e41888f1127d232e3cc87790a3615fc3ab88caa59b1e7c965c7590f694b2693f878ca337466c10d52c78b2607a2962c51b25871d5c29952c18bb616343ab923aa57f1de41d59222a57b086c7b483d4a57719fc36390ba9ecf3d9c1e952b9825a0f4a95bc175041d4ad62c9925aa4a303ec92852b3814a4712465c5331196234449c88f1124a251c49f878d0f7a1c543d852b1a3822492957c0970116009a956c79f24294aae3bc9208a55317942c285cd23e921ee49c887aa54f24943c852a5a452248a951c41511ab251446a855aa5431df43bf8630912b225c44a529f9296230e48d88c2a53b05fc3ab9204a30f461c94dc5a904214a6603d81d2a52f0c3c1eb529582fe073a949c0e11f494a461b981e4a51f1d643c8528d8b0a173c2fd528b8f7e48ac2fd52898be60f1c8c6453f833214fa943c5890cfe1e4a2fbc58309c217da942c5270b894a0e03d86b2a50313ec25d527f8aaa10da93ec17d041d47e6327826a9eb3083c7ac91f8a4f717cc1dc918ca4f3173c912527782260922920c88b11262514478883511de490410d491f8a46247a93ad225035a23cc10d883f912e20fa939c5df0a0a1822938c5cf0b0e48940e788eb24df24a4410526d927224dc3db526b9116224c4a288f1106a23bc10d859f0bf53dce7b9821a9ecf3d9c4a152698be60f0c8c652678be649961e18f4ca46f48dc41a52638f4a1e8c3185261808e067492fc01d01ed1d3629387a30e9949762f887a7078e1f3292dc5230bc214fa92cc5230a7d495e1fc853aa4ab192436c525381aa0842928c0d502b5493e291853aa49b23c4477524b83f2083a924c20f248f478440f519fa33e073a922c1ad243502d61d383d2816702cc00580b4a48720d44a2888b07a549062a585faa47f1c243868630a47b01ec219523b82fe47de28d91f6a4731e7c3da52358bd248d291bc94511cd47e62f491f8a46b17ec473894523f320d44a191f8a3fb176c8fe5233927e23c4418820ea46308040838224a40b160428d9204a45f0f44916c8ef11e2224a915c8e7245325144a15227825608328fec3ad23f948962c385faa4471efc4a1894511160f42910c3ad0bd617347b09209126e152449c88e90bf5487e20c844ca43b24e449b521b8bd60ea40fe821aa43324ec4668532a42f23a48c4521591a223c449f87b4a427038403d8f26a42310e4907c8cb241b24e445348cd92522332905c51b0af614cc8e19188a41317a43cc8f610f7e481e49b8939128d481629981cf2403232c49c881ea3fb17a43cc8f61126e24e441b894723f3086c2ac87bea3ef14cc4668929105a083a8fac7b50bf646de8db8936a3e316ac3da51ef8e9e1ed241ec8f1107947b68dc820ea3c324e44154f798f223dd647788f112593dce1e88f69906a3d9e4a2888a9ec31e643da4f59928a20a27a6c1b723193cce2f691e09e5710542194eb38402089a758c5e107f214f2433c36b0b1a074a339c45d234919c633986710aed01be12a867300dd1ace3598f6700063d341258eb11d663d847b482d105be0b747ac8f751e56095c3578f77018a1bc41c988ff23d23ccc01c833702d23dcc8f6825f108224c4433831d0e8a03e47bc51ed9d663ac47b080031e9a0b7c7ba82d11eb2095c35786f105ba3cac7bb839311fe18cc36f4f739ec2000c7a682df1eea0a7c7b98eb31d620b447ac82570d5e1bc416e8f2b1eee0e4c47f86490e721b6a8f4c04701ed4616496918191e220927b7c573088d3da67b48f6f0d663d9c1bf8f5904ae0df47b080031e9a46047958f7705be3dd28c0c00305ba3d327b8c2571ee145fe14286949ed345fc7b48f58a2ff000c7a682571ec20b7416f8f2b1eea0e2c7bb46b38d663d827bbc6af1ee3031416742778cc209da7b4cf6100060b447a640f98ca21b7a067c0cf0b8903d607a800d01f1216e441890f10b53d5632b876a923f177429f427784960a2413b44838b8a031c24180f68943128442048a191ca228247fc485092a1712434c0470339106e20d80268fc70f9429683f48dc309648bf46b384b2000c7a682dd05a20b7c7958f591eea03148f444818c921a52037c06f05050c7e02786b28633081c102802684cb1ccc36c41ef8fc60022002c6550db1000e47f828504ca3d8412980030c2a193c32a86591ee63dd47bc82e105aa3cac7ac80c5059e0df49008f6704a21d140028f69055e3d5432f8318800b000c32c8f790c9e21a2001cf6104a6123c799831f000600140148033007609c47958f7109023dd416a81ef1eb1120624986e083df0d5c7bc83471ece1d1447f828504ca3d841298eb11d66031407780f70252124c0f7431f891e3ccc7b0825309023dd417082d51e563d6402480c504e203bc07b8129068e)) (q (ReplayFast.packedGroup 6 0x22c28d6c5e7274546762c993989e9f17349ba480f899a203a4a2c5d5265d24e62f292709267179493549318baa48ea494c5e524811a9619a86a483a3162c0e849278be64732490c51b2379246e2cc9388922307f497d490f8b92482a484c5db24f924061d7919c91fb17bc94048fb8bca4a3247bc36923b523c61488f4e90db09444364897853247623e2c593235908762f5821c84eb093413a45ff8bca17fa18dc25106350c76128831c862f094418b42c9849e0b221f9c3e507e50fd61f283f487ef0f941fb44ab8bce12aa299c51b0a6514be28d852e8bfb17942fe47bf8bd21efa110c5eb044108662f58218843f17ac10f47c18bd21f023dec5e90f7912be2f487c4895b179c25744a98bce12a212fc5e70959092e125825e90fb225c43e48dd91e22372409c8f1102520c64788830915b23c445647eb92421faa46fc93311bd226e499889a908724cc42148b7923622da42fc91b10bd204648d881091af24a446b48f59252249a46cc93911b122ce49c88b290bb24e442e48db928a236a43cc94510f12226444891091cb222448448a39112228a404c8e51011200e47288029107243c4414875921e21d240cc90f1031238e49888e283df24c40f7487f926221fa331c9010cc5184647d861091c723d430848e191fa184246fc8f70c2116b647085ac91bb238c2d648db91ba16b246cc8df0b59156e46d855a91af23642ad47f791ae156a004c7f700111fbe3f780088fd71fac00453af8ef24ba63d081fd25d14eb632f827b849a09ea2fbc5e50bed4eae325876a843717ac10d53a98b0e17e62f285f8a6b7007419552578b22178492b47c38bd21f0a939c5ed24e547ce2cc935a9d6717cc75947e580761f921a6c34d23e546c62f791b084e3094c138426f84a609ba207c3e9081d1bc612b86f082e714a40b9426b84a609aa136c25304d909a612982688507095414146098bda18222a1c5230a8514f6291853c8a83148c2a0445f87da117a205c3e9081510361f4840c896f17bc25b442187d61082167c257059d12e62f784b8896b17bc25a44bb8bde12ea25ec5ef09791f362f887cc86570964195432d84b20cb2194c25906510c9612c8324864f0964193422b8be608aa112c5f3044946362f9918c844f17cc11342298be608a29c9c59527251d363be874c9eef095c7bb51e584ae47928cac5f323294e9e0da81e6a74b011424c422d8be608b29d1c2190b5212aa9d0c41909ea11323ffc7ff11e54e7e2e687990ef24dd229dc6830a754e762f784190aed4e6e43d8836a73307a40f68191255d48c62f992309e2b14b478a539787de4e5635e849a91571d8445553938bda177c27e8608a71b176c90c53838bb6492a99ac761271922a699a88a8a4f324fc45cc8f1117122ae28d85db11554896468893ea41b4834459521983e6083a8fac7990bb61ed2477c5e523e922ae3da81872431209690784309043179491288ef11d623c4494892d10424d72411c5e524f114ee291807f0b1a0db49c185590aaa074c4118825123623c4455892d086a1e541f7874f0a754e46083810d004d4e3e381925ca58716342ed92c2a6bb16341b6807f0d064d729c6c5db265d4e2e0db92888bf717942fd53898a1a02940f3857308994dd62c29374a70f1e7c9545385a492072a97dc1ad25f54e0e291858d06da1a0c9c087930aae24ac496891b11e222ac412843503960fbc0ba853ca70316341b6807f0d06074c8c28792a6ff08cc0f4537d8bbe13ac24b4f4d8bda08cc7a6537b8ef21e642ed875926e94de63bc87990bb64dde2bf875726eb1e449b9c925126f24e449b87b4a6e324943c6536f8bd606b410d536d8baa05fc925536b8d064da62649338a3f3094c8fc536782ea49629b2c17503d120d61d48f730a9620d29b1c6830f254d862778496915f24a44544827904e10cc44b88aea6bf23cc9258833912e20ca9aed33f03a54d6e0db822f014a079a9acc11302c54afe2f487a1257d4d5e3c98923128725142f489430f7d21ae490886aa6ab173c3d0935383f20ebc91ad2350a9615248cd5351836e17cc2db81130449203e03e880ea69f17cc2db83c9044d4d360a182a702814d2e07680268a63146c2985349836e08bc9a3c5f3074e044c1155345a61e0f5a9a1c1d3263b4c7441053418baa05fc90252bd8bd64af241ac5eb07aa222c4478945125220d4493821b267f15643c9533da3c22232407d30b028a22a4494880ea677175497c5339882a10da96cc5d925b14cde3978927266b24a448b5333847a474a8fbc5d523ed4cc60c3820ea65f061c8fb47f3801223943f952758b9e07cc2f59274a65b06b40e7532b88b21712994c8e9105724e44158210a64f1664052816502c6030407b804b008e111c992c57303cd4c8e8f0880ca6434754411531f924e4c764949306a637045c8d248d191e2234298cc147102b225c40a48bd928a22f20eac03f01dd072e0ea854b039549962f6823324c94c5e9148912a62b16ac2ce820ea62713fc24d53118676083a987c1cf24de223a986c51b0afe061c3ae85d50a65495e29192569d63148c758530b8d06162403e8415099a10da984c89507ad48b62f2928d245a464248cc91b12314c1e44783d6a60b05d40f8820ea52b160494a5303836e17cc117822503da07a40839302a343441c15691a0a607063c957530191de) (q (ReplayFast.packedGroup 6 0x3dd42fc55398ef22e8aa9bc58d11ea49bc3c98559039d54d607e8f2eaa6715fc3ab85d328c92fa63ae875917d154c62b28226aa5f1d5c6bf552da5e64b32a95c1f90bb60842797cf7d1e5e04dc7fa552989ce17f2a93c585297148662e79218aa0f173ca8388faaa4b05f449c552383f20842903c799075e4ee490387bea5d71de40d681f325d5485e92481cca387470c98641a7a3c2485a0d0c1a7001e0682a90c17f1271547e09291aaaa3b1d5c3c8551b8baa541c8c455198eae1ed2a8bc50702bd545690e8836a44f00340565201835a07cc2c0817f0baa480429988c911a6477c41992270431544e2be93eaaa2305f41b389388013038406b83f311460022a87c0cb004d025604a8026aa1b049425e40758d4201d4004550b8f3222aa002c6af000954268dc8822aa0f23a48f09218a3db47b441155058e0e12d2a81c3ed0b8954063ab92a8a8d31d64a3454ff8a5e0fbc24c54fd8b9217e2a7dc701096953e62ba822ca9ef07f41d787a1246953d632a94f3809209c2347c7790f211a26344868f0c6153c613e82bca9df238445083f2a9db53a41b6892d2302074aa75c4870db953a61b686810f2951de07e947704bd539e07e8140a9cb03f410c484991462122383c70b0e0e18c2a71c65308195386100811b0449537e33f85890ef217a422984150dd212a446088c3295a252c2d187bca8eb1ba43cc922928ea1f0407d83a7045553760f9821aa9b710842bb54d9926a1ec2a6bc0fd28194fa629793e908f153562e891b327d214baa69c8b91299534629794cfa5621e32a66c79f11b552b647a88af11ae1e4c21b81a906be52b2a65c82923be22f4a3cd4790431532620f8123234d3fa61f88fe8905720ac45f54c78c96464ca62c61f0ed5530e05485090d22165ca608449063e520aa60c6910a121132a5fc073281121f61c1887d128152f62bf875723ed52ee22c849ea97346e42fd54b78e921daaa5ac1b9015d52ce06080eea9631e9c3e654af880a14f2a56c07303d952ae20c84b4a95302440dc81e6a94f23a49ead1e1243a4f52a52c5e124b614f43a783ef2731528e2d38474a94323d44579398a8a31b1ca28846ea93f1c3c8d8549d927e49342fe549b88a6236aa4cc5630aea079aa4bc04b081552562ba81e8a92710549ba53e58b9215ec26a83f127c94fb69f68532a923103c329849ca91f08b4a46c119023e009aa45c789214d4b26276845527ed1a8e35188da80fb01f434192c8800710a433a842d000548de91b85f8a913028c0f25487814607b2a42c4ad02621cb2a41c5610ae607aaa04c8af11ea5022a40c1a9043151fe32d87e8a8fb15d40f6547b836e07b2a3cc5570955100e2018052a8ef16a410c5475a45222f43cc86e90f7a155425654738dc61f32a38c6a90db551be03182bea8db0fbc3a7924ea8d715c425e543381c250caa34c3670f2148461f885d1242214c2a33c0fd120151969728532a8c7012c2065461a44a1ec2a2fc70509695176254929f0f79516e8ed82c4a8b306b407e81cd28af49bc8d65455818203caa29c41501fa514c8d65201a40214caa29c8af086d51462d387b0a89f0fbc0ba853ca833162c3a7854307de10e4a0c8432a89b155c0e9544b88ea512645b882ea88f017c05654458f3250de3bc9436a88702b4a20c017033950fe461883aa87b1e643de543b86ce073ca1cc5590f2150de37487bca86b011401f849aa86717648f088b3041a50c62d48470a85f011c077542d8b4e1ef2a15c5ab0f7d50a64a3921d2771509e2c6836726f550963cc94238ef21ef2a10c2030459507e02080aca83b00740ce541b8c96464c30f8768a35b20e446091aca833155c3c481d2a82f005405654158d7a1caaa09c7a126cf1de43df46b18e9e4d9a258c6b10962117aa08c3f127e9503e22c8498a5171de4945540d882a12aa001c0030589502e022840aa8131d5c33f92c8a80f15543c654058ca21b62a01c4570b895006053869102ca058c224804b27ff030407b4673821619ca9fec11709714fee08b8162a7f306b40f98218a7ef1c1425c53f58b921d5c8c493f3a38614ba9f8c5cf0bf607cc47391df04314fbe91585faa7db470447485faa7d70fc4298846f27d322dc46753e78b921d749e353e58a6247049f1c8e90bf120962e883f1104a14c29f0c4a90e4e2316462891ca41b10c4906846ea7a74f4c3e652dd882a4b729efc1bb004d4f763bc93db8f321efa9ecc5c109794f5e1e387dca7ab4c543da53d38dc612b29e8c07308654f3e49d87b4a79b195c20652a7a56214ba3b9c45509691db63b986170ed948162c087570ba614cc90291c10ab24a9a9e5c45309554f262e48757278f17e48e18532a78b06ec0b953c3a41e10ca9e0c3a704594efe3f988e0a77b193420653bb8e2a12a299fd26f11ea163499f9294a773176c91c53b786fa0e829dac58d02fe4b0c900d20103994e8e06280f6a7334e8c3c6538991ea4e249cc83ef0e9e150a9d9c1ef102d4ec635a82cea753014432d8270a747155421853998cfe1e529c4c8af11ea19fc21885550f254dd622984a8a65f478448452fb8cea0b12946c5cf27514a0692792590336103293ec46f0b4e1eda938c04f081949ae35e849ca4831ba4254523b88321112905c17524b5476e02080450a7947660328576a39b05d42a051bd898a1b1c23784a9117a) (ReplayFast.packedGroup 6 0x1a52b27c3e90c5618642c9853d249e06643b5564da44a1ecab25c7ad0b8951863ab946083af075c2bb5023a036410c1989022ac7303ec7a3c07302b523c67a3963911e2432c14e8f56ac9356348e25647875e59163df855904350e561ca85c4ac87590489082df2221590616882d9228158fe45b88ecac7713ecb1d563d9f9e3f8c16a8fc2ac770fb41f594faac733d1c7b190dd0516441ab1bc5c9265253f2454c36b2b6d1176265933911521cba085c10b08ba12da9ddc4150bb2162c1f8817f0a62209446488bd277551862e994610a6548ee279923aa793177429e49318b0224c23dcc3070e551ece3d9859d0f711cae364872a8dff16149e444118096194c20846f98dfe1be431856359a8e1d5c6a54897849a225ab19c345073158c60aa80ee9d93095c1678627004d3b167608ec905a23b12b17c64f009209b276ccec11db20b7c764562d8e8a0c72b13c64f05763c86021826c9e330ad4b164f0b8796589a784c66f05053bc61d78cc29ddf3c2c78c82a91e410a063108281004d3b9633582829dc307e49604edd9dba3c2477082891ddd3b767728edd05363bc2772c28f050e3b92b16c66b2c57018c14156298b063932b13c5f10bda1f6a9a9c5db0f3e4d4ab11c0592c45589602c827aac47198413d562183e6173c1064d5f89a2139c6af54fd8af653f278ed3290bf93c4634288e510a93ba67748f1d1e120a7c7724ee99dd23c441518ee09dd30a6c1548ee8ac3f43c48b5829f228955560eb9554ac3b195436f561ba3d6103402282c4ac33228c402557d877a55f2b0bc597047a49cab0ac415099212aab09c597047e07a2abec2352af9515601f814928a9584619e833321ad583eb07833d06664392b07d0ef066e456237ec06103ae57da20ec6fd083a12d2b06c5e108aa13b436a8405092d110e221864d008a103aa73c4c729cd582e2b9843d03cd4fa62be93e8819305b40648026ac13160c2ff56078b1219fca5056058b26025c0cb81e6a45f173c91785faac07459489e872122c55806340867f1aa157fe86090910e4242f2afec04901ed57ee4dd867f135d57e60a9815909314c8e1b292a586ce2dc27a8c77925493d2607e880e982f31ac3408c169a2f348433f8d169e8f3d2414f829305563d1a7a4cf49054a0a347a84f49a6463d22afbc041016157d65028a07254112063988480abe7008400980f6abe308242e255ef8032006c95053c78af64f1aaf6c681182157ae40a88f2abd308c411355e79a261a046be55e58cb209aaaf1c0e901be2c32af0c0e901be2beaaefc6b51ee148de096813b246e0862aeec0c7285d4f8e0fc8944a1f747849f150d5a1aa43ec16a90e09f733ee487d82e121c1576e8f286b50de21712a9dd53b0f25576604e8091004d4c8e14c90c6a2b7542496d50e784224c8c0a1503d803a069281cc0c72b3203ba80dd039207a439c1a0901aa07b0cfc19e903ca073456c81c834321c5575eaeb8faf05a23f32aebc2d705a6435a867cfc1221e0b7486755d58caa09aaae9c047034908562ec80e90425082e105859f0429199e3338780aba31eeca9c55cf8b0a17eaae6c5cb0bf1572e1e09390ab93172c26d85f8ab8f048408d8026ab8b012ca2a55c38e9e495a8c3c8e9116647842e79186ab8301342a155318b6e54c42a055bf809a014429e55bd8c360044316819d0ed64962aacc3f92ab156ee36486cb1b4d56e641d88c3107217acadc53218b1a19fc03d81d3264210e2adcc0fd082a235c2d084aaab6f16340e755b18bae56c2adac5a7095156ce11585c10ae612f2ad8c7990d8e163c2ee8f33097e114ca22894711664874237946d0f61534e22986e908ea534c3de55af8e9656b6328876aab4b493cad29258ab570c1c7cb55a98bc2150aad3c76b0cae14f2ad2c04f0339568e2868691089956863cc92a58f224a943de559f81c213640a0559d88ba009aacdc4bb097215cc2e0822c9d6316447585599808e012c29e539183764e448e5c1bb045608a40de91ca821f04240878026811b02640468026ab2f1b7436490c2ab2b0c1c84755938b0e17eaac8c0a702c555de11a9576ab1f080c114558d8aca15cc225558b8a021122ac4c8eb2519561e20f8111096d55660539558a7374e6c1c141bb83fe06ec11355858ec2243a9f6c5c927d9212642483f2ab0714340b253c583fe4f12ac0c3b9045103763c892d10f71002606e8008aaff114c12f529ba53611d2969c57f25a553062ca94c0a7bf06f49ef53eb80f6072a920c4d708a6105492053bb89ae114c9dd93eaaafb044c1144bc78afe16245e3557b835a2feaabcc779188d55de1de9575822608aaab9c5950a161132ab8c3bd04554a8e2f392a2a5cb1d5c972556f9b7619fc6cf556d91ea1e4aab5c6c72acd55a607085d90421559e3cf87b6aacb049411452e5a5ca14ba36dc6250db5558e22f85c4a7d317441f893e8aac31d649c3555f91ba24faa2cc41528b155762e98757242b485429947a58f4a1f32aadc6d10f6d5566348850d0891555e3bc8e16aa5b1d64a96539f8eb24e7aaaac16b037d554e02695518cb209c2aa7ce050eba35ea5f2c58517c9467e0d6919f26dd516603d9458aa9b16742fd4be58afe16345f2554b8cd2199c2bb55498caa09c2aa3c57f2a8b1d742e89464aa870fc42985541a44a3d82a9fc75d15e154f63bc8e0aaa77)))) (q (q (ReplayFast.packedGroup 6 0x5ac2b25c62b0c4e0fb4b2546238c36188c349576f8c321884349554baa961a4abb6c7571b695daeadd90baaed3186c311825504a65d9e34982bea8cb15fca325765897a1cdc25b5583814a560abb1c3af174d5d86028947eaebf0ebc8b8575d86ce35fa9abc7790f420ebc9ab575b809a09ba9b7c7911246477c914942b26dd5d6627a93faaeaf0134aa457558c2a185c3d65753a28243bc16e8fe2aea3554cba7d1eb2cad5d363a3876b0c261e02ba5c43f298e595aba4c58f123e4f349e457478882476c2065745a2de4514390916aae871b2cba0c30701c63f5ab62c3072d895cfeb6a8e42ae7b47942e244798d5e0b3a239c4730b3611e2b9dcdc9075e3842b9cc5430cd70b1415e866b23255cde5cd836d1a615cd698b872e861b0c34340872eae671a046a75667acce24f29dec7130d02345a21fc43f277945b62bf92c48e3b45048b6871d22c95cc66c0836717455cbe47a8794ae5b1954137572b8e921eb2b94c6150c4a1daa36dc6db2b595c9e58383af15e95c9668f90a6ae47185431287689a831e7c3cc8d409a3f40440e48f4096f7347c5c4836516f55c868a091690e3645b2b8fc30722815c761809152ae3706b4a7257198f3e1e647225717866240eaa6cc79f299a53622afc55f0b895c5613f82fa8db7185c36d54cd8bd6533273fc57f0b1239fab78c7592de15c4e32c826e9a3f0d9c1b68d1eadab1de4b6a571189f61c149fe570f89b21054a1f554586ce5512b86c93f0a9e2372b85c6830ba20fc49535709a36212ecb83c123004d5c1632d94f2ae07135426e8a90a8df51bc16257019bd601ec58256ff9b8201ec57a56fda36e48e2b7dc8f50d1d5be63ab87591af15bde3cf955aa8df51bc05642ad85520ab40a256f5875e504ab4bc6d101c611d2279c4f32d2d5bce3bc8e14ade316142fd88eb11ea49bca1d56ef945628bc01356ed8832042a231d21d2382175c2bf87570a5e118cb4d53f389aa0fc49f985f8add719643b554718ca21e96a3887a50dad5ba603d9418adcf1b443d956e58da2430ab71c7570eb236c2231c4630f615b8633a844cadbf028413082bcadbb2e7c1b38d7cadb7476c0f356d9a5a21e3ab6bc7572d295b560d692e8ada719fca5656d187a23dcc44685ab243a4b2ab67d2ef0f65487e97783d292171654278921e8ffb0eb4b60854b0ff920d60fe883491bf237c485543f88a603f410c943f09554cde99b8792ad9b48fc3e656cb86060f5ab64c3ad1ee616ac91156c7a126181c8a852bd83fa0ea495e56c5a11e181c8a756c3a9461edab5dd6bb214d528e2ce94a2ad831de41d683d5257a222c2d58942812b16542788419088a11340228094ad7f1d64b5ec6c70f655aee3039164ad73477c914821d0b564d9ab5bc6cb0da2390ab5ac58d06d61e4a792c3a92cd53c8e22984152d0d39a63bc8dde9b2339a43ac87571b2139a66ca875d1cd13c4e7898f230e363c92b59c2cf0c2a09c2b58c3eb0a4a15dab57d6af0986319a9d3c59303224e9ab57c4c109aa31f2953c57f254d5ab619096a8a1ab4354b5682df05a244bab56d15705b244628a5cfd90a5a3e1a88ad11505c20b4c8945115a2960b6c88a56ab8c2a187434c56a9836a05cab53c55d0ad607a2a4ac56329295a96140828280e306e403856a38e7253d416253258ac24c923f4c44d088e19343f456a180be00fc057569f878a4b54a58569d9a660c24580569b8a36174446c49b3936626d40135699935a26ac0134c178e2619fc60b408983325a4a043c087000202223c7c78f0a921e52908c4d70cfe4842b4bc70529555a562e8857f0cfe0fc4953d2a70f2953360fe94cca8c315fca30569386ea52228d8c11d236127364e489cd004d5a462f58af515fa2c0c582956b0f3e07f4229955ead1f0ea457a568d81520dd40f2568b8786563ab44c779075a4822b43c7790f421ba4a2e56858d8e19fc26b8453082a4f82b41c59509e21822b40c5d707e24b92aa2c58d03065512b3fc41508a6146c2e883f10862229445e88db09521e5ca39567d845608a42b285b70c1159ee1d58c46acf3175c3ab83f124724894297567789f259ccb3ac5610c1159ce08b870f0975475e92c93c90e9e0fbc3ca91d7086156462869590ace313e430485610aca12dc2e08224acdf1744aa156038c46095412b86290e220bd238fc71f2c0556863bc95a0acdb175cab554118b065042a74c58d29d14f9e2c293e6a42315f490848258afa2092140c25505014f1e2e493c6ac171584b0553f58af64fd28fec1f323f912063328480abd306dcaf4555580c25552afec0c52bf92f1e2c68bc6919717a44655665836e59929e4c58f2791554e1ad95528e9b1e841d5936686470c8c3a6529d8bb64a72b30c57f2cc1546e0c3951aa46b1e641d69234acd7490c10e559d897612e420f959cacd317dc27088ed2ccf24643975665846249eab31c4c9082a12a2258d1df0bd61e7c90d81fd0aa2236a066c5c5019a12c297ac77925e910ee032843b084146f622985d72379598699a85ab1155597e1018224acbb08bc0db81ed24624abab2dc4532c295966b2c89f50eae2802b2cc75d0eb229d290ac761242955762bd955ca9a71314a69537d87d20fb49be56578b1e1774927565587da0fac27c8117096d594e1f483ed0bbe141424b565187d20fac31086190b2a142c2228447014e) (q (ReplayFast.packedGroup 6 0x5d429e83ef07d2247c3b287670e9e16343e78f33097e176cc2f86c729ae03744ae877530a5617e5818dff01c255a4c2ec453289211c2c2ad85b0b1a6144c2a97e4b0b75fec3e781f330b32e7ca6b8a8aaff71f3c79985db09f2142cbfd836b30b242bc1e28b9117322e54bea8b9ea15f1b7436890aeb0b35fec1b587cf079a2e7c36386dd211d615e5d38bb12f731b1c33f980f2f715fee799850b2fca5fec2c6985530a160563ba981501b961562ee858f02ea5ea448f835301d23e6ac29d23f2961614699692472719613e2ed81f30bd63dcc1e885511116223444791e1243a603c47a821128721ebcc0c57fb83e6176c79984bf0f9e13e42858b99172a5fec5cf584d8b0a5e8a745c5df1d15612e2e9916cb09307cc1089251a4a20862c23c6830f1d562e1fc80a52b153a2e7458608b08b3ccc745c5030fb139de5978e7718fe3a2a907c7570ba610542c498450f1e0d7c0f481ed02ea01cc8b6920f086d61162e98589124a24ac8e091d522da4ce40ba807303cd610e2e9851b247224d449f94cd29ff234422894feb083378433f86c90f1e4b4696887b29ce70b6c8a44d598ba648e26a6cd4d1ce61a0c6ac4d4d8d0219fc6a6583f82ea541ac1ec79f243e1ed2b3ac5df09d659d43b9583b861e03f4b35583983e6086c107983783524d92995c319265560d62758608b067142c79955bd804656f2c18c4052cad60be18780fd07ae222c44791df11ea50e410c582d8c621b4cc15c45730530b3435d58258eda16fc2da94b7080a60927bcc7751b9216147bc97a2b04f16fc2da925707f252dcc12c651092d5e8e2e685faaf43223c47a878e918b1cb446284ac98ff06b4bd14c6b85960e6255ac1ad097e31d46358ab509d601ecbd08c7eada31d641b183d1111e23d4a1c96d10b3e3dcaa1cc54b28711cae182872aa60f5fe41879306b04713ac57d582196062be4bfd8afcb03f37846f797fb1be960765eb8bc52ff62f42c08c1f30bae222c44684b123c26044c07581b86d64cb2c0cc5d711b611943db5817875237327aac53d1eaa4962c0ac6c71b95604e36880e329465f1ac08c4650421603e459921d24fa5e343d9580d81d20842c05c3cb0fc149f62eb927cb0134b3c10858078d8e162433f8f470f65601648c893caf570fbcbd557fb882a19fcbfd58038bea1f6abfdc5890bba163ca3697fab00320cc4a096e6afff03ec17c54cb81fa114ca658210affb0f2cb4f57fba3ae20b495b54d78bb203841878211267a0f5a415c0e11056535abfcc67f0b1223d4a368555250d5fde1d392d4afeb0f2c1cf57f380ee4efabf8c4d7119d5b5e61c96d7188525162bf875d12895fbe070944b2ad15fb692488a8afd70fbc22457e98ef20eb43cc9222afcf1f3c70557e587960e924a2c1f312895f8e3cb92d4afc30d8c1b58b7eafbf0dac5d057dd87520f42bedc3a923214f2e26193caafb30d9491d57d79c1237ec57f97c31b8d5f5636385890cfe5f5299bc589266d5f567a3956aae6719fcb9957d386be3dca6a1c6810cfe350abe8c3f12579233e2e883f10cfe233abe7c6e3078a1f3295ec57f0ba214ba3fdc7fb0a964af23fdc3a9257a15643fd57cd86d234ca41ac30b0d020da441a48cf8b12233abe5c7752d3d5f2621a807303c95f1e2eb955aa9a315fca6857918ef207f41d787a126ae4d9c4a3894910f623d43c68335070546a63bc92292d7246a43e153998d963e92467c52f119e47048ea8925273148ee340878e8ff71fec3c8421f81fa114c1d697c512962534461883d2f6e155c10f46b9875248e497783d088bf1ae422f48e1898e46ca372c1fd075248e449a91df0dca12c2373d1cf0b891b9622897910439148633a923a8a3f131436384530bae17ac0fe879f2472536449a893f127615142a6854f0a3e148445e977d117223d43c684ab0dce1b9423784750cf603fc08088e1006e1fcabe2c3ad27b95f0e07e84530bae17ac0fe83a90f3e0874bca88370aa22362be0c3ef08615efe33f90baa41b105490657bd8dc652c2bddc67911f15ee648a872e88ef49e423b57b7898e12aabdad78d08ed535e26c845329ad3d1e20a845309ae24d449f88bd117222b42558475267203ec06a8f46ad9f0c0cb6757738b1e247ab71d7732dc636e2bd9c595083213c422356cf8da25b3c1eb441b87d6106abd8d21d0f655db63ac976caf5f0d9c6b852ff83a619d497f48258ba219fcaa18825238215544929286a47b136491e57ad87de4f22bd5c17527915ea62c795992e915e9e3bc96c8a8db23d4457879528da10c2bd2c67f0e5d5e8e03d97a181fa1054a2b8866af3f20440a2579d8cea242a9b7c36b0b1a1de41d6936ead9b1e5cb66570988325c22bcdc4df01c61b2c23a51a981f61b8c8d457958bd65e52bccc54d11b15e5e49288b308dd5e5622980fd098e50fc10c854d11b220dabc9c4f92b0d5e4607d91a4af1f4c848c2978d87de5e2e3a79656a30b163403d867f03a646143c757899e665e1e28787d8af0b1e643cf8e24a66f19fc99b57838c921a4ab4dc4532d355bde2eb96f6af030ea46e4577fad9e0f4296ad2d50f991c8e27a8722aadb1c9c9f089170aaa55b2bbec453117a236c2a69374aef7186cbbcc62d0ed501fe03f81d2a98b184ca62577786d63da243ec87d24715dd630c862b0ed55dceb71875d1d4d5dc6310862b0f02) (ReplayFast.packedGroup 6 0x13f428184eb0a0a12fc2ee8597304225741af882b037207a25e8d2b92fce4ae41e587d903e61e942cb8df11c0e1b1cb4a8aff17a2182473c85b309ae13148c78de497a31e946f881f31c0e5a5457f86c70bb6165c2f584bf0a1613e46f28dfb0b1219fc22984151e8e4f843db86e3078a168ca5887752da6245c5e852b98f4a5f94746c1991e6617742cb8bd3a792496432b9747152f0d4c0f2498d903621ba3d2c7a5131a0dacbf4498d8f4a5f144a78895129a20f44a391e1075a1eec1e58e8d131a611448e850317a62a5c63f8b4ea4270c0c1e94c7f83e6176c10892b904392f4e5a781f30bb64e6a4c6d7e50f4a3a34be2894d107a251c3cc83ad065e31fc4c68bd3169e3ccc27b8b4b1506087c5a64bd38f4a3a34be28947243a1e643dd83cb2f122f4a4c6d21d23c217ac0f985db04224e3410d821d0f6e02e40198551036206cc46c818b07ce119440b898d03dd3a362e987572d112f4ebe38bd298ff1e9448ec7bb2d9d1e963d2891d0a063ccc3e79213123a1f3c5d14be7a34e2f8a55ad1e1243a08443d980d5272924763d283cb0fb224749c98ab5178e2d0c6218be7187e1d5c55381ad06d6461461c4be7988606b49c98505187e174c3ab8c3906d619fc9538795125a4604433842b1d19247655a81f3123a2f9c1b58f692582371a5f3c91d27262ad45e38c7f17ce2e6c5458b910eae0c3c1d4921f27712f9e2ed81f30bbe2a6c5f3931d0eae13aca8a531d8bb62ec45f3879f0eae610c3da80d5127e20c4a95491d83e62ad49c9978f06d606b4960891d1c0e379457f807b061e4c74433491d86d607cc0d68f73074e4b042ef9393123a49cc2b194b10dc6381c6f2867f2cee37ec26583050e595e3e55a939318fe5e3c5cd8b9f15162e543ab84e50cfe3a32bc7c5db27262f1c25f84eb17362e7c5458b9517321d5c187867f082a03f473b88c52daf0f143ba97bca837478485ac0df042131fe55a93930a0a31fc5cd8b9f172a2e643ab867f09963a3685c941b216931fe2ef9676956b3a3463f81ad06d63ccc28284bf2726118455a8aa72f1e30e263fce8d06d6163479984eb0a0a12fc2c793930bb661440ba891f0e9e07cc0d6836b304231fcbc7982f1bc531fe6f48c7f1bfd3a365a18f3309d614149c981f30bb63a345cf8a8b17322e44792c30f01fa3c92a9ac3a9307954565ef8bb1257b03f41d4929da472545410e4e8d89d6141425f87a7173e25f44bc8a8b172a2e6418785890cfe03f420a88c5078a1b8ca5887751cee1d3cb2b983108f6121cc1492a09cef1e344918925117a487425585a70f6920ae103831925c2101c8ed92bc8f4b0f2c3d2882b17b60dac0d687d91d1a0f2c7999789097e13dc2848e769d1b3a3494e8c7890571e944158ba32427311c1b581ad253a382a415d6d70f4a5f941e58f332f1212fc27b85091056484c55c8c8318fe31ba909c58d06d63ccc2ee858f042e61440ba891f27925d24bd487672e8e002c00681272a6a484c5835535964e54d473e482b8bae2d5c54f8be3179e07cc41556d78f4a5b3e1e587d894931b243d947a594921e9461d4a498f9e29243d297952dae0dac61f8aa70eae5b3ab6bc7a514925e5462186c72dae142c8e985b3263639e42628c3cadaf0dacb6b8c3eaf2b5e5479940f1ab3203c2237c46f2f1a1ec2bcac4bf06d6310c363980f2eff2234b66c30507ad4c8620091db2b324af6adf805294932d0c3d2c1f30f4a292495e92c11be14af65248b96a487490c10d4a498f9e29241b581f326424af454596958d8e176c07084df042255ae4178833116e2504b6154938bb607cc1d4956b126a24fc8ef88312737087410880fb01aa058295ed3210d8e29241b587a50bb607cc5cd87570f6624fc41888d104224af41f88469172a142c73c532194920dac5cf4a498f4a29243e781f325824c8470394d715fd4c860f992c11c0e1b1c48e8bd197a2142c8e98e790b6613148c7d31b1bf52f465e884f91cf2135c6f24e798dba42da5e8cbd109ae131473c4bd19bca19fc182872e923b06b42ed8913122a24748ef91e123022f42857c4c129252f464338073309129263e78a48975b062c427831a949307ccc2c87a50bb62e7c3638a4917a22eb43ab96950afe1ecc06e8ba7126a24fc49d855923be20c447a98490f2a029c3408b7297a35f74977956a94932e7c36387a50bb607cc5cd857f0eae5dfc3d980dd074e24d449f87750aaa22f441888d129621c3c10892bd0dc62e6423493748f4b1e94524836b172d2f169cd921a94931e943e78a490bba163c2c6985102ea3ccc3e781ad03e6247c2ed8bc517a25a0c3a78df515f660bc6f74bd18bba163c29e83ef0a2a12fcc118df5264237825e2c4bf09f2142cc0f4a499e6612fc2ee858f0bb607cc5eb8a4915260c3c1eb888d111e4784bfc938d178a05d4b41891f17a21d3cc174a49897e13e4285981c8f4b1f3c79985dd2ff61e941b58a492d0612fc5cf86c7301e20345cc8a8b01fa463a524c7a506d65fec3e78f33097e292485796cd30220f4c545830f173d5b365468bb1061e615a857c3c5215d29261b583cd172a5ee45cf47a5aff61f3c79984bf0bba163c2ed81f32fca613c1d383a930b606b42c6985102ea247c29e874f0ece1d941f498552d06617cc0a87a514921b1c1a996ba94932c445248e3d2d9a5e52c2fc5dd0b1e))) (q (ReplayFast.packedGroup 6 0x5d4372818907960dac0d692c107ae219c91b87db00e6612457f8af52d3e158c3ba87910e9e496caf04bd3831231045a1882b107a311c2c297a311d606b4937836b03a64cb40ba81890b0a5e8c479889511d623d4474921d11660f2cb4f85630eea1e443c9874f0eae30fc92d854107de0f5c1558c1118761b44181927d154e12fc26a9401187120ae4158b42978b176c8f0921d04221edc232846b1daa2362558c767143310142a146e58b0a5e8c479889511d2487447388790b9a07f43724a118a0e05821c1c1f30f3e233c9c681670bb65f7435c888b0ea221e418d838282cf059c0b48bc4923b4e5c3d9483d8312602a415c36b1ed230d23d2c1752a6d147ebd888e8843f239c474921d30310626bf285eb0f4a165c0c487792f8a251c4a4894d23c2470447a883d0a3e20ac462821f0a3615fc2e9875722da14bc3c6879102ea0d7c1b481e90352235c60884252d1a30e210fc5970ef25f144a391e1129a20f44158a190b2e1de4be2894723c2253441e882b123a087c638491d8a12165c3bc85dd03325d248ed81e703ca06a41af96c8843f143c27b8ab1043e31ea415c799075a176cc1c835f2445147e48e81898f4a165c0c4851f17a620ac50885031ced20ae28f81890f4a165c4158bd3986a1d5c2e992390d7224d449f835f23be234490d983722d920ae28f81890f4a165cbf2882b1cee177c30484eb17a607f41d48c3d154e60ec6214e778a3e2864bf287a50a3e2f4c0fe83a9187e165c2ee81992792496432b974703ce07940d497d297a7062428f8c34905720ac50ccf33187d20ae2859617105628642eb8df08a3f06243d285970a3e2f4c3ab8a0d0f9e373a506c5db14192f4e0c4851f1cee2844281851f0f4a5f9427b8bd32fae37c273bc50f14231f3c7998e0a919f20cc4a091e1111a20a443c85db03e61b961d4879f070a0f4c16a87b68a3f176c0f987a50b2e5f9428f93930bbe585c30484bf09d61b943ab88cf141a15fc3ab81f323ee05d457a8dc11b8a19fc20a80fd305e483c1af81a903ca52fc8d648cf9606372c95e8dfe8dcb165c2ef860909d6585c2ed81f30dca28440cc925b0e9e233a508caff1b8e3c946fd48cf8b2e177c30484eb097e585c9c985db119e28361d492390d7224d449f835f23be20c4c1c48cf95ea371c6e08dc52792162433f841501fa0fbc73b96070ab246b2372ce071606372c6ff819924b60ea407e874f2539147e2ed81f30f4a5f947a3851b0afe1d5c8fb81750a3e2834467921f2d2a5a4457a86e52cf22be2467c57f0eae07cc8fb817521625a344674a0dad26233c50686c729261ecc693893b06d21a04b974a0d8bb62842467c5db1b96283469a451fafca1e947a3875703e6146c2ed84bf0a3e4a9c90f9695119e13c4b48521f9b862bec1d49239061e487a467c7572d2a233c57c52a79606372c6fa90b12f86463e2788dfe8a3f12fc2bf875703e647dc0ba85db2d26142c27c90b10a3e28466e18d2d141b0da435c451f8eae233c6e08a0d1422147c6f150b18afe37a46e596791be93d1e0f987a52fca3d1c7468df11c0e5a5457f4bd38b2e17740cc8bd29e8f176c50c8f331b8e37c4a498e069433142c27c882b1b8e37c47038de52faa37ea415c5970bba0664ba4925923b62a5a407c3a9061e0f4a0c4c82b101e0622462c5df0a061822407c7cf188d06263d2880f1056165c1e581892726177cb0b86090fb212fc27587a7187a310c61c8aa70cfe483c20a830f01fa15d4be788c48313203c41587a503821d5c0c4484f8b664c6a0c4c37d2fca1b741978c3b18861b1c861835906960d5c808909b20c600e40b48317109e0622415c80f0eae15fc3d285972fca0f2c0f991f702ea20ac2ef86090a061f643d385970bbe182428184eb097e585c9c987571e162864b5381e903ca06a40da81b900e642c47a3809d1e9142c63ab857f0d921ecc49a893b23be502410c8af901fa378a7a4ca2b145e4cacb774f479a6a37fc6f48b0305fa3d2250cc37506a65b1c48dc2fd06060c1456f482bafca1e942cb880f0afe1d5c0f991f702ea174c4158a190f9e37e448d8b0701c26004108491bad2634e41b4970b1bda246c05286752c16111c5e8c3ef254d28662cb81f30a1e13dc2848a1903d206a43e78df9160e380cb878dec9433143c5e8482b8eae1b742bf91f702ea3d1c50c852b0dba5a4c41581e5014a025c2058757216237d46968369308142c636890a721620da41f88d2a90575a4c3ab85d30b2e0d7c41580a5264a111cab983ef0cea4a9a7a3c7570dba15fc8fb81751e8e07948c78a1981ea57847fd8a191f49463e285969302aa1a6c7fd8d4d1bea1b2485d4ffb8da203a47d24f4786ea20ac2858bd186a603d4af08fa894331b246fa482b8d360d4c85f8d4d0dba5b92407c82b187e20ac3d285972fca0f2c5e893930bbe585c30484bf09d6140c3ec87a71c0e379457f8dfb061e162433f841501fa231440783c50dc634c43e683750aea52540f6817500e64e3499c91d5105d20aebf287a50b2e3c2c1e585231e6617740cc92b90a061f64b2793c90f4e101c23d85c510560814103819924b20d4c0f481b92d3120ae10282071e6606649e48489080e165c2ee925909fa140c2758505042e176c7a3835303d206e441596ef024e283c3118a190cfe03f47fd4f4783e23ccc0cc93c90912) (q (ReplayFast.packedGroup 6 0x58e410c5509aa1254aa71ec61d0db138ae71584e1099238f2715ce27099e38aaaa1d5e70f1d1fa62b987e8aa4323d43c6551d81460592a8ac365308d52fe30d82530c5a0f52a5ec6af0de1527e26a8e4ca93324fc926984ca42b174c90a5493821e056aa48c6bd2c7a0b6c1709110a8a3101c24c54018eae4e1a9f0c50107f212629cdc09902b54e5e36e9724a72b2464394482589ae20929c6c05f004d4c762bf951ca5fb1d5cbf852bd8bae5142953c50702c90f563b4835c831319fc5a44167afca0f2c0b381890f760eb41ea92a725fa4af47458df7188a07cc2ec931d160a0384995c3d3267a084298ece8b1bee165c1ba97892d26028c704817503da15fc0d48573043620dc8e095430a6237ac1f7850b088d4af6bef92bca5fb4a9c1ea8189075a1eec0b397e525fa3114b67931d06062c1298ec1f30b2e5a4c051850f02ea058c0b2860901f603542e396b91052083297ec1890ef2059cbef92b92d914b562ec92b6a57b5b0495cc1ad17413a2e2cb8e8aa35304b410847fd9ece1d323e1cc8718da0fc463b43d582ce28340b38d37254e06241d6877902ce0bf41ea87fd11161a0c34092292d72384c6f587c30a1246a470084a521154a9e0c4929d8f7648de1e587daa41f0814b564c7f814a31b2506c3691a6d206ea488498831306240b3881b2fbe385c50687cf1c2631140f9859718fe2c1406f920f2726177c6f5860909ca13ac70080fd082a050c405880d117a4784255921f8b360842907cc45160a037c7098df721631b7407a93989e8f02740ca81e498ff384cb0b8df70dba1b2c847481b8312059c40d8e171e8e31fc0b387cf2162384a8b6c489292d42c60f9859707ae223444891e1102220e46fb93930bbe585c6f58609160a139427580df028603f47004f4798fe07cc0b38ba1035a0f5c446888f23c249bc41c929510ce37dc70493931e661414b804c7f82ce28363e783051c2524e699e8838919f141479948398bb260320c4c18902ce383a0c4c1671c2e16140b38839119e07f41d4881b0b9e23ec0c4892911ce23a41e9950706be0da48ef91e102ea34dc10e8211291204b458248cf9072059c40d8dcd119e0d7c1e5892f2d3d233e0b3881b1b9a20e41e588cf2d3d24bec1f9494919f1dd447d88f3112a23ac47a858502ce5f943c9983f292a52641ba8d370d0637ac05292fd160920e62c281672fbe20e40c48c449073059cbef85850796206c0f985cf11f623a447591e111ea2e846e681ad2a4249d449c87a71c120e9c0ba92d50ac61dd43c8874f24b660346fb481b82ce31120c4c3a9245d059e1e5818902ce1eec3ed46e58ba61d5c91c416783121b9470886e510720624bf2916d03e6059c0ba8199070752f47024167a2da1b9441c81892fca0cbc1e5816721625f94197818910721b948b6816703e60e0c70288cf10360dd4a4a97fc919f0f2cbe5481b9a661d5c2bf85db25ca1e4406e83ef124a24bc35e91e1112a08441eb80d508da5a741858df31c1a1ae6283849a87075f94197818910721b948b681670796164c1c197e507965a7c1a99494870749642db87a72d3e0f14a4a8f472c65059e2ed81f303825e046e488cf0422059c1af836903ca34cc0518b0101c237cc1c18e050eae4ee449a894123be225463f43838b26496c3a78a0c82cf07cc3cf88cf271a059c2ed821100660e0c35c886f0eae206a8b6c6e5031231027bcc8f517a71d3ca1c46e5907206241e587db03120f2c5e98f792a0e05d485885cd1ef207cc2c297a311d2478410880d52a0e05d45e997e50dca23cc44a88eb11ea06241e583d722da5a7c3ba94950f221e4c1ba87571a620c2c18486831c0e2bfcac18de4a2db00cc0ba858503825f9419783cb0a5621b42c9969f0eea52543c883750e9e15048f382dd068a415a436c86d131b05a44c64f79afca1614bd188e9238217347bc8175033245b461f4f7997a606241e58f7921630d7c7fdd4952d3d3de65e985852f4623cc44a81892fca0f2c1eb969f292a0dd473bc2fd18212f4ebf286e50b0a5e8c479889511d248748f088e723be17340c483cb186a541c0ba8bd31b8e1d5c3da87971cee0d7c1b494951a4e5a4c57a97f718fd39de2c297a311d248742e687b50f2e23cc44a83cb07a23de4bfb4bd3afca1b9461a950702ea281450381f30b0a5e8c47391df0b262f4c1af836903ca07a469381a90ae606d40dc8089013a08640138af501f603f4a4f8dc497a71b9461a950702ea17340f985852f4623a48f0821111e6225447588f5243a06241e583d1074e2f4c3a78f792fc61ed25e9c59324b649646e185b501c24b5457a87752932028c3c980a51a4e1a0c6e0483d8cf24efa41cc1892fca0f2c41e8bd303e639dc5ce8e1106d606b42c68f69258261447b98dc91c0a05d41d3969f0eea158c38185db03e63d1c41c97ff043120e641b883923c223d4108879101d21d3c92d8df29e8f158c5138a2505960b34950876724b615046f984090ca603dc7fd4e7797a6176c0f9883d03121614bd195070dca239c47488eb02ea477c8f088f5042239dc5c88ba31e8e477406a81f301d2037c5cb8a8b0a0e05940b080a701f62e5410e83cd2116045c2648b989e8f0f2cb4f85630eea1e443a787571736496c792c0e9172d39de2ed81f30b0a5e8c47491e1042223cc44a88eb24de23d447391df2a0e) (ReplayFast.packedGroup 6 0x4b5e2f792d6a8f322f48ef85ab0b4e51e29c4c4070a791e962c2867f2dca138447587a52711047608e9706afcf1a141f997e391362412a3bc0fd28ed56461f79590a82b115427497cf093a1b8ca0a5477a8ee155c25657dd8d925f5e183872eafab1d5c3c657d38e1e5f3e22a84e92955583626885cb0bf2239c8ef88bd2f951b9eb0686e6a50b18c48e79284af97114cbe4c0fd28f153ee22a84ed29f55f1669b86811c254ac63ae930d25621e3a432c5cf10ca17e2730c4e11cc159a633f9668a973173ca5c9620a99f533c2994e4b899e392a7a3c3751e8d5f0e3ae97f0a387470c8c451998d060d943c94221a3320882a3ec56328f9063e0da818f03cd5f063c9878d0682083abdec17f0a655ee60bf9218ad3b0354b4e57b1818e03dabcbc4e108711a3e3a7868eaf2b135c92086e908a61054460945d0b46235abc7d2590a8616448f55789880e150a730c4c91cc152a62c994a90a7a101c0135779a4465a26b4483d0ae5f0dac5ce570f860a0f4ab85c2e3211d5c0649483d2adcb13842ff56e186d62d0a207c65b081d5b4e29e93cd24b15b063ba87cca41f063c90756b986c63092b56c599032e4c8295bd2b724b1097612e9060ad3b056c0b280fb097e12aab44c88d23c24c52b40c3631af558e60d493aeab1707cc7b953e18e9e5dca992c5d5252a05fc9245253883259ca2b6cc330306322210fc36b1ed237020aec1671bba087cb4496170fc258e410f96892c2e05740b3856d1bb12ad60ba96928adb141c0f987570ba646249fa88e907de2ad20aec1672d12375c10f96170fc2087cb0b81671bb24c940b3821f0a0e15b4b1c8dd10b12176c0f997a302ba23a41bc91e10146494c0b2532582ce087cb0b85070ada37442f085930112066492c853d07de37643a7858902ce5e8c47593250d0634a2992c8af11ea16243c7878d06be1554be4456d9d62065c0cc92572b1615b43259778a58b561c18c456d8b2617842918eb107f20294c138191088e15b420d80c708b24f8295ec74f1ff6496a5e8c5852f46219647491e12431087e0b38dd3043e059cb4492bd10ca1d5c5e896812fe2376a5e8c7570b2e175c28580a51bb61b1c96293252dc22f42962c57f0eae4b125e8d32503ca111c1af8bd0ad03059c6e852c582ea5934962486590ca059c6eb54d18212058a3f4c7e9256552060748feca5a35f64492921d2d7d4af610f96890bae21940b3850f0f9e39a46eb87570afe4af46e883f12d0253441af86750d0634a405182c302c6059406082f125a25a8c3a052d19e8e03da95ec57f0eae39a42f58c3703e64af449284630f32377a95ec0a50f221e341af8675256615ccab9520d86ca4dea8ebc415098210ca48fd2d10f1921960b38dd3043e059c43285891e66142c6e848b587de5e5a432c16710ca087ca408f33097e142c28784f9241a22d46e88ddb0d8e19fc48f81972e965a7248fc58f123e531cb4e48b59e6613e4287850b097e17742c7808903324f24ba483ef23b607941af8dd123ae581c45a893b2579475e2ee858f1cc2352420a868323ad5a7685f86db2175520679984bf0a16143c27c920d0bae2efc5db9807177548362eb858f0e9e1d6448f965707de52040cc8d8b1b2648346c754818bae2efc5db8bbb241b1b1c2c4867f08a6483210fc1671bb21f8410f81672d12374c2c28c372f46520447491c10b9a16142cc969d02ea4b146eb54818b0a17346eb875727e63742928c0690505087e10f87e08f2b194c328924e843f58e40b3821f0f2a0d7c6ec815d83e621940b385852f46239c47488eb23be478447a8b9302ba164c051948903da05d40d492512c413fee0ba92188f2b087cb1c81671bb221940b385852f46239c47488eb23be478447a8b9302ba028c6b885db03e61d64108943924a105762ed81f306f21e5405292b3290205723cacd710eb234a4a8a8dd0843f059c6ec87db2c721e541af821f2d1206647fd568990ca5a2210fc1671ba636fc2c297a311d207cc2f5821e8f2b58e40b38dd90b0a5e8c47588af11ea21940b38b931ba6164c04481991a525a746e884d50d061e543c9874f0aaa5f042a0569d91d2478447391df0bb607cc052815d03ce520607d9480a893011c0cf486582ce21946ee48c7918e20fc10c486582ce2194b1c944903e64b04939858f1bad5126b1c81f32582059c6eb963903e621940b38f33097e51246e95677a48e4cb2b05c4cb2671564635e849690cb21940b38dd8a89303a43688ed7942220e4a2494a29423176c5084ec78bc21712508c6d11072220e96787b690cb220c2fa87e12c7207cc2e7882311d247844329253035a239c8ef821901f62842432c5f502ce21946e94bc584ba4162441c1671bb921965e2837d2c721f840f985852f46239c8ef81ad043203ec93a88eb24de23a48f085cd02ce17acb3b836d1a522194ac88dd090cb1614bd188e709aa1c4c09487db0f762194763908b09f61cfc6ea908d082a1e1c46a486586220ecc4418864978b059c6e9963902ce1f842c297a311d207cc2f5960b1b7e087e3cf9387043e2f143c4873f1dad582e2c297a311d247840f988eb24de239c8ef85cd2c155a46286844cad13059c5c9415d8a1a494c0ae56798e9e150210fc8e923c207cc2f5879f043e54aab3bc1f32c17494cb05563982ce30dab19d3b91b7d582e0f981ad03a6))))) (q (q (q (ReplayFast.packedGroup 6 0x340ac70cf9702563ceac6fc3a91b9532ae3ab8caaa3b306e48ec58ddb1ba4152866c2db219938f63098e3cb1bb41c416b8f96b1b75c8ca02553faa7e2bfac6cc48d0db954fe3ab953eb1af0eb40f98799244615647b958d58eae4ee4c69d22530954cc62ea9330b1a308bc9c5558184725602b2fc1b70466597ac67c589099a22bc93793390f0e4a62c54c6e93152511294dc5db01c2610c49f883111724a6a9bac8bd24524dd42aa87bcb06b177cc1a57f78bb65fdaaf5d5eb10715f062c281f30b9e17ec47488eb23c223d4be058cd8b061354b7b91b7a36e57328f6c17d23d9465e3cf9196a51716149455403a80618c2c08c4eb3021033606687cca85708cc2cb987f0192089a43ec79f10f94fbe2c293ef0e99154e4458553125248a42a4942ab1971de41b59222a9f353e43e658c986d64afac63d1e11071631692688fab1871b5431858c1a3b65b4ac5fc5dd23b65d22c40c4c32b9a62044735277844e49dc11654ef87ca53ba037c3b7059d01b6037828300da15da061c0ef01860892c5ec015001a02bac5dc12f1f2d62e60b4818ab16f1d1418d58b58c8a0d0c01c824a8c7718ec12558b38512092aa2ad5c528aa111ac58c3c90e1e0494acd58af84764c9a94cc58b2531106e2cc841b004e024c2235565877a5592c43c1b703da5974936c15103fe0892920c6c70bb61e64920926d117d621645e91df03e65f2ac2ec5d92ee6595c0ba83ef30ba082ab38c4f92ce1503e05285990bc20fe475885012d5a111c0c8841b01d6503aa5ac1e9296a07923fac1e52e8e3cca3b1c1690a5a1d140c587f50ec55ff60c597fd07ed195e32b9462a7c71d849f1562584a609541bb82bcac3317642ed8e90aa771614a9d55eb8b561eda968d1e111d217f2948c75925a121962c28864a40708ec0529290a3df08dc8e94f75b1062806af5814293ff47bcbb949fbb10a621a4fbc7ed10965894307831a93e718e421680872c320fca4f8c7791b0112ce11881b70782089c259856313e228044ff83e1019127c63e98d7b184a12cc1f085850bb608c4a4a81750bf626968dc938292b3161433f85f71eea1e32259cd7f0fa635ec25996f9270d12ce11881b70fa20f0411385c30f9a16f42db8eb303761f4c2f985932db615dc25992030836186c31689f7134a27fc4fd89f30ed655dc2c284cf24ae2564c5189f0819307b40f4805f00820322137c0430c9e09ba9ded4890146123c15e4d9b8a52148c0d24d17a77a345c3418d9ab15b5224051848f058955c60db82312ae15b6e2c981972db562ae0db9576b1534a7c25658a781da0592c52c1b7246208940b181ff255d628e2eb80e121f654aabadc35b2eb5628631c889707e6226c42641e383c602aac4fd2e12ee562762a58557086d626e2c58557038f071c21b453f8b2614fa990c5912641626641989411ec1625e4a087b4b12b0a3c42b58938d6e0b3a4a1c799075a07cc92183d30ab2250ac48c8bd2452097ac47c58d06d61e42c46c5db23c248749c193e12471622e414893527064ee49f0c17527c1569e2c985e12b4e496ac44d189236e4ee2876d0d921da0a4c8645887a0aa41641549060a03b407419d90f0b10b621414f829b2149621684682a32109536e33894daaf9322f48ef97c8a82b46ac07d830f2829620e2e584dd0bf962062f385cb293550b60b6819c8edf148c3b7425f895a097c2aa942cace30454b3882370b6616dc25b98618ae60892c0ac6490d31231e38298148bff134446388e730c217fac3fc1b7046608aac3ec00f001a0e341678625065561ee21683f2a6074c0c0ff965cb0f315f4455587782fe467ac3ac1ad2a2161ce2e785fab0e305d40e49418b0df51742d094acb0db03d47d2586b81ea4a4aa3bc1fd07520872463c8bd23be51da2ffc5fd0bfe166c46358698b9a17f2c33c5cd2ff561961f0837aace308dcb3845c98af6172273fc5851cfd59be2be966ead430524b5054ad8b1252b2a52c5892949537e26294dea90b134ca4250398a4640e203ec58900f950262be9408a8771634a1d52358b9a48d2adcc4cd2b7152862c494a0a77713149dd56fd8b9a5bf4bd1564783fa48a48ef87a12c8d50560a180d52829618e1d68e0a918f152c46358618b3e17f2463c0fd118e097ac2fc70f30ad616e39f8739093561662d288d4b0af0f14a58472b899e1caaaa6c5ab126f24dc44649439286222a499c6590ee1154e1d6888b112624cc914924d2a9a154ac2acbf330a31d84524584f804a004c0d158498c9e611e02682709433554450c8270b08b0fb41f4849eb0871e643db58418a52149c1944e618e1e6052069c2cb01a5392e7258e611ca1392e2708e4ab07b01cc0af5839821e057ac1bc88f2d995636054958cb05f5ebc5c95253ad561d0227ac4f524a55b961ba96e4b05303fc37693beb04f0dd405486912b195bb627a96ecab1b1664ac681eab0471b8cc0f58218da211d2a81c5252a0548ee1b4923ab03f19fc393581d893e126c22a8518b03317347b0476f8a4e1dbac0ac11709de604622a84b8b01f06b44545807a36e1edac00c3a92da15be6b7c8e090eba35fabffd6071ba15ff640c889e8b93172429757fb8f3e5fde36487b6afd3139c2688dfe80e309f4038528f86c64a3ab83d69f0fb55b9605491c6a73f01cc0f546e786ce4e7a20ec5230bde1154276841d0dcd) (q (ReplayFast.packedGroup 6 0x24d470388db1e66114c8c744639bb602dc706823f272637d403e8e151c2646ac58187990b2e439c2f48a2b145e16b43048f330b66381c2318837117e251c9b39425074e1b8ca1594ab198237fc26397ca8b5b376c05b8e0d047e4e4c6fa91ab1606439c5158a2f097e13c46ff84530b5a15442a6943f19820ef4a1545ada3562c0c62180e100fa38546ed8e130f32176c87385e90b5a22dcc10526d9afa1d64c048f60a45f08fc2cb8373033262fc0f251ab816e3834b0b8df500fa38546ed8e130f32439c5088c42813b02740f5518b89ba5fa48d58df4a1cf310c0f981f9198259946e54f4980860792201c5f50fad0c260ba92d8816f17d43eb807d80fa06dc05b8ddb046259941e087d3044e372c7098e0d0b6e5264201411b91f60da498040b7988602dc70685cf00fa06dc5158a2f023612fc2fe88e923c20c24581822f31a2372c925817523e637a42c18f4903ca0d7c9a3922e9e9306dc117923124da4aba184cc43016e38342e7811b097e17f447491e10612372c6acc1f921691c2e196835c86130c0c03e81b7078e508407d8c43016e38342e7811b097e037c500411b988602dc70685cf0612372c08d807d036e0f1ca1080fb31a22c0c6ac87098606280208dc07d31a22c0c0db83c72842080c5158a2f09c65fa46f4811b02421c2426e8df48e1310642cc85f108aa5f3c38487c90e164e742d88529250a009c1fd809f088d280650085fc9ab301f41848dcb31a217fa46ec3d7028a0d7c9cf45ff91ba2c0a184cc43016e38342e7807d036e07e42c288fb11d223cc8f088950422492c0ba85ff0b26381c9988d7d11ba2c0c11796931a6a0da491783d7074e0c2411548dd81be310a2ffcc43016e38342e788fb11d24784925817503f208442c2807d145628bc2ff80df160502d607d812d016a08b22ffc3cb036e08bc8c5930303ce0d7c04b922f074e4e4205bc07d036e165c11992891c26372c05b85ff269e18222ffcc43160608cc2cb81b7145628bc3008403127e250441888ad112a54ac9c180e102ea37d40f481e709fa13ac1af8de91bfe0f4498583a71a6a08ac0dd809d2919100e62185db27724b343a7875726c635f205bd6171bea01f4b388dff08a6179c0db82332462310c9448dcb03f2384c3cf85db145628bc05b8e07233a60ccb02835f1bd25d242c481991afa54b4b8692cc816f1e7c28d875711ba24fc6ac407d998201f470680b71bb6100c2ff8b0297a31c3cc0847af988624d4c4593b90eae381a201cc4301be310c05b8ddb08063304c6f81f30606384c2ed932a8807384c5e88b030f4e310c66080b71bb601f470681f30be2176c0b386070c06100c6ff80fd097637d43d791df29ca06a42a585591e9237a42668c430606037c8734f499886176c0f98f491c0e25143ab91f71afa05d406f96e5042234d4416836931ed3d265158a2f0a463ac4b5683f903223d2400a841a8f5f310c6608bd11606176c0f98829216912ee0f980e1098e532a201ccc100fa38342cb80b71bb62f440b3860718862c0c0f983c50bb61e9c2f58a2b145e1c3c3e685710eea1dcc25a84bb236237d4228845b01f6048c07092a1042220a4416882f23be23d440888b7043a08642a58551251e236c6be920f2dde065413384031bd21364acf814308ea11c421683cd0f5e1e3a201d455013e100a5e8ccc1016e376c03e8e0d0bff08f40b340b780fa1f4c706407d998201f405b8c4303e628ac1df8e130b0a613447388e9117a48745e88d7d266a1d64ab092df1c0e1ecc6e585a729621b8c3878dff0bfe598c5818de9281e63c25e8cc43077e384cc2688e9243a173c5e887cd0b6a1e5c3da936b8e9e1d5c9b1c53f1c0d2f461b98e1317a2613447588af0b0a1b8c3878dff0bfe2c0c11d92032d2607946f48d3500e64daa5e8cc4331f6613243bd3b3031502de2fa87e080fb330403e80b71c0d11161238166816f02dc5818c4303e6384c212d84d11d2478462181798b9e42d205bcc43016e05d45e88e12816f158c2ba8775016e376c11d8c43292a079c1b98377014a35f469a8de90d065f0205bc585188607cc47d88e911d6478447a9363016e1e443a7817924b663f20bcd83f188502de1af836303d606646be407d8b0a1dd42ba85631c261d5cc2693ed11d605d447a931d06be52540f5807d160608ec9b18dda80fb158c2ba8585188633042fa8e130eae4fb40ba8775309a23ac47a931d06be07aca4a878d03e64cd46be98891b96483c4798815115e239c0bc93f500760fbc28d85eb038228b45148129048e0f2c2228de909c601f42128d3506de2354048809d10ee06ccb7780b70fe511162b1857506be07ac03986750ae2310cb7284451a6a12fc15498ff81be051ac7ec8391be963ee47491e11ff54d8e05280a31bd234d41b49362b1f3028c0f543098612044c58158f791ea4c72c7ac74f0f6563ce089968a8d771af435d58f18da237d2c77c3b71b95571624495c4a85706dca15575b8cb25d6ac3dc63930f563b62f083f9092d63ae1e481250f9a16fc2e184bd0ae608b28e2c5d30eae4aaa7b3c7991ece4d9a28cc0a92389145e28b92570a3163a60ba9772917722ec45b8833127a639e8f88210b1c70cc48ae4cabb1c632aac72c25904ae0e6256cc167157d246e48d98e51a920c1c56c58e585fe0c0458e4cab995632bac71c7590eba) (ReplayFast.packedGroup 6 0x154b77840704c20264b9c4055945a28a402a87eb11020eca0e1c07d173e310c7068e130b0e5e8c475926f115e23a490e91e111c217942ed812f0f6a1edc3a786bd24ae37a4581817524b2150c3eb87e10ac60fbc20283e11e56372ca9580d5093a12fc27794191bfe07240e1841508621e0c46b82e11e0d3cae5158a2f07760c8cc294b039886384c2ed807d173e38342c397a311d248743da874f24ae37a43db86bd23c2239c45e8523025e28ac51793830416083c90c8dcb01aa07c42d48cc1093e12742f9840709de17146ff87a72c2a1f7407d83b9046a472a470c07d173e38342c38c431c2635f40be97a3117723a48f0931525bd19b62ea97bc8bff0daca1c88a8883f23342d593ce825f04bc62185ff083e3cac492441fa31619b46ed807d173e0dac2c6841f025e310c581878f287219d49a092992b6e074c7038de902ea01cc70993c91d62242c2ed88bb07de37d44708dfea31704bc621881f1e57478490e8e130bb6639a336c66d1b96310c0fc812f1606384c2ed93b9124324fc41890b4904f0384c42880b29cd19b620f87d31c2a384c03e8b9f1886509c1cd8d7c8a2f066c990447181be082a212c0d703de22641fb441f9c1a04bc5818e13255216ac212430983e642d2106c1f32ad104e68fa8e14826705d4105412f988601f45cf8b030a2e33040d681f3025e04cc09c8e0d0b9e4a3447388e923be478497b821882732c0c03e8b9f026601ec6f48073025e145c660874f027237d492b93308273310c0f9807d173e038409c8e0702fe1604490866d07de20a4bd998851bfd04e662180e10bb207cc03e8b9f035a595cbb983ef02ea50cc96c8837105e3cac10c88b71bfe03ec2388451234904ce0978c430a2e33040f9807d173e06b43a78b030266381c09c8df50bb2038410696572ee60fbc0ba943325b220dc453881f105e3cac10c81cd116e37fc07d858b08e248f46f48451234508365818c43027237d407085d9025e145c66081f300fa2e7c7069329251904e65818517198204bc0998e0700fa2e7c0d6874f1886495c6f4858b027207340ba9773231e3834457958882732c0c28b8cc1025e04cc703874f24ae310c0f9807d173e06b440e926f23be23aca728219251a37fc07d8e0d234e13acbb9841f283e1aca099cc4303e601f45cf81ad0baa05fc2c081cd103a207c93791df23c2470447594e50cda4b64298928d1bfe03546fa83ef1c1a11542ef84eb093104be6218517198207cc03e8b9f035a1d3c58181330272381c0bf8581039a207440f91df23c20864097866c82732c0c3a78517198204cc62181f300fa2e7c0d6918b1c1a5dcc0ba8e130b1a176c0e6881d103e477c8f08219025e0832099cc4303e601f45cf81ad00f604e40998de9043220dc8f0866d1c0e462c92b8e0d1bea0c24bb9466d8baa05fc1064517a66219b407d8827024a145a8c5c4e309ba4cd228bc07d173e38342c3874f18862c0c6ff97e90a2e4a3447588af24de4d1c8c58df4a68f01f45cf8c43251a23cc40a88e91166239c45e80e108a64d1cbdb965b02820fbc2098de900e61644223518f8e9e01f45cf918ba4ae17849b548278e9e595cbb9817507de19b46218b030bfe082c79581251bfd1ebe266940c8cdb1d3c621807d173e2c0c5158a2f23164cc4b2b977307de05d42c687af1b96080cac08ddb06d6463c10580e11bea495c3368de91bfe01ec2668415104e072a8c7c07d173e1ebc6e582032b02376cbb98175105a49bc8c788a88f5f595cbb9804f0f5e376c709807d173e0dac62181f92ee605d4b2b83ef0bb64e0c9c2882d1e5601cc03d95371bfe5e746f447af945628bc11c87d32396385470983a70f5d48f603e8b9f082610646f4858b247919b62ee85233062604496b91a70cda473a795c82f116e20b4457807d173e310c9a38df524ae37a42c5807b099a3caa9a3c5d901c223828c7c1a9231d462e8c593319c0e1d5c709518b9c1a2c0c8c58c4300fa2e7c2e785870bf223ac93788af0e9e4cc46e59347269e37d492b936b9bd201ec9b1d41902ea072c0e6878931354d3e621807d173e173c2c385f911d247840fc9568a68f01f45cf85871886178470998a31be94cc69988ddb0772080c1f18228a66b37d492b8de8a6633834581918b188601f45cf85cf0b0e17e4475926f115e23a48f083cb04924cc4b458dcaa6631d3c621807d173e07e4925956902ea37d492b85e12dd237a2981c1f3246949b696791f48f7f20a48f0922911d21efc2a485fa88c7080c0db822f044d01f603e96cf08c51ebe9ee92290f5d46ae0db918f878650828c5d18b09c637a2873c303265516b60f983ad042220a48ef922929ba15649ed44639bb602dc7068597047e46ac58184631bd2439c2d686090bbe37d426c918ea1cf46ac5818c4301be439a2d6c0b71c1a12fc8c78df50bbe384c9b5807d1c2a376c7098799188616b41d39367128e48749dc98ee8b5b16b403e96f31c2a376c05b8e0d1c26310c5158a2f28563304903839b1b95463e2318de91bb602dc7068e1323562c0c621846101c2439c9178e070eae1b449f450e780fa38546ed8e131886176c873926c8b5b118c6f485891bb6384c03e8e1518860d7c1b9937b1af9118e03e8e151bb602dc7068e130f32310c2ed823f21ce17a49c98df508c60d7c1b98d7d0eb24dec7b085450afe))) (q (ReplayFast.packedGroup 6 0x19542478f811f2a1d3c29684a30d222bfc1818307027a3e8439e8e671b620f841a08f9a8d231d3c32a800f0cca16d42db83a507461b7c312869106523e62348c313076e0e62321c6431f2a0b447c8464385ba0b4c829418d973e1954136954901ea2c0c1a7818d1f363ea47ca84a323d61b7434887891f45128e7d483471f321d141288655091e3e041a78f9b1f3e00ec32186a50fca1f8c36f84231f523e7c3218f810a5a0f9434f86a90d5a3e9c44f93c90a82158436e84a3096a3e8426c84c109aa2cc2251c7130a261cec2518fa30d4e197446f489f95fe13647d0873d0db906365cf95490caa123c581826d01760b4c84090032c3a1aa483f818d0a5614b4517418d869e02ec1699075068e41cc5cf8655091e400c840832f02d21d1412880330caa1b7436f869f113e47ac83b83e50c861a943f280e908d2063483c88170e76238c32e907a913f1a4442cc78920f502ee07a8b9f20e23e5c16b90550caa1b7436f8dcb212602ec8f591e700a21a44aa4908d069e1b163c4908481770b5c82a8655091e401401986dd0dbe372c84986a921221a7c312861d211214b405d8aff01be038c3f2889f10321b141388da3001e0cec19490828d8b0cbc1a3818d02d2420a05dd09321120b5c82a8655091e401401980bb0a8216443629549068e0d3c84190850d4a1f94234873d21151b163218655091e40140218f3b0d8a0d1c1a782612106421434c86a5211a10b43f146c580863cec3218655091e4014aea83a3050a0df416488590d8a2274b1187e320d210b4159908c9b970d5cb944d7d998234d631286de98e32bfc06f80e318e133061ab876a9887038c3f24b9f945a03d45154b0386ae5542517d47f20ed28b651682e105b641c2516d07d05a6423a515cf971f4a0b547ca4a2981fa07cc06f83030286202c40697c923c2487a493c23d02b9238644788af24de2326c4e929891775234493483f9e8e009a41ec17f240920ee8f38540900f4d8ca1c47f981f61e0e06a983c8e136234446428b8b9e07e406f8f1c84bf20fc4a7883b118603f4374825e80f341a482a828b1e7501d603c8074821b0434b37466580a2570232bc249048e06dca104531875a3d9a232c41508a65a748d9445b8146056a20cc415099a12b2202c4532d2d0ffe2ed955a863f173c06f8708825f05fc2984111848a0572081c23531e50156097812900fa2e7c6218a2d1452384c2ed80551c0e05fc2c081111c1a5e8c47388e911d622f48f091c1243a49bc98a9219041e082c29887b70b5207d40fb80d5006e0fbc35e846d1bea126c27785011bfe37a4b0a831f0fd6201c081431f80ae06bc0e641398eae4fb2088cc4300fa2e7c02a8e0702fe384c3ab92c311a647043fc89250bfe376c3e98e1300aa381c621807d173e4b0c466893b0eae04e2086c8c9117a42ba066c113272256648ed815a811f4a241e387a70aea0334114405580fa2e7c2c680550b1e384c0978c43145628bc0478df524e6141412082371bb633043ec836b1ed206b40f98dcb25da35f43d381f3035a0dac7b983a70b1a043441688f524de603c0ba93c92ee610143a78765247e5b04c47410d8bba176c108820f01aa05d49e49773080a1d3c3b2923f0f9a1dd495080dd08ae49aa047ce13188601542ed84610da203a436e80db011d042e93c87b681b720bc41988b712821edc3d985a72f69023e62180e908c217740978839041607cc0ba8cc127925dcc11b91ef0cae3e9202acc431c26176c03e8b9f1c1a161c02a85e11bea5e8c47491e1243a1b44af54077907216acbe3405580aa37d403e8b9f1c1a161c70997a311d222cc90e80771b96036c0478c430bb61192047cc4300fa2e7c2038d7d0326066c2c397a311ce48a46fa812f145628bc25f84d5098637a46ff85910832042c970808f2b0e044422393a108b6567418f83ff0dc61994a1286310646385206dcc4300fa2e7c7098e0d080e35f402a8df50b0e5e8c475926f11ea043492c853d0e9e1d943b380db097e13542618de91bfe10643c18d3506da1e3ca1c92fe8f0710640978a2b145e029c9d086750d121e3422d95052de5036e1f7807d173e384c70685872f4623a490e88b301b5119636880e92d85043603e8b9f1c1a384c2c397a30b2237a402a8df509aa23a490e88b3021a1d3cb7344078bb605f4b78410d8a860fbc06dcdf50da249f203bc07d173e310c2c397a311d622bc474921d23c2239c2f285db145a28a40fc879f270654ac9dc87b702ea05dc0bd80db0e9e1d443aa846508d611b4360925911b616442a68de9086210cc03b883c80ab01f45cf8e0d1886384c02a8d7d02fa22ec03e8b9f1046310a02ac05508aa37fc22b84590b8216fc228807d173e38342c38c431c2628ac51797a311ce23a445e91e1021a330493a83a7080e3ac43eb8de92cc61b8c3e68563295e4a82203cffb1885043603e8b9f1886383470985872f4623a48f0812f145628bc2038175021a4e0c6e583b927ad101e03e8b9f1c1a384c2c397a311ce22f40978eb10fae1f846f483c1046a58540e1c0fb045104360cd92e127be0434116405580fa2e7c6218e0d1c26161cbd188eb24de23d447491e111c2148c2ed812f038616ac3cb93150f321e7c108817502ee05ec70a8dcb1d6217c43f08de90b8a4d741e58203040a081c69a8cc107c206b49f892750172) (q (ReplayFast.packedGroup 6 0x132c37495b5284524b609292c8925701ec33f84e5250e24ac49691d5230223227cac289227d3da62c492dc9ecf1de41b197789e97143c7994f39920e620a795c0e1310646e41054f1d83321502788c1b7045e49a2413c4c7104d3c1e9c583a09c0f1e643bc84c508a651143748e0728b9399eaaf966c9c2b4e4c28593269c2706dc08982249c1b5a1c703d799128d1ff61d587fc9bff1b1c26f929a9beb0494b454de9808e497c0cf454d86d620f20e1c4530ef21e642f4942528ba251c4a5854d11b2230c0f881c32afd372e0bf88ca88cb475c03984649b6317542c593c3025d35f6adc88d70b4a539268ec0fd099a10540d6945725313466266945296ef56fcaa84b318b1628b603d94528fdb0dac3f647e78fce536a515c12930d5241e8dc9568920b0d5caf24903a48e0732471cf5f1ea60a1c7a548a38082510a44fd36d248e4a5244dc23b290d06fe00d8025037e5ac242cd10b053e440240bc1752405068e02081a2900b013c20547ed83e61604c3b441d8bc210723b1c50d315d1cc62c985f3036e55c4b6d97712919196e01080250412540a241c61f0d3110fe0f981ad25d9021e32487310db10216598808705aa021482a440f891210fa127c04b090507be3269462810b07bc04382d52112093c04382d50cb601448f3848f04e22c0c142832f068e42148499005210605a43c4908d05760acc79d9069039200b44fb80591002205c042818b084614ac207463586fa3cc21fbc7892119093e0f7808705b60b54598824e84f3122407a424fa0aa0d3c84497051f2d07be04382db05aa2cc413c81ef20aa0d3c7cb8df5211907be04382d516620fdc82a40bd849e02f402b81ee87ef09e404382d5211a0fdc04382db05aa1af4515864f091e00c431f804929e62c0c1978347210a40148499083039214b40b487630da25ff21fbc279010e0b541fb8f3b2c4e42321fbcb31010e0b5482a427987de021c16d82d5166209e4211842d085218d41fb9055069e1fb418a826900863c9a3f6c2b71e7518d682a804d2aa60d547cb8f3b2116055407a80ef0916005400e80ad034a078492744a38b26493a1fbc08705aa401404382d51662415404382d50d7a0fdc471863487ef021c16a83572126021c16a9085068e14b401d8279085210b431f808705b60b5435e8f971e76422c84181550d4a2e7c23083f684f3021c16d82d5166209e482a8f9700920c54581834f0c69113e14c83f484f3021c5988279005200c416a90551e762c0c15b863484f3021c16d82d5166209e432f87ec84f3021c16d82d5166209e422787ec84f30a14251808705b60b5459882790fdb41547cb906900920abc5818635a10a1e2484944a38c7e213444f8854889f0a141fa808705b60b545988f3b20aa3e5c7fa80431b610fd632f842d006218fcc5088970d963c42043c63520ea113c83b863f09462cc482986bd069e238c3f682b705723ce4516907120f6021c51583f51bd11fb6840834f04d20c54135800b001e01340218f950c26185c32790031e7211b483d852d120e1fb414c828320cd1fb668c92571a390fd6482900300920fd231acb3120a6113c83b863f0946108c31a86bd145a28ac0248b03210253cc32788588fc700ec3f1463591460d5401d9002889f128c2118b3120a6196c02891e704e20a14197889b20ea201479c9627056241ec83890670c6a1c8432f868512062c0c1a387ed109642048398745089d201644d90751662414c02888051606420244dcb3120a6014432d834f04e12016598905323ce2014598905300a2196c138832f23ce0a14251842300b2226c801802d0392021440089f7068e41ca4fbc16913ed226e59890530cb6123a1fac89b07e9228e1aa83572006420445187e2920f0cec194907291470d5c8408347069e41cc3529074894735f479c8b3120a61af4516907114560124251962f23ce09a483d907706aa0d3c21682ab200641d40f281c916ed128e59890530d7a28b4515804920e22c0c840863d1afa3ce4451848f06aa193c32d907b20ee0fd445089071bd2128a1fac031085a0fd4c3d852b08c2069400e91e891470a1459890530d7a28b45158049160642046be8f39200600b4043907723d6103c248852b14320cbc1a3834f20e641d40b481c90316205c4fb8805a0ce0acc42c4087805a0a1459890530d7a28b4515804920e22c0c840863d1b9622844518907100a37a483a81c90d4a021c839842d068e41ec6fac64f29e537a614282af0572419c83d865f085a1c843424dcb805a2cc482986bd145a28ac0248b03210218f43f187e5085a1b4483d864f057209c483a832f068e07243b190729afb2cc482980432c4e41ec58190811afa0adc2514db1829252ca6bec04316064204b13907b04d20d3c2514b3185be0b648384a2f82d258b2043c085010e015c09494b31fe5238e32c94f311bf28b4515489f913623941f986cb0d091cee3f688968d4f1a9c07180e915051a9e54980df1695128e3c49074831b430ca4590ba81772e7c07a80bb0c8619540c6848f00a2010c25182d3200641dc79c81370d4e42042968aff0a82164436f861d0e7609841a7869910b241d239dc73b01d22ba43ac8b2c8e772a943ac8ab68d4f19546be44a381ea02ec3218b9f0caa128c6be8fa88d235ca436f44a381ea02ec321818d00863c9c0288f9f173e) (ReplayFast.packedGroup 6 0x282c4be87a7259217d429585e308c2171c1e38203143606dcc68822d01f64f1c3ab8951016a25829e3c96f2777134418f539f8eae1eca44dc37711354bce3bc92f323e94cbe36c9652843b07cc10e52f9810a423a919c0e31fd9475645b893d2f8d412632b968a882f0a0c17a40b58af613442fe88f3112a23a490e91c111ce22f429793c70f6a1ecc01d85ab0b4e1e743cd863f2c6e02d4b0a84ab082e53ba823c175273d404e0e28a069f871e64c034ef3a65e23a24e6c2032b0107160e292fe8cb7173c97c41c5939a07142e78a1b0b0a196c26785f911d248748f08ef32ff6173c0fc899d25f229d2779ca1b038a4edc32d89cd0b9e161426785f911d248747e190132cda3bcc4c75013a08e3f0e2e78585099e17e447491e103f2404c4ce820f0bc2173c2c284cf0bf223ac457946314c219fc7e181c90f49404e2e785850bf223a4769d21d2ff527360e294550cb6286c9db81c51da607142e78a1b0b0a196c26785f911d247844e64ed38b9e161426785f911d20fa48238ed32025411e2e78585099e17e447491e103f220e45355013a802298a4e6c5930b9e07e41078175287d26d63d094368cb7273402a41c5944e273402a89cd276e0df450d8013004a008400d81c5136a196c2c6901313661f4c4df83e92cae1d3c2ee858f0bda14940128021138a592c3bc94450412252411c88f50c1256c43c689b109fa57ea809ca37038a0fa451193c92cae3d460ba874f283126d62f3823f204626d453a81f90bb61f4c53b86e9288a381c4a4894b14c622bc46189192c2e4e4c57f91d514bd196e1f4899112e24f24b2b81f902ea1d3c4ce93b90bb648ca0e2d3b71436196c809879f0eae07144b893b9126a48a4a1b87d313410716295862b0c32404c3b487570f3e15fc4e693b71436189c3108ee1208e1f4c38889c50dd23d440e293af218a08e44d1504791961f4c4e25013802614ac012865b033e27349db8a1b137e26740bf90132ca25dbc530867f09964eec823850514d5404e50d896f09a61f4c540ca1b0c4e18843888a810dd2404c30390488cb7196c2ea85d3137d196e51b852b0c5618649db8769139a286c32d87d30eae08fc50d86270c421c444e286e92189196e3ab879f0c56165c28d85ed06fa189c0fc93b91cce24d491494370fa61eb453697710bbe06dc32d54238db2125a4e6d44b139a4edc50d92ff2846515c4ce85cf03f216141f49401270e61344c8874f11d24784769820f131e05d4ad45457a8ae208aa31c17502fe3ac453a545791d2173ca3194571de5518e8f081f907d20fb4283821101aa1ae424c86bd0bc248748f081f9041e05fcab38a749de7173c47491e1243a239c2c2837d0bce0fa4313802114d61e7c9c394012a564e0c3a787b714c603540ba85410b22297420a83e1059e0b84a4882db1de61e140e288d4a8af173c47491e103f26032769d21d23c2173c0fc879f2a5662043db846d07c63b4a4e6d2ff28964edc3e89457147a004c012802100364d544e65457a76e62aca2b544ba896289aa2bd44b2846289aa2aca37276250045115453878257a2a25c7d5276d209e4da8aff14be01ec413500d82fe4032a21ca730eae29f2501c75714c127f650d86270c42427480a87d30e2243141f090ab066627f43748a02a87f0fa42a0874f270e28daa19c79f28531d5c9ae53f3845e06dc9f94a6588a62992a13c22f036e4acaa11ca1b00260094010801b2d322584a0fc4d1051550662ed93831066250491c53f3879255d29f4c22f2ae945ee8bd8607217d399e3cf85e708a6399a9d0c5ed27414f6e1d591c4a70b0dac03d9384a7af114c26085d9107203a4a25534f87d2004c1f68021269d4f3e47491e1278707e441c53b18bc2593a9d0c1b7273b165cbb85371846e233a9b6c50f046e3cca9b5d3c92aa6595a9b4c5f504894d763da921d26e14d1e1f4801307da00842ef84fd268d475626985890cfe10548ea534f8bbe140c9a3c0ef09314a360fc85cf251a4ca606f9328a03b15ec9f9501b933a01ec53042bb8576406c19a833920394d0619e9094a6730ef4af45335949e09044b3533180260094010801b13991f063d086e90f814c86479889511ce21e40fc83ab070a0b4c1e952ff80260094010801b2d314bde3a785fea5db07cc924932ca5b309140b352c98be6080ca8141398b0a05d409c52c78b0a04e2811c5dd2c9d3c762c98f1c8577406c8118333066e43c2137c2bb04dd08368f0820c9f87160c9b446f59676343c07e8e9e8de73ec47e182d91fc51836379860d0de94a6eacc94b2887f16341b3843ea52b59dc1054b31835a2cc293cc15701e92cbe07480df165d49aec6388e890b70ecc42d82c8a4bf47fc92a47e3809a0d5413446378c6e10b43f15247904605f4a53523d868e0e34b59521f83323ac28f7c4e70515475e2be867f2fa94756a429338a37304b479351b39f9e3ec41688fc2a3474934c34518f86e641fa8c5d3dd0eae50a283fc199258d41ee2e787a126ce48acae747f7af4615249ed455bac4e3cf2232c5e70982105428d85d107e21fdc46a855b116622944618464a0ef16249bd5073ac1e4102838c3bd0cdf08d42f9811331e655f4abb90670b7a08042b2857500da187433782cf05f1419e11a811331e655f417982fb04024ec2829c25704aa044c1de82f29fe708dcc794fa7882a)))) (q (q (ReplayFast.packedGroup 6 0x1fac70588e723be491465e941f2ad20c3c6fd8df100aa13b4c5847ef8e1e63aa0c5cb9b03f2173c50e8a21118632f41d4892907a223ec47388e923be478490d9477249608440d881b3017200cc3f7881906c6062a461c8c327e6382a461c5cf27dd22ae57f879f118622ac5cd93c70792600a455c79f1186375c2e685872f4623a48f08c3f03f222ac10848c38226287c51183bd046a55f43378c3f272207c404c815b142203b46f847c787921c3c09298eb0f8e53e2455c8230b9e23a44798895243a38243cf87b706d60b841eb48278e1e06dc1e4812531d608b42b893d88fd71e84990476ba4ea32f22ffc2370a0a59f21dcc8e923c2037ca9541bf8af622aa05ac1a5004e06e48ce407d946e4bfc50d80b5037e01f40f988fb11d247842e78a0b042203542fa821702ce091c47391df077248743f085ff1072285a2ffc3e927621ae451186bd273d046e17e811a89770dd4c7c43b9842e4da40ae8167130e5c6c4b1407d946e06fc50592ff00fa0ee44fa897d107a288a1dcc0b525fe176c0df807d077207cc1f493c92cae05d43a7820f105a23d493785ff12f90ee610b92d914a501f65138a1b016a4bfc0df892712c228dc2ed84bb142e249c51b934f00fa249c9a7862b0c32408c3b484d3268e5dbc5118a130eae209a0dfc0b525fe286c0df876b0fd60ee44b88a3703e608ec4c5977513de23ec47491e107d2470c96f8799262a230c53b498baeea179c53c8a7b13f2176c3cc96610eb229c47b08edb276224d453288da92e34bfc0df8a270b0a28dc3b580b503e6085c50d862b0042186400d812712c203f4b068a1727621da4511875712c2004c01080ef01be3dfa3f5d01307361dac3e892ff0fd602d450d977507d227bc03e91c3099e288c43288c38b2647323f5c1bf144d1dae05a901325fe06fc4be8a27035a54441cd89ee8c43173c923453d82ee1faa0dfd0130c5618643b581be84bf03f4c54825f0aae53920e2c5db1c0d06fe51b87d3143602d40e2853d0eae006c10b80210faa594409385950bda189c31586210c321e0438881bf047e4e4c7fe90c511861b5c07e90c30d8e25aa29ec3e92cae288a0e2c3e92cae288c51b80b525fe286c0e283e92cae08fc009862b004a1d5c1dc81a506521f544fe43b98736404a0e2c3e92cae004c012819f038a262c2e38a5f02fe480480a824112c907161f49657077207143ea8bc7002600940cf94432ede19fc265853d14c626440d68967145a2bfa4b3c6270c324cba29ec757133a05fc29e900f048225ba0e2c01307d2595c012819f07960fb43138619038a25c42ef87d52ede263c4b384bf2845263e4ce8a7d02fe19fc826497180260fa4b2b8025033e263c0bf9201266a40524b3c01307d2595c012819f2ede209c4cc81ad02fe4ed4822842d2099209e33f917a838b0fa4b2b87d514e65dbc33f81c487730fa4b2b8bc70772288c260801307d2595c012819f07e25354859904501c209040bf8954877311840098025033e0fa4413875707e20ee44ce82412019209e23086270c3229d44c8882704821f5436b94432ede4aea3b5c39b0ed5230e53386e914d914f62669458838b132c8bd41c381be050a05ac1c5140e070c05a43b9933a25bc4df8a7514d6298480d84c7082a0fc46d841c3a6ca286c998853d12ce269c2b28203273a2e7c3e983b92b0203eca2a897103864e4c02a89c515022684461898a938b27144d788c38dd2230a540ca3d0dd2230c6e58a5e92e3004c012819f143626744b789bf14fa29d4269817f1501070e02a93a1134225544b8898f0dd2134c2ed81c2a743004c0128021003628f4b4c8dcb14452e7e5cf8a0aa73b4cc429e89a731e54d965cf87d514152e7e5cf853d27392e7e998853d12ce269c2ba82030c4e18641e387a7296208a496487cf0bbe1b5cc7982ef173d269e4d3939d0f4e4d929cec97d146e28f41b5858d07d2004c012802100365a642a692f32f16288a4b3d33112ce1e9c94493658c064b224fac36b12f9269e11c8a0a92cf4cc42f997710c0a269a461c415284a252c46184ad215e10642658967269e25aa4d3d269266114f699885f3036e14f49ce80b5816a289a29ed3310a7a02d41e38f4d144d14f699881b7016a17cc0e286270c32291c2cb96b12bea4e82136c8c112923e9a05ad331016a14f4136459186be4d9229ed665202509b6809826d28c64fb4136c3b904da50842b2945486b7493c1ad853c84db1644009801b134e08d405683b9040618644fa82eb04da0e6c1ef8271057927d61cd83e9002618ac0129775065206741cc85b50a8509b6009801b015a188430c826c934f49ec2b294550736269a136c69913c209b447849a78c5618643b485850026009419498652cb2613c13882bb13ea25d49f489a68b23404c101957d28ae1d3c1f48013004a008400d947f0b22512aa3fd45728c7288c3ab8a36a8af404c9f6859128ab0e6ca1f544ba4ae15040ba969912c23cac50b543f87d2004c012819d2eea15029f6c97d144616144d693e982fe4fb205ac0b526614f1e0db93e8816b404c05a980294071e64a8045c79406297a05ac9ad016a1e9c96485c70b0a17ec47493c7243a22cc50d8a3712fa288cc6893b112c2285c2689812a78f17d40e08951878e080cb4f857524ed02d63d392c90b8e16142fd88e9238202d49618a36816b) (q (ReplayFast.packedGroup 6 0x148c2948a7983ba067a2afc55d0abd29de16a848f1f0929d6a48963d05a64482539d491228129b653682dd05c20b4c8694a6d94d63edc1688fc894d70b5416f8faa94cf47acbad924e94cb0cfcc714a6386d2324a3b7c6510edd0e261c482ba94c313647f443979b660fc46ce4395872e0e5252fd14b1fa528be8d98a2f21b20b4c8684a2f85ba0b5c88846438c866372516d05b20aa0f3482c4a1ba456509250cc7572fa1070e18381c28aa70eb42a94a17846a572a018c031314127ce01889f290eb174c43a44058bae1012503c09100e1116e11d845a825f160409749fd8b1e62fa2e5c5cb203927164e2923c93f30cec51740878d52021a4fac14d2b8919b62c0866c938b0d1cc3e49a78e8e4eaa4cec5cf2c31117eb2a807c81a3034422f4991ac7601f24c7d37d00f9261e375982892c71624a364929898259fa471c5e129510f962f4979480130f9400448c38afe533a412c57f104922ae2f3977c9107131479148758afe4b9242cc5e1143120ee2eb98208e1716248cc469f8b1a51a22e8c5d12a251a5e05395a28ccb1774bd4466186aa01340ce44198f7a4a7c20c455b89ba3dd224ec5d9093a16a42d388832ad112762ec80e108ea5fbc45b85ab127a1eda235c0e10bae478490e9569041616ac1eac17513fd0cb60fe85cd2e010cae0db960527210a5601f94b2851f00fc06296308517241441d426785be0b847c8407980f2099c14a905084cf0a4414788e2849b17849c4405187c201441de906680a30934145805107b60fd416786af01ea099c8289069052b0a6c836426784ce4154147905884cf0a1c144914105c63f3a126c05105160a1448291e706560ef483383f50b7a0b3c014804304ce1abc35a824d2a621992126c29903ca1a7c30e828523ce241442c873f2d56108c126829520da0a9c79b4295a202441481291090a5a5cda126c0f5068e0a148f38905049a156c34b870b0e8a0a5489e91411f9e450c89d863d08d61984a774295852a3cea028c28b093a17841d183bd03760fd42de82cf0c2a1874312832d07aa0144021829910ea21668bf82988e17451414a8f648d2f44c414a8f5c8ab70a3c148855a85330a6434b91a105520a9c7ab469785323d4c88082ab22150a6634b829905220a4c7b542998d2e3d7c14c913e8d2f0a3c14b82951ec50a3634b828d21da0a3c14b90dc8d2f1a5c42c829b0546441a34bd0c9218e0aa4865428d850e0a347ca449d893a0ef42dec25703760fd4764801b023e472a24ec5bd05160a148f2800d059e185430e86af093e127445591e7008a23c439f86968b7b0a2c14291e5018a3dc47bb86150c3a0ef483380ef009600fc024849711e21cfc34a44678be617142b5822681f31abc07c43f584ae003401080cb23950cae13582690c2a0034167428b85160ef40dd85bd0196047c76483e106560afc02182c286570ef42de80cb03760b3c312832d077a16f40928113019606ec08f8ec9059e185431286af051618741fa867507c2119c1d182611e8e5b7c385832b057a1d3c3e8873f007e50d461d88c31252172c4b14929956631f407184c71251258eb5785872b9a23a4475921d11ea258cc0c923918b1258eaab878c91872d545a88b45319a2d22385c26106b9119e1d18261057e19d415e8045007e01ccb6f8f4706561cfcc2d870b0e9e119c4618b9688cf119c4b18df30b0e208c47588f50f1a37bc6f08559319d258e5968b29270e2c32233c0e91f42119c7d2470b83761c2a233c4671f3d230e46186a71251230eb818a9909b22f221fecf8b1f1e0cd47c443f587460dc43ea832b84c25b7cbb3428b8b7a032c16786af077a06ec08f8ec905de0a2c0dd861d0c2a0f843ea832b0d2a0fd2145c5bd01960b3c357861d0c2a0ef40dd811f1d92044c09282ef23ca258c1f088c30fa20cac1fa873f0d32344c14583fd131e21d6024985a851721d45708c211a7e35a46ad84dd051521d66a0887515ae2a8c56d81f9142121d643a8986931f18940dd98ed13175c8c3854987983234ec6aa941f1aad21d623080e310a31b44c364405898e10121fac85107e90cae3128615065e0cac135972905750fd685e90c107ea4242428c3e100520f2c428887520d24214846866110ae2134421863b20aa1e24482909290eb0b7c17083f520c201247d143f585c20b7c43a90511f22012c01f8f3507ea417243ac051008601247cf8f9307ea3c9a428c02920de423c85390bb0cc262544268851108621d431d836f20c6010cb9248c381960b3c357861d0c2a044c09282ef0d2a230c4b8d5ff0e2f25c438b871b217525c684787152119230e56f8d671abe230a4b1c5bd01960b3c357861d0c2a0ef40dd811f1d920494c49811305de47940db95e912e216dc4b185630f9a25841f081e5007e011424f85130e821f5a4b8c1b712c21a624b1c3e103d125862cc809f03cd24a67ea8fb505be3fb22dec3bd0be608a42db85bd0b86576c17d48c3983e359c5be928d1a7922ae1fe849e90330cdc9a047eb99c21d5c66e47bfa51215d492e418b8b9e07e43f5818b15fe1efc65e83a9125223ec1e988e711d2477c8f091a928ed1efe3f5818b15fe07e42e788191c161e841d587bf216920663f5818b15fe2e6ca0f88271bf51fae41188e723be491465e87eb115638223f5c82311e622541b583d70b9e23a48f081f90422) (ReplayFast.packedGroup 6 0x5fe449d4d5789be1b1c0854d5588aa4d826a7c3772bb2079269ec5cf216a484c18f81f11a79350647588f511d247042c185c9085a1e32351c79d0d461eda69ec0fb278134ee4749882992f50f498b872698fb09044674c438bb65fb2615c7a70731307e53690df222e0b5c7eb4c19ab7e09a25e4c5d30f320dac3bc9376973f038441888b9286255a25bec3d31116224c3fbd229249a1fda5bcc5db09be0384363810b2ad12d262e7935f23111bc6378973c95bf0da46084adb8de60b6c17190d095032a0456d91370662438256dc33f066a435a56bcfcd066a3f62540d14521b20ce4898409d86ea027253ec7750aaa4f4a53dc5db27a929e6b2b92712ee527e68dd966e93ef162c457926f289a10ca4f9d1dd1a5126360428fa520fa0b5c83149378bc24b5a499c655091d11d62e792d10415042e2d485ab021611d244cc1f92d2921ce3b3925890af13e49fe484d8cfe1c82425c7a70745211e27098710f49210e0fc85db30124ee2400c6810e411dc62c795a48297052c34d476f84aa095c17a473b80165102390d6d927711ac62fb8cb68d4b136c8db966c8c8b061c0be8bbc85830034a0e41d981460b0416281d90fcd1906b75974e8c6f1b8cb4241838306317a307c36703061d74821460b8c9a192c92745b1a3c223a447d45678b9e456a2aec05509ce2c121dcc3b911f514a63ab8c2a8a4f05a4019898d316d149695781e688db1d64965893f1276460447a943a88d3163c7aa44438b263d52215c7cf00a910460db8233044d0f7e49b929686df06a4a9242b58bb61e5c2da91e1243a083c35887b4854f22341e9427b81460b1213bc6c72cce59b213ac1f91ccd078e11e9488810313e49fd40398786523a01ac7130fb100b629385230ed100ae3549404800f149c2918c968003000476f80072c4e000476f8007008616ec29385230a5216c401c8efb01023ad40f18f05005600d41a782b71d7a5cb42968f01093e11b46d1833b06523bda015c0011dbe001c0f18f05005600e477d80811d6a3be4016827506aa0d1c75e8ef70d4a09ec761402d80023b7c77a80811d6a1954016427580023b7c003804304e1078e29385230cb20d5c3b8402b81023ad40038ef500023b7c2938523025204b475c8ec300be09d40f1802b12663c120f1c043056e078a015c02b1dfd09d600380811d6a3b0c13b8ebd00723bec0008edf06ae0d3c1a38f051df23bdc3528c42810302040008edf000e010c5818f051dfe0c5415b802a8103000476f800700862c0c7828eff069e00aa01cc0011dbe001c77f804327522c0c1a78f0500571e2477c400780023b7c0158ef9069e001c017c2b923f1001e77f803900023b7c0158ef9069e159c2ae93a90896020401797571e0a001c75e40819d6a00b477a40079d5e000476f802b1df20d3c9d48efb085a3bd415585230a5a18dc6a78899055e001a01ccef51d5e0aac0008edf00563be41a7804900720c54a7a828904e22c0c9d482af1e023af43198f051df63bb439086370cbe5f8c342402b9d5e000476f856b0aba0d7c0408ebd03d607240158eff056a0a9c75a804904ea00e45818b8306823c12153c2b500023b7c9d48ef51d5e04dc15a802b1dfe000476f835f01023af40e4855d0ad607ac15385671df6112c4f9842d08da2e0c78083410ede3c1215ac02b1dfe000476f83570f123c12016c2e11e0100ae75780011dbe0d7c0408ebd039215742b581eb1dea0a9c291802d1d6a00ac1598b79056a0d5c782852d23ce3bea15ac00123f23b7a040c5230a5201341aa81a480573bb402c802b1dea04dc15381c90102200415a98411dee0ccc4fb42b59dea0a9c0008edf065e0d1c4fb8ef6805b000476f864f1d5e3bd415380492c5e09c424782b3065e0d1c75e8eed1dee00b40e489f700b22004439808106060dba13ac5230ace1574225844d09125d820d1c84711421f920a5c64d088d00e6291814a806b148c294835103be068a018c42d006100be1a9876e800f1cec776400180023be429180071e0a0d4c3b640079dea0b7416f8eb51e0200d401780011df2001c1ef8ec2805f0cbc1a182891d79001e003864500023be4125884110960e941a283511dee00bc75e4035853e0a1c14e8eff1dda3c64757402fa76e27e2003c523007a00d477d84111d6900067618ef5053609d40008eed0a46001c017806304ee00fc0a98ebd00720b7c07a8f0108c212342088efd1df6191c125884711420fcc2118429015e0ad477f402f800e3bd414d8275005e3aba0a5c423085a10bc77d916d1df900be017852305be3c0420884431df63bf4323842b0496211c450880307e611a42308eb9029603d2234c0570262020a221c48d24f10a260238d9a84f7148c3f2852d08d22bfc0ac8efc84ef148c294804114f1000629180010c8e190477d8f010822001e75a82dd1de90006000884d108609d4c598029005e00e47578ebd14f63b0a000c2750512148c003884b108200049d6827b1dfe182cc59803d005e3bec2218eae80030a24291800100b262cc31d8eaf0c8e3bfc2218efa84eb0cbc19898411ded001e14488570512183c13b8ef70636001c13a42778cbe3bfc13b8f030512149c294825906520d241a58ebd1e0a021cc5a8f01108e228413a852300b6016475c8eaf0886149477d8eb508da1f92292c03f0a4a14a4060938c94f7))) (q (ReplayFast.packedGroup 6 0x378cad88de08f631de43cc8c970dd237bc2eb87b1127623d43c685891bc5220e2378779038e1d64120983318fa3ccc27c86c71bc237bc2c4867f2a4209b23e0cd390ccb1a048a98f7b053a43e2237c1c70fa631f423786c71bf111be120983318fa17743ea832f07ba1b6c3e997bf1bd90f762ee858f298e182c53c42158dd21e642eb86c708a64dd4458893508dd07661d787c0838f31f46fb8241306617743ea858f18fa1f4c79984bf09f20f740e3821503b21b2c1208c7d065e220c2ee87d530661b6c22f8f3309f2177429185ed0cca498460f83930722299e06885c48ccb41742ee85ed27921994bb997490812307cb9494c50722034494248839e6613e42ee858f3066148c2f691eb2b7e19049e484abacae18943a48af083b309043ea98330b1e31f479984f9065e148c2f684ab113640f42ba81972e965d440ec44ab842a090479984f90fa6163cc1984ab1ada3584a6f8d5289570904c1985dd18fa0cbc3ea82150db61a04255470bab7e299cb89978e89570904c1987d50d360976365971c842b09042ee87d53066163c63e87d31e6612fc27c83dd038e0cbc82e845f1d5a3a1c74a8e9d0b12105422988831a1a323410a8bf115b61b8c1db870b095603ec17c82cb1c1a1a6c6b58c190d060972706c89b06ee40f40da8b47832e02d2385c2410bba1f5479984f90fa63ab42c784bf30663a1c63e8e950ef216241ee81c711063434646821517e207cc45f88c123c223d43858d6b25aa40f256dc453082a16243bc85e9215e517446085a311ea235c38581a9113635aa441c24131e508560be836703e64cb440f91e104290f762ee87d504821f4c79984f9097e31f42c7983306fa0f745a38ada87bb31f42ee87d504820df479984f90fa660cc56d82410faa474c2c78c7d0fa63ccc25f84f9038e07e402a8e0d04821f548e9858f1e661f4c22f8c7d097e13e40e38055065e417470b867f0b125e4473d83dd17b2220c5f0505d8c365dec53c43dd86560f74c434e7b99ea220c67e4b4780aa07e45a38e0d9d1239d473d85e90f4217644dac9b508a638325a3c17d06ce07e4bfc882d168e085474c4b4784da38020e3ce471c5a390c71f8e370ef2162433f826d29be10541f288af2ff2071c5d946db8b1e1b6c3ca8a7895b732446468c6d18ae31dc4418c8083cf165c11981b703cd19162ef92d685330a3414c80432e59060e3228183168d23f60b1803f02c10e7608a84fb073a1bce1e187052b350e7647e839c85af2b6c89086f305ae43ba47ec2350e0a045427d84b911fa1704c3045ef80fa17bca815051a032574a826d08120ca0b448494fb98b26077cc604faf8a465664bd84a659f723ebc16f8a649f730cc419a8fb89f5f3ebc86b82e121c9411678482f28907185c241503d84760ddca445035abae433a819cff106763f72814c00b002a03da7cac3ed1f2912d61f583ed096a01f2812c3eb07da01f427d945e9f7f03147df4f9587d63e5403e50218eba322280ec70500fa1be280dc5e72d35406600e800f01ed3e4e7c99018a0270d048324f9589f612da77ec50d264d366e0c3930d237608520f0cf951df906960da81a483af07846cd81d6a01f3eac0628266a01b01345364ffda262438c16f91589fd30c1c8424fd5810a429a7e9d48d23953f4603e93909dfb3bf486c466f8cde044c9cd4fcb808e012415d4f199e32451a7dbc2690fc63aba239c4d707e211ca7d5c0851f6e3eac8474fbf807e03da7dbc08520f93eae168906284cf3eac133906305ba3e927d5d0552e163e5a061c03f052a030a536ca6d1f553ed6092807c9f670b848874f8d866a3e1e88c8fcb05c244ba7a9cf5305a60b6c81a4f539f0e0b547c64a759ea647ea539ca7514e53eb65bb924e9f57307c7d1cfa305c643327d1cfad05b23efa7cad64321a20b548774f939df60b548104f9185be583cb8b90729f1f0b7c7ee83311fc53e2e33a94a0866f3e2c7c79033066e44c27c7c33d066240c27c5d0d92c2240627c4c01d001e03ba7bfc0df160d3dd6b2388289ddb3bb47e84f6baa4e08427b2c00d20793d8e06291e89dc70cd47714f5d808206727abc2e121dd3d561a1903305a240a27a9c6150c2e4d6c1674f37a4a20bd2791c64f091d3c668ba82d522453c1632c94f29e0744e48af82df21d10ace15991f89e03010c1344eff85b240d277ed64122213bee816902705be405a77cd03320820b548144ef786ce05f42c692948ba3114c2e84ef587c20b12776cfe705be3eca76fc71112e12bc6160942d2ac51d0e1838af08d2b0f8c84743bb87761a543a1877f29611c36386877f30ad3b6e0cc81e48f471e8c3a387cc9d8735ac33f8d529d7b24fc418820a9d73417c8518331213121f60fc887c9d5f08ec04b81e4865b0cb46494db3830e14ca6d8c5cd2cda136ca4e4da3862621ec8cb4d2786e6164c6d8432d842e30446998d2703e6368c3cf984d270e500447388e91a6221e48f0952b270636cc02a8eaf1a520ea41968eb585a60e12757d3530fa234e26d9d84d11d649bc457874f0b0a1a9469692570bc234ac29f884716e136c6145835c9b4736c46d18d329b63344c69b8d271822324c2ed92cd126a48a4b7a8d390fa660046944da39a2634dc2c287592dfa349a6b3c5e1297512be11d80a3277a0af432782c2844312d425b86e301f608842574d5facda) (q (ReplayFast.packedGroup 6 0x27367048641a43a478403b44199e722bfa110c1fd0f420ebc110425f84be307c6cc87d5272619042ef87d3197a49ec4e6856501f649cc3048aff09d63824705953d0f32379402a8d211bf5097e60f8d990faa4e4c2ef87d318fa585c2cb8aff0c1213ac12f8c85190e32246348c7b1bde1e643bc80fd0831097e57f8e0b1c1207cc02a825f1bf531f663e8c3e9bdf1b8c374967518f531f6320839b18f937862ed875926b9366660f87d51b3136d62ed83090eb262626cccc3f00aa307c11c8cbd183e1f4c70481f3183e090457f8e0b1af31e6468d443f887e2faa12fc4d304bd19063208dc69ab303ec9fc4d238b2e08fc46280548c83307c3208c978faa015221fc43f1b6931f67048b9b087e35e2320cc3f183e31f432083db1a4638242ed97f7127e20c47058d5927ba2bfc64b85ff822617fa6b5d7f7300a1ee26b0c4cb303d35361de987e9a4b1f4c7054d23928e4874bfb8e089a431ba420c4d1b8bb62484bfb4c97875e32f263ec7d3183f118460ccaf11c092eb6b6a8cbc95e302dc61f48e191c2613256dc1bb291a08aa3b5c5cf2a5105e606f90e6816f02dc0c580b702f21f44c62893f0ed505e605b817915fe27de2e788fb11c323a43f3d1e11ab105e605b817931561f9a0bcc179031602da441c137210905e605b81791736208c474921d0ed7173c02a97fb1c1105e63e880b71be22e6c411876b11d247843f3888302f22bfa458c82311d247840bcc1f902f1220e28388c700fa414c11a9391107f044c47e47e7997a4d54705476b874e0ef43b547b1a43a11ba320c7a10f3e3aa218fd3b33171062e0c58dd6816f30fc05b8dc6821306dc759883e81a703ac22c82070212034a05bc641016e1ec418f4657860e280218fc5f51bae32f49338f110786195c57f8125063d1f7636998c2863f03ec18f84d11bf51f061b183d68f63190405b82170bea375c395969f0ac615d43ba8e090b0a23ec0b388eb2a0e091c47a8175251e35e425d811b1a611cae70593031c111c2eb878054816f02dc32044bd897a01f205bc70b1c1623ec474921d0fa202dc1cd8e092df22922388c4550e1e51acc2b470b9c121e6496f839b1af11bf68d1893e8cfb141c78d453d82f614f2320c641173619f46e385f51c1230fc6eb882311da246437e8203078649dc2ba870b00aa1f743e3925d1bf61b8c395470b8aea4e3c3ed46fd9bae17d4122816719791b6e08995170d7f03ac9a5467d8736371a33dcde52f9e37ea332d0b50b565fda320cc3f173638242038d7881af0c1c06f8fce80eb0dac94b888f24de23d4446921d23c2176c3cf83df0ea2492ca9587b702f605dc06b86bf0c821d54b5a85590ef601d443346418cf619dc212d3bf00ea06bc4334395a52e2244408888f24de0c3c03d83952532072c0a389f70cfa06ac0d7817b0849168636483070d29149e18380df1fad12ae2d185a088df07e48cb85db27724e0ca9593110a4d05a60b48bac887750941b59309129d10161e8859127050f768ea8404872b01ec47083d6854307e40e3c79f142101b612098330b1e177463e83dd00da0d6c38540b185d629b2036c5dd0b1e02c48ed82412b32056c1ca98330faa0f7433281c71e6613e43e98c7d0a4617b436e8a6d01a20a841cd806c8543003c0069893022657c2058c241306631f4ba4839507ba19943e982a10dfa02c403291d106b25d32150c24130661f4c79984f90cca0f7463e9749072a1f540e3835900db177436d869b0b1e148c2f694c530ca5d34150806d11e2348c69084ab1a350e56bb9846f0326163c21d82411e6613e43e985dd0faa31f4c198a790c261854388861b0c2e493c02783dd08be148c2f6878100da043c17b815b05f603441ca8f70895756c4696446f8b1e177463e8241306629e43ca86170c2a493cbb9804f0cca3ccc27c87d30a4617b457887ad24c20e4c536443b84823ccc27c87d30bba31f4c198a790c26163c30b924f2ee60f7437e843b0f0247421eec5dd0faa09043e9845f1e6613e463e858f3066148c2f683e12ed20f741ad846f09565dcc53c81930c2e182c77a808d057e1ec4aaa82012af912ae1ad87672e8e19aa237c3dd27920d64b2b435ba3d60d6a1eec241306631f42c785dd07c21f541ee846f2e9219943e98f3309f2148c2f684ab057e19043d8816b03391ec63f386710f0119062c785dd08de5d2429185ed0c2e189453c94b715e112ae1208f33306631f42c785dd07c21f541ee846f2e92199427c85230bda47ac25586408ccb31f41209833245e1ec4120858f1e6617743ea87d3306631f491783dd0db6071c27c870b11060d7c7dc86651b7a36a46dd86c70f8119961ee85dd0db601546bf858f0bba1c2c79984bf0cca56c4a228d992ff22522332cd1b1b421b1c3324883848260cc2c785dd18fa48bc38587d507ba071c44189fb1a41220e120983318fa1f4c2ee87d51e6613e40e3922f0db60f742c7870b054217a425f88831b4e35346cc8da10ef21e6413686e9082a61ba2d0c5a128b9220e120983318fa1f4c2ee87d51e6613e40e3922f0db60f742c7870b054235dc2c795b129be3672150cdaf2ade36f46d48d9f1b763494363858922d243e414d82a108b91ec6120983318fa1f541ee837704f647ac9b5446fab7e516a0e3c7d500aa220c0e3846f0eb2090479984f9097e31f4c1987b10cfe) (ReplayFast.packedGroup 6 0x1de42ed96cb01be0c0c446888f0876478490e88f524de084410598432d6a07d40fb817b0d861974212422588322e6a0f1cb9b087e078c1128e0515e22f9403a80b1089a0f0c10192770aca06a42b988fb11d623d4a9e96b524de219c1b588f3112a23a48f088e70bca20e408d83d70b4a34c418188d515fe109c34b8de4844b078c05889510315078e0f184a9197a02c410641e389522bfc0588bbd1cca337457881e3230501d603a8054828b1a0413b407580ea156c0a2843f044a499465e42258162249c57f830f044a2bfc0f98e09079e20bc41988b7123225042ed8d1b0d92169c3d9979b0f1237c4bee872909ca134c371867a879f176c1844225861e0f5c44691e1243a0c8c70441458ab610fc03a822515fe371c18780b10aaa1ff465e8e0b0792209c03e814507ae0d7c50f942a828b08cc2cb84110b6e182425f987f01f6223444891e11022051403981e702ea4e0c70442258162155445a8dc72c2e37c42ec823d0b2e07e44838cbd036e4fcc08993c708be54f411283a70b6e07fc99983cf06be287cb2e43cf879e222c447922911ea1d349438e84920f585c6f8823d0616326c4f289e327e659c408998a51aca357425f825e916b02c42aa8cbd014608f42cb81b70226079ca3d822502b60dd40ff95d28aab07cc4938aff061e371c1d487fd307659ac1e98e0b1bf603ec446870f23c260442aa47f983e60ea4995455b887e01d40588c190ff222d457f830f01c2062c702855b01f646ac65e48b58162062c7888cbc8ff330640f98e0524d623ea3d8c3c720911556ab48df089ab24e4b6644a981620914058815d19790fee0fc94d684bf1e842f489b4838f08dc944856524e501d603a8b9a82574a5c99e8b7880eb0154704843f06d602c426a81c715fe083494b888d23c22de412f812b00e90c8e2ed866482570dac94b888d23c22de46f885db0fb20f1c3d3836b252e223c93788f50406224440888af111a478444588bd061e1f1c6fd84d3038a37942ca84fd06461dd42ac855514fa4974433812b0dc608442d484a88647288c50f836b0b1a1e44b5a874f2df219d419183fb00e663fa03ac1c715fe371c5108a1d00e9071e0e387d88c6f382cc6b8cbc8833371cc648e0a838f18dc44c83c51fe6176c1b5858d1442287465e81f30f6237c43638dfb038e131422987f91a6237942ca850b014e106433a956d0dc652c42b88775088e22d4b5a4899878a13e438796730ae252c23fcc7b11be21b1c31b8ff3197a07cc9eb47b18c6e3fcc65e81ad03e6176c1b585052d9a222c446888f23be478493793f904221fe443346379b8e5ddc65e82372ce20f240898dfb0bfe08acb3e82291be215d428585c30f9a18dc6f244d581621f82226c0b10317371c0c58e04887f02c46eb4419889a11242b8841307de615c37191bc87f71134224857107f648fcc2b4395a3c221ec3d8430d89ca09b445781c484bf37c457f80b10486275c4ec939319ce13941ca420d842e090c0b341c7835a310c0bd81770bd6176c1b5830b0d020f5c445888d111e477c90e88f527f253a4b5a80ff02021d543a8854f0ef61a8c9df41c58b1a01ec96e4103a5de5b32058cc3f0162040c0e39665197902c612f8df1016207cc20c825f1be2040c05881c50ec6379426a9609139a23a20e2c103038e599465e825f016207141068df0838b02c412f8103047607cc6f885d9038a17f447491e1042203a46f841c58986136c18681c51d350c3626d84d51d01083657f988303c7083447440b1887e0f84081830d1132381405889071c1102c6704825f0dba015412f8df10da2040c70a80b12e661a6c7db915322d243e414d8d308163097c0818e1508be165c0f1889b095e5da47b291e9036a06e4013845b009a02c2483c25f1be22bfc36e86d1145522661cd81c690a306e40f6430d847e38120e3cdc7061a040c0e389f731562bfa339c1951d5d0c36186843f8faa3812186c0551b8e097c6f8843f15fe040c0e3830d04be37c40818e09199e0494ab8430d89be03840fc81b70bb20c343e98ea90d8e55ac109817507c2584a186c1f9061a241c3b5430d89be03840fc82310bb23a947518a6f14e2514c363966d03fe0804ab5893d042624640ba8d4f061a358a21fc1c73156040a1f2cf752a55071e704825f190e37c40e38dc6838b0294bac4103987e307c3ea8c1f04be37c40e2823902062bfc07083e51d4e37c436e885087cb097c08181c5183e08e457f8df101c242c2081c899020607165cd8e0900aa071457f825f093a37c20e2c3e5183e097c6f881c51a06340467386c70482474c2d9850b1be24c6c6828dfa838b307c12f83e5175a09047058055038a37ec27c811711fa058407b86731bc907161208df1098a0714741850b0dba10fc85b41c583e617ac0e24d05898a39e25d6c7d3183d10fe36886cb1d4d0f9660f87d30482226412f8df1087e0f946fd84f900aa37c426b8e090d8e39e21f2c3e51a06490468043e58b1606b402a877907c910fe7548d05073610fa44ccc1f0faa307c5d68e0904be37c469288992ce2371c12f8df100aa333e0fc85e90bb2381c6fd4bad975a2e6a44ccaff1132371a5d6cccf175a371a667cd25183d226644c8054990f07cc0fc8cce98fb045c8f282f8983f307c61f4c7b8c8223a224ec6c709be127260fcb9b1c0a208c474825f1be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16341b585dd0b1e32cc0f981ad1ee6310c5028dc3074e05d4363977310e61d3c3b280dd0eea51c431b860706a61c72743c4251d0e5ddc6514e87884a35ba10fc055043e08dc545821f046e2c1426a821f046e39ec57c836b0cfe38fc4168e870e424f849c14e87846e2bd210fc21f1d0e2e8274dd28717993a1e26a8e819b9a5ddc661421f89aa087c5c88b5b060a0a9a10fce7b1d02087c65b4e8186d619fc71f98369cf70dac758925702ea1d3c53d977e9c7f23d4a9b93e10f1d0f561ea924a89ab0f2c26a87d89bf72a4c54a8215153d1aee5448a9f15220d8c83b4693a7524daa26ac3cb09aa090c1908e3e89ab08dcbf280550d261aec6618df7174207cc1b584d48d7701543d383c5113203440f886bb1bf62e5a35dc3c50f4e226406885c103e201f42ed80550bba163c1b5858d1cf606b462181752ee621cc3a787650d76135450a46bb8e1a1e9c91f84ad0c621dd416686bb01b939ee02a823717372e6c65c4d998bba163c26597f88d2738ac02a85dd0b1e1c3444c8def0d263a046cc8ba11c0239ec6f54d999bde22642828d9917322e5433f84cb060a45326ccc1f306d606b462181752ee61d3c6cc96cc9d0b1c343d3923f095a18c43ba982b0d7a0372740c5dd0b1e2d6c65d8cb71cf70dac33f84cb082a258cc1b442586d61d64212817d0b5629ec6218925287139e6ba393c881a3177429185ed0b8a034471d83989ccb121cb2b44c7898e617271fc2030bba148c2f687a70f8e0e942e280d1091638ee1a4834b2ee538ae3b3983086430f0c10185dd0f4e4b24c7283209c271e7c0fc8d1a86430f0c10185dd0b1e148c2f687a7074a17146f2845927be523c0c983209c1b48a4c454b79a7e61f62047c203011d0c8619093c4819b044c5bc80cc9c0f08f47a54dfb8d8e26426f7ceb106b2495a6f2c19b04993666446921d149107d642184c703e935a6099888c9ab3049438284f72b352e7e41b8d589127038426f85d9252e223444991e1173d35962ed81f3075a47f43cc874f2ee605d47ac4b9f973e513c1054d63a3c2487410793e10f6526462ed80e901b620e23eec74f31d2083a153c3a9311a0a9a322c5050bba148c22a86452f26081435f9451063104ce2ed91e1243a04cc4ff4525a78a14922a8d1df143a154490d441b88b23ac41fc84ff0322106a305c703078a1dbc3be870d13221e9c2f085070fba60ac3a0860b2541130622984c08a4b06dc11792310a4927de30c862b13ed0c268f083089abb498c3e64d578752490a692d78d2d79306608983c9045216dc066487d8bb621f2460d4c90632191245fc33521051d7e8f0921d257a1ed23a9c74f24151306260940c88ef1b440748a1107fe16a423b472b832e09322c5ccad0ace2da2256c63730ad0d863958cbc83eb1d3cc2e41cfaf56082a073c5dd040617cc5728afb15f22bf4545895b12be05f41b0858b08a6105460c83a7039e03eca0684ad117e230437586ed23c229ec937890904161d7c3a981cb03ee07d407397f2993f139494141cf8bba50848ca81a90ee2073c3a78a7b103d12b63cc84ad312222fc40e8c9f039e1564a2e4d05a3c248748f895689a07176c6dd8c9b1b51339e10183c319cd3406c418f2b1e72340447481750b560fbc90e96790f69340607091873105339ec72948e999f473ca014c9f8a4616a422882b50b89326e0708d572d29321e2db81f1256d3066b448c18983f496c06992e09833488c1e885590a924c3a5d6c22f1c252e6e320977e896f12dc03e46db9d623d4492b41bd8bc2044c06983c31f2a50848ca81bd16f2009c8ed86da96f3095412b82f295e347fc36c4a718b2e29c209fd047027d29c628793510c1129be27b959c944301f40874a1f8e0a051a50ec5e729350dbe1b789b493f303ec0d493f093b303844ec49f7a03a0fb4a86807c93cb011439e849e93c72a24548879930f127664fc820a93af035435c46a18dd61bb43504931a7762e6248aca9f27762f8a3b9cdf907e237b2202c1b9011607b2191c947129e478444a8404828f13ac3b941038baa051a05ec30f0d92037c19197f70206346c20f880d122a24f40c3885f05d25f7415180bc8cdb13942698b952a3e2e6220fc0df1d7a5fda0a3c931083e19b205ec0df0e5e070c05e8146939b04948d54533aa8214ca081c1032fed26d610183c324ed24e68ef9476882308cc2cb83c9082216dc30484bf30fe03ec413807d0fde50ac0ca835f03ce0f5c039979f11212106119938a817b17542d581f50f6e24fc49e883110be082c17382e9030a02f4420863a8977158c2ba84ba920f1e7ca9182e10f6d22de2b1809c916b0c3c02a409d832a0272433c4d314511286228849885930b24250824a90af4a5c4468323a3c24874191482f822a3f423f7c3c90cf606ec03e8fd28cf70f243f781250aea08aa245c3c704060e6223fc47f09161712011c2590022008c129819f06b918de387807d247d156eb478abe8aab4b3c3d944a987a63b4c446446d865a35a2226c32d193d10fe0c39584883338ac7208e2b1c5238ac2658e3a821b38fc716810d1c6d0896228870f10ad0486a708121004d078e03a81e30f9e2e6c21f822506d618dc7044225973610fc0f182250832382221dc6070e8110667f98aff1c16288450e8418844b089421f44258bb605f4236441986d6163497987550ea2) (q (ReplayFast.packedGroup 6 0x5d44478f792ee5064e5d080d1afca135400880d103ea064c15a8d65319232ca15acdcf2eee33120c9c58d06d608dc13e92f30e9e5dcc0c9819b0f32632c1d38d5906d61634979874f2cae0fa4c6485db15ea3714502948d056a370c07084c6856b35646e2977302ea140c92b8dc12dfe4e1426686b303e202b4030822c84fb0dac13e83d1074e356415a8df91b9e2c1c0878e02856b0dac13e83d1074e35642c685dd1b9e623436d8925114e207c5838e031bda01ec94c84cd100d09f61b5888d111e623447a926f162a11ac6fc827d0e9e5dcc92b817527d638ba13ec36b14f650e40ba92991d6238ba0fac0d103ea087c5c841f589aa2e8a087c0e103e90346bf284d500220f2c3c580d10486181c15a858d06d64bcc3a7965707de1e646b285db021e11dc65c410f8b1a0dac979874f2ee6066cb2b83e9032635944e4810f0f32632c1d385dd0b1e034c92b8c1f196e14ec649808d04fa60e417d80d50dc604cc4a39424903b473c37c982c856b1e2c1e58243056a37e466287fb83e61f763688990856b0dac2ee858f0bda148c6f28e2b118e01f451d8cc503e606b43ee8c43074e05d49e497731d621d946f686f90a7634e43fd8ccf0b7e09fc15a8b9f05f51fee1028319021e09f417d45bf8bda333c8f188aa81a3004426a97e50f1616341b5823704061fec3cc92f331961d3c1d396572ee60fa40ba8193033620746ac80d10b7e22a441a895c9153080ca46948f03524f7c45482cb237e207c06a8132903b16341b592f30e9e5dcc0cd819302ea595c1f4879931960e9c3bc85e9040608dc92b892d12be2bf44ae8af9082a523c0d488a91886616440e4963960e0f0c1018d5901a21e5c4afc36b10691fee11b801109aa5f943c5836b0bb61fec583495ba8362232455c68708751f760f985db07a23dcc446888f0a9615648f088f50fba1e423c5c78b174635945ad478b846e1e2c5d18a8b0f320f0c6ac8b9907ba2e5a43eca8b10af1e6441a478b846e4d3c5d1879910ae24b45458b9901be21f4099893f114e47d43a787890f16595c92b83ef172a1054266843090fb037c4bc8831115a082c0ba93c92ee63ac41f78765125a0d7c71582030bba17b42918ccf23ba2e645ca827f0d0e1054266858927a20b0a42bc799046e2a2c41ad6cb01be35a23fdd6cb01be223409991e10eff16ac85a472f976a0ea45b6471d8b1a07cc9b783ad0e9e63a48cf468f87863562212c42515e5156e1038459250913563e7801089630eb41b18f672322562c0ba888f0a965dcc47a868e8023004402a42a7b1160ea4153884323be04b410e4011879600443ec44ad957e359458343fb86c6328a0a3c5db1ec24ee466b412ba52e02fc446988d199102fe2ee858f260d00460958233047a408c2ee858f002202fc29f81990e9e1d9c3b28b05061e024c66181f31466605c6e687fb106a490cc1d966b06be34dc0d48e0101f607ac91f96e5302227f2049c199204628cc0498a330f4e0c3c0cc93c907de177429f87650ece1d3c811858f1bd619fc27294a1122e1cb439786e30d7a12b427a92a1305627f2049ceb1012502fe11e85dd0b1e2c14187831f03e635fc1b187c11126222c4478df723be0fec70097d30e1e051c6f58413017d0fee47a8d9929ca37acae19438863f08cc66140bf8bba163c33f84e512c500460958233047a07042ee858f0a56176c00883fb3116623449288a709aa0cbc29f81990e9e02fc1878c9b054e32e436d8cb70cfe1394a5240bfa832210c01991df0bb62afc4ad895f0ab6486c258947710fa06c40d980bf063d1356c46888d09aa0c3c15387c11945135657297db157d10d633f858908690fee00885db025608f42ee83fb0a7e06649e483ef15ea326c26a8eb11b851356187874f0bb6370433f84e52942223c48b893b07a61cb43da83a70dc61e5c3e686070efe464c8a643fbafea00462ed812b20460fec64d97e509aa004450a809289ab0664758858f0e56177429f87650ece1e9c119823d0bda148c386919310ae0d7c1b4855109aa18a450780df0d92501433f90391fdd13563d388c109aa34ac69784e5145115461af89c909aa298a1fdc12b047a408c1fd97e500222574049c3c50bba5ab40cc93c90a7e1d943b3920f0f4e163c27a86370882024cb84831901a100460cc93c90bba14fc3b287670b1e4f344fe801109eb12b42ba835303d50fee2c7812b0e5608f481185dd0a465f9429f81991c561d3c3b283fb06be0da44ae8ad509ab1c3425686310aea15c422b81eb235e024418c43fb9d62176c4ae8af90b123a12112c36315c9087e706874c82570f2c3ec805502562e8426a812b043e384c5c8412b843e0dac095822507f64a5c44788f524de38fc33f8df71bd63ac492b817525ed089609584d51b9904ae1b5821f061e135409583d7111a62346e1836b043e0c3c1eb888f1c7e19fc446988d09aa39ec6e0421f80aa13d410f82371515087e27a8ba10796090c27a821f0bb61c740fc879f31162d6c5cb8551096208945cc471d89aa2e4227ac21f09ea08dc58284d5043e13d411b836b0bb62bd40fc879f3116623444683d715f659b449d8e3f0cfe1c9438d8af911564bc457e44f589aa3a041e5824306d613542ed8e870e3a07e43cf97773116623444683d7197259b449d8e3f0cfe1c9438d8cb7115613d465d471d8bb6) (ReplayFast.packedGroup 6 0xa9c66180e78bba163c6598cb700aa357c65c40af83ea024e0088f330796039c049850f16f1024e07381b701260044057835f20fe0892057c0930022177407381b72db60f2c0e287d9015e25b43f740af8022039c81183cb038a1f6405780d1012617742ed820727265a0c57a8afb15fa2b9402a81f90d8e399c3ac85450a9e0372103c01101ce408c1e581c50fb202bc068809315ea2be457280550eb221320e2c0930022177407381b72db63ccc2c788c50a121f3cb698199160a2be4583907715c9039e04980111e66163c1e580e706d625e44be8a8b0a1e30643ec40e780223ccc2c783cb01ce143c27c87d900fa07145198c18838b0f2c0088f3301ce143c3ec80d11e6613e403e85dd0b1e081cc46888d0389081e03e8a05183107161e883a70199039e0498b052fca024c00883cb01ce1f6479985dd0b1e257433d87ef1bca048e28b851481cf034404987cf15ea087c13e8a9e81a3024c00883cb01ce0dac0688ad902ba0fec531808916b503461b5835f1e66163c1e580d1036e597ca3d907f02a20892068cf330bba17b429180d11516023cbc340e781ce048c00883cb038a057466141c581262c12091c09300223ccc2ee85ed0a460f2c068808f0fb2143c58240e780223ccc049816701ce07140918b9b00a907d6008809315b1071628787cf0959048e2828ad881cf499404980110bba17b429183cb01a2023c3ec8f3309ee01f4284850f0bda148c2ee808f097e039c091887d0b1a2574979968b023e1d3c08c989e8247258c54f40e78b1e1aec073842481a33ccc28181f50fb102fe3408ec28127024c0e290230796004409187d901a204a405f835f06c6373402a8d7f03f20c3c057907f198606a46ab4093817e0d8c1e581230fb207140688055012635fa0e2c0d12fbe02fe0e280112726081c06880111e6612fc05f8dea840f048c02a41c5824603442ee858f1bee224c02a412b9e5e638409891b8824704a40088f330bba163c46285090e7a5f941ad812281e314fc1a9907e81a304a40088f33097e17741e5816701a203c4811812b0fb2071429f81990e9e4f241f780af063e4e4cb41968d040e298c15a431f99664ee449d80552c0e32da057c19927923ccc2ee858f0bda148c0db81e72db641fc2208375015e00648ec805f0f96472a103ccf319a6043c67d412b81e203440088f330bba163c46285092fea14fc0cc89fd152d03c6068801102ce03c4103812b03260dac02a82b58bb6326c94b8709199504ae00880d101e2081c0b38f33097e4e4c5ad836b02560152103c1671e6612fc2c788c50a121f3c15a8cc481e30714068812900223ccc2ee858f0796081c3ec831f0cf6145428b87ef0c36007c12982570c521b5c078898c863f081c79984bf0b1e4e4c6f287ef12f20dac02a80bf141d081e79984bf0b1e231428484f70f9e081c15ac21f025217746e18b912dfe3704235836b0b1a0ad2103c12904fa37e45f1810f17690716bfa80d180220f2c06887bb0fb25f942ee858f118a3ccc284835b0e7a04a4091c0f504cd034600881670bb63ccc2ee858f0796034493297e50a7e06643b387652792048c3ec805519360714ba389d509e9071606890232fca499400881670332177429f874f0ece1d9409183cb0fb201543d393c9241e3ccc25f858f0bda148c9c9872b08f615442e281c5017e081c47a89d311c61a743c741238f9e3312038c0270122048c03840d180225f9418f80d1079600443ec81f502ce176c02a8c9b1971071644796ca81a30f2c00887d903ea059c15383cb00221f642c79835272607d40b38f33097e0344b65888f115e015465b81c519750c7e0b38f33097e163c462850909ee1f3c6fc846b01c2249440f831f16da33fc677836b30ba2f4c94c431f8f9e163c462812912c62e8a15ad2f3114e207c9b142a786d62d6a0fac5dd0bda148c190808e8327176c5b48c9b16c503465b480bf16c100460c982a7002203447038b048327034418f819927920fbc1538193056a12c40fa83690ef2373469b87fd25d2591c48081a90a96155c4528131026a5b942198dea896300440689023063e177429f87670eca07d41538a330df20da469b920f03260ad41d681f30b1e0c0c519966b248603ec07e81a91c02027453741f5856a07d40c9431f83260ad425882a71afd0ad6153831f01a10a9e0c980d10466359410f8cb30326034411980111c0e408c26a82a7095a1e646b282330ef2176c2ee853f0e9e48241d389c923ea24d491494250dc624fc418819927920fbc3b287670a46215c53190b508ee07c465c85bf103a09fc1c982f4854f034411980111c0e135425681931aca034411983fb10ae064e26a8e1701a208cc0088e0709aa12b426a80d104660ad40c985dd0a7e1d3c66282a71b9d0c263a58442856b034411980111c0e408c26a85dd095a064c29f81990ece1d949e482b506be0da46628d3903e60c241f7874f1bf2530cab48ded2c3620b426c8f8a861328ec40e827f0d0e0d5c15f42b5895a331415a888d2d950ad62ed83088327004406884d50326381c11983030959064e26a80d10466004470384ad0bb636043e0888d23c248743bf92ca81a303440c9836b056a1c746618237056a1de40c980d1160a0c0c1b583d7111a223c8f088f508e24f84c4742b581a2135470b41f5875a1de4b64977907a2))) (q (ReplayFast.packedGroup 6 0x32dc214842d31fd081e9bc8cbc8357165c0388011036e08cc93285db03560d7c0f4817503ee371c3a683ab064507de2bf87570a6506ae9bc92bf1b8d02f6038801103c64de42a691c507560a9c05e8ff3172102f603887790f3200440f1857f0bb61d5c9ae91f5127e23442978639126a48a4a12893d10be20c433a8533030a4de48e283cd07560e9c1b4835f0a9a14ec54591dd2fc22e440d58055017a424c934958f06ae159415f88c505d602ea0d5c0710022078c3ab91f5126a48a4a12893d123224fc40987790f3215fc2ed935d0a9a37fca22867f0e322e5c5cc8b950bbe505205ecb910dc61a3c5cc843b0dd61af42ed80df216a0ba417381f7059101c61e580710b7e01c405e83cb0952330c086d3f307bd01c605e854f0baa01c40f9855080e302f466184a9035613f405e80710a9e59c411b83c9022617fc114822b2cfa07c42e181a90aea131c28587cd0dc6081c0bf836b113e0432103cbf117c22f345ec85e70cfe081a27ec3cb0aae13f42dfc9270951155e27e81f3017a153c2ea8551974205fc924857f02fe606a27ec0bd09523fcc66144a9817a01c458241ab9c2e02f6038854f079602f40d584fd124e15442ea968f15ea015418284a88aa31f3c58344fd835602f42a784fd0eae15342ea8b9100aa0c14a9a44fd8f9e07cc3ab82170a9a17545da872f0f3e1b94a9a84ad908624d443c8eb4835714ec2a7857f00e21d5c05e81ab0796249c58387cf03e647dc0ba85d515ca01540848ad506ea1b2418287b3127e24ec49e883111a223d448c82110a5e57841f7844715f219fc8eb96d70e51111e2cb80a909fa520c223441189965e920d5c0bd03e617ac2a783cb041a154444c87cf0afe1d5c8fb81850a9a175428d80110bda25dc02a8b990d921ecc49a893f10622344108852f01aa3c941f784610bbe141424c849b0b7611442e0845731b6497c36c88db0c661e743cd83052d8e4554265867729dd04261858556817b153c03881ab082214ec0849617047a1f3c9f980bc821314ec55f87570792210411988270f9e61fc0dd807d023e015457a86e5127623d491d895d15ca042456a44118356153c2a6807115162d6c3ab83c9046e044c2ff87cf2cfa01542858b952fe22e5a0d5c07103560f2c5838cc507bf12b43ec41ab8aa2153a05ec7571972015465196bd127e24ec46888f5309648ec0ba9693192501c603883df082101c60d580bd0a9e1754038841103e63734c0b87f92cd6038407d80fd1bee2f447004071835602f42a784110b7e00243e780550a7635fc5198a370b2e483c4338e010e1e615c2b885752362027403845bf83e634dc1b487cf00aa17544ad92968823385c0d5c0bd0a9e10440d5459189ca5022208c7570f9e01540d7c6c90aaa0f3a0d5c54f017a06bc6e783030a9e02f41e587d90a7636041e58129041a07cc20881ab1bf110462bf875723ee05d42ea8d052ad2223441683d7119a0da450c852f1a7237b41f79826835728e429d8d810afe07cc3ab91f702ea0f2c094820d0bd611840d5842308220da469c96e5015215cca6044118afe1d5c8fb81850baa146c1eb85ad111622343bd877723824874297939f0d4618fca7741ab879604a4106853b1b02483c3ab8ded082234e40d58573143e16420d5c53b1b020f2c094820d06ea37b40b38607147628f42bf81f30eae47dc0ba859703d6027404880270356116406093f70b23380c2668a2888230da434197a107ad06be3ab85d50dca54d44218935025a24e20d5c0110c06181c0d58df92816038453041ab88b2206a05ec54f035e02f466181ab07bf0c3c21541ab8a76002451984111afd00265d08a31001102f60d7854f035602f41ef87cf00aa384c65941ab8a9e06bc3e788b50f9e0df43ab85d50afe14ec02a85570d92037c3d981ab127e24f41da883111a2217c440820b0a5e0ba442281850c8e092a1efc3cb10821f3c1cf88b5046606dc420859700aa0f7c502841087bf1d5c2ea879f31aa16441ef40bd8a9a02f45ad455786d24c7c91d40bd8a9a1f3c2ea80bd00aa326c5cb40bd8f9e15343ab85d500aa25ec33686c9017a1ecc2d58920835f385c2ab854f07961f643ab81af198916b698f8790835f165c11988c51bf2038442192651b9d06ae995954d07a500261b5817f0baa15fc9a283d70ab206ac0d7888d111e51948f091c124de4cfc3ad820b025e072c21680088aaf153c70b85518a9a2e8a2a7c54f00221f3c03a454f8022382a29dc3cb065e0e9228bd3c715e913d6374872d1226136645e92291f4d135633f8cee898f143c3e78a9d1626632459e432b845e0caa258c3e3210d12b61178a7089171eacc15446b824a1bca220cfa308670b84535428b8fc60a2a212c3eb13ed103e3d3848a86b70dcc339429582920a52016c651005900ae399802a825f175409743218162317a18fc5930e550ad6025840e84fb1bec37b870100fa18c20e2c7990bb60eb49ee8947243a1edc0e282e1128509061188730844b16249b1421f8202261a103c57d125107d62308a2a81b7175c06d41c58bb616b2073c659198103463288690815f1334598409384823852008c0110796024c057815d038a039c0688cc281cf0fec0448a6281a3024c06883cb002202bc0ae8f330a1e60cc46784bf01cd071604980d107960044057815d1e66143cc1988cf097e) (q (ReplayFast.packedGroup 6 0x3cc402983cb038200244da85752e0d014e79883230012081c09f97e502360dd40a183cb0366541c0ba80532d3e06c41d44053828623ec47491e10b9e0024103813f2fca04e408d81b303e6084406a950702ea0eb4907921d0796385c51e8a3b02ce01dc1238df90146141cc1c826100a60c7c1f793f530c506ce08d8009040e04fcbf2813906fa050c47d88eb11ea23a490e91e10b9e16141e583df0f765a7c3ba81b31396271c66183b5197a01dc44092c7273e54649fa8757113a061431f86c30f361e34bdd83f2843723ec47588f511d248748f08077263a02da0d9c57506ea066483f81b18976091a08dc11b0645062e3a787570a7e01d208dc139040e5f94907814311f623a490e91e1027e00241e5818b075a0e0cb4f811b0ac615d4a83835f06d228340ba81eb292a27844ee8077048e06cc696411b828623ec0c58139075a0e0c0f988f3112a23a490e91e10b9e04fc00483cb07ae0844116969f0ac6046c41c82e11a6e34b49cf860b1a61062e0a1813f072904e609c814311f623cc44a870a82735f940d8814311f623cc44a88e9243a478447391df0b9e04fc103800907960f4c09c81f304360874a838211035203ec0ba80d5025a062c05184bb0f8a545cb4f836110720b849cf8df68273050c47d88f3112a5f940d888e9243a478409f820700120f2c66189c9251601dc9098cc51972062c1e2969f04fa12ec09c8cbc8367034c95741b1828623ec479889511d2478447391df0b9e04fc1e883d314c607cc10d821d2a0e08440d881b3006602e417083692fca0cbc0a188fb11d2487450689db13be4e7c43b427d8b2606642f0925b097621cc3b2827d29610ea60a1892f040d0e5608d8c928707046c69c41c58eea4a3a0c5c3cb048e2b620a1c0090316050c0e28e0e859b028c9d38b472911062e0c5800902860fec1e68e0f001204fc11681f3040e0e0c6e483a90f3e0b341e897cd01460e547028757095a1b921cac3a9040e14ac3e281a924360e5441b438380120f2cb4f857507060f221fdc009027e050c11681f30316081c7088e0f07f637241d483d3059b222c446887923c2487416643fb8012383c1e5969f0aea0fec1c1c0a309761f140ba838287f70f2c004969f0eea383cbe683d7111a223c8f0921d11ea4c7470287e10ac6002430580771be50b36372846e831704fc00483cd059a050c116818b07f60c8a0c5c0092f02062a1fdc00907965a04b4f85630ae21dd470785db1af625143ac8e050c1637cc1e486971bce162436880dc87930bf469942cd80120f2cb40813f040e050c1168d7b1c1e062c4a28759075238141eb8dc90b262234447969f243a29ec47a85710eea1df43d981750f1e4a3cad386750b1237cc6f391b5014a5a42116c3cb0889062e6bd96d11c1d050e0048cbf027f04fc004929c827f081c0a183fb045a5f9409f83c927e623ec47491e100120f2c1668517160a062caf0952a845b04fc9f9811b15a904fe1e4882711f623cc40a889511d247842e781b71a7a0c0c85a84d109c60f5c0f8835f045a03ec09f85991bc50fee47d88e923c2046c2e783fb081234e4583822f175a4c14b494409960e36049a4922c87f723ec4798815112a23a48f085cf036e34f418190b52426134427183d703e20e9c1af822d01f6049409f85991cf9050e1038009079a4fcc5808207079a5f940a183cb00120e84166c82700fa06dc90787a72d3e22dc673414380125f34798800907965a7c3f087a7104e01f40db920f19ce06542b191ab01f60f2410198e50606037c00483d7111a223c44891e110ba23d4408813f028612fc1fd82cd068a30aa166c7030eea0b1c16682e725421af43a086750d1639fc3c943fb8ac60f2410187a731ca0d141a9840f0a820b3420492a087bf002491b43cd8012384209fc0df027e082a1d5c0f50bc240e20c5c8fb11d247842e7924b02ea487400483cb0dca4e1c0c5874f256909262f0853e840f09241e58009040e09141d5420787be081c1e68009040e2ebc1ef972f257d081e1ef87790f7617a41248009079626d42b281a90ae6081c2c288fb023623a447591e116e20fec3ef443b8f325fda1fdc697172a0fec5cc841511ae146c2d281e3107206f45cb43fb89f611aa1efc3cb074200241e5895117450c8e004980a84930c8c10388fb11d247842e78249151642d40f98b5a8493081c2e793ef17222a2c00483cb0492081cb4580fb024a24c2191c3df06462d6a1efc3cb040e0e8400483cb04925a2c07d812512a224521e6c5cf27de2e421d5c15d16b50c8e00482c98796085c96c42a783361784bc4420780122e720d5c5d50bb237c20bcc4cb017b19fc27a4071882a235c1364011b0fe3ed4a15400980e200241d681c500220f2c0bc8927017905e60388009075a07cc0e280111c1217540bc8b04817b078c3f68ba0801302f466183cb00e21eec004810d07be08cc0db8597017a004470481ab06be28340f48b051bee14640ba89d91bd506ae03880bd0012499495f8dcc821b08cc7454009817a330c05e80091fe601c45d098c91b99002600881e3017a2c141818008817b01c41e580bd0356043411e85db040e4de40fb8a63156a0fea103c011197906ae05e807103561e642ed87790022081c1af8a63157e32f42bf8757238a07dc8fa935d079a05d449f86751026234429783ef2b1a) (ReplayFast.packedGroup 6 0x4cc5498a9d07c65a0c10a8a9482f307cc0bc92d3016105e62c7806d0faa02541f185df0c124e4cc1a84bf0266070c6da8be082672a7454887790f32087204acbf11b6a2a6a008c095040e004409981790e261b74add80b10eda12b46558caf195203a497e8ff1194e024c07a4179895a1f5465641338022081c64b81330e261b7405881870eda12b46558cf501d21b2c82790511fe104ce13e80b08023081c11f85970bbe585c9c998350c1212fc164801102f21e64bfb8935026608fc0db94751aed004616487d5195a599400842c98162348c26c8187047e4e4c2ea8deb0ef20b2226cc1871195081e03687d5040e03d436e84ad09b232b455e95bb0a4d136611f806d040e03d43ea86dd095a3ccc64b84d9159e33d42a6c6cb0a4d13663cc86c92fee24d491485270ef20874a1b8ac509e22b220bcc7431b3a05e46d6413382662af2103c7d500aa081c11f8597306a4e4c79984bf1bd60c8c700420780da08fc3ea8f33097e4e4c2cb983500aa1e64bfb8935245212b40999437159104ce3cc97f7127a24646b597dd0dd219fc6724095826602520c9c4d917e21b445eb4095816217540d0876d040e064c3ea86dd04722e344b9897516b22e145c595bb0f321de43ab857f023603a497e935d29a60e9c7f88b830cea1a045c381bb01ea5bb404a8b6e84731b742ea818717d208e482784d98d921b2c5ec4469a44a28620c9c0b1040e17543ea939303262e345c58b830f321de43ab857f076b19fc9ae41938162081c9c987d50eda17540d0818704722fa41d19037060e0ed493985650af249ec0c943b593c62a7211cc1f717e1081e11c8b592cc22daa0c9d50b16d504ce03681330faa0ed40c982071e6612fc1838a85153a37ec6fa83a2840f01b409987d5076a1b7435380f5040e2dac3648fd6883f0cc47e6419384722dac0c98a84876b1b7403686a701ea2fc45eb86d107c25b747f1413380da163c3ea8133171a2d645448b8b0f3208e49c99835170602f45c3413380da163c2a68133150a2a743ac823923ea4e4cc1a89351522136454a4207840e2e82099c54d0b1e1f540998239272660d41da94c52e52531ca028ede8267037c2a6858f287e1774ade852316d61e64099841f0eb2251c0ba8843286e11a41268b5d16ca1ea4460454d8faa2da45f8823927262f2c2c496dd26f514ee2728dd089fb49b41e744fb89f61b243658e5a89f739bc3688e5889eb07e412f44458012096e06f80e9163101de12d80771c210ba6075919d036a06e435f42cd86ee0b3203bc07705d213d2204c6cb0ba10ba622282e91b7a1024bb68af3035e1f546dd42e9888a1db4058823f03e6061c3ae84fb0faa366c1748b3d2c2e3a62174c4fd2c2e0ba474b44fd85d22cea27dc12901be40547d48f892ba5111611f859703e601b479987d5097e13ec6de8af31b760f3c2228d1b105260d42d397c91b5d13ee2ee87d500da08fc2cb81f309f613f459e8b3b0eb2176c3648a49127e24ec41888f504265f640ba8ae30612110cbb983770c4a2ddca02960e89fb3ccc25f84fd1d5a070c75084eb1d321b7436581f4838707cc07e81c310162034be491e10b3642d227ec06d079e131c27e80f50dba3a5c3648fa489fb0f3c41989411052176c79984bf00da60d427e86c9035e0c1c34a874f1cc9145ec6c8f9689fb085c74f86f50eb251e43da44fb80da3dfa27acb8f00ee2fd43ac84f501624c3446687d51276615227ac06d0faa2a7c0d78bf2898f1b4406d425b84b62e3c65880091b2e12b6b3283a284b7096c70842e9b0a224fc468930c84db5b6c136425b874601dc256825b01621d840c38ba32cca612c466893b14921f54687425b80ee12b40368ba3047e59943ea8f3315a2343c25f875901be1b241838a49127624f447a885f12325f6417497dd1942096c33a867f06ee0b140548cee895b3444b328bf489575b546e644a98f325dcc4ff874f2df624ea184c59306124962237c7990ef207dc2bf875702ea4d7481e8d1688d71de410e44458faa340a204d61700da024c3ea8da90162367c97e8dba87f763547178e4525fa38e21f9c67f29490f7e64d8e1a87a3162490643cdac8e622a1e4cb93124e2bda1e2c92b0ab2461212fc4c504bd0d861b08e0e876b08e42ee8771077a06ea1d4c0091ae10e567f9839e842b131410a43839936374a1b0c75902fa29ec492881f287509b61de8ada817b19fc2c484e50ef234841368415017a22bc098843686471de43748323082a12aa191c7790bd219fc136841529590b263ae867f118509061168cbf173a4ce42db81ff144a09040588e111c1e35ec13ec5db030e07da116c0091bb1051ec698146843b162433f8de080234ce46a683bd0b6e07fc09287d52c060044120835f06ee02c410e95e72a5e35fc3908d6e843b02c42ea818703ee086ebe292b0840f08e43ea83bd037617743b8874f2ba21e648fa893524521ef437181b103670154a228b9883630ef4ab281252b65050e0048cb4827f164cb2780c8827300245c9411b8bb64aaa03bc0091bbd014e3638bb8801301dc004805303820b2203bc11b00a60dac47d88f3112a0f5c474921d23c2173c03b83030272330c4838cb28273014c1b588fb11e62254b66805507be0f2c004969f0eea158c47d88e900ee014c1b58abf1986190410d860b1971046e0048cbf00ef)))) (q (q (ReplayFast.packedGroup 6 0x32243ab813d26b22ae209ec80d0eda0d4c8428f3d027a428a385c00902ce303c28188c527263ccc2b28c890eae4d640048b5706d62ae4934857d101a0e7c1a98f3c87bb1f543e787f50f1600243cc870b103e143c27b87f918760f7461e481f9e661fa45e4881b801230fa409c167102300245fd470b8f16059c2818f33102223142b292690e1600245a793db168920460048b3f1792301a209c4132ae511a65da8bcf17d611a4b7b480da172424c09e8f44901711a43ad47f58f9e1fd411e82330ffa14c43c548078afe1d5c299c5d30a6514c60048bfb060614c23fcc009154d1fd630387cf0faa1fe43fa470b80121e6438598ca8ffb002462347f980120e941d087e90f16311c2d6c2370ef21e645e498cb074e1fe42d6830380120c0c55345ad86d62f243bc858d001216b41eb874f111648a4a1286e3096a30fc4d58119023e627a3fcc36b0b1a0024a1081a9154e30fc18185ad27c24d123fac7cf00121fa43e287ed188d06061b592050302174c3ab858d07ae1d342d6888d111e1dec3bb91c1243a23d4297875b2dce1e3c31c842d0f3a53ba3f6c0090f321df4c6547c586d6002464887c518191fa60048b428f8b06b4bd347c198ba286462d47b58e962f0a3d6c17f04251eae27e8c368ecf1d9c6eb47a9986e374c2ed847683cf165c0f3835128f51e2e0048c448eff49945a1477d875a2fea3b8c009041a2cfa3b3c75709f91d760f183208eb7174ca8c474d8b1a0dac0d693428e871a0c3a1836d176d1d2e3ab81028e87393472a8e530e63174c3ab857f25e91cbe2bf859a8e5b06b42c393f08c3b184c30e86de8e5753d40b244b787d60fb425b4729802a489a38ec7472dd518de005801501dd01260248f89033a216225ec62b07da18dc25e457d96ae01ec637406b865a3082033c0cb024e01ac0338126897b0fac25e44658afa1192385cc372cf630d2384c19913f91c0e6018c0107e2301a37dcac50cfe2b3237ccc7907e231ba37bcc47275e30d237ac75706411bce3ab96d88dd7336c3638ce08daf169463a86d11919169636486cb18ed11be2d2846e87eb16f41fa80510016098430e82828d772d8cb7a8ba88d6f38dc1d78cf48d6b1b740c98b6b17660ebc7f346a39c6e2f64b6a8cf48d3b5c8cb9582cf0bda1bc4065860102c1067e036839b06aa067c1ad987f0b7a4ffc536419f8376067c6f4866e8d2f037c0748b2c8d23037c07495e3158e1a3e1d7918a8d173e047cf852d1f511a1e07a86dd159e33d42a68d0c8ce70d5c1aa978e82470fd435a85bd0362048a038c5e916d62fc45e68be12ba24ae4038466d8b2e19b4c1a807c890f121cb2b466d8b2e50acc1a96028c63037c1f244b1953a2fc45b58bb3060e0ebc2584625a792121e2438f32876b15fc3bc85d50eae166c1da92071939174630b86250db116fe35b87ac8b4b06ec1cd83f50c4a262a2cdc7790f3250a21dac77917622ecc5d3879907690fd61fa82ce8aaf420484982d31f5115461fa8478893f127c8f288de8a9f0d5cb918fab1ee2099a26cc0090bb2176c72d44ad801232d4b6a8dbe891f0574670446f9f263bec1688efe88d708f4052850b0fd1084e2ea984b11a62334419893b042616aca8c43d1810a40420ecc7a12036251c0ec43979f1251221b0d4a112750b363ab8bbc8593165c11f427d9c3e1d5c7114241a792163c2ee87f4847f06dc9bf403f807e505c0774239893612642e08af082f3004411c8179074a1db41f180b102fe07040d0952f202908e60bc8d7b074a0f8c1d185ed0bba163c03686931e661f5411c83ab31b20e4c7d542398a46190c1338391043b1e54578420781d23f8a0d5c2e11f3505e600883a506c205e41b383a307c21a4c29187d507c63ccc25f85ed210a416416882df05ba41d4b5d8f9b07260e4447f86dc82f302c40e0986503421db4307407785ba3d5a008c077002235ea04acf0104d201340f24077874601dc008809502f22e74512821d0162164c11d83b7040e06ac14585b50b6e40f424786170c321b8463582cc840f02541f0809502f201dc0088b9d040e08ec3eb8efd1c1e379c3cc87790b123784906867504f634ca116c6171a69081e03b8011012a05e45ce8a25043a02c4a07820706be383c83b8de6840f087405893b1144a08ec1748206843b17540c381f71c1d081e11d87d70a0e560ca8e8206842b06d48ce42079c1e379c1e88d3283eb037c580417980222c040088e0f002201dc0bc8011048106ae2c993a916ee128a0bccdb51af504ce2778455258a4b5a04ac22d002301dc1d28011012a08fc2cb8133040e05e405881ab03ea024c3ea86dd042a56ec2378da71b3a03a41cb84d729be36b427c8fed292e45da10ac46f1b7107d607a81f50e2656ec36e852701ea1db4574953f01d23fc20fac1f50faa36e20fac23f0faa1b746d28aef0da207d2103c133047e165c2ef9617272660d430484bf1a46081c6ce83231b59081e3cc97f7126a24fc9148831079e50dc5754133826625140584133826605e611f806d0d261f5407a86dd04cd04ce691823f0b2e177c30484bf306a4e4cb0b813302f2070e5998323164905e611f85970bbe182425f983503863802099c23f2726585c3cc97f7127e20c41e7879908d62be204acb7f02f2025405881a10eda1f5411c409582f2177403680f50faa1b740c980950a4e) (q (ReplayFast.packedGroup 6 0x34322bec39b0cd607043fc880b191e2ae4364830722823d7c36e93930af9202e55387310162189402a86c92e3d189636e862506b2121a3fcc7f90e9602c42c785dd1e661ea425f8b3b162a1e7c36497f712765fe45939393165e1b7407a8fe28ff31de497380b10b1e177479980dd0f5225ac4b48b112daa2b343d58de52b3256fc36e812305ad1eae0dd8fd28f53421479e813702623e6c94d8ff681bb3ccc3bc85db0b1a1b2421d80dd126a24ec3a7922911ea595ca1287930dc619d4a7597208cd719ac3b881e52af205d40cc953301611dc65a98a830d920c1c8a086dd1c7a4e4cbc18189227d19ae1cd866b0dde2fcc7f48a9e8ddf07940ba8199016263546e7466b8cd601542ed86ef0162163c2ee8f33097e1dc421d8935127648a4bfc944515225a0c54a47719e661c56364830701be4504c6c8fce879b07cc3cc83cd1a362a32377c7790afe1d5c2cd95a10e2a0372335c1e502ea066440380b08c7f06b40f993248ad704246ee44df8a0a629a223c0d30dde5dcc1a983570cd5104664f8dd0872b042461b43839772326c54743458d92149a0c0cfe306aa01da09ec5db07062bda084c1090302000c3c583cb0fb20d143d583a52c2e0024b708811072a2264182846100120f5c09e8c3d11221dfc364841087a719fc9ca4395ac2e0024415418187961e2c00187d902120d143d5800907963cc40c0836b1686249c5fd418180121b5c1e58811124e2d0c004957b113230ec2c68009135230f41828181098a1ea461f434582120f2c00187d907a61e2c1e580030fb20424004839503ce5b841a2439582120f2c1ca4345846e00242f681e71e620f1c3df92892b1e1b5c36e856b05de023c20785dd06920d2c1a2972522de1d5c5a743d3838e0e8209ec3d7111e23d4446921d238200242e9857f0eae612c3ad931d0a5e1ecc3c7879d0f361dec01d863f135219fca77410987960e9426f878b0796000c3ec80090ff2203402a8305027a2a9c2cb85df00121b243b881090f66304449f893b127a25041ba88ad11a223d448c889507a60e9c40585970ba615fcc25852f02ea0fbc0f584470aea30e4a5884e530451dc63a787570a7e30fa09ec009079608343b8813d154120363fc84df0f1600243d587f5954e002409e87710b2e30d400487f5111a223c90e88f5115e1b94405c77f187e139433f8199294904f61878009079607041b58243041a0f5c9c9888f180222bc937813c8ff3137c3c580030012079c02a87e9154e0c14004836b07ae2234447921d115e49bc09e8a490eae1dfe61c8def187d137e3c580030efe137a3a1c1a1185e2d4c3078c8489bf002402a84df0a530024b5c44df954e002418783d7111a30ec90e800909be5afcb5e87430a511dfe3c583cb00061f6400480550efe1b7407a8c3b154e2fec0b3860709591ee600487b9186a1fd60048aa7101e2fea3bfc0550012079c3fa82030dae1f1c3bf83050ff20dac1eb47f98012223490e87b30eae30ec3fc8aaf15fe13143a147f9a43a22cc26f98128feb00245a187b900120dac94b8aa68f73002461a888d243a0024b368c3a8ee30f2c3b8414589be05123bec0090ef90c2e004830b061e2a8a3a1c6c7243a34943a147a9a68a0f5c0ba888d0f524f223d5c00300a909de33f84d704ed1ea61f787439166487493e470b8726299a374c6e909a61ee2281c8f50cfe1394bfc90210f1d10267048df71bd61024700441192321042256c4df0d9648ca1eece751b3a551c741413d86d619fc03d84e51191000e09e87cf0faa17d42568503000639c46328e5d02f2176c0f38bc307ba1d749b68b2101c211de26387dd041616ac0ba97ad08ed0f763e787d50e9639c2001c4ad0faa000c0f383dc80071d0c28184ad027a1f3c3ea870b00064db40e7c799088a374c0e787a8821f4db46e98dbf31162bdc914810f27ba37541d38d5880071e640f18003100e1d6c284817f127e2ee45db88d11431079e11981e68e8704f43ea8ddc8a0704f43e787d51bbe12b43e787d5021a140c09e85f51bba000c38581791bde2e4c281936d15ee374403d892d0d6613346ea470b827a1f5461b40038f321de43ae857f0eae174c403875b0b3624fc49d867511a223d4297931d07de0d7c22487430e1605fc5db800316e91c2e33a83ef0892316c0018c14895b04f43e787d5095a377c3858cb4839f131c0e7470b9bba30dc366c1f30f3228446e944ad827a1f3c3ea8ddf0faa1f3c09e84ad2c2e177c3bc870b1bba1e64366853f1bde1d3c1a983570f562ffc66c85db0b124d7433a8683058a32523d5c7ab09fa2bda3d5c7ab15551b362fa87d50f9e04f4366470b895a377465a8dd70f3207043ad893f10620f241e78c368d9b05e461b44ad9bbe32d45c986c10eba140c6ee8f3304860e943cc87790b1a06b425686cd27021c2a3bbc503131e1ccc25a470b918e034c03e8c370bb6282469486ef2ee61d3c1a9835725f64d72377c35506a253c497046cd9bde3742256d6d5095a3122360cddd100e05fc61b467982ba123c66c8cdd19b61e64405413d8faa1fd409e881303ce0f76932839e827b1fd400487cf0faa1c4c3c583dd1382270c5ab870b1bf2175c09e85090a1e1cdc39e873f18de2ae403d8f411e863cfc36686c10cf21bbc48688f90ea21ddc3cd9373311d04f63c5800916ae0dac0b38c0f1e66) (ReplayFast.packedGroup 6 0x204001839b103e1b740c788350afe1b741af85d310561d5c36495950f6624fc468984b0a5e05d41f797252f662a4c3538a9f151a2a5412f84c50215063e07a839b06be165c0c781e503da06541aa81b9102629b476480cb02562adc5678b2d0d2e5c9c41ec6cb1fcd207e1cd80b10fa60f8c1ed808100064e4c40f882b106b12c41cbc39719223034b6a8c56872f05fc1cb8acf16265b5459e4397860e037c80283971f2d12c62588bf490572f1c1af87570d921ecc49f88d1309605d441281c92e4a636c7a248258eae1b243d989352452209459f8b572dea2d12412c7570d921ecc49f88310ba6209433f859b16da0f3c54f482595222f3c27e8b60903f4e4c2ef839b0b2e1824c1a84bf1026555c0e18e1719863734a338e008387070c59e481386be07940ba875730962334407c93b1491203633f86f38de61d6a152cf3b211a0a9482a405380a62f022b6cf3d11063e6a10ec52304390f765d983af16d5040e6c88075020659845c042d7a43a1d6a040c081074a020400185f507c60f843e9817905ae01b4058876d07ba06843c787312eda2d5c2b690428f1f30c43078b5487bb01b40589617012607940ba95792a6630c463b83dd2f86323216bc0810fa60f841f1800305ae01523b8c77116a911261d78c3485af17d40bc8fe9154d081e9c98e50826313ac092967c810304c4040856a8263020408480030fb204c4103835306a25dcc16b80750f1e1124405c1e7124e337a3c7c35306a25dcc03a834f0f1e08f441e8b928f1f5dcc03a875702ba565c3ab96171b7e071c5af86c90ddf5934961434f9dc21bba103c20705af04240408c36840f000c02a8003069e01d42ee858f0a4604c404087d9021217b41038607047a08dc9db878f0ce636fc3d38faf0dba0b5c1c887fb91321c2a3d4cb5f0ff62ee23c7d3b71bde1ea4364880b02ea5dcc3a787b3127623d43c7867f1ba1202e2c685db25da336433f9537105a24ec98a97f68f53259c6f78461130a2e9420987a70cfe19145dd86c90996458c8b2870d2f05081e001834f00ea17742c78523026202043ec81090bda057446787a910161e9c0478faf0c4a336c3758206901704c479985dd119e19cc25f98330102057471d858f00061f640848cc71c32386cbfc86c7101624ecc7a47a98262000c1a780751e6617744678673097e60cc040815d1c76163c3ec81090f522034390874f1015203633a82c51a85202e1ae928103361fe630d87ee8f5333646af8cda869f000c1a78054889320f45df434f8eae15fc2ed81310102000c3ec8109069e181c11e883d0d921ecc49f893b11a223d4297878f07de19d433f8449176d0d3e0ae93b7069e36fc38ac1c719690d3e0ae8757069e1b74364916f06b25c945c9466b9c364bf470c434f83ce32d2098c081000604240988607069e0d4c1a897730e2a318419086f50ba629242bf866a8e2b0d4c1a8977300ea1d2c02a8b9303ce2bdc3ab81468ddf2e4c1ba86ee869f0204084834f186d19ae49f893b11a223d4297878f07de19d433f844918b50d3e001834f00a9104e5dc8def176d0d3e09886050102000c3ec81090bda0e843d3834f0756035c57b434f80ea1d5c2098af6826302040018109026230dc1a983512ee601d43a5835306a25dcc03a8757069e19ac5df83751a92424c7a2829d20c919ae1a983510cd51bbe3ab87210d0234a2335d77300ea1d5c57b857d860e424a098c081021204c461b44138d920c1c8a098db228906066f287ee828f06bc65a41318102000c3ec81090bda051c3a580750b1e060458e8131210a3cf471081370f4e0eac7cd4181800602043ec81470e96060403a41319e66421479e81370262210c7cd8ff70e9e27d4b2b41818b1e17b41d086250d921e9cb929141075606020a3c00300aa0424001814700ea3ccc76d8715151d051e36485db0afe1d5c3d9893f1276234447a984b0a5e1e3c0ba83ef0cea19fc0f28a8f176e1c54224408180060f6c1cd83e307c21f4c2be845f00da02c428d857f028e020464689bd18ae32443358b55082630349c887f909be05d436b939688271de42f481ad26ae5bd433a867f129231b420988d681030e6c0a3806d0162117c0408ead14fe1bbc5fa817f0c7e1fe468846efac2e024c0f28e990f523a22040c06d016217541cd87790dde07040bf863f28ca1d3c01187f91a1a020466a47f980da0e6c9c884df0dba067c23783f51df102063d081f90ef2020467e943704be252435188f527264a1c67646ef87361bbc5f8866b1c851bbe2ea839b0dde2eccb0b809303ca38dc71687a982ea2092377c77903f21e84335808117c250dc12f894917b223d49c98e9a8cd7585c0f381e50dba0d547788f02828f01b40588731188e01b405887310eae117c377866b02fe18fc77081470426292c9c880e909be38e2335c7570ba615fc5f98bb52ff61c8449f86750cfe23445e7852f0a165faa2bec7d307c20f8c1ed80030afa19ac7568fe9167919ae00183db07c60f843e9857d0cd632347f48ab68cd70e6c33587f90b1e177479986250f5225bc4b68b132daa2b3c3d58de52b32048c53947f9816205fc58281c101be3e6c1cb90088cd719ac76d8bf11fd22a72335c39b016215fc3358b3916262a740f381e5159e0d549ab86750d023bd4570466b873642141838bf11c86165c0f381ed2c72))) (q (ReplayFast.packedGroup 6 0x40e02581c10bea1f4c0bc839b002201b405883e30102000c08186a70b41040e25581030dba05fc0c081c10a1605943648de91a3d040e282816501aa1eb4255404b802201b405885d50a3617d43e981790736000c22f83e307b602041af81472ce206240258bdf17e22fcc4cb8bb10eae5c648fa939103f224d426f8a1d17ad012e0c4967100da02c42ea85f502f20e6c08181b30326165428591d302ca058c2db93ff044e012c7b741b397b22ecc5fa84f517c1064e2ea81e70afe166c33f8b948207062422f927309be4e4c9c8899f1336040c4c441478006051c02a418f8dba063c5b58bd917662fd45e6867f01d21b2c1f883af0d6a135c8b89175056a45ca0c7c1e7031e2d843478ba6831f064c21d8935127e48a445c86bb01d211ca0a3c00300220f8c2fa87d302f20e6c0a3806d0162175428d818f02ca058c9ff835b009607dcbd981b316d62f645d98bf517c207cc0ec41b383662ed45ed827517c506ce21d8935245206ca0fbc5f502f20d6c1cd806d27f607da0c7c08106be000c25f84f90a16063c0fbc1f716d62f645e68be1257254e423241f7876a079e2348bda831f07940ba8409030317540fb83fa828f01b405887d30a0a49ccb0b9393028e1a9c5f841478af217540a38bf5176a2f3ca9c867f2865051e2bc85610baa146cae8807102061d5c5b09207174d01c6ae88b6b176601c495c84550441040e2bc80bd8cfe166a008c0bd0212004461b40bd817a004404081090bea040c0bc839f108260ba081c103028d04de00187d8820700440848af70006042400880bd0fb204dc30381e700aa176c64d81031726374c6f784108207040c03a413780aa176c0f38c9b020601d42c78dd314120602081c74b172502f60088109186e00440848ddd017a00440408109000604dc0e08243031e081c081836715cd081e1b38ca4831f0d9c6c94103838212741b381031b1a163c9c998351b16363c33f80ae826f0044084818f026e32d20c7c10915ed04de00881090006376c05e80110bea05e41cf884b01020424001818f0c0e180c12181f32d2a081c6e98523141607cc2ed831f1ae228243ac88c11baa134c07e86b305ce0844107813702ea0ccc184913285cf20a44199479312d081e03a96611ae1063e2ed8b9303e60d7c2cb81e528fa07b40ba81a9041e20a48ef94dd29ca0e9ca58870f1ba902f60088395028e004405e810900061f6457b81c104861d2c03a8207031e32d2103c5dd0b1e17b43d390390c4a037c7d28f270d9213ec03d8206831f015424e8dbf035a07cc2c7988b23be53946e998351ba902f605e8147802215aa05ec011017a180c084800315ee0154121818b028d02f600880810212000c6ee835f17263b6c0f2807502ea612c46988cd106624ec98a875a802302041f187d3002202f42fa81790dee0d7c0c485f502f22d0a0c4c59728f502f605e8c4500060f8c3e98011017a020402a81e7031e0e6c36482e704f2062455c8c590f3e518405886252b290b9e1838aa6831309e4465818884f3072479d418f87362d4c5418b55168a2d5c36483070f4204c40c4c0b10c4a1a52098c5d32a3215fc2cd89350cea0624914890b288a2d3205ec3e3000602f40988055160a037c1838f3b1f2e01ec07a93931bd504c60018055017a1f4c1f1800302621d2c058862510562c1a098c081017a0e6c00883e307b6000c6e580b11e6618943648d1f06aa066c1ac85bd2cae09e453640bd873600440f387d307c60f6c00180bd17ea2a7c4d08bb5133e2fcc364830701be176c3cf87b7127a217c17387ab0262163c2ee86252b32149a098c3070d9202c43ab857d0696636c89a837f229102f61cd801103ce0f8c1ed8003031e2fc454e8bb30f4202f436e81932b2902f69c98bcd017a04c45f0418f800601541cd801103ce0f8c1ed8003031e163c2ee8f330c4a20ac4aa89530f563794acc95bf0247048c536482b9e6612fc426418f8f32176c05895190afe1d5c49a893d0b36046c914885f0d9219d433f8681284a511438d818f1522242c54a418f8736037c2be82e706960d5cc6d91351dea0dfc5b940118fa60204008818f0bea05e45a186f786ce30920c7c0110fa60f6c001839b031e12ac25845a190563ab2255ce170956330a0c7c003031e0f8c312839b00223ccc25f87d307b6087441a83cd10ae1bdc2d08ab890af2a84426c6c92d891bdeb6a85a115510f365418b3f168a2d5c1d786c9060e452210ec055037208742d08b06843b08742d08abe843b5b5457a81f31af106e679984bf0372168454f41b98bba163c3cc83cd150a037c6b586c9060e3f5c371959901de52cc06282f88023063c3e983e301020d7c00185f503823b6c0088c4500aa063c2c7808106be0f8c0f681a90fa617d476d81c100221bdc55380810fa60f8c1af8edb0bea0704008858f03da06e40f281972046177400185ed13561b2418c821d2b291bde37b8bfa831f000c0c7805490575cfc68646a7ae321a9c4154835991e302c62a96d516a520ae3ab92c317e62da45d88779240d1a9e912875a831f02c43e983e301020d7c2fa818f0eda05e435381a1103f1e3c2fa81790ba615fc3ab881f0b363d8433a8813126a242c9149445169a0d9c614481f98660d9c5ab4813831219fc1b38c268d4f02c41af81e502ea311c4658c44831f02c43e983e307b6) (q (ReplayFast.packedGroup 6 0x64e5419741169506262d280f507360f340c080b10bba19cc13341818b1a14ac2e9859b0cea153c0c6413787b60f8c1f087d30faa0e6c02f80bd0f32000c9c980dd0162174c36487b7126a24ec91488f50ef25094a1b91d70dc6040eb3a8c66817b1e642cb80bd0b4a04c405885d30f6e24d491488cb26ce05d411f844917f502f62cb85df272619b4c1a8609097e1b240848aaf189e319c60283072dea19fcb9a405f8faa0f8c05e86dd01ea017c34b95ab27322cb202fc05f017a03d43ea86dd07360f8c1ed87990d9210ec29389352452040ca1294370dc604dc6e58123816217747998673024504de0d88a948207017c05e80f50faa1b741cd87d307c60f6c081821d0161017e05e80f50faa1b741cd83e107c60f6c001813703021a1caf482c930fe06ec100804106aa017c7648a6c83031a5cad58b13165a0ebc41e4137826202c407a87d50dba232c0818175059104c62cb85dd033221cc1204103887624d491494250d92176c2bf859b0d221c6c7eb40bd8faa0f841f18003272602f439480dd03aa040c582830701be3e5a081c0b10baa4e4c3ea87991b961de45e3875711961d6c9ae8175127e1b2433f88d1152214bc18380df0a4e636c8a540bd87c64e4c2ef87d50fa6000c2cb98350c1212fc05e81c3060e037c7cb80d78a2e0a3c97c40bd8bbe0f8c2cb8609097e60d41f087d307b61f54336939307361e642ed818b017a47d40588935127606643129229279250dc1f784892c0e0d1459140bd8f3215fc3ad859b126a19fc914943719ca5bd471340458fa617d40228179017a1f541f083e3000604dc3b893930166228c06780b10eda1e3c30787311865033e2c7824d0d265dcca63946e808b1f543e983e10006011436e80f5020601143ea86dd07c20f8c098804501ea1f5436e83e1019e1a5c06b8fe30d962cb2067c04501ea1f5436e83e10e62033a081c1890302033e05885dd0ce6040a022c39b017a1f543e983e107c60f6c00193930e52037405880cf03aa01140c0819318b231bc3cf880c832706043a580d7153d01169c980b32ed2177c39880450ee22adc636830709ca0c3489e84eb190101162f4872903aa146c03985d501ae1de45898b2512de2a740fc87a10cfe4a1c0bf892303a21eac46d84bf008a1282067c00307c21f5405e83e327260374058839b0fa62f1c0678193072e2fd20c9c757104a1d2c55c83c518dd033e3e9839b017a02c43ea83e107c6033c39883970ee1037605985ed0a46163c7158de5015a0184aa5946f06ae0d54bb940cf873602f43ea87d307c20f8c1ed80cf096242141838b132daa2b3a067c39b017a1f543e983e107c60f6c39880b10c4a03740dc40bd8faa1f4c1f083e30bea02f40678179026f1b74098c5a5214d033e05e87d50fa60f841f183db00060e6c36e80f5019e04dc91780b1031204c4092987e831303d40c080f50dba040c1ab96270eae5d1209bd68309e216cc53994ab05de4692098c0f50faa1b74917940b01621cc409887c30b4a4582067c7d50fa60f841ed807d026e033cb01942a826f02f407a87d50dba1f4c1f08003026e1c7cb138103030104de05e80f50faa1b741cd87d307c2000c2f686010a2a02a409b81819922035c59e413794e6040c3648f211e3e1854baa86f0819f02f407a87d50dba0e6c1f083db0006033c38f9627020604c47818c57075e3032067c0bd01ea1f5436e839b07c20f6c30080cf0262169463b8ab701c63f8a098c0d70d2e1a1c58983af1fc1033e07a86dd020619cc39880b0817b165c3e983e30bea177c9c99835017a05e42cb8609097e033c0988c33157231bc3ac8503101d04c62cb87790d9204245578c67060e4cda084c323288a2ab44a589190dd1033e6488c6d0646320205ec59707c6177c304983500fa0f843e987d52726000c2f6839b017a02c429191db0a7e41fc0cc8625296a0d5c3b28061036a4f24bb4802708f607842df80ce82071b24ba940bd8b2e0f8c2ef8609097e0f843e983db0faa60d49c980bd1fd2070a05ec66d0e621d5c6238cc5035e2c1a040ccd925fa3372025c79f0a36174c3ab875b29b253fc49f401187ee424a001c1090006012c61b400380960044040800307b60f8c3e9806d016204dc0818181073602f436b86dd1a3e05d46f481650a1620140cf8130817b040c9c980bc83030d7c3b681a1103e1d0a05ec581188a311c61c80550ba602f209bc06d01620d7c0c081e482631b5c09b8131181906060ba8c45100e311a09bc6d70dba04c462b87c32ebe3242098c80728c21e7c62c410396a62d5c5aa87990261012e0088137046e040c02580810212000c0c98ddd030232d40f9874b00ea1f746e9418192ce5ebc6ee874b00ea37bc0e0818913e628242234137820607040258011010204240018137032606040e38203078e1efcac7982f0dba0bbc27d8d1f069230aa0eccde91f49064e02583a08313070447b418182ba32d2081c10900960204008810306be08dc0c48b928207012c00880810212000c081823d1725051e3d48bb9059a155441c410386be123c08183a503ca585c2cb8edb032a01d4235815d0eae336466d97f11015040e0ae8b5e80970044040835f000617d41ed83e30fa601b40bc845f0096070408180232722137c36e84df00da02c40bf839b033e11bc1fa83d08047186c31687690045) (ReplayFast.packedGroup 6 0x1b7436b812301523f5c63885dd0a7e0d4c56f914082471c2440d41098bbe000c02580dd001201cc40d853f03324f243a783ef0efe162433f86c90f6624fc49d88ad11ea04da06ec00900e61d5c36487b3127623d491d8aa7182202a42c88c388097008c38987d9009621042cb80030d9204c407a86dd0246042419080dd0bba06644398e788213165c03a85dd23b606640c597490f66108c49f88310211048e07a86c90e2601cc3ab87b3127e24ec4188123186e042636e8445021202a448d8fd68263012c01186c90e261f6442085df0262051455583210a7e06646f793c90e9e316c1f787b30cfe13941b041458bbe1b243898023000601cc0c580750f6606646f793c9127e24ec1f78831115a23d408485890cfe04dea038434826330dc3ab8841196a06bc57b4123a812139457b4109962e0f3c66c404b8006012c0048109024605240988c4d18a21b1c97e87570f66312c49d80a911ea48ec6094131826204dc0548144829306dc11985dd01e1051618580091be22bfc0a28c1a826f1c240048df115fe31a41878276826300243ab86e5127e24ec46888f5309648ec0ba82c906ea3042091c1b7046600242cb800300e6177c9c98609097e03c440d8c3500121b9449d94091871042602587b9009600243fa404b8046012c61b40cf804630da025c0230e26012c11980cf00e23a3403a40cf836e08cc01187130bbe01c4078807480e336fcc6a817505920d7c1a7404b80461c4c02580cf00ea17740c58070819f1d5c038caf7019e096c421404b80461c4c00185df031601c40ee804b00ea37bc9e483ef15ee14ec6df93b92ffe24ea025c57f0a3601c430387130bbe062c2ed80231b7e4ee44218935127e03544688cb5299a012c29784512b2101c638985df0316165c011800300e660d49c98609097e042403a853f03320d4c9e481e907de06a46e885890cfe581c49d93b900e2331c68c8e1c8213165c2ef8609097e4e4c389818b0046000c039810928123742084c93b2c65040e11e9617014a17747dc813081bb31742568aaa81af13ec2228fa4819f00242ed83de817b002461a4097801226c2049ccdd0012301a038cb0900122aa2036cac300122a8202fccd900123002022d75d1741008e64b87d307c20f8c00185f5008a01b4058802302f21db402f8c33192201c4051961718464a4463c407198662d5c0d0860e80bf1db43bc805f00e230c463b95452f8631fc5aa40718afe1e642e987570b361d6c33f893524525094a1b871b0e32454427c850b18cd017e2bf876d2c2e4e4c0d0878f0ba61cc4409859a8047011403680b10fa60f8c1ed80030736008c02f8c9118b2174c3ab857f2ff61b2449f893b11a223d429780710df2029c0498c2329d22d5a038c57f00e6177c2829273272617fc2b08c6f181e502402584cb0292469c641405f80460e6c022806d01621f4c3ea83e307b6000c02f86dd00e23a6407486cb012e2fd40bf81d92021025e05180a51ada1a6c05f825c80e315fc2ea851b00da1d5c36487b3127e2344297807125862ed45ed81e703f2399c8e9884f17c501c6052877280bf15fc039961724e64e4c2b085ff00be391c5fa8d1103f205fc0d689032675017eb0b85050bbe15fc03987570d921ecc49f893b11a24b0c5da8bcf16da502402584cb02922f9a011c023188a011403680b10fa60e6c011857f0faa0f8c00187990ba61d5c2cd875b0cea19fc49a92290d925094a1b86e30e361c6402f86dd1e26455c8a7835702aa1a74536405fa726040a011c39b008a01b405887d30faa117c1f083e307b6000c039805f0dba01c404b8023017a029c8e985b3019e2ecc66a8d3f06da18fa067c6a30baa07e412f80cf25d64c6c67e40cfa63606ca011c06d004602c42ea839b2ce24e440cf81b3008605fc23740bd8d46063c0bf921119da5b5471640978146025c052869b081602fc05e80cf14d250ac35b40cf8d9609748bc83f11aa502f68ba91470d960c046ad40718faa0f6c1f180450736017c36e806d016217543cc857f0b361d6c33a893524521c5ca12405f80da02c428d85052c2e49cc9c985ff00be01c466192eb1b9901c62bc856100e1017e2bc85d51b961d5c2cd811b0cfe5d8c64e40458fa601142fa805f02f2311a022c7d30bea017c0bc8c45008a1f4c2fa805f02f21f5407a8aa70b4a1b74ba08c3a808b1f4c2fa805f02f201143ea83e107c6000c9c98799017a02cc45180cf0162174c2bf87570ef2204c9ae40bd8d924e4c2ef8597306a182425f8779021230a463387590b1219fc48f405f8faa1f4c1f1800300e6017c05e8c9115721b2406b86dd01ea5d0463c40d7860e1b249c98c6f0b1219fc27297dd08ba245c6419409306a163c05840bd80be1f543e980bd167a035c36e80f50a9a3a6206bc0bd0fa6017c59e80df060e0f8c001939301ae1ca40ea8f9681af177c05e87d300be2cf406f83070faa0f8c00185970c12035cad540bd80be1f543e983e3017a1b7407a86c9165e3e9205ec05f0faa1f4c1f083e307b6000c0399393017a037405886c90e961d5c54f8bcf0f661394a04893a817b4e4c2ef85970cda60d430484bf0d92062c3d9893f127a20c44568919017a2cd47b48b26817b0f3c26a97dc80bf02f402f8c44817b017c1cd87d50fa60f841f183db017a04dc36e80f50b4a06240c981810245))))) (q (q (q (ReplayFast.packedGroup 6 0x14c47a68149074e00e2025cbf70e06024c1b488748073002462391c5187d00d60118ddd004630dc01a80230bb601c43e7804b00be4db401c844500a611dc72e4053804600d403887cf0096017c9b681cf0073008c01a80710f9e012c02985f502f2017c2ee858f0006476c9b682030eee37bc05680170032018401c405f8eba1ed43ae880702fe04e2029c0710f9e008c6ef8023006a01c43e7804b00a64db408785f50f9e05e401197851bbe37bc00185dd0b1e476c056806100ca47443ba8063288e008c6df988b24521ef49ee86e3074e0bea029d7850eba1d6c49f88d125862e4a025c5f50f9e05e4011810d0292017c7a683a7009639ac0298df080971d5c025405faf0a375c3ad893f1276234447a984b02ea0b241af8e692639014e9ee8641128d00d60118c37006a17d4029842b02f1014e02f805280e300d402a405f806a10aa029c053004632d2029c0cf00be000c03981c103e64b040f1858d0bb606b490b81752ee61d3c3b2805300460574302860310e61f640a78f950a1e1de43cc919b095247d49ae83a706da24d433a9229284a1b8c3a0807101f20be2038c3a1141234a4b8a881c80bf014c011800300be2d7c67180a52c2e08f4081867880bf048c029c0230fb2000c02981c10486017c67186c103c6163c2ee91db1e662314284873f0ce627f4059835128dd017e2c681c10bb601cc0f981ad2582485c0f181750b1e177479993c910e62314ba340538046050c0118053088a07cc2ed86cd0422397441984c70da225049cf8e6a80a7008c2ef8b9300a614fc3a78ddf09fa0f22029cddf0ece0f22025c11b1bbd00d60298009188a014c02f836b010200d4004807100961c4c011800300ea0e7c4258811046e59c41e382032b1e01f41bd81bb31ca041c0a89391011a3ccc04d869b182e1db440d875722d501d6040808f1fe601d2047c05f00a60dac04080350012000c03a80db014e30d4047881a814f08dc09b8002811f1e7c004808f0de6029caf640db846e0dac00493712726206c61a808f80121e7c379867f18710206001807300a6017c3c58009154e0dac0049297111a223c90e926f1492072c3a7875731d230fa03ac053001201c45fd405f80961fa4029c05f004630dc01183a500461c4c3ec8071009617b406e807500a602043d386dd0d9204240f185230b1e17743398faf01b608dc04740db8bba148c36480230bda336c07480db107229b40f887fa8103014c03a80dd00461c4c3ec80710096000c04082370262078c09bc58f0bba476cc1998c106b21fe453c4131804604dc02940818dd6331c66d81092cda078c49f893b106223d49c1817513fa5dcc053874f29d23252029c07501ba008c38987d900e2012c0018b5f1772014c11b9671177613140408ba5078e563c36e829502a25202040c9850bb607e4733851b03c6163c2ee91db0fdd01d606e80230e261f64038871501020374011871302624dc403a81379dc236fa098c02300e232d206ec0230e261f64038804b0bda035c36481310dba111407a8eb701ba04240f185dd1c7604dc101808f081e181cc58870a826f2b0c121929319b504c601180d70d921c4c3ec804b0006177c040810903c6163c8ed8def288e02b4030806523a21f2ca1082430c4a04da084c7570ddd03762ed838281af008c1d040cf8046377a040c04b01b901c60388081000601cc182874c8103012c3f48071819e008c1d2803503e6008c0258713000601cc2f681090f4e035c0ae814f02b218143018153096e04c42c681ad00e2078c291808109b21b74339921714da05d412b839110e627f4bb9870b0eca1c1c39140818046057430180030a4605640a784b702a607cc38980730bda37bc715823907de04f46ee86c9010104f62c687a7114e28246e886450cfe10e42658dd48263008c0ae81f3042e17ac5e086c9028e008c5e086c9130a000c0ac814f096e180c03985ed08c204c404086450826229c5dd85890cfe582a098c46117821b242ed898302a605643898073059a01d43d9851b0afe24d449f893b23ee234447a81850a5e0fbcafc85bb08a2115411c88db177618cc3cd879d026253bc33b877b0f1904c6265940881af008c08480350f4e07cc10b804b0e26000c03985ed048604c40d6807103c6163c2ee86252072035c09bc5dd0b1e476c9c98e2b015a018403291d10f92122caf74131951e2f0406f849d035e1b245dc874f059a121cb2b8f3309123e92084c03503e6008c025800300e60424091858d035a01c40f1813109b2485c0ba89fd2ee6029c3a7813729da352a09bcd291b7e23dc40041318046000c039812303e606b403881e31bde377403981f3035a01c40f18dbf0bb616343cf8dd10cfe39846ea8415099610dc45391e1243a0f52091c02302520f22084c03503e6008c10b804b000601cc1218b93035a01c40f18109027a3772084c5dd0b1e476c29193931c561ca4056801700c2019410491af23a2115caf740dd80462e4a040c5db1ac501c62c0933b02fe240a025c04b00460e92025c07100961e2a038c04b00bf008c6ee4035804600d2025c7130046000c3ec804b014a585c081892700e200249f9805f01264bf46014071924e040cb0b80a50e260204c68807100ea0c82038c5d30eae01c433592ad0f8102060408cda80971c4c001804b00120c1406e810901ea) (q (ReplayFast.packedGroup 6 0xefc3cf85db0006289465f8a2716026354a8c81b71d662b6c33d81bb02ea24fc6a789611bfa22b4699930b1bcd043e3cf81f90462341c68d8aca81bb1f4410b85db007e0e6c00181470476043c06e88fb11d2478490c817524065a4c19680550d920c04b348dc0821f176c3cf810f0291018601f823b06e60e6c00186c902a202c40cc8593011241fc76d920305160cb434d80612c020a3418082831c7a454a0a8c6c9047614ac3ab98d502ea480cb499601065a1a6c180915331b645520a4c03f028e000c02a81f30f3e0dcc11d8a110bb65fec49f8831115a4e0c6f981751cc2480cb4981e51bfa379cb0080730b12582a0a3c1f30bb600fc1cd814711f623a48f0921d0c8242d490c8175029e2c4458686c902921eca0a7c8fb11d2190490e85db28024e1cbfd80b10e9e4ad45954147807e0e6c0018147161e390424e81af1c6605260c587570bc202c20a3c00316021e7c0f98d1b00a905163a78757054e02c209ec5e1020b01ec08241378736000c62983072f3659a46268def189504162718224807f00fc622803f073630d401f87d1020904c62eb8e6682476134476891911d24874364830709ce1ecc36297d6820b1e7c04085cd021d02060018c40807f02045d087d1007d0366a0080b0807f020401f839b07c6036409885850246265c4cc8bb116d2285c0fc879f0cf655dcabe810517be15942db959901da02c45eb851b3101048e2ed813712fe26045ae8a170cf604145d580ed099e2ea42fc963f024504dec3386a5127e49342fc84bf099e04dc829883f0fdd04de5b18e6116c904c62ed8003175e2fb45b397fb127e22e44c98995142e19ec0828bdd01da048c5ea40d9810200fc06c984d11d223b48f0921d0c82246490c817500aa0f6c1cd86c930ce5fdc3d98ba90f2e1d3c3ab8e6101622eac6f7925b174e158ca398d6081b3020406c412381d21314229883a821f040c086c6c900a9040ec03984c81b3000c5ce4081807e02043e8808f0b9e0e6c1f1882311d2478406c8103042203546618105877e414c33787ee820707c40fc957d19a90366047882311d622bc47491e107c6161c2e781f3035a4fc499d8839042203ec05880d502b6058403984bf1bee39846f78e0100aa4b746f54081807e02043e880fd0e9602c41cd83cb0f760f8c06c810320a61fbcabb80130aca306206cd84d11da2464475926f11d2487442e91e111ce161c2f285db02520cbc0f99275035a4fc490c821101f605dc06a80d902c2056c25f807303a60ecc1b68881110a21fc422886b1012218418b81070f6e1ecc2d1879d0f121e14c5a885b11aa0b9402e8311020a129c393410781aa1af41708267068e420a081d84d11d649bc45788e90c8248748f08cd319961b24bfb8def0bc21ecc98a8847199103f6c2688e9243a478447388790bb607e49c3879f2a564e0c3a787b705b605d41708011870e0f84189835d07c20f8c84282792c4e0042040c7d101ba0a8404080dd80060e6c6e44081807e176c06d808101aa040a040ce6100aa07e496080b11bde0f6c1f183e101fa4e0c0ba8081000603742c6879f07361b24bfb893f127624f445688f5123201f42f08de71bfa19fc26584151ac210c4a5286e307de158c3e6849f1c7a498a07ec5db01f9040ea9580fd90662504bfd805481bb095412986232ed20a344f340db800637ca057c3e3214d00fe057803f0bb20e6c00180db17de2a745d9858509ba43ec9e140db81ae000c1508bae815f1f4405740d798f66132057c00301ae163401f839b015e2cdc5898b39279e572206bc03f08c21b7407a839b015e035c26e928d1c865adc29340d788c21b7400197431d5502be01f84610dba03a407a86d107c63e9201fc7d1007d026e2689636812726745ea8ba911c22f62040c5e1156101c6421952b013620b201fc05507c601c41cd8003007e024c0408a9c81270e6c00180af01262fba057c5db015e033e3b588e923c2487433240af80060e6c7098bae807f00fc0578b048167211c0e4927f12b102be1cd85db0d9202bc41188e911d6478490e88af24de5fecbfb87b3262a1d5c0588def0bc2211c58540af80062c0201fc0df060e0f84842803f011e139c411847511e6072498c403f860e0f8484280df0d921a5428b8e3d211613942738f9700061eb41b680b11bde00fcbc18d51058a0d5c00840a7b09a4e1c271807b11d6026e457926f0449024e8f78bb2811f000c70740819532023c54640718736000c4ce80f50dba01c40498e8f01022caa049c6c90a4e2c34594808fa932619a040c8e11c6901d6175805080e33a445968e9523de38da032c6d11fe1017e3cf81f911b5014e64080091cc5012e6708009181900e620a84cd0bce16340d680fd1a3a02bc8d687871af900d63d0838480470b8c86d4003806a01c43e787fd00e200d401180030ef200e4029805f00ca002449380a3014a585c703804a80cb1e6400480650fda2cfa032c3ad31961fa202fc0391fe6035a029c03901ae01c43e780350012008c7f98c0d124e1f145aa4039806a1e2c01c93dd129e225401a800924262a9a01cc023006a00e4029800900060e9c4d689ab16862f2461f858f0bba476c3d583a50c0e00d42d680d680a708343cc8009167e1df4c654039806a002462280d7006a00e493285290f321de43be92228073035c03887cf006a) (ReplayFast.packedGroup 6 0x29419681e3035e008c1ab8355068e479c79096272d4e349c30986152eaa195477782830d72178c37881dc80471734100893530861af477682e1004508069149412835f1e7c2e683af196e1de42c298cd0d0606bc65c41e3852a05540f195df208907de1b9879f01ba07920f3c7331f55078e17c8f7724a63dc20eeca731e320a5c154910280a300441b9837d0b9a064c0db8231033e02c48c488e9243a610c04282572ae20ef42128adb05d6065402841b98f5616f4129876f0e6629b207ec5c10b6e065407e89e503c9030e0db80c3285e079207ec5c10b6e06dc0ca81e501864e92008c37d0742004401f81b901fa311a0dcc03f174600461be8011074104f649a87f7127d00462e68011037203f49a98b5a80231e7c0c980111686161c1de80992f46060447488eb243a22bc93796f7154e30eca80877f027a02c2008c79f0b9a064c0fc81dd0b0e542441181810366239c474874f02ea21e490e984305c20b6c00841dd877a02641dc8a8a813308d4829811320e210948e588fd0132098439f8ef483b31c1463e97108393173441180851f8503c62bd81c8810303c404041d1800632fa0e7c3af197d072e445855323be48a42cf859d2c8907260bf81b2838716141b581c2838f4784bdc41c3a6025e8a0dcd4f717f506ce4d297a2835f026c9ae41a7836e463a0cfc1b720fd064e01f80030fad063e0048c40831715ecb14418984b2095c2078a3e830317344774159a93e02da066c5b70aca03320a9c6c901d2136c76b414f829e02da0a8d87311d24874c338054829f07e432d4149a3e60d44a13405f87ce147402f406d845208ac2b28c86807f00fc036878a807f01b401f8ddc80db00fc0a881491e0e01b209bc4e309ba3922036c06d026e053c0a4c15302a201b401f8003309a23cc44a8159045e0e843d88137029206020c2d84d11e6205444a8aa7060630fc0a181990b2630ec46e84e30efd052610187c700fa05220c0cadf2d960f5c17e8aa282b3054c0a8806d007e000c1d0824702b25a7a0aec10325521b443a786f5049231720acd84d11e6225461b8159187e066425d8adf1cee0f5a0acc775309a23ac47a92c7263a05d425d8ade82a701b40404151807e000c1d08951007e04dc0368003048a053e0b38bfa8287613447488b30b9a1b4407184dd2946040a09bc06d007e30da087c6411a7501b601f83a1026e483c3d38003028601b4c6881b7078e080c3d898e501f6043cc2688e90c82053c0a880b70b2637949d8948e82a36134474921d2382478447388bd0bb60024a8c85ab0b4e048c10880d5028e13fc2768b172c2a2c6a0a7d84d11d2190490e91e111ce22f43d38203078e6394c68920f0bb6002422282110b5216ac954875b0e9e37c478e8a4f01f62734a468e570802585472441498f4e080c1e398e5036e483cb4f88b7291901b601f800900da32d2088c6d101d2176c2fc88e911664874a5183fe80db01b40878585028600fc1d085db03e661cc47491e123824874320821101aa176c004803f00065a7c2b18dd30a0e182c0a380b680db043c09b8009007e613447491e10c8204440368cdb01be048c10585ab02ea4aa43a792b50fd50446c2688e923c200fc08840f1801203c20a3c57f0eae24742974143807e000c3f04137807e0e840018147021e00fc1d08003026e25440a1414792a2000c06c8142826f23ec47491e1022300241e78af6821f002401f80f18006376206cc21702210326954809b8e9e1d5c064406182ea0664c6a80b0807f018462287d101b200fc04d806127e6330a06cc03f013604dc030823b01b2480cb49869b00aa34dcbe2810e813704dc030803f0736051c0a49453046206dc2db81f101e202c404d8e431626037c2739636813700fc1cd8061026e051c0a494530b6e06dc11880f1016207c433d814f16723a7406f809a829f01840a78136828f051c02a814fa3de2c120a4cd0d159e47bc66a414783e6173c58980df1ed504de030808e821f0c0484640d982ea066490c81a70161033e2ed80ce80c31f44030803f0736000c06c8c5318aa17343648137155208ec0a380b1033202249018c13021e312a0a3c5cd0eae1ecc49f924d11a217dcc258817189504de364839b0006314c2c285cd09ce17e447488b3243a1edc3d985a70eae04dc05840dd82ea0664aae80b081b31e7c030803f01b2173495481030e9e1d5c36886c90162092463a40d9810201863e8806081930924058406181ba00fc1b9839b000603241ad823b00c203640a483c1036e08aca13907f022a02c403e84192722051c37f4149873603740308cb281b333445238a452b95018601f80c904760d6c1b9879f00c203641e081b7045641fc08a80b100fa55749c8814782ea0964a5f40d980c21e7c01f80c9047603742ed839b0006036405881990112480c2268055196e1b24087c3012cd10366aae951902ea24fc901924d0d620152030c03f01924fcc06480dd0006018468340c981ba00fc1b9839b01b203241f1810f28a607c457a81238bb64ca4c26410f99a6048c56040c986e60e6c0018cd1161e291c5228e410782514c11881b704561b2418385b70b8603240c585630b321ecc3e68e29127a1b8c1e940d9807e043c06c819903f2176c47d9329029d043e001803f01ba043c1b98147016241fc0db8cbe828f000c01f80dd021e))) (q (ReplayFast.packedGroup 6 0x239c47482ff117a47846a582112dca16a43d78e52804700446ee8051036e064cab8823106e60ef4abb8093023201f406181b9032a0794021802280a30144038c00900223112028c0111bba0044622801107363734008807100a25b546614051832600441cd80511b9a00442e7882311d21f9c582407180222e82030cbb307ba41ec5aa40358b1a0db403f4011806a00fc00180111c2100d60088081073600440018dc900e201843cc8011000601ec0448c0903fa0ebcb7a894710f6487401a96f70eb631cc058809b0b2606643d9925b05aa0b641ab83db21b5022600181f90f32284404480df07ca210c04d8cf081131de45948acb0136481a03dc00300220184038807b16a22444604407b800601ecb6a81d080f72a643188b6680e3064c008806100e20dcc118819f0162174c0db839b0f32000cab883bd01264ce408c811f00fa030c0dc81951e8e258407e85130eb61cbc49a86752452509437187410aa2187420b40718736000c6e4800318821e6400181f9011202c45088b9d1be624b42f08def1bce2c046fe807b099a037c03840938e0a06c2044cee1173901860c98011012601441cd8799007e000c0308c5319a25cec9ee811b128e026c90e83ff1c6501860c980110126014411d83730f32000c03089b7137230240fe83af2dea251c43d921d006a5bdc3ad82c718e602c404d859301120ba43d9828b088101860288003039e01848c593dd023640f405889470e9e368c693409381320e6c00880031b92000c0e896d5173901d64dc800914a501b60c78dd8802300fc00880750ff9004601f801100da01d406480930b9a064c06c8e2514b2296c9078c6503e61614c26812311d22c848f091c1243a190490c82111cba05d406a8507028e39ac2c9925b06a6041206cc03f002201b403a80c9012607042e68193065e0e6c62c81f3309a048c4748b1523c2470490e8641047648641088e3901aa039404d8507028e1ecc43681068193335c1cd80c8812701d401f87fd007e01b403a8093073603240018c6503e603640918b208193303c0048ce28127024c03ac0dd00ea0eb4945407581920e6c03a87990b9a057403a80c901ba0e6c3cc86cd25521d3c3ab82491bad041628380d3255e07ac4fc815e81bb01b440880c900da0e6c65a40c9802202f403a806d002203241d087990b9a037408192a90da2026c62640dd8f3207cc50892a90136370a064c799198e173408192a90da2026c665407580da004403a80c900060f2c1228f0b0f3217341978811075a48d49108b7d027a07c40fd98432f8e0b7c170808507160e4c1c68ed11f3a416c84b83552bfa1d1418e900b10de228406e87e521590376248824e8193004405e807580ea0e6c001803f0fb501d6008806d00ea0e8461a8799140602c406485871046060447488eb23c21904457926f01ba0f3c57a40dd9582332c6f785e1020a3322064ca8d16ba07cc0914075807e000c03a801100da03240c983a10f3217345fe8b45035a564c2c387792a02040c47380b10da2313446385071bde313c62584c925460f8c76a40c9802201b43cc85cd03260e845c885871046060447388e923be48a48f0921d0c82610c31e80c91996290c520927527f248643a89425074e05dc0bd821f03b238c2064c82311d219048f091c10b9a4874c2186bd019202c436187990b0e060431e88e72452477c09485071bde231c06e81f327f2084407d80d507c6058206ec7990b0e06042e6871313a2273c6648ccd0ea2509441084c90dda23e41f188630622422a064d7b901ba332a036c06d007e1ff4097839b00da0322097c06d0127004401f8dce80db1e640368093025e050c0db91ab01f654040048184828704bc036800916860c0c0e1412f81263c44049806d00120f2c3cc85cd0326000c4da85652552040c3ab86d1187e06f461d4093802202f4036c03f000601b403ac39b0fb501b60088dbf025e01b411881a680db04bc3cc80110b9a02640368b451552613495481030da223ac62688af24de37bc2f08105189501b609781930126208c4739229077a5094371876f084a0f8c41188e923c21e642c381810e9e0ef42e6806d03921eac0cd80748127004404c83bd0f32000c546897f1302050c04992a9028a0f8c3d5412f825e280c1908aff028602da097c7990b9a04bc1cd817f0292118c0c583a727ba251c4a6921d249a60642fc86f50eb605620bfc79900061d745f28757030104be3cc8011013209f495440dd82fe04bc10583ef13ad032601f8dde8133064c028c3bd013100461be83a107c60042011c64308f2099a008c023007e0324008805103fa311c0918b06802303241ed801106e60df40c981b71d6657a411580c3024a01f40dc81951e8e03f40f28075008629b4399861d1e6d032601180110f3e00fcc558cc503fa311c50880c91bf1014660783b915a1008e1f183db0326014400883730f3e0df40d780dd03ee0754011835706aa010cb5381dd04c65a34100893530321d6c04d80b1081a3c720eed627068e0d541ab8373032600fc001832d23ce3c8469386152eaa195477780b103ba0b3c37898bd2626178a0eecf1914e60aa48898e7314bd07561d78bfb07722afa06ec3730c6e03740f2829503aa031417982f91e120ac40f340dd8f3e03720d7c19300220dcc028837d007e000c0fb80a30116) (q (ReplayFast.packedGroup 6 0x240118d91026217d4c6887b101f61e9c1e38dd711f623cc40a88eb11ea23a48e088e7117a1614090807b00e20024487930d0b9203f40ba8d9507de134453e931d0f1a0d7c33a82ad1a2a56340898d8a804701ec0048dd7007e01fc03881b7024201ec2fa98d10f6203ec098802302861c0492e857129f6158c07880090312483c3d382030bc617bcae3809d11f623ac47a88e9238216143ba809f1a9658d46a293f50f1a28641f785211ba1027e47d88f3102a23ac47a80091bba002498e8dd301c24d3201fc07f00e206dc090807b0bea63443d881310046050c380925d0ae253ec07880090312483c3d382030bc617bcae388fb11d623d43ba84dd09c604dc05b8e5b013e0522011c12100fe01c4907813100f617d4c6887b101f606dc1e380f1001206242e7807d11f623ac47988f5102a008cb4f8775007e037c500814105fe01cc6a38d4b2c6a35040a4d2c7263a05d41af91c71ba1008e011813082271ebc2d38112828701c4098807b024217d403f98d10f6203ec2e780df00aa139c32b413f8a46585426084511d8e2c6207ec00901f9008e03d8009004504c603f807100f600247888af6824317d403d87da8227173c08985fa8193487c06441158b9e340207ecd8f087e398a064c59909fe17841fc925701921264c1283aa81e30df403fc0fd00f701fc3e8807b00fe01c4b3280f1022a04840588a05046206dca2985b72db61fba090c18727ce01542738af4822b01ec0389665021f00446b740f180e208c40db807f078208ac08a807d00f6599402a8a051b8a043c19584cf1ade02c40c393e680f701fc3e8807b00e208c40db807f078208ac078837309660ddc1af80fb28a607fc2e185b70b9e01542c281310162593cb6d813f0ed6139cab088e714665f1445e81212a7629f4700413f95aa2c1434087590e4104c69f1821a81e301c411881b700fe0f0411594530b6e173c00884b301e202c42c9813f2ef616c4643410f846206dc115835b105d01fe03f8071002259940878dce80ff07e40388011080608c40db85cf11f623a48f0820f02ea039499c85b7026203c405884432db618b403f41318806039447d88eb11ea1614008807102620d7c4f88791267216dc11881b713d609b4b7c4131802201c4b328231036e173c098933903e223ec47491e1243a083c0ba81e90b2602c40c38d871b121e643ad413180e2004411881b70b9e07e40988071267216dcab883bd03f208c40db85cf0f4223ec3bc88e711d248a48f087bd041e1b8c3b7813f0162061ca008d7e826323ec47491e1041e05d40f485930162061ca008dbc821f37349718d6e819f3604ab08e1680ff0ef43d5400b8016005c05a407bb15601c603d807f001201c45c9407b82b201c6038807b00ff05f403f882311d247842388407160901ee03d87d1002235fc02a80cf02b901ee0388823021e05f403d88e923c201fc2388b04821f01ec0088d7e80f701c4203807b026200440ae8d8100e200441be882311d248744739229042e002494594250762221c4f689e90b9e043c7b08d75028624b46bb407b80e2208c474921d00fe01ec02a413180e205240988071002222c46b741318262057603f814f80222b92098c07100fe159c57a407182621f4402a807f00e104e6291893682632e8c097c15d023f4b8c5d0411385ae23a2078c187169101fe078807f002217d4004811f0226159ca9281a9136a36fa089c07f027103c600883a900ff03c403f823531e6052203fc23531e601fc11a867b0262004411a807f078206ec19287d101e2208c47498650b0e04bc0a781131b0a3694b6e81f90f3e3b34c40414fb0ca173c2f28d871b4e01140fc8453212a427c766838111b1044e2c3812f1ade35d40fc8112826301fc3e88055002203c46bf8461104623a48f081311ade1b6c0a7413190461184475926f115e23a48f08d6f1ae6053c9c393830bc2211a097cdad1b56360c3528da081e308d4c79807f046a19ec07841138262151435240f180fa057406685cf0162057c09788cd12762e8491c8b9080ff01fc00885f50012044c07885671b7e047c1b7411380fe04e2078c011075201fe008807f046a63cc078407f8022100c11a839d00fa05741de811320a6033403f80b10a1a141c0c38b9527ca2e5a0afc5cf0bea02c45f2812f1b6505760088b7e82b300441d441498ace101c6e640f1aafa07c441188e923c2173c07892db12123732078c9ef1ade35fc06680f10161051e3e88e16828b0db469b41438eaa1d4435040cd846a0ef4abb80cd2af904f613f82ed1ab9040e2e68102825f14ac5f440c987da0322047c2e1011d047ebf0982e823700440bc411980220342085c0112755041e00883a2820b00441d240fd80220e7a072c62f08490376008828881b3004418a40b5816a067200fc01f0ab5032618f841a818701040eb409b80223eda04cc59f0215024e19f8f54811f29dc2194089850a0a62040c377095d01fe25b88fd272101ee067843b160d01c65d080cf151500fe0db85630ae20274a468a071175008e2688dd48023008c008808e804700fc01180111c2d01461d681ca804701c40088ddd00223114011801107360144029d3551b9901460088cc28047014400881b700460e6c1018f11241e27348d583c314ae2954631948f163e014c07d85cf032a037c26895cf1402) (ReplayFast.packedGroup 6 0x18bc01f87d681c7189c30c80650db2064c0c780130042038c07785cd00fa0fa424d84e91376255c0a089ae81c70194010801301e6189c30c86d9031e0622032c193031e409403e83ed09e605fc03280b1282226c2032c62b0c321da40098627004225942e3817f01e61b7c52e80e300c9064e4df818f816e289a0c5c3e304cd06264ab89bb2e8626c20c3c01104e10616c22849909da1b620c0c7610b9505fe03e84ed0e0a12d20bec45723fe125a028c051075a46420b4c3670eb23d3a03dc07b2011057e19c905882bb02dc05881a10eda1e3a06cd5d501b105665528aa306ca2f120a8c10f05f1012602480f4829f1cf4395414384ce050c7d540d981b2237a0a4d3a91f59051e2f0879482870314a1741418d920c1cb34413f8dfa606209bc7d1016202dc2bd85cd0bf63094474921d30a20152098c05b16d504860bc8c2c822b44348a2828705220a4c8788f6d04de45aa089c365184903c607893e682231784251410f822e2882078c05509c230e2019c0331849016e1b3987500b5038655380231601035e05b8e0e819f30c405b8db680732a945fc8b41184e00e461440a9815214640d281e48123024442840c9832205ca035c46d006601aa05fcd09016e303205cc3771a65029e011817880c30a940308f350556418204fcadd150e2b4cc3a8aba813b3b9c75d852d1dd501fe30b832880e3286c47d4061854a0a7c14e8f3e80bf34cc05b8c1080b7008c5ad85870046173c2fd88eb11ea2d6ca9285590d3e330a029c587035a1ffcac9403f80fa045c04e4033807e00cc6fb8053279e23ea029cdcd007f0044029803f00465584651403f807e4d4c00880332ac2033c6ba8db100af1f4402a403f816e00fc2c98057002200cc011984d1b86239c47488eb23c223d402d921902ea017c08a8af480bf1d642fa87631b82545481e832c807f004401f4057802200cc6e18d6f309a23a490e96bf00a9014e06b80331b8500fe01f81f301c100ce0298dcd00be1f44029805703e6004401980b71ade03245c8859311f61d6447488eb14f6015447a88af02ea139c75883f31b81017e02f80531b99017e029805f25c6373a02fc10f00a7014c3e8806080a702dc038859300a6015c01985cf00be3ac40ba924b23c223a43b5805480bf04a447d88eb00aa37ac2ae88f5115e19fc02f886480c3015c0089355019d017682b833320b1015e01f80231986017402b80b680bb004401980b70bc2008c36d9561194e029c5ac4053877200ce02e8dcd00c20174019858530e6239c008805b25c61f446e7403380c201740198af50b0a61cc47588af11ea23a48f080b70b260044029921900aa37040ba84e107e5018601f805d816e00cc2c9858500ba4d540788b05028e1614c3988eb115e23d447491e1016e164c07885cf0022014c02a8deb0cfe1384925805f82ea529202ec023198602dc01980578b2616140784053a4ae5deca07403380460444019805719aa014c3e88e4680af015c01988fb11ce0444203803f0022016e05f87d11b11015e011803302222d743e8807e80670444019809f26aa051a019c061104623ac93788e710f2477c926856703f2044438985850b9e17943cf93872a1206cc02f81030eaa1d440198177013e4d540d693f905b602e41c38251063621bc43887f10fe62224080805700ba016c30686c303a618443c287890cc5027e0308567013d03f60088ca280c3044401180fd00c21f445fa40fd8b0a02dc295879f30e655849c381b3020623a43a891e101fa54aa088c113022201c457a88fb11d649bc45788e923c202dc2f085cf026237040908054826323ec47391df27f203ec0d688eb24de23a48f08585016e3ac428081752c421e0c0e6411380e22e42088c023196601c62c280b700e261cc47488eb23c222bc9378111022601540988deb1ff63ac2098c5e10b9e0486059921882272e84088c58502a103f6019879f11ce21e40fc82db02d20e1a038c02300e2330a059c4e10cfe1e942c280b280e3161405b85e10046004403888fb2ac21b6c9c381b311d62d6465388af24de211a078d6fd0ea606ca070cd6f172203267798822817f591c6b7407f80fe2ed205bc0b1017e546c05b40bf802235fc058857b0b9e01cc2fd88e923c20f3c04fc011013d01fe9aa8b9080e702c4008807300fe008c8e18abc80ff546c0a78073816202dca8d80730162004403f87d11b0101fe8c488e900fe35fa039c0b70162546c05880b7231223a48f09219019202c48c488eb115e23d40088175207a01cc1af952f2a8501ce0ba823b03ca029411d876d0af605d481e81e500e60384b71852d0eae367405f979681c31a6c68b90be819302c405b8011231223a40e38b7e816f02c400891c3013f008c651409d8c3212f203fd21d0b9e1d5c7b0407b867e3ffa038c0230b1500fe659802380e201fc4e6807b0012377403880230be6164c2e7803f013a13442fe88e7117a01ec03f85f5025204843d880fb016e050c07880090312027c06481151ba502de04e807f00460484008884b0406148c03d85f30012169c22884530b8a17846c692df1cb5027eb0a8dd0813b002403d8dd4807f01ec0118071024217d403f98d10f6203ec3d3820301e200240c481430be62c7c58d858511f6239c45e813f162e032458c84c30221008e0388121104e01fc038812100f6)))) (q (q (ReplayFast.packedGroup 6 0x4400186bd020e56b43eb884b00c24ea4aa48655126601f40c6800f0db21ab419483990b6e126425f80632a9e155a031c0b100220574a7e87570a3d01860028001007b0f8c3214005800a041a01cc0391fca0ce47ed403986620cfc7ef400580061f5c35786d90ca65014a5e800500020f6c1f18e3d0ba2038c008838d007a1efca5885630aea051c04982bb02e607a408482eb007258ac0ad812b00c22b4a01cc013071a0aec0588011007e000c162806305961c44013808d014200e434580b703e9024e07186af0db20f6c00187d7007a52c42b181470aea0f8c1c69405000a38f400886bd02ea06840f68041012658ac054827b01620044001857f013a033ca3081370eae16ac8fb8c2c813b02c40018a81013a027c06b8b0101be084a04fcab3060e322a04ec0b1016e03c201ec39300061abc36c8653280a52f4002800107b60f8c2e880e300220bbc114803d05da0a3415f8109013a178492b81110abe1cec23e95f702c204ac04f8158821300440c68092807b1abc36c800501c6051c04e400187b6038c0088003092a1214a7a80010d5e52f47bb839324aa1b642af8795007a1f5ca58809d85da024e14682bf0006017a01ec5690ade23fa000c01129ea038c249848d07c60004a0292550db218cc04e80e308c200f4844905521164214049903722aa0cf40c740938126063c846403d81c611840be818905a241e401e8109223d00f6168829b007a40ac8178093031d00f601e833d031e092c0d1912c8313417c02a872520c105f60be90f5021243ca0bec2d1224e4494084c72500a902760088003013a212c3eb409d8026041c06e8047002253d4071849507c600fc7628108800300442e895ad00261aac071849507c6174400894f50002041c354803f1d8a027402380dd0213577447f800b063102761ed83e3002253d424980030d7a0634058809d11fe0e3c15d80cf01f602dc0bc94b1292a04245c440fb8022309204ecf0d1e2a3afa000c107002253d4071849307b60f8c0c98ec501f6148c00080dd01620b4404e40fb80261aac0718485092a06243548493091a004401f817d018e0e3c10280fb008e02d4aee40fb80260044a7a80e3007e000c15d8055060e0be417a80fb052a01a40f286bf15122a94576872d1579065605b811a8327174400895ac831f191c01e82a30852212431d418d8bc256b42a14189ab1e119c111918c830b40d419b8a2f06620ccc0c2418785660bd20c2d01705a63e0a0bfca7302820b5416d8ad682a706ac84240e5867642aa047c0e502820ccc047902682833ecc7e040e59ea60b5416d83331f99038e07280e2822f050453940af94e6045c19980ae813302640a99159067645ba0b3c01114e9054e04c8341066645720a0c117066a455c7f882d3225d045e89a8fdd05a6446a071c3e30dba0f8407190a681d3116c175808081c7041c1f1809701121b7400880e31e0a554c46f9011071a0ccc84d40e3820e0f8c04b86dd21860d0419a90112136038c1c688de81c702240268f230fc60f6c1f083e300224ea400180f52bfa4ffc07b926101465924a68851105f21c3c3eb40af9ea640b204cd04f20760cd48204097812e004402a95bb01121b7400180990e9e554c58183e1008602bc18383e303ca5c945448b89171a2e140ad87b3022e03ec49a893f170e22f492693cb0a8e5722057c0112b761a5204cc6dd00220154add83e3211e1b74044801100aa025c1f183e1015e0264071814104de03a20a0c3e300225daa074c01100aa56ec04486dd05663c8c8fc80812e4a2e140748b4081330f8c1f080112b763fbc1378f232e4a079404c40e3860e004457480e9154902be00880550cea1b741f183e12b76063204bc0110dba0154add80891e0a53cc32783e307c20632044c6dd03161b74044805507c2025c1f1814101aa0044add92610132347c7df8faa813300440018b8916822e145c684db0132054a04bc0890dba01541f080112b7602ba044c6dd020e0224072809707c2038a04bc3e121dd022604486dd06be025c07a823b028303cc7d5412582363022079cf631f7e0792072c0550d961b246fb40898dba0f8c13386dd020e0f840798089071a03941f1801124c23ffc199905681e71b74077c3e31f55039608386dd03c202241f1905881c7590c044c38d0111025e36e818a811302247b1809701c60b8c20f8fce81c744d41989140812f0b747c740899f220cda03bca8114ca3ff403b8fe506723ec203ec01112663d24aa44075a1fa0b847dd4065a22a3f1201fc03f004a282201fc009135500961f1825704a63eac31483e10c36094c12a86d90e720afc04489dc804314e424c40198026095ca8740158032022c0f2800b80260054005401b8586612415e40138026006c0128021048e282c0048167134500860728020803700940108013003601f41f683eb204613dc7999765024a090a012d0250043000c3f08013803601f41f480130c4e008430c80252be603bc2f084ef1aaa099425a4025803601f41f483ed0c4e186401285e10309009600986270c321b7c0c3818a8037000c03e83ed007e019403a801b14ae294452787570b96293427980248037002400d8075012e009403e83ed09e6019450985cb144501d60bf8025807e1f8200dc013004a008400d89bf0eae26ca032c075007f063c4dc80e300ca) (q (ReplayFast.packedGroup 6 0x21c00c808901fa00446128d7f016e173c0f9984d024623a44758ae523c21904457926f002a48646ba8b7f02ea17847588d730166015a00cc089002200646c04087810e002407d4089804603ea00cc0030f761f6c3dd8011184a35fcc2688e90c820064651984d11d247841e78ae4810f00446b840819f0e455c16d8fd880fb18e4214865d2fcd01cea1780dd1eca17840634033866a4192012c025002200ca009c013023901c6009813c80d3004c099401f8026007a02fc0131a9d016e00980b480a7004c20e403580261a22013c013004d00ce0018179185a000c03e8c40804b00640088015004a008c3bc8b43188a00cc6124019804a0054097801900b6009401a879900223094411807102064aa447486c90d9e1d448f08055194627a44f6872d2432231c0bd8177043e35da01ac05b0b0a00943bc8003079604a462288fb016e239c47491e11afe00d41b68145198628c451a81ad0e5a1f5c38985072ab2231c6f58e01099203fc95181011e1e0c4490c853d10c500d666180b711f623ac47a85850ef21e443a792570f2649bc45785e111ce173c2f481ad00a64cb46f58035085e109c4238d3711aa01541b8867c80b7009400a86e700b63112019c79902d1009670b802500063842012c0151746004462384071b010066001801500322f6c7498c791d32101c0088da8803337dc06d80190ef21e640b480111ae9006e00980cc80332e5c00ac05f002a1f543e880190022048200cc23b00320ddc00a87d1014640f4008801b004a5474a6881632d4647a417882eb00e50096009801906ee08ec01283b7014600543e8805f0022589481e87370e7e0b140268c25032a06440a882cb0169009602f801100650056083800300320ddc11d8011002a0204000805f012e028ca3e9625004a40f202fc107002608ec197801906ee028cb12805f0fa2005481e8175076e01a4043808902ca1cf439f8a6d315a013430b949306321b840da93a70732226c05881950f2e15e490a8c448113011c8f4901929a21cdc0a84087865e00641bb80a300d208ec02f87d1207a006c28392a702c65a8c17880738e820acc06b406980320ddc02f80a3207a0cbc00d823b05960bac07491e90a0e058a02fc32f00320ddc11d8015014640f400d947d2c4a000c0718001020e00961db80d3004a0e4c17687cd0fad0096012816d02de30ac3eb40258026009c35f900c8033006402a80691a6e017c034802506e6304468987591492631449f405f8006009403480b8804b006402f80e300260064012809b04760ba4035c00104cd017e02f8195010d017e00c80e3020e08ecb0b85f1003201a43d380110136000401f801500be004c291831f0bc20ba418c8a6d0b8a023422c80a102b500663e880690faa0064094809300e6304200cc019004b004401240198026022418f85070476006417480eb00d64e9c087816280d7004c1b980890bc21f5403481df03b64abc18480c9278a08140354019802602242f0831f0b26141c3ea806904764a9c0b0808b012a0dcc0ef925b06126094292806b06325aa400c83d90731025611d8089254e022c2838161063e026c04686428127046c60e408d8026032c10a8018811302243ea806900bd02261f0808d013608ec8078267011247a4757408d87c208ec77e85930faa01a40468eaf03d2538c0db806b0a820e6c068408d845a0664370801307c2164c0cc803f032259743ea806900d60f6c0098593047610140cc803f032e0c643e88efd29c6064405a822d0c3a04643c0873d0e66128ca6885af0b6616d406183990842006425c4089a01e03dc1334087982201a61f082850136021c14680690476004400a810700061f5c3868282810f01a411d82850136022400181070fae1a6c1dd8599256614040528573029501a600887d1011a01a404380c127fe47a41f08eae810f004c04f8107011a0edc043828500d208ec77e80cf01b2037c80c8483065207bc814803f012a23f404e83190d320e6432585b521aa128c049409d8026021c04f8107011a0edc0348285019e0364334823b1dfa406424183290cce40a401f88fd02c60c641f083991dba02742da80c30b26630206fc61d3029033e8148f0905063b94067861d029a1d02034c09f011a0a1411d850701d603b406f816301e201a4b5293a707c20272078c0df011a027c04388f101af004c01f823b07c2035c174876c81bf0234083809f010e0a1411d808b014a5a8406780d905ee12047d540d987c20a3206bc013007e08ec1f0873905d2024c86a40cf9e120edc17c408d813e021c0464093832a024a04fc087050a08ec06c40958e7e05544784087802600fc142823b07c202543e88015013a021c146873f013e05840b280cb01430854957409f80260ba407940878026041c1f0823b050a02543e88015013a164c291803f010e0bac1418ee9059619c40da92af05020794023815a813b1db40ca811301260a14b0f8ee50229024e05887571889023611d8642810f08ec14280151dc901f6197817880f7392c7278e5f099639b2030c06100f60cf4809407ba1560d0c82c405d80f6206402e407ba00e40241988ffe80c709140308183145a0d0c19e90aa80c301ec80a4005800a3b8c775400586620cfc78b400187c6000400292550d5e0f6c32180870022061a002c00500020f6c1f185d101c6) (ReplayFast.packedGroup 6 0x5c2c98090804f00344998019059600c2007d665020d002e08283e107c60064008800b004e0034a7a8035005e155c0078341200a3e041699002804f0184ad7805c801704141f083e30032009c005805c804f00640068035005e02140138fd4806b00d402b90150666427202bc3350682401a023c04700a20b840a98f99066a3ea2028d09b21860cd48534047a12622fc842403b9a163444677818119ed00c608b817f14e600c419a82e1010100d684a80e5201100be1c68166804f01448614017832e009a007d08520ea0b4c7cd400982ca15b40114007820a002400c801107c2041c00b8007071a002c79194f3001a29cc007803a8017041c1c68020800f005c08383db07c20f8c008803f003200bc085800d000e269c30f87490eda00d40108391018a017404585370a6a011c7b1942f08fe01a40228461001605ac2bb8421087a058c17787a3004900d6006818a805f005c1f083e30012006400880351e4653cc04c802f05c2019402c402f805e0ff201ac01907c200d200bc3e10e720002004c011000600241f083790d1a1f82004c64b0c9e185c008801900121b8400b803587c6001200bc0030fc2193c32580090c9a192439a868d0c26004430b86e1020a00640088077002e21a4ae9801d802a044407a4017820e0f8c00c8017003a0a0c02b942f052a0054043807925490026325864f0c2e184c0088019057601c41938329071a005c00487350d1a105a004c64f0032192c15d861700220c9c1c686490c2a00fc0108009006a01b40f040098c9e192c30b801100320aec1938329071a01c403a80210c9a01ec3248a6d02e2000c34d8009136a018a03dc0030a86178407187e080130064001801508c6028ca4487df03d6055c2b1985f001201ea03ac64f0c92006432582bb071a3e245364071803200441c48327057501960328341066644da032d037066a40c201dc08106823d4c81340378bc20522018ca73022e2b5c16a8f8d028100be0178fdf06663f92017c34106763f6a007c0112752003400c803700ca3d4c16a90331fd63fc401d834114e6025c796800f1f7a0a44018802f1fdd003e157800e80cb003401b8011275200647e48f871f0a0cec1a08fc114e6025c00782b9055e019201bc01905a60b84197912f00e240b4c2386170fc600dc53983350dc2446a01bd3a92252025c01b8f5a80e30cbc9d4912906820cec890911b012e3d6c0078037806e0a1415c82af225600c487f402380462ae2037c12b00b501b61b183651a51017e0118ad08087000c021405b95c6008e011805b00062a9c0708abf011a2a2a011cb0500322a9c3cc805b037e2bfc2c98023157e07cc5088afb012620dc474894730e661a42a585490b060864a1e8af9094a1b8cbe78afc80b7000c3dd804382362aca019c3e300861abc36f86550ca2006408383e1071a0016043808b000a00cc04a40438086016c321404380221b74aa48043029e02ea02dc01129ea006408380f5002a49841f0805b071a03e415d405b802253d4010403d8ca256b4a5b88ff045900ae230802480430f8c321802b002a00841f083e300320044762904d00c2011c0ce816f010e0cd404a402b804203bc1f083e30032004401e80f51f1212542498061285e574c25182c08043041c07783e100021cf41f183db0032004432895af005a1db40158119296e0e642e0820500b6017c010818480bf16e4aee805c80b70054321805d01da0672007c26904d6003c03f40138026019a005c03f0015012e05f804a80b30f848424045807e016a014c06d00523df409d8ff4805304d4c5d400d808a00a40088f05120a2c0caa98659069a1db438e94c52e520414006819302320c7c3e880190022000c1b38070801b04141af8043001e003400c80110006094c057806f00b20d9c1f1805f00e35cc408f8b9c80b31f440388058808b01d4581800d0052010c00780111e0a241400c955304a60114175810506ce0f8c02f812b02b62a2a022cb03001a271401480452aa604141af801907c60224800404580520d7c5818043001e003400893a91e0a241400c955304a609cc1618367020a0f8c02f80450d921b4402a985b172d01d635e802900223c1400c95530cb20d34047405981c63ac4675402980520412018c89710aa239442988030cbe016431c842d00621a14ba1808280530f8408283e300223c140148153214d00a601480e70e8e000c1f187db2d3e0e82015c119002217843b64029920a0a14581802900224ea478280e7045a174408284610e2600ac39e83e130b6428c85090a900fa4292032c2d500ea01947e3844f1e51025e15b8f0080e701cc07a4095820a00141f19056807302547b1400586620cfc1af800500723f2c54082df05a2457488e93a3012b52f47bb839311fd00e6198833f06be44dc16e8038812717343af408d83e6173c8f6801881173b0476783311d950226836833320d5021e855815f212901ee03d901f21ee0d04875407b80f6412c19f903e80f70cf41a1916680db422c7d0812d1ff10026001807b00120154001808700da132c674408789c2133c672406d800633e472f80098c6a0022028c34107a10026043800907960064001806d00a2311a043c0bd00120f2c00c800300da31142c2984d11d65a7c47a81c4804f0644013405785ee0e2c17d4019803200440018d7a8033))) (q (ReplayFast.packedGroup 5 0xf841f180110fa200149d4800d001624cc0078013285e03d400bc2c102223d92009c01500564982007c00d0032237c0178046800b001408280210fa20f8c005818b028600ac7b14005820a002410b8021000e0f8c1f087d100661cf436994bd001e041c1c9838d002a1b54008803f0032002c00289fb011600b43b685370a6a53148e4803d25ae007c03380170052016a007c1050e7a002401087d107c20f8c003800b020e0e3400c80110342148c007808b0071003e01994bd002200fc08381a100a60b0439d8217001e006c17582bf0025006e00c816100522a2c02198750045004e02080110e76118401280aa801f0b14953812713f601ba004c10507c20f6c1f18007003200440058107003a004c0dd800f24f606747ae8869034215942b9804f058a112c00d87d1014e009c39e93230011009e082801d0026002c00883db001e0f8c0dd886904cd006e00180e30002178400d981c80270074082810700160f841f180070042004c01387d1000600041c883930022068407181390be2148c1c68019031611fc75c805512e21c7c01882ed057e2dea018c9fb12e2133c17682bf1931009e082810700060f8c1f0812500260074010838d0006006402580050e9e4b8c01d4013820a002c0ba8003004e049401a8191020a00c40058175020e009c00183e307c2049401a8593032e148c00a805f003a00841c9838d002200fc00c80050116050cba680730e7a004c0144031820a002c1f183e1002a00740008142804f041400a8107003a00841c9800b07c20f8c00885f10fa201cc035401d820a002c1ed83e30022611c30b80270dc20072013c1bb001e198200ec105001a00449d4800b02ea000c0138031024a00d400e926100560122018c02700160414499800d020e006400880030be21e9c3e88073002a012c0188054809701646844031820a0f841f180190d920142013c00b020a1f8c0268933001a00449d4810707c20f8c0038019000600c41c98391004e015c3e8805d002a044402a804b015232ac364915722fa0c1c37d405d800632fc08283e1004e002c083800d1266006401883930722015c3e883e300b204340284057801601344998105001a00449d4817507c6000c092803524ae04446b381390fae1cec35c805f015a049c09540358032000c058804b032a15ec90a8799181d009e0038105001a0f840058933003200c41f180e30fa2009c3a082ef02c200a402f4027820a041c00183e307c2038c3e8812500161f8c0268019002212fc013803500b21d6402b40598262303202bc019027e00ee607862116d900d60ba803f002e02c4655804b015215ec299803a802f) (q (ReplayFast.packedGroup 2 0xc01083e1000a000407183e3000e041c1c8839300d60374062942f002a3b6423f8055003225c438f82ed057e4c8a001c00b020a0f84002800107c6003c0268175020a003400893a907c2001400080e300120f8c00b942f008a00540b781a1006e15e406a8019000601440868c4529723bdc5f74005820a) (ReplayFast.packedGroup 0 0xb020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41150 : (runProg 6 (evenMask 217) (s41150,get4 s41150 0) p41150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h78 h87 h88 h91 h94 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7174 u16 16),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R Z4464 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,(R Z5064 u78 78),Z1772,Z1772⟩,⟨(R u128 Z2475 128),(R (R (R Z5691 u27 27) u91 91) u126 126),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z162,Z3609,(R Z7330 u16 16),Z162⟩,⟨(R u87 Z981 87),(R Z4732 u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1975,(R (R Z5176 u78 78) u126 126),Z1975,Z1975⟩,⟨(R u60 Z2646 60),Z5803,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z318,Z3791,(R Z7502 u88 88),Z318⟩,⟨(R u22 Z1214 22),(R (R Z4844 u27 27) u91 91),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2088,Z5299,Z2088,Z2088⟩,⟨Z2821,Z6434,Z2821,Z2821⟩⟩,⟨⟨Z474,Z4080,Z474,Z474⟩,⟨Z1479,Z4981,Z1479,Z1479⟩,⟨(R u43 Z2246 43),(R (R Z5597 u27 27) u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z6901 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7198,(R u65 Z30 65)⟩,⟨Z750,(R (R Z4491 u27 27) u91 91),Z750,Z750⟩,⟨Z1833,(R (R Z5086 u78 78) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z5713,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,Z3639,(R Z7355 u16 16),Z183⟩,⟨Z1003,(R Z4751 u78 78),Z1003,Z1003⟩,⟨Z1995,Z5207,Z1995,Z1995⟩,⟨(R u49 Z2682 49),(R Z5852 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3854,Z7593,Z344⟩,⟨Z1286,Z4867,Z1286,Z1286⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5348,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,Z6612,Z2853,Z2853⟩⟩,⟨⟨(R Z508 u78 78),Z4120,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126),(R (R (R Z5000 u27 27) u91 91) u126 126),(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1569 u78 78) u86 86) 94) u126 126)⟩,⟨(R u45 Z2306 45),Z5625,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3121 45),(R Z6926 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7253,(R u65 Z63 65)⟩,⟨Z823,Z4521,Z823,Z823⟩,⟨Z1876,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2529 49),Z5743,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R Z7392 u16 16),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z4773,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2050,(R (R Z5254 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2742,(R Z6236 u16 16),Z2742,Z2742⟩⟩,⟨⟨(R Z375 u16 16),Z3879,(R Z7648 u88 88),(R Z375 u16 16)⟩,⟨Z1323,(R Z4908 u78 78),Z1323,Z1323⟩,⟨Z2205,Z5372,Z2205,Z2205⟩,⟨(R Z2889 u88 88),(R Z6775 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z565,(R Z4185 u78 78),Z565,Z565⟩,⟨Z1608,(R Z5019 u126 126),Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R (R Z5654 u27 27) u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z6960,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R Z7302 u16 16),(R u65 Z116 65)⟩,⟨Z923,(R Z4616 u126 126),Z923,Z923⟩,⟨Z1943,(R Z5153 u78 78),Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z5770,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3738,(R Z7432 u88 88),Z262⟩,⟨(R u22 Z1111 22),(R Z4797 u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2066,(R Z5275 u126 126),Z2066,Z2066⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z6304 u88 88),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4004 u27 27) u91 91),Z7750,(R Z403 u88 88)⟩,⟨Z1425,Z4928,Z1425,Z1425⟩,⟨(R u107 Z2228 107),(R Z5401 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,(R Z6823 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z606,(R (R Z4268 u27 27) u91 91),Z606,Z606⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z5040 u126 126),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 Z2360 109),(R (R Z5672 u27 27) u91 91),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R (R Z3316 u124 124) u126 126) 128),Z6993,(R u128 (R (R Z3316 u124 124) u126 126) 128),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,(R Z7178 u16 16),(R u1 Z18 1)⟩,⟨(R Z665 u78 78),(R (R Z4474 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1777,(R Z5068 u78 78),Z1777,Z1777⟩,⟨Z2483,(R (R (R Z5696 u27 27) u91 91) u126 126),Z2483,Z2483⟩⟩,⟨⟨Z167,Z3613,(R (R Z7336 u16 16) u88 88),Z167⟩,⟨Z991,Z4738,Z991,Z991⟩,⟨Z1982,(R Z5182 u78 78),Z1982,Z1982⟩,⟨Z2664,(R Z5816 u126 126),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z329 87),Z3800,(R Z7510 u88 88),(R u87 Z329 87)⟩,⟨Z1218,Z4849,Z1218,Z1218⟩,⟨Z2092,(R Z5305 u126 126),Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R Z6456 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z480,Z4086,Z480,Z480⟩,⟨(R u94 Z1493 94),Z4986,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5607,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u60 Z3067 60),Z6906,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z7217,Z35⟩,⟨Z774,(R (R Z4497 u27 27) u91 91),Z774,Z774⟩,⟨Z1849,(R Z5120 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z5720,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z187,Z3654,(R Z7359 u16 16),Z187⟩,⟨Z1007,(R Z4757 u78 78),Z1007,Z1007⟩,⟨Z2017,Z5239,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z5862 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z3861,Z7614,Z353⟩,⟨(R Z1304 u91 91),Z4878,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5353 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),Z6718,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4141 u27 27) u78 78) u91 91),Z512,Z512⟩,⟨Z1575,Z5004,Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z5631,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),(R Z6930 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7280,(R u65 Z67 65)⟩,⟨(R Z829 u78 78),Z4538,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1886,(R Z5138 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2549 113),Z5753,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,Z7401,(R u65 Z231 65)⟩,⟨(R Z1068 u23 23),Z4777,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2054,Z5259,Z2054,Z2054⟩,⟨(R u22 Z2749 22),(R (R Z6248 u16 16) u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z380,Z3883,(R Z7663 u88 88),Z380⟩,⟨(R u94 Z1339 94),(R Z4912 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2213 43),Z5378,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R Z6781 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,(R (R Z4206 u27 27) u91 91),Z579,Z579⟩,⟨(R u87 Z1618 87),Z5024,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),(R (R Z5658 u27 27) u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3242 128),Z6967,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R (R Z7308 u16 16) u88 88),(R u65 Z126 65)⟩,⟨(R Z930 u86 86),(R Z4642 u126 126),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1956,(R Z5159 u78 78),Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R Z5777 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3759,Z7445,(R u22 Z267 22)⟩,⟨(R (R u22 Z1121 22) u30 30),Z4830,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2076,Z5280,Z2076,Z2076⟩,⟨Z2795,Z6332,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),Z4034,Z7759,(R u1 Z414 1)⟩,⟨(R u60 Z1431 60),Z4933,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2233 107),(R Z5410 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6842,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z614,(R (R Z4421 u27 27) u91 91),Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5045 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5676 u27 27) u91 91),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R Z7184 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4479 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1782,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2505 49),(R (R Z5701 u27 27) u91 91),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3617,(R (R Z7340 u16 16) u88 88),Z175⟩,⟨Z995,Z4742,Z995,Z995⟩,⟨Z1987,(R (R Z5192 u78 78) u126 126),Z1987,Z1987⟩,⟨Z2673,(R Z5830 u126 126),Z2673,Z2673⟩⟩,⟨⟨Z333,Z3825,(R Z7568 u88 88),Z333⟩,⟨(R Z1226 u23 23),Z4855,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2096,(R Z5312 u126 126),Z2096,Z2096⟩,⟨Z2834,(R Z6476 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨(R u94 Z1500 94),(R (R Z4991 u27 27) u91 91),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2270 107),Z5611,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6917 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z7227 u88 88),(R u1 Z39 1)⟩,⟨Z809,(R (R (R Z4505 u27 27) u91 91) u126 126),Z809,Z809⟩,⟨Z1858,(R (R Z5125 u78 78) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5725,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,Z3671,(R Z7379 u16 16),Z191⟩,⟨Z1018,(R Z4762 u78 78),Z1018,Z1018⟩,⟨Z2038,Z5246,Z2038,Z2038⟩,⟨(R u113 Z2718 113),Z6006,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z3866,(R Z7633 u88 88),Z359⟩,⟨Z1309,Z4884,Z1309,Z1309⟩,⟨Z2177,(R (R Z5357 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2867,Z6742,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z525 43),(R Z4160 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5008,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2314 109),Z5639,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3179 u64 64),Z6936,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z7293 u16 16),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R Z5142 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z5757,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,Z7413,(R u65 Z239 65)⟩,⟨(R u22 Z1096 22),Z4783,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2058,Z5263,Z2058,Z2058⟩,⟨(R u22 Z2754 22),(R Z6262 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z386,(R (R Z3926 u27 27) u91 91),(R Z7676 u88 88),Z386⟩,⟨(R u94 Z1345 94),(R Z4916 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u43 Z2218 43),Z5385,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z2947 60),(R Z6794 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z589,Z4211,Z589,Z589⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5029,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z5663 u27 27) u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3299 128),(R Z6974 u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z139,Z3561,(R (R Z7320 u16 16) u88 88),Z139⟩,⟨(R Z934 u86 86),Z4676,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1965,(R Z5166 u78 78),Z1965,Z1965⟩,⟨(R u113 Z2616 113),(R Z5788 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3763,Z7451,(R Z295 u78 78)⟩,⟨(R u87 Z1193 87),(R Z4836 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,Z5287,Z2080,Z2080⟩,⟨(R Z2810 u23 23),Z6364,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u78 78),Z7799,(R u65 Z446 65)⟩,⟨Z1450,(R (R Z4940 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u107 Z2238 107),(R (R Z5588 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2997 u126 126),Z6863,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z618,Z4438,Z618,Z618⟩,⟨Z1742,(R Z5052 u126 126),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5681 u27 27) u91 91),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3324,Z7032,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R Z7190 u88 88),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R (R Z4486 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5080 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z5708,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3632,(R Z7347 u16 16),Z179⟩,⟨Z999,Z4746,Z999,Z999⟩,⟨Z1991,Z5201,Z1991,Z1991⟩,⟨(R Z2678 u124 124),(R Z5837 u126 126),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3829,(R Z7576 u88 88),(R u87 Z340 87)⟩,⟨(R Z1276 u27 27),Z4860,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2100,Z5344,Z2100,Z2100⟩,⟨Z2846,Z6540,Z2846,Z2846⟩⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,⟨Z1518,(R (R Z4995 u27 27) u91 91),Z1518,Z1518⟩,⟨(R u107 Z2277 107),Z5617,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),(R Z6921 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7238,(R u1 Z43 1)⟩,⟨Z813,(R (R Z4509 u27 27) u91 91),Z813,Z813⟩,⟨Z1863,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z5731,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R Z7386 u16 16),(R u1 Z195 1)⟩,⟨Z1030,(R Z4767 u78 78),Z1030,Z1030⟩,⟨Z2046,(R (R Z5250 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u113 Z2726 113),Z6118,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z366,Z3875,(R Z7644 u88 88),Z366⟩,⟨Z1316,(R Z4899 u126 126),Z1316,Z1316⟩,⟨Z2201,(R (R Z5362 u27 27) u91 91),Z2201,Z2201⟩,⟨(R u128 Z2877 128),(R Z6766 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4172 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1601,Z5013,Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z5648 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6944,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R Z7297 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4586,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R Z5147 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2557 113),Z5764,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3719,(R Z7424 u88 88),(R u22 Z255 22)⟩,⟨(R u22 Z1102 22),Z4789,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2062,Z5268,Z2062,Z2062⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z6280 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z397,Z3998,Z7693,Z397⟩,⟨(R u94 Z1352 94),Z4924,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2224 43),Z5393,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z2959 60),Z6812,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z594,Z4231,Z594,Z594⟩,⟨(R u94 Z1652 94),(R Z5034 u126 126),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2338 45),(R (R Z5667 u27 27) u91 91),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u126 126) 128),(R Z6980 u88 88),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3589,(R Z7326 u16 16),Z152⟩,⟨(R Z959 u23 23),(R Z4704 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1969,(R Z5171 u78 78),Z1969,Z1969⟩,⟨(R u60 Z2636 60),Z5796,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3769,Z7479,(R (R Z299 u78 78) u86 86)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4840 u27 27) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2084,Z5293,Z2084,Z2084⟩,⟨(R u87 Z2817 87),Z6410,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z466,(R (R Z4074 u27 27) u91 91),Z7823,Z466⟩,⟨(R (R Z1461 u91 91) u124 124),Z4946,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2242,(R (R Z5592 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6872,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4452,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,(R Z5060 u78 78),Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R (R Z5686 u27 27) u91 91),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,(R Z7062 u16 16),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7175 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z660 109),Z4468,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1773,(R Z5065 u78 78),Z1773,Z1773⟩,⟨(R u128 Z2477 128),(R (R Z5692 u27 27) u91 91),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z164,Z3610,(R (R Z7332 u16 16) u88 88),Z164⟩,⟨(R Z986 u91 91),(R Z4733 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1976,(R Z5177 u78 78),Z1976,Z1976⟩,⟨(R u60 Z2648 60),(R Z5805 u126 126),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3793,(R Z7504 u88 88),(R Z321 u23 23)⟩,⟨(R u22 Z1215 22),(R (R Z4845 u27 27) u91 91),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2089,(R Z5301 u126 126),Z2089,Z2089⟩,⟨(R u87 Z2822 87),Z6438,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z475,Z4081,Z475,Z475⟩,⟨(R Z1489 u30 30),Z4982,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2247 43),Z5601,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 Z3054 60),Z6902,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,Z7200,(R u65 Z31 65)⟩,⟨Z761,(R (R Z4492 u27 27) u91 91),Z761,Z761⟩,⟨Z1837,(R Z5087 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R Z5715 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3641,(R Z7356 u16 16),Z184⟩,⟨Z1004,(R Z4752 u78 78),Z1004,Z1004⟩,⟨Z1996,(R (R Z5235 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u49 Z2687 49),(R Z5855 u126 126),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3858,Z7607,(R u87 Z345 87)⟩,⟨Z1287,Z4869,Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5350 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z6674,Z2856,Z2856⟩⟩,⟨⟨Z509,(R Z4124 u78 78),Z509,Z509⟩,⟨(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126),(R (R Z5001 u27 27) u91 91),(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1570 u78 78) u86 86) 94) u126 126)⟩,⟨(R u45 Z2307 45),Z5626,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3143 109),(R Z6927 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7255,(R u65 Z64 65)⟩,⟨(R Z824 u78 78),Z4523,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1879,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z5748 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R Z7393 u16 16),(R u65 Z225 65)⟩,⟨(R Z1040 u88 88),Z4774,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2051,(R (R (R Z5256 u27 27) u91 91) u126 126),Z2051,Z2051⟩,⟨(R u22 Z2743 22),(R Z6242 u16 16),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z377 u16 16),Z3880,(R Z7649 u88 88),(R Z377 u16 16)⟩,⟨Z1327,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1327,Z1327⟩,⟨Z2206,Z5373,Z2206,Z2206⟩,⟨Z2893,(R Z6776 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z567,(R Z4187 u78 78),Z567,Z567⟩,⟨(R u87 Z1612 87),Z5020,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2327 109),(R (R Z5655 u27 27) u91 91),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),Z6961,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R Z7303 u16 16),(R u65 Z117 65)⟩,⟨Z924,Z4628,Z924,Z924⟩,⟨Z1949,(R (R Z5155 u78 78) u126 126),Z1949,Z1949⟩,⟨Z2600,(R Z5772 u126 126),Z2600,Z2600⟩⟩,⟨⟨(R u22 Z263 22),Z3739,Z7434,(R u22 Z263 22)⟩,⟨(R u22 Z1114 22),Z4798,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2067,Z5276,Z2067,Z2067⟩,⟨Z2787,Z6306,Z2787,Z2787⟩⟩,⟨⟨(R Z404 u88 88),Z4012,Z7754,(R Z404 u88 88)⟩,⟨(R u60 Z1426 60),Z4929,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2229 107),Z5403,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2971,(R Z6824 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z608,Z4290,Z608,Z608⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5041,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5673 u27 27) u91 91),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R Z7180 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4476 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1779,(R Z5069 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2490 49),(R (R Z5697 u27 27) u91 91),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z172,Z3614,(R (R Z7337 u16 16) u88 88),Z172⟩,⟨Z992,(R (R Z4739 u27 27) u91 91),Z992,Z992⟩,⟨Z1984,(R Z5183 u78 78),Z1984,Z1984⟩,⟨Z2666,Z5822,Z2666,Z2666⟩⟩,⟨⟨Z330,Z3820,Z7526,Z330⟩,⟨Z1219,Z4850,Z1219,Z1219⟩,⟨Z2093,Z5306,Z2093,Z2093⟩,⟨Z2830,(R Z6464 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z483,Z4088,Z483,Z483⟩,⟨(R u94 Z1494 94),Z4987,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2251 43),Z5608,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u60 Z3068 60),Z6907,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,Z7222,(R u1 Z36 1)⟩,⟨Z775,(R (R Z4498 u27 27) u91 91),Z775,Z775⟩,⟨Z1850,(R Z5121 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z5721,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z3656,(R Z7360 u16 16),Z188⟩,⟨Z1008,(R Z4758 u78 78),Z1008,Z1008⟩,⟨Z2018,Z5241,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z5864 u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,Z3862,Z7623,Z354⟩,⟨Z1305,Z4879,Z1305,Z1305⟩,⟨Z2155,(R (R Z5354 u27 27) u91 91),Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z6725,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1576,Z5005,Z1576,Z1576⟩,⟨(R u45 Z2311 45),Z5634,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),Z6933,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7281,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R Z5139 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2550 113),Z5754,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z7406,(R u65 Z232 65)⟩,⟨(R u87 Z1082 87),Z4779,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2055,Z5260,Z2055,Z2055⟩,⟨(R u22 Z2750 22),(R Z6252 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z381,Z3884,(R Z7669 u88 88),Z381⟩,⟨(R u94 Z1340 94),(R Z4913 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2214 43),(R Z5380 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z6783,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4207 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,Z5025,Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R (R Z5659 u27 27) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3244 128),Z6969,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R Z7309 u16 16),(R u65 Z127 65)⟩,⟨(R Z931 u86 86),(R Z4644 u126 126),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1959,(R Z5161 u78 78),Z1959,Z1959⟩,⟨(R u113 Z2605 113),Z5778,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3760,Z7447,Z277⟩,⟨(R u87 Z1186 87),Z4831,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,Z5281,Z2077,Z2077⟩,⟨Z2801,Z6342,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z4036,Z7761,(R u65 Z434 65)⟩,⟨(R u60 Z1432 60),(R Z4935 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2234 107),(R Z5413 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6843,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z615,(R (R Z4422 u27 27) u91 91),Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5046,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5678 u27 27) u91 91) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,Z7018,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R Z7185 u16 16),(R u65 Z23 65)⟩,⟨(R Z696 u30 30),(R (R Z4480 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1784,(R Z5077 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2506 113),(R (R (R Z5703 u27 27) u91 91) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,Z3618,(R (R Z7341 u16 16) u88 88),Z176⟩,⟨Z996,Z4743,Z996,Z996⟩,⟨Z1988,(R (R Z5196 u27 27) u91 91),Z1988,Z1988⟩,⟨(R Z2675 u124 124),Z5831,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3826,(R Z7570 u88 88),(R u87 Z334 87)⟩,⟨Z1254,(R Z4857 u126 126),Z1254,Z1254⟩,⟨Z2097,(R (R Z5340 u27 27) u91 91),Z2097,Z2097⟩,⟨Z2840,(R Z6478 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z495,Z4102,Z495,Z495⟩,⟨(R u94 Z1501 94),(R (R Z4992 u27 27) u91 91),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2272 107),Z5613,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6918 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z7228 u88 88),(R u1 Z40 1)⟩,⟨Z810,(R (R (R Z4506 u27 27) u91 91) u126 126),Z810,Z810⟩,⟨Z1859,(R Z5126 u78 78),Z1859,Z1859⟩,⟨Z2522,Z5727,Z2522,Z2522⟩⟩,⟨⟨Z192,Z3672,(R Z7381 u16 16),Z192⟩,⟨Z1019,(R Z4763 u78 78),Z1019,Z1019⟩,⟨Z2041,(R (R Z5247 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u113 Z2719 113),Z6008,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z3868,(R Z7637 u88 88),Z360⟩,⟨Z1310,(R Z4887 u126 126),Z1310,Z1310⟩,⟨Z2178,(R (R Z5358 u27 27) u91 91),Z2178,Z2178⟩,⟨(R u128 Z2868 128),Z6758,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4166 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5010 u126 126),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2315 109),(R Z5641 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6938,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z7294 u16 16),Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5143 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),(R Z5759 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3715,Z7419,Z244⟩,⟨(R u22 Z1098 22),Z4786,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2059,Z5264,Z2059,Z2059⟩,⟨Z2763,(R Z6265 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z390,Z3974,(R Z7678 u88 88),Z390⟩,⟨(R u94 Z1346 94),(R Z4917 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u43 Z2221 43),(R Z5388 u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2953,Z6796,Z2953,Z2953⟩⟩,⟨⟨(R Z590 u16 16),Z4218,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5030,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z5664 u27 27) u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3300 128),(R Z6975 u88 88),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z141,Z3581,(R Z7321 u16 16),Z141⟩,⟨Z936,Z4680,Z936,Z936⟩,⟨Z1966,(R Z5167 u78 78),Z1966,Z1966⟩,⟨(R u113 Z2617 113),Z5792,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3764,Z7468,(R Z296 u86 86)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4837,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2081,Z5288,Z2081,Z2081⟩,⟨(R Z2811 u23 23),(R Z6401 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z455,Z4070,Z7804,Z455⟩,⟨Z1451,Z4941,Z1451,Z1451⟩,⟨(R u107 Z2239 107),(R (R Z5589 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6869,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4442,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,Z5053,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5682 u27 27) u91 91),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,(R Z7055 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z7191,(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R (R Z4488 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5082 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),Z5709,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z3633,(R Z7349 u16 16),Z180⟩,⟨Z1000,Z4747,Z1000,Z1000⟩,⟨Z1992,Z5202,Z1992,Z1992⟩,⟨(R Z2679 u124 124),Z5839,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z341,Z3830,Z7584,Z341⟩,⟨(R Z1278 u27 27),Z4861,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5345,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6545,Z2847,Z2847⟩⟩,⟨⟨Z505,(R Z4114 u126 126),Z505,Z505⟩,⟨(R u94 Z1546 94),(R (R Z4996 u27 27) u91 91),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2299 45),Z5621,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3111 45),(R Z6922 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,Z7244,(R u1 Z44 1)⟩,⟨Z820,(R (R Z4510 u27 27) u91 91),Z820,Z820⟩,⟨Z1867,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z5733,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3679,(R Z7388 u16 16),(R u1 Z200 1)⟩,⟨Z1031,Z4768,Z1031,Z1031⟩,⟨Z2047,(R (R Z5251 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2731,Z6174,Z2731,Z2731⟩⟩,⟨⟨Z369,Z3876,(R Z7645 u88 88),Z369⟩,⟨Z1317,Z4900,Z1317,Z1317⟩,⟨Z2202,Z5365,Z2202,Z2202⟩,⟨Z2878,(R (R Z6767 u16 16) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),(R Z4176 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1602,Z5014,Z1602,Z1602⟩,⟨(R u109 Z2322 109),Z5649,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z6946,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R Z7299 u16 16),(R u1 Z100 1)⟩,⟨Z883,Z4588,Z883,Z883⟩,⟨(R u109 Z1930 109),(R Z5148 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2558 113),(R Z5766 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z3721,(R Z7426 u88 88),Z256⟩,⟨(R u22 Z1105 22),Z4791,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2063,Z5269,Z2063,Z2063⟩,⟨(R Z2783 u86 86),(R Z6285 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4001 u27 27) u91 91),Z7695,(R Z400 u88 88)⟩,⟨Z1353,(R (R Z4925 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R Z5395 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z2960 60),Z6814,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z599,(R (R Z4265 u27 27) u91 91),Z599,Z599⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5035,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 Z2339 45),(R (R Z5668 u27 27) u91 91),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),Z6982,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R Z7327 u16 16),Z159⟩,⟨(R Z960 u27 27),Z4708,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1970,(R Z5172 u78 78),Z1970,Z1970⟩,⟨(R u60 Z2639 60),(R Z5800 u126 126),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z300,Z3771,Z7484,Z300⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4841 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2085,Z5294,Z2085,Z2085⟩,⟨Z2818,Z6422,Z2818,Z2818⟩⟩,⟨⟨Z470,(R (R Z4075 u27 27) u91 91),Z7835,Z470⟩,⟨(R (R Z1462 u91 91) u124 124),Z4947,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2243 43),(R (R Z5593 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6874,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u45 Z631 45),Z4454,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5687 u27 27) u91 91),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3335,(R Z7063 u16 16),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R (R Z7176 u16 16) u88 88),(R u1 Z6 1)⟩,⟨(R u109 Z663 109),(R (R Z4470 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,(R Z5066 u78 78),Z1774,Z1774⟩,⟨(R u128 Z2480 128),(R (R Z5693 u27 27) u91 91),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z165,Z3611,(R (R Z7333 u16 16) u88 88),Z165⟩,⟨Z989,Z4734,Z989,Z989⟩,⟨Z1979,(R Z5179 u78 78),Z1979,Z1979⟩,⟨Z2651,Z5806,Z2651,Z2651⟩⟩,⟨⟨(R Z323 u23 23),Z3794,(R Z7505 u88 88),(R Z323 u23 23)⟩,⟨(R u22 Z1216 22),(R (R (R Z4847 u27 27) u91 91) u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2090,Z5302,Z2090,Z2090⟩,⟨(R u87 Z2823 87),Z6442,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,⟨(R Z1490 u30 30),Z4983,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5604,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u60 Z3056 60),Z6904,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7203 u88 88),(R u65 Z32 65)⟩,⟨Z772,(R (R Z4494 u27 27) u91 91),Z772,Z772⟩,⟨Z1840,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1840,Z1840⟩,⟨(R u113 Z2515 113),Z5716,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3652,(R Z7357 u16 16),Z185⟩,⟨Z1005,(R Z4755 u78 78),Z1005,Z1005⟩,⟨Z2006,Z5237,Z2006,Z2006⟩,⟨(R u49 Z2688 49),Z5856,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3859,Z7612,(R u87 Z346 87)⟩,⟨(R Z1301 u91 91),(R Z4874 u126 126),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5351,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6690,Z2859,Z2859⟩⟩,⟨⟨(R Z510 u78 78),(R Z4138 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126),Z5002,(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126),(R (R u94 (R (R Z1571 u78 78) u86 86) 94) u126 126)⟩,⟨(R u45 Z2308 45),Z5628,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3145 109),(R Z6928 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7276,(R u65 Z65 65)⟩,⟨(R Z826 u78 78),Z4534,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1884,(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126),Z1884,Z1884⟩,⟨(R u49 Z2531 49),Z5749,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R Z7395 u16 16),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),Z4775,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2052,(R (R Z5257 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u22 Z2744 22),(R Z6244 u16 16),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R Z7650 u88 88),(R Z378 u16 16)⟩,⟨(R u94 Z1334 94),(R Z4910 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2210 43),Z5374,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),(R Z6777 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,(R Z4188 u78 78),Z568,Z568⟩,⟨(R u87 Z1613 87),Z5021,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2328 109),(R (R Z5656 u27 27) u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z6964,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3548,(R Z7305 u16 16),(R u65 Z118 65)⟩,⟨Z925,Z4632,Z925,Z925⟩,⟨Z1953,(R Z5156 u78 78),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z5774,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3756,Z7440,(R u22 Z264 22)⟩,⟨(R (R u22 Z1117 22) u30 30),(R (R Z4826 u27 27) u91 91),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2068,Z5278,Z2068,Z2068⟩,⟨Z2790,Z6312,Z2790,Z2790⟩⟩,⟨⟨(R Z405 u88 88),Z4016,Z7755,(R Z405 u88 88)⟩,⟨(R u60 Z1428 60),Z4930,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2230 107),Z5407,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2982,(R Z6827 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z612,Z4292,Z612,Z612⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5042,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5674 u27 27) u91 91),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R Z7181 u16 16),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),(R (R Z4477 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,(R (R Z5071 u78 78) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2495 49),(R (R Z5698 u27 27) u91 91),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z173,Z3615,(R (R Z7338 u16 16) u88 88),Z173⟩,⟨Z993,Z4740,Z993,Z993⟩,⟨Z1985,(R (R Z5188 u78 78) u126 126),Z1985,Z1985⟩,⟨Z2667,Z5827,Z2667,Z2667⟩⟩,⟨⟨Z331,Z3821,Z7529,Z331⟩,⟨Z1220,Z4851,Z1220,Z1220⟩,⟨Z2094,(R Z5308 u126 126),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z6466 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,⟨(R u94 Z1497 94),(R Z4989 u126 126),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5609,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6913,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z7223,(R u1 Z37 1)⟩,⟨Z776,(R (R Z4499 u27 27) u91 91),Z776,Z776⟩,⟨Z1853,(R Z5122 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z5723 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,Z3658,(R Z7370 u16 16),Z189⟩,⟨Z1009,(R Z4759 u78 78),Z1009,Z1009⟩,⟨Z2020,Z5243,Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R Z5871 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3863,Z7625,Z356⟩,⟨(R Z1306 u91 91),(R Z4881 u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2175,(R (R Z5355 u27 27) u91 91),Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z6727,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,Z5006,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R Z5636 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R Z6934 u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z7285,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,(R Z5140 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z5755,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R Z7411 u88 88),(R u65 Z233 65)⟩,⟨(R u87 Z1083 87),Z4780,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2056,Z5261,Z2056,Z2056⟩,⟨Z2751,(R Z6253 u16 16),Z2751,Z2751⟩⟩,⟨⟨Z383,Z3885,(R Z7673 u88 88),Z383⟩,⟨Z1342,(R Z4914 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2216 43),Z5382,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,Z6787,Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4208 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(R Z5027 u126 126),Z1630,Z1630⟩,⟨(R u45 Z2332 45),(R (R (R Z5661 u27 27) u91 91) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,(R Z6971 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R Z7310 u16 16),(R u65 Z128 65)⟩,⟨(R Z932 u86 86),Z4648,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1962,(R (R Z5163 u78 78) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z5779,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3761,Z7448,Z286⟩,⟨(R u87 Z1187 87),Z4833,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,(R Z5283 u126 126),Z2078,Z2078⟩,⟨Z2804,Z6350,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),(R Z4042 u126 126),Z7763,(R u65 Z437 65)⟩,⟨(R u60 Z1433 60),Z4936,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2235 107),(R Z5417 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6846,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z616,(R (R Z4423 u27 27) u91 91),Z616,Z616⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5047,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5679 u27 27) u91 91),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3322,Z7023,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R Z7186 u16 16),(R u65 Z24 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4482 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z5078 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R (R Z5704 u27 27) u91 91),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,Z3619,(R Z7343 u16 16),Z177⟩,⟨Z997,Z4744,Z997,Z997⟩,⟨Z1989,Z5198,Z1989,Z1989⟩,⟨(R Z2676 u124 124),(R Z5833 u126 126),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z335,Z3827,(R Z7571 u88 88),Z335⟩,⟨Z1261,Z4858,Z1261,Z1261⟩,⟨Z2098,Z5342,Z2098,Z2098⟩,⟨Z2841,(R Z6486 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨Z1506,(R (R Z4993 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z5615 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6919 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R Z7234 u88 88),(R u1 Z41 1)⟩,⟨Z811,(R (R (R Z4507 u27 27) u91 91) u126 126),Z811,Z811⟩,⟨Z1861,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1861,Z1861⟩,⟨(R u49 Z2523 49),Z5728,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,Z3674,(R Z7383 u16 16),Z193⟩,⟨Z1025,(R Z4764 u78 78),Z1025,Z1025⟩,⟨Z2043,(R (R Z5248 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u113 Z2720 113),Z6050,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,Z3873,(R Z7639 u88 88),Z363⟩,⟨Z1311,Z4888,Z1311,Z1311⟩,⟨Z2197,(R (R Z5359 u27 27) u91 91),Z2197,Z2197⟩,⟨(R u128 Z2871 128),(R Z6764 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4168 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5011,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2316 109),Z5642,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6940,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R (R Z7295 u16 16) u88 88),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4582 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5144 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2555 113),Z5760,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3716,Z7421,Z247⟩,⟨(R u22 Z1099 22),(R (R Z4787 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2060,(R Z5266 u126 126),Z2060,Z2060⟩,⟨Z2772,(R Z6269 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z392,Z3976,(R Z7680 u88 88),Z392⟩,⟨(R u94 Z1350 94),(R (R Z4919 u78 78) u126 126),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2222 43),Z5390,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 Z2957 60),Z6800,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4222,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5031,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),(R (R Z5665 u27 27) u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3310 128),(R Z6976 u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨Z146,Z3585,(R Z7322 u16 16),Z146⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4688 u126 126),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1967,(R Z5168 u78 78),Z1967,Z1967⟩,⟨Z2628,(R Z5794 u126 126),Z2628,Z2628⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3765,Z7469,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z4838 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2082,(R Z5290 u126 126),Z2082,Z2082⟩,⟨(R Z2812 u23 23),(R Z6402 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z459,Z4072,Z7808,Z459⟩,⟨Z1453,Z4942,Z1453,Z1453⟩,⟨(R u107 Z2240 107),(R (R Z5590 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,Z6870,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z625 45),Z4448,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,(R Z5056 u126 126),Z1755,Z1755⟩,⟨Z2435,(R (R Z5683 u27 27) u91 91),Z2435,Z2435⟩,⟨Z3326,(R (R Z7056 u16 16) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,Z7192,(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R (R Z4489 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5083 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z5710,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3635,(R Z7351 u16 16),Z181⟩,⟨Z1001,(R Z4749 u126 126),Z1001,Z1001⟩,⟨Z1993,Z5204,Z1993,Z1993⟩,⟨(R Z2680 u124 124),(R Z5848 u126 126),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3831,Z7586,(R u87 Z342 87)⟩,⟨Z1279,Z4864,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5346,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2850,Z6552,Z2850,Z2850⟩⟩,⟨⟨(R Z506 u78 78),(R Z4116 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 (R (R Z1566 u78 78) u86 86) 94),(R (R Z4997 u27 27) u91 91),(R u94 (R (R Z1566 u78 78) u86 86) 94),(R u94 (R (R Z1566 u78 78) u86 86) 94)⟩,⟨(R u45 Z2300 45),(R Z5623 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3113 45),(R Z6924 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z7246,(R u1 Z45 1)⟩,⟨Z821,(R (R Z4512 u27 27) u91 91),Z821,Z821⟩,⟨Z1873,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1873,Z1873⟩,⟨(R u49 Z2527 49),Z5734,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R Z7389 u16 16),(R u1 Z206 1)⟩,⟨(R Z1036 u88 88),Z4771,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2048,(R (R Z5252 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2734,Z6182,Z2734,Z2734⟩⟩,⟨⟨Z372,Z3877,(R Z7646 u88 88),Z372⟩,⟨Z1321,(R Z4903 u126 126),Z1321,Z1321⟩,⟨Z2203,Z5369,Z2203,Z2203⟩,⟨(R u128 Z2880 128),(R Z6769 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4182 u78 78) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),Z5015,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R Z5652 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z6955,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,(R Z7300 u16 16),(R u1 Z101 1)⟩,⟨(R u22 Z894 22),Z4592,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 Z1931 109),(R Z5149 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),Z5767,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z258,Z3733,(R Z7429 u88 88),Z258⟩,⟨(R u22 Z1107 22),Z4794,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2064,Z5271,Z2064,Z2064⟩,⟨(R (R Z2784 u86 86) u126 126),Z6296,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z401,(R (R Z4002 u27 27) u91 91),Z7728,Z401⟩,⟨Z1357,Z4926,Z1357,Z1357⟩,⟨(R u107 Z2226 107),Z5397,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 Z2962 60),(R Z6818 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z602,(R (R Z4266 u27 27) u91 91),Z602,Z602⟩,⟨(R u128 Z1658 128),Z5037,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2356 109),(R (R (R Z5670 u27 27) u91 91) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z6988,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3596,(R Z7328 u16 16),Z160⟩,⟨(R u87 Z968 87),(R Z4716 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1972,(R Z5173 u78 78),Z1972,Z1972⟩,⟨Z2640,Z5801,Z2640,Z2640⟩⟩,⟨⟨Z309,Z3773,(R Z7489 u88 88),Z309⟩,⟨(R u22 Z1212 22),(R (R Z4842 u27 27) u91 91),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2086,(R Z5296 u126 126),Z2086,Z2086⟩,⟨Z2819,Z6426,Z2819,Z2819⟩⟩,⟨⟨Z471,(R (R Z4076 u27 27) u91 91),Z7844,Z471⟩,⟨Z1466,Z4948,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R (R Z5594 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R Z6885 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4456,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,(R Z5062 u78 78),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5688 u27 27) u91 91),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3337,(R Z7066 u16 16),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R Z7177 u16 16),(R u1 Z9 1)⟩,⟨(R u109 Z664 109),(R (R Z4472 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,(R Z5067 u78 78),Z1775,Z1775⟩,⟨(R u128 Z2481 128),(R (R Z5694 u27 27) u91 91),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z166,Z3612,(R (R Z7335 u16 16) u88 88),Z166⟩,⟨Z990,Z4735,Z990,Z990⟩,⟨Z1981,(R (R Z5181 u78 78) u126 126),Z1981,Z1981⟩,⟨Z2661,(R Z5812 u126 126),Z2661,Z2661⟩⟩,⟨⟨Z328,Z3799,(R Z7507 u88 88),Z328⟩,⟨(R u22 Z1217 22),(R (R Z4848 u27 27) u91 91),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2091,Z5303,Z2091,Z2091⟩,⟨Z2827,(R Z6453 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,⟨(R Z1491 u30 30),Z4984,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5606 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u60 Z3061 60),(R Z6905 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z7215 u88 88),(R u65 Z34 65)⟩,⟨Z773,(R (R Z4496 u27 27) u91 91),Z773,Z773⟩,⟨Z1847,(R Z5118 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z5718,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3653,(R Z7358 u16 16),Z186⟩,⟨Z1006,(R (R (R Z4756 u27 27) u78 78) u91 91),Z1006,Z1006⟩,⟨Z2015,Z5238,Z2015,Z2015⟩,⟨(R u49 Z2694 49),(R Z5858 u126 126),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z3860,Z7613,Z348⟩,⟨(R Z1302 u91 91),Z4875,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5352 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z6715 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4140 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,Z5003,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R Z5630 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R Z6929 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7278,(R u65 Z66 65)⟩,⟨(R Z827 u78 78),Z4536,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1885,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R Z5752 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7399 u88 88),(R u65 Z227 65)⟩,⟨Z1042,Z4776,Z1042,Z1042⟩,⟨Z2053,Z5258,Z2053,Z2053⟩,⟨Z2748,(R (R Z6245 u16 16) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z379 u16 16),Z3882,(R Z7662 u88 88),(R Z379 u16 16)⟩,⟨(R u94 Z1338 94),(R Z4911 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2212 43),Z5376,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z6779,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R (R Z4205 u27 27) u91 91),Z573,Z573⟩,⟨Z1614,Z5023,Z1614,Z1614⟩,⟨Z2329,(R (R Z5657 u27 27) u91 91),Z2329,Z2329⟩,⟨(R u128 Z3238 128),Z6966,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R Z7307 u16 16),(R u65 Z125 65)⟩,⟨Z929,Z4636,Z929,Z929⟩,⟨Z1955,(R Z5158 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2603 113),Z5775,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z3758,Z7442,Z265⟩,⟨(R (R u22 Z1119 22) u30 30),Z4828,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2069,Z5279,Z2069,Z2069⟩,⟨Z2793,Z6322,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z408 1),Z4020,Z7757,(R u1 Z408 1)⟩,⟨(R u60 Z1429 60),Z4932,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2232 107),Z5408,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨Z613,Z4294,Z613,Z613⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5043,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5675 u27 27) u91 91),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3319,Z7012,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,(R Z7183 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4478 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,(R Z5072 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2496 49),(R (R (R Z5700 u27 27) u91 91) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3616,(R (R Z7339 u16 16) u88 88),Z174⟩,⟨Z994,Z4741,Z994,Z994⟩,⟨Z1986,(R Z5189 u78 78),Z1986,Z1986⟩,⟨Z2670,Z5828,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z332 87),Z3823,(R Z7567 u88 88),(R u87 Z332 87)⟩,⟨Z1221,Z4854,Z1221,Z1221⟩,⟨Z2095,Z5309,Z2095,Z2095⟩,⟨(R u87 Z2833 87),(R Z6469 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,⟨(R u94 Z1498 94),Z4990,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2269 107),Z5610,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6915,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,Z7225,(R u1 Z38 1)⟩,⟨Z808,(R (R Z4500 u27 27) u91 91),Z808,Z808⟩,⟨Z1856,(R Z5123 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z5724,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z190,Z3660,(R Z7373 u16 16),Z190⟩,⟨Z1017,(R Z4761 u78 78),Z1017,Z1017⟩,⟨Z2021,(R Z5245 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z5978,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3864,Z7628,Z357⟩,⟨Z1307,Z4882,Z1307,Z1307⟩,⟨Z2176,(R (R Z5356 u27 27) u91 91),Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z6732 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4156 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1588,Z5007,Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z5637,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3163,Z6935,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7288,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4560,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,(R Z5141 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z5756,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3712,Z7412,(R u65 Z237 65)⟩,⟨(R Z1093 u86 86),(R Z4782 u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2057,Z5262,Z2057,Z2057⟩,⟨(R u22 Z2752 22),(R Z6256 u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z384,Z3886,(R Z7674 u88 88),Z384⟩,⟨(R u94 Z1344 94),(R Z4915 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u43 Z2217 43),Z5384,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,Z6788,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),Z4209,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5028,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2333 45),(R (R Z5662 u27 27) u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3298 128),(R Z6972 u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R Z7316 u16 16),(R u65 Z130 65)⟩,⟨Z933,Z4674,Z933,Z933⟩,⟨Z1964,(R Z5164 u78 78),Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R Z5784 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3762,Z7449,(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1190 87),Z4834,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2079,Z5284,Z2079,Z2079⟩,⟨(R Z2809 u23 23),(R Z6356 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u126 126),Z7764,(R u65 Z440 65)⟩,⟨(R Z1434 u27 27),Z4939,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u107 Z2236 107),(R (R Z5587 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2996 u124 124),Z6857,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z617,(R (R Z4424 u27 27) u91 91),Z617,Z617⟩,⟨Z1731,(R Z5049 u126 126),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5680 u27 27) u91 91),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3323,Z7027,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7189,(R u65 Z25 65)⟩,⟨Z724,(R (R Z4484 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1801 43),(R Z5079 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2508 113),(R (R (R Z5707 u27 27) u91 91) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3620,(R Z7345 u16 16),Z178⟩,⟨Z998,Z4745,Z998,Z998⟩,⟨Z1990,Z5199,Z1990,Z1990⟩,⟨Z2677,Z5834,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z336 87),Z3828,(R Z7574 u88 88),(R u87 Z336 87)⟩,⟨(R Z1275 u27 27),Z4859,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2099,Z5343,Z2099,Z2099⟩,⟨Z2844,Z6526,Z2844,Z2844⟩⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,⟨Z1507,(R (R Z4994 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u107 Z2275 107),Z5616,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,(R (R Z6920 u16 16) u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7236 u88 88),(R u1 Z42 1)⟩,⟨Z812,(R (R (R Z4508 u27 27) u91 91) u126 126),Z812,Z812⟩,⟨Z1862,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R Z5730 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3675,(R Z7384 u16 16),Z194⟩,⟨Z1029,(R (R Z4766 u78 78) u126 126),Z1029,Z1029⟩,⟨Z2044,(R (R Z5249 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u113 Z2725 113),Z6086,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z365,Z3874,(R Z7641 u88 88),Z365⟩,⟨Z1315,(R Z4896 u126 126),Z1315,Z1315⟩,⟨Z2200,(R (R (R Z5361 u27 27) u91 91) u126 126),Z2200,Z2200⟩,⟨(R u128 Z2874 128),(R Z6765 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4170 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1600 87),Z5012,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2317 109),(R Z5645 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6942,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R Z7296 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4584 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5146 u78 78) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2556 113),Z5761,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z249,Z3718,(R Z7423 u88 88),Z249⟩,⟨(R u22 Z1101 22),Z4788,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2061,Z5267,Z2061,Z2061⟩,⟨(R Z2781 u126 126),(R Z6273 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z394,(R Z3980 u78 78),(R Z7683 u88 88),Z394⟩,⟨(R u94 Z1351 94),(R Z4920 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2223 43),Z5392,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z2958 60),Z6801,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z593,Z4229,Z593,Z593⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5032,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z5666 u27 27) u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),(R Z6978 u88 88),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z150,Z3586,(R Z7325 u16 16),Z150⟩,⟨(R (R Z958 u23 23) u27 27),Z4692,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1968,(R (R Z5170 u78 78) u126 126),Z1968,Z1968⟩,⟨(R u60 Z2633 60),Z5795,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3767,Z7477,(R (R Z298 u78 78) u86 86)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4839 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2083,Z5291,Z2083,Z2083⟩,⟨Z2815,Z6406,Z2815,Z2815⟩⟩,⟨⟨Z460,(R (R Z4073 u27 27) u91 91),Z7819,Z460⟩,⟨Z1456,Z4943,Z1456,Z1456⟩,⟨(R u107 Z2241 107),(R (R Z5591 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z6871,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4450,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,(R Z5057 u78 78),Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R (R (R Z5685 u27 27) u91 91) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3327,(R Z7058 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,Z7196,(R u65 Z29 65)⟩,⟨(R Z749 u16 16),(R (R Z4490 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5084 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z5711,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3637,(R Z7354 u16 16),Z182⟩,⟨Z1002,Z4750,Z1002,Z1002⟩,⟨Z1994,(R Z5206 u126 126),Z1994,Z1994⟩,⟨Z2681,Z5849,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z343 87),Z3848,Z7592,(R u87 Z343 87)⟩,⟨(R Z1280 u27 27),(R Z4866 u126 126),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5347,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,Z6554,Z2852,Z2852⟩⟩,⟨⟨(R Z507 u78 78),Z4118,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R Z4998 u27 27) u91 91),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u45 Z2301 45),Z5624,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),(R Z6925 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7251,(R u65 Z62 65)⟩,⟨Z822,Z4514,Z822,Z822⟩,⟨Z1875,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1875,Z1875⟩,⟨(R u49 Z2528 49),(R Z5736 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3682,(R Z7390 u16 16),(R u1 Z207 1)⟩,⟨(R Z1037 u88 88),(R (R Z4772 u27 27) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2049,(R (R Z5253 u27 27) u91 91),Z2049,Z2049⟩,⟨Z2736,(R Z6186 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R Z374 u16 16),Z3878,(R Z7647 u88 88),(R Z374 u16 16)⟩,⟨Z1322,(R Z4904 u78 78),Z1322,Z1322⟩,⟨Z2204,(R Z5371 u126 126),Z2204,Z2204⟩,⟨(R u128 Z2883 128),(R Z6774 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4184 u78 78) u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1607 87),Z5017,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),(R (R Z5653 u27 27) u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R Z6959 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z7301 u16 16),(R u65 Z115 65)⟩,⟨Z907,Z4600,Z907,Z907⟩,⟨Z1939,(R Z5151 u78 78),Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z5769,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3735,(R Z7430 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1108 22),Z4795,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2065,Z5273,Z2065,Z2065⟩,⟨(R (R Z2785 u86 86) u126 126),Z6298,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4003 u27 27) u91 91),Z7744,(R Z402 u88 88)⟩,⟨Z1413,Z4927,Z1413,Z1413⟩,⟨(R u107 Z2227 107),Z5399,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2964,(R Z6819 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z605,(R (R Z4267 u27 27) u91 91),Z605,Z605⟩,⟨(R u94 Z1663 94),Z5038,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2357 109),(R (R Z5671 u27 27) u91 91),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6990,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨Z161,Z3606,(R Z7329 u16 16),Z161⟩,⟨(R u87 Z969 87),(R Z4730 u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1973,(R Z5174 u78 78),Z1973,Z1973⟩,⟨(R u60 Z2645 60),Z5802,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z315,Z3774,Z7497,Z315⟩,⟨(R u22 Z1213 22),(R (R Z4843 u27 27) u91 91),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2087,Z5297,Z2087,Z2087⟩,⟨(R u87 Z2820 87),Z6430,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,⟨Z1477,(R (R Z4979 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z5596 u27 27) u91 91) u126 126),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u107 Z3042 107),Z6899,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4462 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,(R Z5063 u78 78),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5689 u27 27) u91 91),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3339,(R Z7173 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41150 ok41150)
