import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s22450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150359763266782461976) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 1004396186532397094) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 855780696961564720) (lf 1712209) (lf 1712209)) (lf 62129856913489)) (node (node (lf 11476885643) (lf 131954818023496) (lf 11476885643) (lf 11476885643)) (node (lf 105564995944616) (lf 1062965524495695952) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120901657) (lf 103365233573926) (lf 8120901657) (lf 8120901657)) (lf 9372063017957968363702)) (node (node (lf 819738705199775878) (lf 113262583201856) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953542169) (lf 81373255860236) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 129755123646526) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 1384489) (lf 14161117196) (lf 1384489) (lf 1384489)) (node (lf 14295801989) (lf 8560136005003482988558) (lf 14295801989) (lf 14295801989)) (lf 132506789159081) (lf 3440993))) (node (node (node (lf 2483200005) (lf 9150449835259330035736) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1004407181917274154) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 1062952876890751036) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856689)) (node (node (lf 13825597574) (lf 98967321215016) (lf 13825597574) (lf 13825597574)) (node (lf 1482805) (lf 5239505895649074839560) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 103365502009386) (lf 1007691) (lf 1007691)) (lf 16980599027)) (node (node (lf 972861642219094152) (lf 136353669906516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 8707601870102859120652) (lf 8389140541) (lf 8389140541)) (lf 7315693637) (lf 3162411)) (node (node (lf 57727112224777) (lf 1071972719321268238) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 855771900063236116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 3457393))) (node (node (node (lf 9597689991) (lf 131952938975276) (lf 9597689991) (lf 9597689991)) (node (lf 7449600049) (lf 1071979318672736304) (lf 7449600049) (lf 7449600049)) (node (lf 14295802005) (lf 6494019616045590200356) (lf 14295802005) (lf 14295802005)) (lf 16712098005)) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (node (lf 12148170917) (lf 8560027915313891016712) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956932425629850) (lf 8560226095687728234544) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980353213)) (node (node (lf 15033958561) (lf 1004380791356112904) (lf 15033958561) (lf 15033958561)) (node (lf 8523358271) (lf 8707655913298387664908) (lf 8523358271) (lf 8523358271)) (lf 16577798375) (lf 3408193)) (node (node (lf 1044931881915957412) (lf 122606553661476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695947) (lf 1062930883168108564) (lf 1695947) (lf 1695947)) (lf 139104396091621) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477609) (lf 950367286131720252) (lf 4362477609) (lf 4362477609)) (node (lf 1827015) (lf 103365099356196) (lf 1827015) (lf 1827015)) (lf 1135043461781291188)) (node (node (lf 117108257235091) (lf 131953475846196) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 129751499767816) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 15838576696) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 125906229502117) (lf 14161084424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 90169483231246) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 108807751488355205487820840) (lf 3359055)) (node (node (lf 59926672416811) (lf 950350791846445092) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298791108) (lf 11007164452) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140203907735787) (lf 1245208)))) (node (node (node (node (lf 1204357) (lf 7379517368183718068248) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 122606687027238) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 11812470832) (lf 62128917192783) (lf 62128917192783)) (lf 62129722695729)) (node (node (lf 368653) (lf 131955220676686) (lf 368653) (lf 368653)) (node (lf 1080969475564863656) (lf 1062977069569114216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564368537) (lf 6567833617236861780010) (lf 14564368537) (lf 14564368537)) (lf 1693419988264353848)) (node (node (lf 10330573011789929414664) (lf 136352327729216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279119897) (lf 792721504743063564) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 130855843250256) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 57727112241189) (lf 122606285078542) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 114358739402766) (lf 13893181639) (lf 13893181639)) (lf 8855486620552901755048) (lf 3539297))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 14161362986) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 12751994942) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587504)) (node (node (lf 5435940877) (lf 105564391079976) (lf 5435940877) (lf 5435940877)) (node (lf 33538661834789) (lf 720654014831771656) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810643) (lf 127554758180906) (lf 1810643) (lf 1810643)) (lf 1144052860663513322)) (node (node (lf 10403070090) (lf 139653010145376) (lf 10403070090) (lf 10403070090)) (node (lf 106115557138605) (lf 8781397853597086302220) (lf 106115557138605) (lf 106115557138605)) (lf 1908965) (lf 3162419)) (node (node (lf 57728185999369) (lf 116009215361044) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 90169885884436) (lf 128107132035271) (lf 128107132035271)) (lf 9224444023324234301610) (lf 3391859))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (node (lf 7449436199) (lf 1062965522482430002) (lf 7449436199) (lf 7449436199)) (node (lf 974919) (lf 6567833613938326896676) (lf 974919) (lf 974919)) (lf 16980582629)) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 12685058197) (lf 91268592222216) (lf 12685058197) (lf 12685058197)) (node (lf 8389369941) (lf 129754184122416) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902529118)) (node (node (lf 29140078370853) (lf 1004396184519131144) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650863194294) (lf 97865930522636) (lf 139650863194294) (lf 139650863194294)) (lf 16040911047) (lf 3522881)) (node (node (lf 1400875) (lf 116010289201200) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 107762072190996) (lf 14027415749) (lf 14027415749)) (lf 139104396091565) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 1687630) (lf 110512261243017) (lf 110512261243017)) (node (lf 925745) (lf 1062972120223285308) (lf 925745) (lf 925745)) (node (lf 1630359) (lf 127554355527716) (lf 1630359) (lf 1630359)) (lf 8523817079)) (node (node (lf 810731505810817156) (lf 8855364995867386429492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 6493893502061884063756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12986944728738600517712) (lf 8781505966376422457404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 1026919682362613892) (lf 122606285062156) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115691323553) (lf 765690005736996878) (lf 106115691323553) (lf 106115691323553)) (lf 108807751488355205353373736) (lf 3375445)) (node (node (lf 33538124898317) (lf 1004399484933111844) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970471896088716) (lf 11141382182) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 140203907735759) (lf 123155503644696)))) (node (node (node (node (lf 80273610948740) (lf 113259898847256) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915460059277) (lf 1062965521677123622) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 11946688562) (lf 6510223433) (lf 6510223433)) (lf 13577312605488242360368)) (node (node (lf 1171471) (lf 139653010145376) (lf 1171471) (lf 1171471)) (node (lf 11289920813158069854226) (lf 15570985064) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16711885001) (lf 96768432144426) (lf 16711885001) (lf 16711885001)) (lf 16712016089)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279021593) (lf 1044923083876270092) (lf 66524279021593) (lf 66524279021593)) (lf 1990885) (lf 3178789)) (node (node (lf 31338833174537) (lf 1004396184921784334) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 130851414065166) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 3342697))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (node (lf 3288686631) (lf 122607358115888) (lf 3288686631) (lf 3288686631)) (node (lf 1745107) (lf 1071984265401319528) (lf 1745107) (lf 1745107)) (lf 13651140118578511626290)) (node (node (lf 3288440841) (lf 8855301938875533361192) (lf 3288440841) (lf 3288440841)) (node (lf 33538930286613) (lf 81372987424776) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827019) (lf 97868346441776) (lf 1827019) (lf 1827019)) (lf 1711436586065559612)) (node (node (lf 1279072875734843412) (lf 138555109113976) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 105565801316524) (lf 765688906225369100) (lf 105565801316524) (lf 105565801316524)) (lf 15906676933) (lf 3506485)) (node (node (lf 97318121824393) (lf 116008409301012) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 8707628896098669903892) (lf 128107668971721) (lf 128107668971721)) (lf 13429734148749317144620) (lf 3424633))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (node (lf 4228177935) (lf 127557509644344) (lf 4228177935) (lf 4228177935)) (node (lf 1777875) (lf 8707655926492527198244) (lf 1777875) (lf 1777875)) (lf 16711983285)) (node (node (lf 5704425491) (lf 8855446056262632734764) (lf 5704425491) (lf 5704425491)) (node (lf 34638441930803) (lf 9127264264) (lf 34638441930803) (lf 34638441930803)) (node (lf 1843421) (lf 7010609522600271380530) (lf 1843421) (lf 1843421)) (lf 140204578889919)) (node (node (lf 10773348927599102173188) (lf 950362884595482632) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1581121) (lf 103363488743436) (lf 1581121) (lf 1581121)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 15704883371) (lf 14966587448) (lf 15704883371) (lf 15704883371)) (node (lf 15906463885) (lf 130851816718356) (lf 15906463885) (lf 15906463885)) (lf 15906676909) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 2031736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 14966816828) (lf 4362477609) (lf 4362477609)) (node (lf 5973385289) (lf 93469628776486) (lf 5973385289) (lf 5973385289)) (lf 17114800375)) (node (node (lf 954862087250813060) (lf 116560447045686) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136309) (lf 8781289767206029213708) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585320401457315920) (lf 127555966140476) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211529)) (node (node (lf 10847144912192706764806) (lf 1004399483322499084) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115624304800) (lf 792711603501269006) (lf 106115624304800) (lf 106115624304800)) (lf 136904835915945) (lf 3490133)) (node (node (lf 26941055082509) (lf 1004407181514620964) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 846770199171924010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1080995317913796814) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 14966636582) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 129753110380600) (lf 15101206735) (lf 15101206735)) (lf 132507192107185)) (node (node (lf 9597698182) (lf 138555109113976) (lf 9597698182) (lf 9597698182)) (node (lf 100067639189650) (lf 15839420524) (lf 100067639189650) (lf 100067639189650)) (node (lf 1007709) (lf 1062942977796014122) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 119307280490633) (lf 139651399532616) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 6493992581253686394892) (lf 1548349) (lf 1548349)) (lf 133056612319460) (lf 3326245)) (node (node (lf 26940786647049) (lf 950362884998135822) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 792721505279934484) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 3342701))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 4228259879) (lf 950373882396278832) (lf 4228259879) (lf 4228259879)) (node (lf 12544200349672429731908) (lf 15973220462) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16846348531)) (node (node (lf 1225023080049508360) (lf 98967589650476) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11363464596172608667668) (lf 1062937482117349384) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 2056403) (lf 8707709976285125509168) (lf 2056403) (lf 2056403)) (lf 16980599021)) (node (node (lf 123708011454617) (lf 9372081006510169096264) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671898681516) (lf 6567833600744187363340) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15369543845) (lf 3178809)) (node (node (lf 128104984289445) (lf 1071972719723921428) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 8707655917696434176020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175177963) (lf 3539321))) (node (node (node (lf 4899151881) (lf 139650057355316) (lf 4899151881) (lf 4899151881)) (node (lf 11142328850567661928462) (lf 130856044576824) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1777815) (lf 1062939679261130788) (lf 1777815) (lf 1777815)) (lf 16980287669)) (node (node (lf 5704425477) (lf 105565196386356) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 8560145008904202862600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072797) (lf 12616958008) (lf 2072797) (lf 2072797)) (lf 1148555359906676926)) (node (node (lf 125905692598437) (lf 1062965519663857672) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 127552744914956) (lf 35738222010417) (lf 35738222010417)) (lf 66528037642313) (lf 3424585)) (node (node (lf 1417261) (lf 129757338665068) (lf 1417261) (lf 1417261)) (node (lf 14832771213) (lf 90170691354660) (lf 14832771213) (lf 14832771213)) (lf 69826572574799) (lf 92369177608216))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 14161526846) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967257) (lf 8707655927592038826022) (lf 8120967257) (lf 8120967257)) (lf 16577880247)) (node (node (lf 10268893319) (lf 9150449851752004452406) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 6272559594774731063308) (lf 31339772715033) (lf 31339772715033)) (node (lf 8302034753247350751392) (lf 8560172060188781084734) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522833)) (node (node (lf 126456052383911) (lf 1004407179904008204) (lf 126456052383911) (lf 126456052383911)) (node (lf 1459221259681832964) (lf 96766553096206) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 136904835899561) (lf 3359067)) (node (node (lf 59926672416781) (lf 1071972720797663268) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 11409817642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385) (lf 9150341748868272947224))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98966247473176) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318390292645) (lf 950356289538883622) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1044931881311469616) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913457)) (node (node (lf 13624500363) (lf 136352864600136) (lf 13624500363) (lf 13624500363)) (node (lf 131953275011240) (lf 1071972723750453328) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272277) (lf 104464745218086) (lf 15101272277) (lf 15101272277)) (lf 2039929)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 738678309214519308) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 130854635290686) (lf 876645) (lf 876645)) (lf 3473689)) (node (node (lf 26940786663461) (lf 14966423564) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404100) (lf 103363622961166) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1044957720505810986) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 12617777212) (lf 15101206729) (lf 15101206729)) (lf 132507057660081)) (node (node (lf 113259295359110) (lf 100066832859176) (lf 113259295359110) (lf 113259295359110)) (node (lf 33538930286643) (lf 720652915320127496) (lf 33538930286643) (lf 33538930286643)) (node (lf 614427) (lf 104465013653546) (lf 614427) (lf 614427)) (lf 16980599019)) (node (node (lf 972865490711134344) (lf 131956428636256) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 90169349013516) (lf 4094074925) (lf 4094074925)) (lf 7315693605) (lf 3244331)) (node (node (lf 31339370061833) (lf 1071979316391034894) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754491495030974873608) (lf 1062937482922655764) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040943787) (lf 3482023))) (node (node (node (lf 10134560903) (lf 136350985551916) (lf 10134560903) (lf 10134560903)) (node (lf 7449485327) (lf 14161412144) (lf 7449485327) (lf 7449485327)) (node (lf 8117540287063797563540) (lf 6936741473815424745508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712097973)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 12148170901) (lf 90169080578056) (lf 12148170901) (lf 12148170901)) (node (lf 6510321749) (lf 114361021104176) (lf 6510321749) (lf 6510321749)) (lf 139104127525053)) (node (node (lf 123158188531864) (lf 950340894362599432) (lf 123158188531864) (lf 123158188531864)) (node (lf 8523341879) (lf 8781442889593360089100) (lf 8523341879) (lf 8523341879)) (lf 15638257863) (lf 3440961)) (node (node (lf 1044928033423917192) (lf 116009618112550) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 9932570644) (lf 1925323) (lf 1925323)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 139650191573046) (lf 110511187370119) (lf 110511187370119)) (node (lf 401449) (lf 950373883201585212) (lf 401449) (lf 401449)) (node (lf 2023647) (lf 104464611000356) (lf 2023647) (lf 2023647)) (lf 1117025763797401780)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 130851011411976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 15972810808) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 810742502202318980) (lf 14966390792) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441187618913452080) (lf 6936723447322287325198) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 108807456308923179341512744) (lf 3440975)) (node (node (lf 33538124898341) (lf 1004393987374891044) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280788394124) (lf 765703206855852070) (lf 990906280788394124) (lf 990906280788394124)) (lf 132507192090831) (lf 105563317338136)))) (node (node (node (node (lf 1138823) (lf 9150404799263056248856) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 950362886608748582) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 97867272749106) (lf 6510223439) (lf 6510223439)) (lf 62129722499121)) (node (node (lf 11610988683) (lf 136353267253326) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 1062977070374420584) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 792726996664057898) (lf 15101272265) (lf 15101272265)) (lf 13872496543862660726840)) (node (node (lf 10330573028832560988180) (lf 138551351017536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 87970325921804) (lf 35737953443865) (lf 35737953443865)) (node (lf 1594336947366314084) (lf 129757942218856) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3440925)) (node (node (lf 31339370061863) (lf 950349690858405902) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 8707908115977032499214) (lf 15503794375) (lf 15503794375)) (lf 9150666052579047833768) (lf 3162467))) (node (node (node (lf 11074084997) (lf 113260972589096) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 14966669354) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898670280) (lf 1062957274937262148) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8892402629997261095088)) (node (node (lf 3288457225) (lf 123156577386536) (lf 3288457225) (lf 3288457225)) (node (lf 33538661834773) (lf 6493893499862860808200) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810635) (lf 129753781469226) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 4093861909) (lf 136355548954736) (lf 4093861909) (lf 4093861909)) (node (lf 139101174472885) (lf 91268860657676) (lf 139101174472885) (lf 139101174472885)) (lf 15638241477) (lf 3227955)) (node (node (lf 97318121824421) (lf 950349691261059092) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 6494019607249497178132) (lf 128107132035269) (lf 128107132035269)) (lf 1941613) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1474612) (lf 11208351879) (lf 11208351879)) (node (lf 4228210703) (lf 14161428530) (lf 4228210703) (lf 4228210703)) (node (lf 581655) (lf 792723698129174564) (lf 581655) (lf 581655)) (lf 16980582613)) (node (node (lf 12013756563) (lf 138550008840236) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 93467615510536) (lf 12148056213) (lf 12148056213)) (node (lf 761941) (lf 130853695766576) (lf 761941) (lf 761941)) (lf 14093884496544902398014)) (node (node (lf 10773132750418941878276) (lf 1004399483054063624) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17047224511) (lf 1062926485121597452) (lf 17047224511) (lf 17047224511)) (lf 16040911015) (lf 3547567)) (node (node (lf 1342130966025822218) (lf 122607358967856) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 15906513099) (lf 114359142055956) (lf 15906513099) (lf 15906513099)) (lf 16175177901) (lf 3359103))) (node (node (node (lf 756688309476966532) (lf 1736788) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288703017) (lf 1071972722408276028) (lf 3288703017) (lf 3288703017)) (node (lf 2023575) (lf 129753378816036) (lf 2023575) (lf 2023575)) (lf 8121147447)) (node (node (lf 954846693886673028) (lf 9298086853637220974644) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 6936615359831718608908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 104466221613116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 1026919682631049348) (lf 1004393985764278284) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115557105825) (lf 6936741461720796839950) (lf 106115557105825) (lf 106115557105825)) (lf 136905372803303) (lf 3391829)) (node (node (lf 59927477723179) (lf 116009483042852) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298741900) (lf 792727003643379754) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 140203773485263) (lf 131951596797976)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (node (lf 130304812884139) (lf 1062972118746890278) (lf 130304812884139) (lf 130304812884139)) (node (lf 7583965257) (lf 103364830920760) (lf 7583965257) (lf 7583965257)) (lf 13577312604388730732592)) (node (node (lf 122891) (lf 136355548954736) (lf 122891) (lf 122891)) (node (lf 1378164161628233746) (lf 15571083368) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 14564270233) (lf 801734195918815274) (lf 14564270233) (lf 14564270233)) (lf 136905708339416)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (node (lf 94298575369917379513745432) (lf 1062937482385784844) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1925351) (lf 3227941)) (node (node (lf 57728185999399) (lf 1004399483456716814) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035941177416278150) (lf 738678309751390228) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7315742763) (lf 3178861))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (node (lf 4228259883) (lf 950362887279837232) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 15570567272) (lf 1990867) (lf 1990867)) (lf 2023667)) (node (node (lf 5435924489) (lf 9150449844055423057960) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 765699906710355976) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 855780690384846896) (lf 2056415) (lf 2056415)) (lf 14020088513050138345532)) (node (node (lf 1279072875734843404) (lf 139654889193596) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 138551351550132) (lf 6936741460621285212172) (lf 138551351550132) (lf 138551351550132)) (lf 15906676901) (lf 3522869)) (node (node (lf 128104984289447) (lf 950362885400789012) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 93468420816916) (lf 128107132035209) (lf 128107132035209)) (lf 13429788191944845590572) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600039) (lf 127558314950712) (lf 7449600039) (lf 7449600039)) (node (lf 1827033) (lf 96768029491236) (lf 1827033) (lf 1827033)) (lf 16711852213)) (node (node (lf 3556974613) (lf 9150593961442522431532) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 7674692286165279014920) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 103366038880306) (lf 16980386013) (lf 16980386013)) (lf 140204578824383)) (node (node (lf 10773348927599370608644) (lf 1004407179635572744) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35738356260921) (lf 8781505939988143390732) (lf 35738356260921) (lf 35738356260921)) (lf 1908841) (lf 3293509)) (node (node (lf 128654404575370) (lf 116011094507580) (lf 128654404575370) (lf 128654404575370)) (node (lf 14832771269) (lf 765702107344224292) (lf 14832771269) (lf 14832771269)) (lf 16980484269) (lf 3473791))) (node (node (node (lf 900812294652502148) (lf 2064508) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 1044957721847988286) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901717) (lf 792724797640802342) (lf 8120901717) (lf 8120901717)) (lf 16712130791)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 78074720927756) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890896033) (lf 129754989428796) (lf 123709890896033) (lf 123709890896033)) (lf 3326217)) (node (node (lf 100616656707719) (lf 122604942196748) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624206496) (lf 6936768483318561112078) (lf 106115624206496) (lf 106115624206496)) (lf 128108608430249) (lf 3539285)) (node (node (lf 59926672416805) (lf 1044951123033391140) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 882798996190953514) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374734) (lf 6715371531134182948888)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1004399485335765034) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 130852622024760) (lf 16174948559) (lf 16174948559)) (lf 132507192074449)) (node (node (lf 113259295359110) (lf 139654620758136) (lf 113259295359110) (lf 113259295359110)) (node (lf 133053122248883) (lf 15839518828) (lf 133053122248883) (lf 133053122248883)) (node (lf 761883) (lf 11408965674) (lf 761883) (lf 761883)) (lf 8523833459)) (node (node (lf 119307817394313) (lf 123159127523406) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362575925) (lf 6567779557548658819084) (lf 4362575925) (lf 4362575925)) (lf 7315726437) (lf 3162407)) (node (node (lf 57727649128485) (lf 1004407180038225934) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 801728704534691860) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3285391))) (node (node (node (lf 1105927) (lf 113261241024556) (lf 1105927) (lf 1105927)) (node (lf 3288653839) (lf 1044957720908464176) (lf 3288653839) (lf 3288653839)) (node (lf 102762089264516544363790356) (lf 6494001601647080685604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 1225023082331226124) (lf 9150395803058917769260) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 103915996995749) (lf 10738532360) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056395) (lf 8781496952580097933360) (lf 2056395) (lf 2056395)) (lf 16980598973)) (node (node (lf 12886220952) (lf 9372081009808703979598) (lf 12886220952) (lf 12886220952)) (node (lf 1564735) (lf 792710503989641228) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 3277113)) (node (node (lf 128104447385737) (lf 14161182740) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 96766955749396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980484331) (lf 3187075))) (node (node (node (lf 4899282953) (lf 1490998) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 130856849883192) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 11006312484) (lf 1728711) (lf 1728711)) (lf 15369674933)) (node (node (lf 5704687637) (lf 109963242962996) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 104462731952136) (lf 105015642841255) (lf 105015642841255)) (node (lf 794719) (lf 12751192120) (lf 794719) (lf 794719)) (lf 1148553160883421374)) (node (node (lf 99517145063557) (lf 1062972116733624328) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238779568176) (lf 129751768203276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 66528037642281) (lf 3457353)) (node (node (lf 26941055131685) (lf 130856850292846) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513037) (lf 846766900637040676) (lf 15906513037) (lf 15906513037)) (lf 8523751535) (lf 94568200896536))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 14966833214) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288921) (lf 96768163708966) (lf 6510288921) (lf 6510288921)) (lf 17114783975)) (node (node (lf 12282175639) (lf 8265042165009354391606) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136297) (lf 6493920523659648335884) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976714764448) (lf 107764890763326) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178773)) (node (node (lf 126455112851590) (lf 1044957718492545036) (lf 126455112851590) (lf 126455112851590)) (node (lf 1459221260487139332) (lf 9529917454) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 128108474212521) (lf 3318163)) (node (node (lf 33538124849165) (lf 1071979317867429924) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 801737501433020464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946281) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (node (lf 103915728511147) (lf 1004399485067329574) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434569) (lf 1062946279820984368) (lf 62127843434569) (lf 62127843434569)) (lf 62129856716849)) (node (node (lf 7453250302387237781643) (lf 138551887888456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685164) (lf 1071979320820219984) (lf 131954281685164) (lf 131954281685164)) (node (lf 14564368585) (lf 8781713119864653971494) (lf 14564368585) (lf 14564368585)) (lf 1693419988264484952)) (node (node (lf 31337759285257) (lf 123158187999296) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 747685508469276684) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 129755526299716) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 31338833174565) (lf 950340894765252622) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 104463134605326) (lf 1630279) (lf 1630279)) (lf 9150666052579048063176) (lf 3490145))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 1062972119015325738) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948553) (lf 1044939577892864062) (lf 16174948553) (lf 16174948553)) (lf 132506789224625)) (node (node (lf 1006739465) (lf 7084369471799921393704) (lf 1006739465) (lf 1006739465)) (node (lf 31339638579237) (lf 6493884492663606050824) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007643) (lf 107763548586026) (lf 1007643) (lf 1007643)) (lf 17114816755)) (node (node (lf 972865490711117960) (lf 136354475212896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8389107765) (lf 6494001588452941152268) (lf 8389107765) (lf 8389107765)) (lf 6778560549) (lf 3260715)) (node (node (lf 57728186064937) (lf 14161133582) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 10738630676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250155) (lf 3506545))) (node (node (node (lf 11208302727) (lf 138550008840236) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 14966718512) (lf 4228210727) (lf 4228210727)) (node (lf 974937) (lf 8707628904894762926116) (lf 974937) (lf 974937)) (lf 16980533461)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 6494001586253917896712) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389402717) (lf 127555160834096) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 123158188531864) (lf 116009215262728) (lf 123158188531864) (lf 123158188531864)) (node (lf 140200686117047) (lf 96766418878476) (lf 140200686117047) (lf 140200686117047)) (lf 15638257831) (lf 3473729)) (node (node (lf 1044931881915957384) (lf 122606687879206) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663115) (lf 7010609506107596963860) (lf 1663115) (lf 1663115)) (lf 132507057823917) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 1572928) (lf 110512261111943) (lf 110512261111943)) (node (lf 532529) (lf 1044951124644003900) (lf 532529) (lf 532529)) (node (lf 1826967) (lf 107763145932836) (lf 1826967) (lf 1826967)) (lf 1135040162306883764)) (node (node (lf 117110136316053) (lf 8265042163909842763828) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 720654015100207116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2089183) (lf 8560145037491505184828) (lf 2089183) (lf 2089183)) (lf 3285391)) (node (node (lf 1026919682631073957) (lf 1004380791624548364) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115691421873) (lf 8707610878401625505806) (lf 106115691421873) (lf 106115691421873)) (lf 108807751456828358694338600) (lf 3457359)) (node (node (lf 24741897609229) (lf 1004396186398179364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963874826322060) (lf 91270202982438) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 140203907735783) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1004407181648838694) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 846774597218435122) (lf 7583965263) (lf 7583965263)) (lf 62129454063665)) (node (node (lf 11610988677) (lf 138552290541646) (lf 11610988677) (lf 11610988677)) (node (lf 1378131176279400466) (lf 1071984268823871592) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16711950553) (lf 6936768498711723900970) (lf 16711950553) (lf 16711950553)) (lf 1693419987324829752)) (node (node (lf 10330573028832560988168) (lf 139650862661696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 846764700271607820) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 130857453863016) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 26940786663433) (lf 1004392886386851854) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 8781713106670514438158) (lf 13490512007) (lf 13490512007)) (lf 9150666052578913616040) (lf 3211625))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 950357389721616432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 13959954512) (lf 696403) (lf 696403)) (lf 1085498367919390896)) (node (node (lf 5435940873) (lf 7379562412976084877352) (lf 5435940873) (lf 5435940873)) (node (lf 29140480991253) (lf 6936615357632695353352) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056413) (lf 801737494453698608) (lf 2056413) (lf 2056413)) (lf 1711436586065690716)) (node (node (lf 4093812749) (lf 138554572243056) (lf 4093812749) (lf 4093812749)) (node (lf 139101174472877) (lf 6494019602851450667020) (lf 139101174472877) (lf 139101174472877)) (lf 15638241445) (lf 3277107)) (node (node (lf 92919941079177) (lf 950350790772703252) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 765693304271880212) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930605) (lf 3375481))) (node (node (node (lf 13355835527) (lf 109963242962996) (lf 13355835527) (lf 13355835527)) (node (lf 7449600043) (lf 116011093688376) (lf 7449600043) (lf 7449600043)) (node (lf 974871) (lf 6936768495413189017636) (lf 974871) (lf 974871)) (lf 16980582581)) (node (node (lf 7748434236364146507923) (lf 139649520484396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 8560081958509419560968) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1024093) (lf 1062947375842525234) (lf 1024093) (lf 1024093)) (lf 14093884496544365527102)) (node (node (lf 10773348927599370633253) (lf 116007603994632) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 139650863194294) (lf 9395699724) (lf 139650863194294) (lf 139650863194294)) (lf 16577781927) (lf 3178821)) (node (node (lf 129204227498123) (lf 116010423418930) (lf 129204227498123) (lf 129204227498123)) (node (lf 14027415693) (lf 127553281785876) (lf 14027415693) (lf 14027415693)) (lf 16980484325) (lf 3383707))) (node (node (node (lf 900803497552822404) (lf 1835104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477613) (lf 1071979319478042684) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002143725928598) (lf 765703199876530214) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631)) (node (node (lf 954862087250813074) (lf 9298276004821570879540) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558581) (lf 7010402336126691033100) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348696) (lf 107764756545596) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 1368103) (lf 1004396184787566604) (lf 1368103) (lf 1368103)) (node (lf 869299194305052832) (lf 8560054940210190172174) (lf 869299194305052832) (lf 869299194305052832)) (lf 132506789404841) (lf 3424597)) (node (node (lf 59926403964941) (lf 122606552809508) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 801734202898137130) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773452495) (lf 136349643374616)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1071979318001647654) (lf 130303739125901) (lf 130303739125901)) (node (lf 7584096337) (lf 104464342564920) (lf 7584096337) (lf 7584096337)) (lf 132507192107241)) (node (node (lf 122887) (lf 138554572243056) (lf 122887) (lf 122887)) (node (lf 100617462112403) (lf 1071986467847127148) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711884953) (lf 8707664936990316838954) (lf 16711884953) (lf 16711884953)) (lf 2056315)) (node (node (lf 88520954929289) (lf 136352864600136) (lf 88520954929289) (lf 88520954929289)) (node (lf 94300641405253634983526424) (lf 10738565132) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1990887) (lf 3260709)) (node (node (lf 57727112241161) (lf 116008006647822) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 747685509006147604) (lf 1646665) (lf 1646665)) (lf 7449960523) (lf 3195245))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (node (lf 3288686607) (lf 1004406082808283184) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 1071986464424575084) (lf 1728659) (lf 1728659)) (lf 2056435)) (node (node (lf 5436219405) (lf 9371810772940340330536) (lf 5436219405) (lf 5436219405)) (node (lf 33538661720085) (lf 792721504474628104) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826971) (lf 1062946276330897456) (lf 1826971) (lf 1826971)) (lf 14020088513050138345532)) (node (node (lf 10478164998019837231116) (lf 9150666030031676768320) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 138551351550124) (lf 8707628891700623392780) (lf 138551351550124) (lf 138551351550124)) (lf 1876165) (lf 3359031)) (node (node (lf 128104447402121) (lf 1044951121959649300) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 6567833605142233874452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13429788193594314358828) (lf 3473785))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 129756532932664) (lf 7449403407) (lf 7449403407)) (node (lf 1777863) (lf 8707664933691781955620) (lf 1777863) (lf 1777863)) (lf 16980418773)) (node (node (lf 5704458261) (lf 100067638165556) (lf 5704458261) (lf 5704458261)) (node (lf 34638441930791) (lf 103363220307976) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 104465550524466) (lf 1810645) (lf 1810645)) (lf 1148555360443678942)) (node (node (lf 99517413531813) (lf 1044951121154342920) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356260913) (lf 104463000387596) (lf 35738356260913) (lf 35738356260913)) (lf 66528037642343) (lf 3342661)) (node (node (lf 128654404575370) (lf 122608164274236) (lf 128654404575370) (lf 128654404575370)) (node (lf 15906513093) (lf 792723705108496420) (lf 15906513093) (lf 15906513093)) (lf 9298240007368016167084) (lf 3506559))) (node (node (node (lf 2885787659) (lf 2080894) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 1062972120357503038) (lf 7583703081) (lf 7583703081)) (node (lf 5973385241) (lf 6936768496512700645414) (lf 5973385241) (lf 5973385241)) (lf 16712130743)) (node (node (lf 3691192343) (lf 131953610063926) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 720657313635139596) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622460577) (lf 130854501072956) (lf 123709622460577) (lf 123709622460577)) (lf 3375377)) (node (node (lf 127005875314855) (lf 950362884863918092) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115489988768) (lf 7674638246268285353998) (lf 106115489988768) (lf 106115489988768)) (lf 136905372803301) (lf 3359063)) (node (node (lf 33538393350157) (lf 1044957720103157796) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967755) (lf 1044928582776586282) (lf 131405666967755) (lf 131405666967755)) (lf 1144046262788341966) (lf 92369177608216)))) (node (node (node (node (lf 1409392645) (lf 139648178307096) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 122606955462698) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1310776) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417)) (node (node (lf 113259295359110) (lf 139654889193596) (lf 113259295359110) (lf 113259295359110)) (node (lf 133052988022930) (lf 15973638254) (lf 133052988022930) (lf 133052988022930)) (node (lf 680011) (lf 7010609518202224869418) (lf 680011) (lf 680011)) (lf 8523833451)) (node (node (lf 720660063086346376) (lf 131955220676686) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311925) (lf 738667308461096972) (lf 68723839311925) (lf 68723839311925)) (lf 7047258181) (lf 3211559)) (node (node (lf 31338833158153) (lf 1044951121556996110) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 87970862792724) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 3375473))) (node (node (node (lf 1006706695) (lf 116559775957036) (lf 1006706695) (lf 1006706695)) (node (lf 7449485351) (lf 1062965522348212272) (lf 7449485351) (lf 7449485351)) (node (lf 12544200349672429731860) (lf 8560036937906308562980) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16846315699)) (node (node (lf 1225023082331226120) (lf 100067101294636) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 103915996995733) (lf 6125057697579801018376) (lf 103915996995733) (lf 103915996995733)) (node (lf 1663131) (lf 103365904662576) (lf 1663131) (lf 1663131)) (lf 139105067180221)) (node (node (lf 15033704600) (lf 1004379691844468744) (lf 15033704600) (lf 15033704600)) (node (lf 4362592311) (lf 6936768482219049484300) (lf 4362592311) (lf 4362592311)) (lf 7047274535) (lf 3350935)) (node (node (lf 128104984289417) (lf 14966489108) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 97866467393556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (node (lf 401453) (lf 1728568) (lf 401453) (lf 401453)) (node (lf 2023635) (lf 7010609514903689986084) (lf 2023635) (lf 2023635)) (lf 1135043461781422292)) (node (node (lf 83418980840614172431630340) (lf 113261777895476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 114358336749576) (lf 105015642841239) (lf 105015642841239)) (node (lf 778319) (lf 13959299128) (lf 778319) (lf 778319)) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 1071972718918615048) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 792721504877281294) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129453998121) (lf 3490121)) (node (node (lf 33538393350187) (lf 1728672) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906414733) (lf 855774099891798052) (lf 15906414733) (lf 15906414733)) (lf 7584211023) (lf 98966247473176))) (node (node (node (lf 13624254603) (lf 139650862661696) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607917) (lf 1062965523690389572) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901705) (lf 11140530214) (lf 8120901705) (lf 8120901705)) (lf 17114783927)) (node (node (lf 12282159251) (lf 9372080996614564446262) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 7010429357724455305228) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013431976714698912) (lf 8560226103384309628990) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375385)) (node (node (lf 1035927981128999046) (lf 1062965519932293132) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14295834821) (lf 7010609502809062080526) (lf 14295834821) (lf 14295834821)) (lf 136905372803273) (lf 3375457)) (node (node (lf 59927477723173) (lf 14161313828) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297806) (lf 96767761121328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946257) (lf 6715389545532692463640))))) (node (node (node (node (node (lf 1138821) (lf 7084369463003828371480) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 116009617260582) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 1071953479075741744) (lf 5436465225) (lf 5436465225)) (lf 62129722695761)) (node (node (lf 1155085) (lf 139651399532616) (lf 1155085) (lf 1155085)) (node (lf 131954281685160) (lf 14966980688) (lf 131954281685160) (lf 131954281685160)) (node (lf 16711885013) (lf 129753513033766) (lf 16711885013) (lf 16711885013)) (lf 1693419988264484920)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119913) (lf 765699906978791436) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 127557308317776) (lf 942183) (lf 942183)) (lf 3522841)) (node (node (lf 22542605918217) (lf 116009215311886) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 8781587005880947834894) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063144) (lf 3514795))) (node (node (node (lf 9463472261) (lf 1376296) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 1071979318270083114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16175079633) (lf 1062953976402378814) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587536)) (node (node (lf 3288457229) (lf 9150404808059149271080) (lf 3288457229) (lf 3288457229)) (node (lf 31339638579221) (lf 76974940848136) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608356753915930) (lf 114360618450986) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816747)) (node (node (lf 221195) (lf 138553498501216) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 7010510422517748121612) (lf 8389107757) (lf 8389107757)) (lf 15906709733) (lf 3457327)) (node (node (lf 57727649128457) (lf 14966439950) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 6493992585651732906004) (lf 110514274869385) (lf 110514274869385)) (lf 15772246187) (lf 3539313))) (node (node (node (lf 13355786375) (lf 139649520484396) (lf 13355786375) (lf 13355786375)) (node (lf 2886000655) (lf 950362887414054962) (lf 2886000655) (lf 2886000655)) (node (lf 729111) (lf 93469494558756) (lf 729111) (lf 729111)) (lf 16980533429)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 12685058213) (lf 8560036922513145774088) (lf 12685058213) (lf 12685058213)) (node (lf 794717) (lf 8781713125362212110384) (lf 794717) (lf 794717)) (lf 2089087)) (node (node (lf 1351717) (lf 1004392885984198664) (lf 1351717) (lf 1351717)) (node (lf 12886466742) (lf 8707664920497642422284) (lf 12886466742) (lf 12886466742)) (lf 16577847527) (lf 3506497)) (node (node (lf 1044931881915941000) (lf 122606956314666) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772246155) (lf 103364025614356) (lf 15772246155) (lf 15772246155)) (lf 16980517101) (lf 3473789))) (node (node (node (lf 92919001325701) (lf 1638472) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583834161) (lf 1062965523153518652) (lf 7583834161) (lf 7583834161)) (node (lf 2023623) (lf 114360215797796) (lf 2023623) (lf 2023623)) (lf 1135043460841767092)) (node (node (lf 117110136283269) (lf 9298059832039456702516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 6124958620587021942796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 8707718990081450033212) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 1026915284316102788) (lf 116009215295500) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691421857) (lf 91268994875406) (lf 106115691421857) (lf 106115691421857)) (lf 108807751488355205487591464) (lf 3490127)) (node (node (lf 59926403964965) (lf 950356289404665892) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472298791052) (lf 1062940782262845478) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 132507192058063) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 109961363914776) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1044957720237375526) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 1062947379332612146) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510795824)) (node (node (lf 94567463469188) (lf 139651802185806) (lf 94567463469188) (lf 94567463469188)) (node (lf 1378164161762459699) (lf 1071984269629177960) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 15101272217) (lf 8707655929791062081578) (lf 15101272217) (lf 15101272217)) (lf 16712130793)) (node (node (lf 10330573028832560971784) (lf 113263120072776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 882793497290637324) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 130857722298476) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 57727649128487) (lf 1004393985898496014) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 129751902421006) (lf 15503843527) (lf 15503843527)) (lf 1925227) (lf 3228009))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 116010288349232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 942163) (lf 1062977066146562152) (lf 942163) (lf 942163)) (lf 1085497268139327664)) (node (node (lf 5436219407) (lf 8265006128515753967656) (lf 5436219407) (lf 5436219407)) (node (lf 33538930286629) (lf 78074452492296) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827027) (lf 8707664940288851722288) (lf 1827027) (lf 1827027)) (lf 1711436586065690684)) (node (node (lf 1279055281267048460) (lf 139654083887216) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 139100905971885) (lf 6567806579146423091212) (lf 139100905971885) (lf 139100905971885)) (lf 1941733) (lf 3309875)) (node (node (lf 128104447402149) (lf 1004399483859370004) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 7010528441314304147476) (lf 128106595131529) (lf 128106595131529)) (lf 110016824881924623630630956) (lf 3408249))) (node (node (node (lf 11208417415) (lf 113261777895476) (lf 11208417415) (lf 11208417415)) (node (lf 7449436175) (lf 122608297689144) (lf 7449436175) (lf 7449436175)) (node (lf 103367511432038938879508502) (lf 8560081973902582349860) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16711983317)) (node (node (lf 1220629) (lf 8265042159511796252716) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 96766150443016) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 11945836594) (lf 15101305045) (lf 15101305045)) (lf 14093884494345342271550)) (node (node (lf 10773348923201055662084) (lf 122604673761288) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17047216310) (lf 8707709956493916209164) (lf 17047216310) (lf 17047216310)) (lf 15503777959) (lf 3195205)) (node (node (lf 11544125578) (lf 14161281080) (lf 11544125578) (lf 11544125578)) (node (lf 13624713357) (lf 129752305074196) (lf 13624713357) (lf 13624713357)) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 900812293645844612) (lf 1966192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703085) (lf 14161510460) (lf 7583703085) (lf 7583703085)) (node (lf 6510288981) (lf 6936741474914936373286) (lf 6510288981) (lf 6510288981)) (lf 16712130803)) (node (node (lf 954862087049461892) (lf 105565330604086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 7674485122781442850828) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348688) (lf 114361826410556) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 3691323431) (lf 950356287794053132) (lf 3691323431) (lf 3691323431)) (node (lf 106115624304816) (lf 93468018163726) (lf 106115624304816) (lf 106115624304816)) (lf 136904835915977) (lf 3473749)) (node (node (lf 33538393350181) (lf 950362886474530852) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 93469226237994) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144046262788374758) (lf 138548666662936)))) (node (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 14161330214) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 127554087092280) (lf 14027448521) (lf 14027448521)) (lf 132507192107217)) (node (node (lf 647183) (lf 139654083887216) (lf 647183) (lf 647183)) (node (lf 133602945179827) (lf 1071986468652433516) (lf 133602945179827) (lf 133602945179827)) (node (lf 9150593986187708924056) (lf 97867943788586) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523849851)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (node (lf 94300641436780481642561560) (lf 6272631652368769122316) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1990891) (lf 3309861)) (node (node (lf 31339370061861) (lf 122605076414478) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 765699907515662356) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3244397))) (node (node (node (lf 13221666949) (lf 1409068) (lf 13221666949) (lf 13221666949)) (node (lf 7449485355) (lf 1004407182319927344) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 15839002732) (lf 1744981) (lf 1744981)) (lf 1990835)) (node (node (lf 5436219401) (lf 9298239969427482083368) (lf 5436219401) (lf 5436219401)) (node (lf 11363464596172608782356) (lf 87970057486344) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1728715) (lf 11811618864) (lf 1728715) (lf 1728715)) (lf 1711436585126035516)) (node (node (lf 1279072875734794252) (lf 9150666034429723279432) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 138551150149804) (lf 93467883945996) (lf 138551150149804) (lf 138551150149804)) (lf 1876133) (lf 3424567)) (node (node (lf 97318121808009) (lf 1062965520469164052) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 792714902036152340) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091627) (lf 3506553))) (node (node (node (lf 2751668233) (lf 138550545711156) (lf 2751668233) (lf 2751668233)) (node (lf 7449600015) (lf 129757338239032) (lf 7449600015) (lf 7449600015)) (node (lf 2023641) (lf 97867541135396) (lf 2023641) (lf 2023641)) (lf 16980418741)) (node (node (lf 46732801155093) (lf 9297978767246163886132) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 7231979435594699227144) (lf 34638307680295) (lf 34638307680295)) (node (lf 16980353237) (lf 855787287454646328) (lf 16980353237) (lf 16980353237)) (lf 1148555360443547838)) (node (node (lf 95119098552453) (lf 1044957718224109576) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356228145) (lf 107761535320076) (lf 35738356228145) (lf 35738356228145)) (lf 66528037642341) (lf 3408201)) (node (node (lf 15704875146) (lf 129756533358700) (lf 15704875146) (lf 15704875146)) (node (lf 14027366541) (lf 801730904363253796) (lf 14027366541) (lf 14027366541)) (lf 1957999) (lf 3539327))) (node (node (node (lf 9597722763) (lf 113262583201856) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 1071979319612260414) (lf 7583834161) (lf 7583834161)) (node (lf 6510288969) (lf 8560081975002093977638) (lf 6510288969) (lf 6510288969)) (lf 17114783987)) (node (node (lf 10268893331) (lf 136351656640566) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 6124985642184786214924) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714764496) (lf 7674728344649111994430) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457297)) (node (node (lf 100066833784966) (lf 950363984375562252) (lf 100066833784966) (lf 100066833784966)) (node (lf 1613893) (lf 8707655914397899292686) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3490135)) (node (node (lf 59927477755949) (lf 1062965521542905892) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 1062942981286101034) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758) (lf 7084306412609045069848)))) (node (node (node (node (lf 2483134469) (lf 7822284261949826400280) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 1004406082405629994) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595529) (lf 855787294031331388) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809)) (node (node (lf 13825597578) (lf 94569274638376) (lf 13825597578) (lf 13825597578)) (node (lf 133053122240658) (lf 15973736558) (lf 133053122240658) (lf 133053122240658)) (node (lf 679963) (lf 8707709972986590625834) (lf 679963) (lf 679963)) (lf 17114833147)) (node (node (lf 972865490711134356) (lf 138552290541646) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575917) (lf 6936714439023520940044) (lf 4362575917) (lf 4362575917)) (lf 7047258149) (lf 3260711)) (node (node (lf 57728185999397) (lf 1044957718626762766) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 846764700808478740) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3441009))) (node (node (node (lf 2617319431) (lf 123156845821996) (lf 2617319431) (lf 2617319431)) (node (lf 4228259855) (lf 1071972721602969648) (lf 4228259855) (lf 4228259855)) (node (lf 14832803989) (lf 91270471270436) (lf 14832803989) (lf 14832803989)) (lf 16980582643)) (node (node (lf 1225023082331209736) (lf 8264961094718503436332) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12685058227) (lf 6493992579054663139336) (lf 12685058227) (lf 12685058227)) (node (lf 2056347) (lf 104465416306736) (lf 2056347) (lf 2056347)) (lf 16980484285)) (node (node (lf 123158188531864) (lf 950337595827666952) (lf 123158188531864) (lf 123158188531864)) (node (lf 69823350956087) (lf 7674638245168773726220) (lf 69823350956087) (lf 69823350956087)) (lf 16040927463) (lf 3375425)) (node (node (lf 792726454291169416) (lf 116009483894820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443753096) (lf 846758097833099284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726061) (lf 3375485))) (node (node (node (lf 79791760605869319544422404) (lf 123157516910646) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703085) (lf 1826872) (lf 7583703085) (lf 7583703085)) (node (lf 1728663) (lf 8707709969688055742500) (lf 1728663) (lf 1728663)) (lf 1135043461781422260)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 127552476479496) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040479) (lf 15570108472) (lf 1040479) (lf 1040479)) (lf 3162371)) (node (node (lf 99517413499013) (lf 1071979315988381704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 10738581518) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66527500509225) (lf 3539273)) (node (node (lf 26941055131661) (lf 1826976) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906611341) (lf 1062939682751217700) (lf 15906611341) (lf 15906611341)) (lf 8523735119) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 113263120072776) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607913) (lf 14966882372) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973286937) (lf 7010609516003201613862) (lf 5973286937) (lf 5973286937)) (lf 16577781943)) (node (node (lf 12282159239) (lf 109964048269376) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 8707529812508821061644) (lf 35737953542185) (lf 35737953542185)) (node (lf 1013431976446263456) (lf 127556100358206) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408153)) (node (node (lf 126456052375686) (lf 1071979316256817164) (lf 126456052375686) (lf 126456052375686)) (node (lf 15369576645) (lf 7674692289463813898254) (lf 15369576645) (lf 15369576645)) (lf 136905372803241) (lf 3408225)) (node (node (lf 59926403915789) (lf 14966620196) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 846773497706807344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946225) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p22450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23a087c4df0cd239c2083c10f088e041a738c5db0c221b3c6ff879c8263129424c813085b3111c22282d89cdf10b423980db099610f26dec4311b7939b63c48e3b8e920d8a702c4db1c7a381471d47a18f461e82735c26106820d82734c73f06c1399e26c86c49ccb0c3413083608e4f1e8c3934e639c961a226fac4df1be9398634b8e5c9cbf10b406a843c9cbb0c946ea4e5b8ab20e9272cc3c1098138ee181831b06b9376626d84c50d2e38ea3b5c4c90ed50b9606d84cb1bb10b8e171846b05c91dae34b8669085a11cc3b54e359c6a1a1272bc67d1c81395607d8489023d39062728e409ca710b421e4e4f89c2393a728c3f7013d393e24784fa9c9b1f2c1af476b887a1dac3b887c30f0e1ebc3e787c90d0a1b242fd86ac9c97159c3d74dd589b611e42628dd48e6b1f3439a4e498f5e1a22723cdff0f591dd63e68775089d391633b867b0a3110a62708429091613da721c2a917b11d263a587488ecb1f4c3d187649c831a7c36b4e3f80b2043271ec479098e13b271dc6cb1c0213b271cc47d0ab21a2a274c477081e13a271bcd110021276e2f989da9c6b11241d24e3389a2109c27b4e3181a60c940984e2f80b20422716c52d02c938ae23b841109d538a62638df69c4f176c30847378f661cda712c7b30e0137ce339866f0a31371e19f8df31bf11f2e6e387ca9c471a9c35285189be30cec6f84e218a4e1752600cc1506b2300270fc26706c538763c3878480e704c438486fe80e301c400280729c3709941af4dd38aea374a70cccd318c20a9466c4e178c86194428c4e1584ce0d82707c67109ca18fc324869f1c1d384e06a8dd9885a3762708c31d1845383e36a8e0d8bc2179428c4e0b892a047a704c4951ba11f0626f87c09bbf11d42168dde9c0f34541ae8e058f0a1e1c3a34e03892215f43494de19bc21daa700c77d1bff1f343e54de5885a37926fec4d90b8e1b126fdc3211b8137e626f866d067e1b2a6fbc47b09d937d63658df38f961f3439f835c9bc7176c36647c1898a37046f187c1088a1f0c3bf84ec9bb713846ed4df184ce0d7a6f7c389077937b63b386b09bd71f0c3e04de98f8a1db421e47578ed61f0c3ab476d8f661db26f3c4cb085a11bc6f2c43d0ad234526f1c4df0d2e370436587c11bc31f0c3e74ddf887a042c6eec76b0f861bfa6edc48d1b95376621e876d0f661c2c0984dd78a7e1b526eac6b109da1d9e3b387c09ba719c4272856b0a321a9c2f086d49ba303ec08f4dcf8862193c69985189b9b18fc32485188e131f0c3844dcb89a613ea6e4c7850f0e1eda6e3c7cd0e7d371607d867d05cd370e27286710dad370634b86b0878f0f1c2604dbf804a053a6dec4d506fa110a6ddc07b1a9536e62a7854d08d936de2d185ee9b6b145c065829c9b67144c6d8c04502f536be3db87058f0e1c126d6c07b011d36ae39487109b5314a42c341d58b3a01ec10a81d49b4f15146be4da59b1e08926d1c54b0bdd368604084c09b3f12442364d5d8a96168c6ae817e9b3b16740e84d9b8c42149c2a281b30b0d366629a865e9b2f15140d987989a7b115422b8d3c9b2b14fc2f74d93818e0b0c6a74d9180fe074a3a9c77b0ea5363e1e883df0981363601780e89b17164c2d94d89840e07526c3c38d00213616242846c9b0714a42c44d81806e1104077478f8f561e3a6bfc5970ba935f6025817e9af70d142f74d798a2e17ba36fc6df00051b8637080029aef14cc2ea4d758c0615826b9c7ab0f2d35c636186bd1a210b1601a82c502d51ca63dd87288e0f0434376c6ed0e0d35be28587930f761e2a026c04d08d935b6028846c9ad714fc2c44d698a7e161a6b3c0310442058a3ccc04b02f51ba637487988e371eec38d459b807214e40b445998b32166c2604d5f835635940b3850d0a1e357a6b2c005000e05ec28981d29ac716740e9472d81820a32372c6e50e59358601c853907051c863dd87209abf05ec6aec00b03a50fae22c82ea87cb0fac25583e49ab71eac3a84d59807214e40b34d578f2e1c4e3d587129aab148c01081529aa7169c04181d49aa3031c6a7c6370539353629b8637053a00240b54d4b8b46074a050c29905360024288816a813f027c00580a09a9318dc16086628fe70c3417b830f0fe5201e17d8311100d351e0e281bf0a5a16126a2c6370a5219726a1c07f0b3a075a6a0c54b0b2e17da69fc3610f621ecc3a14d3d89c213d436a84bb07f116362c688291106156c440475b8f461d6a2c6c58d105e1564416458d8aba157c449458b8b1a14342c54d3b89c210c4241846c9583063c0c18ac09a73138424684fa9a6f138420c83c107f534d603d8207011d25de2d185f08d0325dc4bc846c8c7316940e943bf88da130431c85190d4e1a021dcc3bf08aa0ee2699c5a10b3e1302698c493024134be04b87e69a5b124c09145698efe159e3e1876a8a0315a428085669a571db43d9870a9a531c243b3c7c30efd1b46272846d0da21302375c6eb0ecd349e24584e1083a348c25584f69a4b138c1c483c1082e0fea691c38909c210741fd4d2189c2108c26884f69a3f0f041f045f58b46075a2f9c5f50a2617ca68ec4950245049633f8518823b049422c811c9a3702040ea4d198a52161268bc5bb0b9f173428c45bd8b7a173c28c4d1589b611bc26184ec9a27136c20a847b09e1344603c807d0981) (q (ReplayFast.packedGroup 6 0x3da600381d29ecf108427e4f3f80f63cfa7b2c279045d1cc63b8873096bb109c27e4ae5891613ea554cae5155202c45ae4f63882a13ba7b0c06901f634b232bc6d70db219dc32b4edd9d0e134c21385c71dba37f268fc5c71a3d03c62468e3281db03c400480ec9ebf0bf441a4f5d8b8e18ba7adc54502fd3d66003806c9e77134c2468f3a9eaf37ac3584f558062023a713c2691c4d397e2658e5e9bd31a5c6f44757899603543ab8e289aef16746bb4e75862239d27a9c07b03a53d4629b865c9e9f09fc1b74f4d898613aa79dc69f0ce23a9436a83670d261b14324863f0a7e3cea74cc66d1d313d2e33a83450d261b5c36d86511e9314fc7114daf80b215646d74f478dae1b6c34986a70d4a3d1629f85290a313d0e1348cb69e8300c40b54f3f8a1e074a2bdc5730af6146279ec52f1e77165c28c4f398af60dfc1da4f378d2e19a435686850bf61b2279ac5830d251f3634b87cc9e670d1471186d69e63059c002817a9e5f066465b45ed8e761c622f5c5ed0bd614623aec75d0f913cb61c9846c9e57036c5e34e4b9c961a12794c5291a323c9e28a865e9e4b0f141f44f239c3a13b2790c6350cbd3c7e03b808e9e3b0bc43444f1b8a86346278cc0fb02453c5e1c483f89e2b1dfc758c7091bd63ac2789c7550eb20e7a788ce1d09dd3c3e24a8f071e1b11ac08f4f0b80663c2629a83829e0f1254782c57f0d2514c61c1853107cd347e20d8d1e9c6b016c2af8e349e0719c43494d6f9ade16ca780c69f1dff19c436a4efd88aa11a40904efb8cda3aca2bcc5790a313be624a81209a8b35141664ee18bae3b823d9c4830f653bde02281c09deb134469c4ef38a7e17c2731ce631ca53af602c8ebc9de3175c364444f89be03d4336844f0faa1b223b2c3ed0eca1b22084c1091ca53bbe3ac83a481af132406b8e529ddb12ec1f44eeb805a01b2774c04100d93b7e34b86691dbd3b9e0368ee5801a03a2771ce8b09813aae23d80d71d553b86134861082170c24085844d0d113b7e2ec86c89dbb12ec1f38edb87c200cc1c14ed989a613da76bc02f011d3b561e185189da712843644ed18b22146c2b18ecf8b623b363bb878c9d971a5c73ec6690d9136be0868daf1cf93b26014806c9d8f003c0744ec58a2a1972066c0fd0199352e03f8d4a8d9719a43654ec38bbe1b3a73ec2fd1cf9043607a82fd02193b063348dd89d7f0e1c1f74ebd8ab238d275dc26901793ae629785d48f5303fc3d447a5891a13da2b4c4c31a2a15a421c46eb8dd61e9272dc3871cb53ade0828c1c9d6b19a4759c6970d953ac609886b09d5f1f1435840cd852a0332333c3c107f1198626984fc8a23199c28886609c9311d42648e531bbe159c2268e489d5b123427f4eab898638f627587578ad2394a1d0c757074138c62a5817e9c571c4c0a74e138bb61b3a6eec67d0dad04266ee8108873f0e7c3424dfb899e120c27b4dcf807214e40b5439f88920e7a6dfc5590d192b0634f86d4900f1c243ca47cd8bb61b223e1c5db06861b3a3dec4d109ed1eee1c483b48f67133c27d47b1805200b422147ab81fe011e023846c8f5303f400847a38c82373a3c2c4950f091e6e2658e128f2b1334718479189b638aa3c5c5251b7d1e1e2668dfa8ef3136c71e474b861a201a0c6c18d15810af615e8d5089e3136c27843ef89ba0fba21cc42d087113be26d84ee8d97137c36546cd89be1b32364c4df0d910fce26e83f287db13741f643f189ba0fc2399c74b0e65113e3c3844e8e1b1e1c386475d8f0e1d72001c7ab00051b863de86e08e9f1ef43a747778f7a1e5237bc7a30ded1d563d987b08c631f0c31844a78f9a129a39ec73d0f211cee39e87548dc71e6c39d450b8f76142a36fc7bb0dbd18c63d486308a171e2c28544a78ef2129a227c777089d000e37180029d5314f40b844e989b613a2275c4db09d51b3e26f86ce9baf13946eb4e81892a3a026a4c5371a9135361608d4c81430b0405040cd886a033227ec4e109f913ee27084fa89f3138427c44f789c213da221c43108850fee27183fa89ff138427f43fd89c60ff21fcc4e307f10ffe27183fe8dbb139436e46d589ca1b5236cc4e50db13a9e07d8d1c8daf139436b46db89ca1b6a6b9c48b1ae53a9634f8dc29d470d1472b4d5f8406357a690c48b1a410e2e1c5846c9d430f041f34e9f804e01aa6ebc67b1bad3a7632a86451c193a6e271838908d93a661a18dd89ae71384268842309f109d613a86108ea316c46b987509bd310b426683251bd13a5e3b887c89c6713847194e7b8a5a16226fbc0fb024137a635880db1bd11e1633886930c86374a380c4db1bee1e143c087870f661edc3808e7a9c53136c7144e958902133472f4e7b89020c4402e855f1cf513b626d84ec9d270bec335868880e701cc0834e918f5e1a12747c4031ced3a3620786109d171a8c35085188eb31ecc3ac45b78b8216da387c74b0e1d3a2602b81069cf739ec08645b78b6e1462743c4d308513a1632386578cae38326e5c4e11b951cae3d5872a9d0737243454de389be378a740c6750d2539fe17d8e7d8cd61a2a21dc42d087539ee226868a9cf31c243a04e77870e0e9237ac7610de91dee349854308d91b9e001877b0dcd149e29385189ceb015c086443d885a033c21e47718f0e1dc237cc74b0df11d863e687609ce700a40354e71804e) (ReplayFast.packedGroup 6 0x25fa4b5c4e51fce0d2c4b5823912f108564ed821509c602ac7f84a85807e05c210ad00713b6096c7f48215044e401427184e5150a350471e89910462263a71ec2351fc92a1651382351345085680389db150a08544bf8e3d127940267f3896a9c7b138c2728d4112d608ec4b2807f1fc52a1680389db04b63fa427184e1045e01ec71e895f152e402c4d1900d0bf218243058a8f20122a12806c23b142a096c2718097105606d43148888a017138c7f15009876610aa803c9db09c6090c7f8500589c6027a801c53b0ac5400650089911fff012c7ce4ff7847a090c4b58fdd12c9276e52289db040e260a4edca451fee29ec27184e51ffa09f41b4809f13b628ac12789a69ffb13941a54ffb808a00427fbcfe91fee3fec104820709ca21d441383411eca21927fdcff712e201ec2fa8a411ff3094c5028fdd04ae264a7fbca2b04963fca7fac4e309ca18642f94ff389c63fc604f89a69fdf138c27286150be53dd62728f748b7f16fc28c4fe789c613942d18fe69fdb138c27285a30a7e17da7f5c6930ad6385a7a6c46f1e993fa60aa88269fcf152c2fb4fe5847628027f1c04101353f862a587989fbf007c0a54fdd89c601fc051c04b01453f667ec8a531462066c4f64fdb892a1a4a7eccfd91476067c4f44fd9832e06944fa4fd782263dea7eac019029d3f4e028804b07f53f462ce82091b213f3e2918fcb1f9b355c2d84fcb803e053a7e4c5df0d993f1e2478139023d3e1e294853f0b46346432085189dc70acc1538c48999b333415982a718a9333662c82ad199933765d28be1056630725e5cbcb18ce0acc66e45e78bce0e3c1fc4c3b89b23b8a016c3af0a5600b41c14c3588fa15647894c31967a31340ff8cb8980f3e1c0e84ac5986a301c3048c30957f1e843c14abd957e066c0c781a715792afe55f81a103122b122e7c5cf1f8e32f255fcc3b157d3f1e62981fb1689173e2e78c6103e22d422e7c1ef03ea2c8a16bc69f1c8219ec33b86d90b9e0b5a7e2cfc5188e2cdc0fd8ca09f8b31b40f481e3164531b66368c609f77031c14f48a39f76228c59981e7163d228e0f688a29f772d3c62f81e5193d3ee67dc81e903f631127dccb3503c62c827dac007001e03aa7d6c005001a03aa16bc2d70d3e399a7d5c53302cd3e1613c836e9c7b168c7c24cbf88de38f2659c6f90f1132c617d8e82992704a42604c73883213da636cb5103ca32825b8c1391b952da629b8164914707fc621463b8062058a16bcfb51f56228c1b58ea306560cb4720845d08d6115c34f86d909ca0b5c5b8863b196e20dc6368fc11662076c0f08b1d16d22d2a636c1df03e207e46368b6918b518ee31d8cb105e2097445c4b7189b234440478027005e048216bcfab065631cc5b88fab1d460cac31d832d0d3e1b6416b8cda98db3f0464c42d784660b5a5b4c5970a66391216bcfc119260b5c6368137047e2da25b8cfab11460dac751832b065a2dc2658ccbf05a232c25b8cb7118e70bc417e880296e318ec34f86d9195a32cc16b8c73026e2dc41258fc119153eae195832d1d4618ec451836b1f563eb47dbccb1196e0a9c1528bbb1ef2314a7d6c32d1d46097445e4fab9d460cac46a4d679cde036c3b98733057123c66298b2303f231aa451c8f11f5a3ee47da832d06561a7c36c8ea31f8223544518d671afa2c5461b81ed17f1228e4518149060e316a478cfad06563a8c46a8fad1f56390422b8dcb065a0cac2358ea31f6e0dcc7e281b702463eec47a88f3100a23c420a8eaa9f8b30747e1c2a517c1346e68d84c09f77135c22b8fa502d6143c7dd4fbf994632fc0ed81e103be318c6808f6d16a93ede13f83729f5b3ed47d58e4108ae0cac2358ea31f7e0dcc7e18cdb05a63eb47db8c829f870b4460e4fbf9f56390433d8ea302f23f0c64182d31f7d3f0e16b82d118f93f062d181d09f7f336c16b8c7c9f7b05bc63e4fbb8caa39127dccfb5065a0cac75188b9117a0bc460e4c3b832a30ea741c4790ab63a0c2764fb78362048a7dacea510e13ece0db81629f63003c0774faf9a223e840474fad9f5a0c2417e88d49f5b200c178880485cb11cc1724fab9d460cac31d8c109afb14cc0b2449b805e03ba09bc54b1af904be097849b026d3ea623c84ec9f4f18bc1fb86289f4b00d401c84429ebb10947ae4fa3864e04ca1f7c49d07dd36be2408dae8c7b12841f645bd8b7a1b1231dc29b0c7a18ec36b4dbd9d163c82242c4851b793e86017803308853e7e72286da9edb00c47b64f9d80ee02727cdc73d0e313e6625d83e09f2f01fc2fa4f958a6a0eea7c9c5170cc53e463368dd89bcb130c6f245ed8bda0de27c7c63705353e3600781d28b9f165c2e74f8b89b2174c3624f89844e3e1e1178f8580f6075a7c1c5c90d892d762688b5c8e6303545d2410d8902016408642b79ca61cc415b4f7d839e3df247ec66b0cd223f27becf7d1f0a3e0c64681fb16593e160ed81f103de2cca7c1c1e303ca2cf27becf7d189a2c640f48c409efb3df458b81f518853e060ed81f303de327a7bfc1e303ce32e27bec1df03ba2c7a7bdc0c302013de601a8f778a6e05aa7bace0110b53dce2ed8d029ee315640874e4791ee38061a188748d17391c34543b18d9e380427543a987620ea423645418a8615042364f6f83c607bc6484f6d8a66088c0b54f6b89ca0d3a74bce971b81))) (q (ReplayFast.packedGroup 6 0x3cc211cc4e309ca17cc13f861d113e08e44c78247143a064c511423993261a0411c498f9432263627184e50a9605ec2fb800512f525960428d9d14e22a6c80289f5140a021410081fd141226344b28d5f1b76263c12989a29413095c1288a091b764022504c9fb1abe28524fac9f514f5281604288369403073c0e8800712f527d627289df06d20d2a4f8c097111927b64f68a1f03ce29a24f6c1e303fa28924f1cdab05252746022806a935f0d843e586ce92db0d44272834b12d9050e0a189de933f29c451581eb1535264e4c9899f13ea0614507499f8326067c4f149939412294c0c489ec932300c47d5497b8a1e059a4afc95f1381258e03d81ce92bf272c0ed89c692b714b44a9c03102cd253e270846508a6050408f49478a8a05e249ec5450a4d12d629681bb096300ac0b34211836a084211cc94713da253c0d08a5282fb152c0be42118a8a01140be40858422060423184e508ca0214194834b10fa293c11c8217096227c425a82ea8473118c232894b13a20aec17340858422021412d89ae810b02147fe8238896b067c0ce8a730482254a258c181149e27c40c2819f033a258a11cc08510fa29ea066c54b02f102165228993200a08e410881810542138c25a84b109ca09f42f9893d12b625ec52d89fb02be08644c88085151e06a44af804502ee01ac00880df0199264610881810a8a138c27285f3096612c40b0821b0b0e16a470b497ba00a264c1508211047224f427184e504fa17cc4bd899114ee28124bdc2a1042208e44c9893d04ae093c510897386d2271a4adc2a1042208e449e84e309ca09f42f981471282256c4b9897b033e093c51149738422138c272827d0be6256c0c0854502f601144b9819d12f7093c50e4973849e25224adc18112b6296a49ec4e309ca09f42f9818103b2080c1048207127a296c4fd895b833e0674547824112bd24f64ff893d14ae267c4b9493d8302067c0ce893d008a05ec2a2897b133e2a2a49ec93d12b6267e00f85910a46054c38c86e90b6525060c08997131a067c0ce899f048225024c9d0050422138c272899304fa17cc5004a0593120da44cd4a01940a28044d18a15048e289a500ca0104aa09244c84a01931e093c5004a058406281450c8255132e06144c64a05942a296c0c289fa932740141088993146228140c98a3b04aa091c5208fed1435255e231846505d508e67f98957047229ea506c5910b6108e611c84e309ca095c43e827d1fe121f643e89e98682219243ec4e51fca21f211cc957047227a411f8235144127a651b824b143508e64ab809104723f9c4f48a0d047e28124f4c251047628da4e8c181146e293c0c581a3034a258e51a8a0c92af258c7fe4947928e06a40ce89f4928f255c0cf8946934f00a4037494b9fb2269c4e88a31030a06744a549a79fb2060453a89e892c708440c089a712c6096c7ec89d114eb27b40c581a313c609044a349d18302060c0cb8199141209044a74963934e08444b189d0929706047ec8a050482252a4b1c21114be27fc355818108c606140ce8a1905b60b344b18045005205ec035850d0a2a15147ed80e50cb92746549836913a227040c0819f030a067453a4a9383023f644f48a310aa606140ce8a35140929d64e28a3582f205dc2a2804512ad276e0228176935f06045228a5f034606940c589631526090450c49a78422118c23282c11ed60ba452f89a7148a0da44ef49a78302068c0d28963008a05ec2a28a9284830114109c54502f5084641389db0426084404381551eca09e4112824114ea269c4d78243153d26be51a89af014a252a4d7c12d139626bc08b8a1294eb01fc53a4d4194ee264412b8a2694ef093412589a294eb138c7ee8fe3037d284e270813c847308e450942419fde3f9c0e04239847209047fc4239847228da509c9a314ee08fc52049db842a277a4bcc33f10b525b67f28a7a8427401410983291fd226344b6820513ca13941a5824b13e125b67f4896c92e30d2c173496d84260ca44c689e909ca08fc1a589f0842740141098211065213840a080a5131108e6121823d13363f745064213854208440a38329010e084c2d5896d12e208e4114897913b63ff44a982410bea257a4edc4e500fe25041a5823f12a525e61088087028e084c2d58329054225b44b88229047225e403f84e1014e05044c4497989c6138405381411fc6262211cc21106520a84109896d047225c61028215138d25b60ec8fdf0e221c842c98075039525ae0d88681808a11862a5817a84270ca410989d9042b13840a0421384260ca4270821f042908e627082158282272a109c211028e0ca4043825b08c2084c1148215152e13941a58fe714ea08e4509421589ca090410a421389ca084c3408a2704820d2c510468189c613941a58d41144208e45004461842211841198087028e096c0e48229046e138c2728a7704623504506446186523ff210ac34b14e9084610a832908c2118c272846508a608443408211042a25ac4b8820512da092c8028964842325ac10a832909c608741088a1b1ffa28dc125824513263ffc502496b842a0ca44b589db12f13fc62f98a9e93b7138c272834b13b608cc11f823920013f962728e3d868221d24edc4e3144208d4118899b1ffe28324bcc46108c61394232845312da08cc340c34b0d0125ae108896b1fee) (q (ReplayFast.packedGroup 6 0x403e34f8dfc9d0b1a7c74286d4a01b021c09749d593aa1b5a805c1e717e137d66fa813106b940266eb8d188f3700dc3cd500783fe3012746c5591d193c8e791874697ff2aec5f0818717d104c63a0870902610d5e55f861082bf057c112435386a60d5c5ff42738ab609cc308500586aa307a800c12d1629243e01780ea881f144c2ea4403921e103c201891c921f243c20489129d6b40043db4de19d6a37846ee50019c3a3fca645c5ab12ca07b40fc8c8a9fff010400849ed93da0dea73cc35f1cf204ca7fec34d182914c629883e292f700c403d820d12f6074a7fccebb02de2fa2282c2930a0a054a375c5dd0dd53fde04481329feb012c04c4d3d9a7a17a421084ab095a0fe423386d49fe711e471d4ddd899237727f8c45b09813fbe20c84f89c77131427646eb8c221bac1f947b99c761ee27eec7490ee51a3634682771fb93fb61998c229b3336642214fe98f421f1a7f3cc09157606645f0468d8ab211f43464f95968a2b3c0528b78871719fc1c549bd892601a40aa8efd137a35147ca49c789ca03ec33e89c7074e34c21cfc47d073d3f961a386d69fc703ec7efc0691a611dbe2108dfa883b122c20e84f6873f10e43b785670eb61ebc1cf46878ab61a1a69fcd3f0d113f763a183629fb3122c1c4841d076d1a363aa868c9ecf154c0e14d3d8bd210847b38d3d09ed3f5e70686d49f9f17745c84fc98cfa1b527e3c1db18c13ece29789bc9f571a7c7c14f9380622dc2793c50d1e4d3e162a581c48b0b15042c24f7f869e0dc27bccdb10245398e2398e629eeb01dc7a34f6b836e32fa7a3c04101313cee17582e30cf20a72798c27906e93c860388aba91af0c2417e88d69e3b375c6d44f0d806a05a277bc07701313b0e063829c821f15640874ebb82ee05e40278db88f5b1eb46ff87c28107020c0eb4e759aa6130270bcdff0d9538061558cce9bf3071c0df85451a31043e134810e93db27b43e34def82aa3d92381c7a10e0537762398e528ff70c443fd4dbf8a6605a26d9c27d06e936ae31a86a8871b0e3403283ba9b13143c28b865e9b0b18d4354850f1e4132c61a28ddc983332c460c4d418a1e145c32e4cbf8a6e08644a94cb19746041455c4c7785b60a7a53fc2e305d603f414e41c1838229fc0e34c738cfa1b6a229c4530981313e31b8a86987b0e341de4c018a6605aa5b8c53702d12cc66508c9103de311a566c39107fd2b1e34f86c4957b089c3518c06952f2a5c0e34a9f84fa0dba54dc34506dd0fae22b83ea927b24f40aa8a979dee01b2549c34506e12a3e23c84ed0f021d54712810a951719ac78e4a878a6e197a53fc04502fd29de2878f9292f325e443a4a75863a1ac24d7c2670cd2176c1a089ae94e70014003809894db122c20e8dee94d331445108c8e94b705540df4a5783a6143c0b54a5388a2117c08f4a4f88ae3c32520c041004e01ba4cbc997132a11b2343c687088a1a3251dc2cd0c6e0a7a51bc1ff1f9d28d63358cb09463120473a4a2788ee36fa512c3291f091f0e33687c29447130c65f4a2183b63dfa318c85b0d8e38022b4c46f0ad110be21786308f3714d43cd4a1f8d2e37e250ec4d118e5286e0218fd6943300ac7d94a1580fe073a06bc47501ad1dae1048d9c89bf137c3b5483d890620f2509c48f16e1283e1658f789413134c3d24a0581f63f1a4fdcf3b1bb527d62ec863d0d9927b63d0861293b304e43d949d58cf619dc7118e0d0db1271e2188d84937b0b3431b865c9347016475d435598020d4c1aa8bfc933f118c260499b8f9e37ac6e0499386520dd24c6c4d109f5260e3388fda8227044c2364957836e059a0c6cabd12ae063461e8199158d25fe13f837492e7051c45181fd1f71250633e894092cb2cec5a581e11661255e55e8acd189e061c63b494b8372256a4a4c4870885250607d846c927b055413c81c6908b05ac13c8168907f01ec6c4483d899e110a3cdc44107051ade7bd80c3000a03a22bcc5710af11abe23a879a89e314fc2cf8518893312343388f46862f09bc18b437b8d5e126435b43178b5a183a042c3171282021427184e1107e20ec263840b09e220f41bd8cbe89e308e449e837514260c5c07289bd06f729c40968982862f13c4081894b067625044a48239010a29144ff8a5f108a0c5c54380af1fe50c5e4b680850542138c27083db07ae2a6c53f8523004a1e2c38a87170e321b8c3a986e9062e0de41bd8669072a11c421585f90b6a376441f484589ca211a278c94b12820cec04284e309ca138442387db107e20ec23d840b12ae211432688430cd213c43be8dff1d85255e19d8697098a13ac3be8dff1f91252e11c836f1279250611c8940929308e44a5494193fe29c40f78a44927b0854042896d118208e44e589d5127a07740fb89c703aa276249ec9cb13aa07d44b4487d80aa02fa11cc4e309ca259411c887d200a24f413f85f31a8124f611c896506763dd44ab900508c611941738297140a209c4b98941049628744f2819d13da067c4a48a231b6624f24b9c23912ca0cec0428f7512ae40144c68d40847308e44b98ffd06d2138c04f898892e7138c04f899a847308e44b28085132625fc1278a2112e63ff24c9c23912ca3fd44cf497f944e29b412381e903c607ac50a897f13f62a5c0d58990847325944b68085118208e454f824f1455263e2a281ab0a5a) (ReplayFast.packedGroup 6 0x5c601f853d032a05c2588c1d90e762f4c2d590a11c7e00c4587cbeb03ee428c5f84b0b80363642582c73b17a62c145f581f717e2076401590a2960b1cec5e981d915eb14dc4ab4ab980da2a16005808e8e77079c5fc401383b22da450785371eee3d040c08013007200ac57a90a1157238b40d5873b17ee2e8c6158c2f18322f9c03a853d007e017c377871b0dbe2a1406082cf0142303a39dc1ed172e2fcc5fa8bef17c60e6c00a8105007e1bce39d86f300bd2bd60c081d915ea38fc5898b0f154638b40d5852116222c14585839b007e0414586c05f21521bc2583d0a7161a2c1c0f58b12a0172f4c5ef81eb17b5308661081fd201530865fb81e318412ae655c81ed1565255e0158956a157145c33250a98e9e0de2615cc2f073630aa853d0a717ee07a461050a7840207b45f850a5a14a2c1c0ed8b02a14b07c40ef8bd2a1470b1c7bb50a1a14207e40f68beaa1432fdc0ef8c049c7f2c2458981e1160d0d8602c830f082615641b087430eb23894223c4471c7d392606a8e48a13f124433a8f34a13b0cb47c1509b9b063a02516c387080e0fca39bc73705b1280e5178a2d05a6280a84cc5ff0c122a32849c25d2125425e06a843a951f13340698a8e9d5f1db42528eaea12b101c75f4e6d8ef20c3473644ef817613ba7d1c0891f45424e04480bea12303dc705508f87ee17ca58cc5371631364628e8d90a11b13541be83e0a11733d46508249190142267408529207d34b60348d2c81bf03dc06f8e0aa10f0c247314d1b9aa6167468d42758ab609d2842c4330539420e0de811c8dd7025c3754ab59612029455a5081867a216a4a0c4e5128138de71b8bd4881f14342074e3797d607945844d9f9a823ae262fc0fb068d313607b8e3698871eec7e086d48b0f16242c386751b3d28866218f8114423232621cc4d18be0784621507f99b231840c28c80a0fb13646884f1d8d3e3c72716c1b91c5941ee24a8f349433085c50c50798a4607fc7e5507781f60b9a83ac34319b53fbe2688fee9e2313341938f109d4f3824753802901dd41ce0768bc6a0e300ac035506f8a7e17bc2878586a0a7125407d867509c204e45028e4f20a63f6c7538d9309520ea4294854105d206d42c4506d81de0482835c32d153d41a61a28ceaa0cf29e475d8c82a0cb336c1b28cb6a0c719a47094ec188f23b02791cf2306bd4186262847b1bdb37b42764fab865e3eaa36ec2f70db93dc61338f709beb19b419f8df4a0bf01440bd505d9ba61a9477f505b86663362815ccf318c2079c6504edd884e171c26986c51dba12ec815505988be114409050058b8614624f1c08b011a00421aad00506aa0d4c60945038ce21b6a0a9c5030a12278c0a950578a8a1e6282ac52b0705414e24784fe8e5707640e745058e461c4c3958504871703ec249838aa0a3164c0e5504f841e12d27dcc00b000e01aa451c8a31f7208040f58b16979317fc5064021804200945e440dd818203720a8c51f02a10a4616982909853308c6148365181138fe23f8e3e9b0f124c6c3801100c60eda790c0591e4141360208f9c9c9f04e4727504b83ce362a667d04b05660ab4667504b97860a945de5049974a411e1568c108553411c1548ba90556315a154c2b505522ef2823cc61178e0ab46694f0d95aa0e6c6764d0f8c0618246874cb3800e32ca6dfc0c5025132ce03f8dbe8a0f1c243bf84ee817732cc05d42918e361ca454285070521372623c855909d237243424d07805630c62968168964310d421880ee963f2c7c662860119852c7e30286031a0d2c661658f0c929301fc0eb444b9cde036c3b9870f025d07be0f78b18888f111c22583a487e31d846ff83f087fb122426a8d9887230fe41fe839101312006005817a8cbf19944a4865e860f082c0e74305860a0c1c40041ef963e2c840f781f1169d2c8658f8b4103f630c258fc1fd03fe07cc59e4b1996422c7c58c820118612c7e0fb8b1e9643314459081f518bd41166dc8f2c8f7716940e84417882e1eea769c0c501d1385621884330cc9384e1a08e129347104c4d146dd867a3852224c67d0db90fc61f983f108923b4a821c67d03ae169436a50418012001c10581d30a2e0a7200ac0150a3636461cd83788fab1f543e145a78ce23c1a2bbc59d1b2115be2bb856f1c4510e623784388107169c0414faf88623eba71ac47d1c69042e240810a9f6f0a847db4f1388fa3c4a799c67d1e65042623a8108a07f18dc3324ef181220e142248ef107fd40f603f8ff4a07706cc1434f579eae1d0281cc5370cc940de34b831d05da371a6dfc22b1b7e089258fc1f9163d40d63398692a0671df42775031806a05aa817c56f0d252dd629786648d671a5c3594aef8afe071a4facaef01622dd2367c6cf089227d2816c38f07f52b361e08acc9e2316b435947d59e221f52815c53507c140a623482eaa04f07a46484687861a1a1a7a8cf51059940961f483e5078210aa811cc4718d607b4591497181f625c2810c4c51b81407e2e3842507c140762198662a0370c3c40247678ece1aca21cc4c308713fc61e08ff107fd40662d68cf29cb3138c72c43818702110a80bccd919c207ac64d50159b261212809c74f0f19097e12f8c909d070c4474146138b5a09bc3094f178782105c78b50118cfa0d1436d4e4b9c96394a71bc45f01f238da73fc55b1cfd)))) (q (q (ReplayFast.packedGroup 6 0x77c03a801d0182000c11b858f14b1000e060801d03be01d415082930e5a14240e58723000600ec0aa815b2146293201dc2cf007605da147c1df00ea0a8485c828f0e2242ac4d9801d0182163c149872d0a120b3c16981cb0e46000c01d8e3113c1163e39786e50e4a41440e5858f04621b9c01d8a170866152c0bd851902ba14bc4fb49b38542077c03a90b9051e1c4485589b3058e26aa147c7210e52072c11a850904620a3c14982cf0182261409b89aca17308dc0ef8075054226e453580c1058e27e485587110e421ca40e58509052542ae00f81970295278650582c713c1281e1188a06a14b08dc4dc504ba026158a7ffc5f9050d32e628f81890a7a158a295c52b076d32662cb85f0991f06c41204c8d805e2c82645c6bf209501de013843500ee3ffa5a7c431086a243a5a0c9b3020a2542229c45108a52cf60ee8b4e858b07640fb81e116660b1457c4b2d9682322c59681eb1679322e10081ed19192d065a08c8f03d232e24b2cc8b12ca077c64c4cb5991632d258bc1e103e62c5a84bc1f103f227da825c52f1c293fd603b8ff4869b0d34349504186d2027c09d8141091e287271bc00d001e0262378cbb31596041464d405f8de2017a1a6c6750ce20d32142d0a51c6d087e10f8284a03f17ac78040a380ee0fdc0514cb380ee32ca3c5c0250f151d5e23787568d6713343594ff780fe3d1a7f8c475212d310e33e8c429f77148c8254d77841e35da15dc2bb1f75397e23a8e5e85770aec820494b8432252a4c8c22313213af623e8ebc927b09e449e4e4b88e6392a271c4e31fe1271e07289c69fab136480f4f8389a63e0a55fc611157e3d32663c50d0a2a19cc2b886f50cc932163a38c799c3a3d8a62cc31f1fed30be0138f1e984f009c6d6478b8a4a17b43c54c038a46053a065c2bf0196353a581c1f303f22c0a1c0c4d5070126364c6842a963b31640fc8b1c8bfb17f447a4b8d89b20cda5b2c50f21552d0e0b281630a1e3da2562c5231fa9180e5628b430bfe180c6174b43980a17ec6014b29965232141218b64965308f411d8b8c95cf07e4573823d04762bc2573cb2904862b9a592cb25168609545744b7798f2331c12a8b7697cf309c5fb824517cd42de136831f06bd42d62638f149a8b05546a250b389a21302858c4d3215f13f476c90ad891e04ea3b1c7630fa218f23bac66b01ea1dd2819c2cb0885287e2ef8eca8faf0cfc1908a1f0fae1d2470d43f187e240ca05cc7890df202e2854c5d90cda1b224d1c097134515762ae8e768d670c8435950a78bae4042846cc6b16b60794655508783be2c5282ecca1197a0784679500b884a172c8464e91941e20f25f9c6b11bd63a424b9c4911e69228e4b988a297cb125433a8e0917ca2fca63dc1a3032231ea7f2c6711fc9379623c8de49bdf0ca46f74d078376341a610cc212015411625c84b308d93a3e23b8e8e8b5f164429185af1aae3f52804c0bb09d52e8e10b8ba29e2b0c9471480d31e29049631b8f8f024a29fa7ddc20b0576295a7d2c20312ad3de623885590d092a8e0538aa29ee30cec7604f5b9c7611147594e69832e31ea3d6c7ad1cfd38e60df8f5b038d1ede0bf8d468f6b099c36646cf84ee0cfc3678e688eb71a7c804406b8f561ec4035463d870e10142ec863d1cf9111e02c8559082638e43da87b70eb61c142234f4981a6132c8434f05891e38ca724c4131c913b9e2f98cca9d730c445684e4d8cea3c12724c3411ee11c0e518870304e935be003816a9a5334a4097469d891a3c1234dc60f0d361a746b746cf9bfe1d842ec840d0d9d390e1a8813a8d9b39343664e2f861e39226c8c0d509bd35b60768ba48743132c23f83a1212d347e23f8e2e997f13447274c739f4a3dda615ced3000e36fa420c8411086156441c4c199ada4112607c1b504812fd626c8d1e97e703ec5f8cd9305d12fbe31b8fba97cb03ec7bc456b8ce615ac3494ab7956e276c5f24bed9816390c6094beb8a2a19fc14e82e697c700a47734bd3868a31cc2f28f3296230d1417546f5890e1a4a1f9c059070e025c20380bd0dea0fca2b7c671092215bc34945038ce2140c7a486d6961f19c482e8fda960b31d45b9824719192ace27280cd1d7612e477f454d82f203342a686da8e7705e4066867b15811bee2138dfa8ddf04ec3d945658b2e186475c43918722027a148c1d9214503760ec829080271cec0098be0802f293c7ed40138b56004c163801703d6308a00bcbef0e762f4c2d5801703b2004c29b82c702ce00c45834017802e2fcc06e83950e762f4c2d581d9030215945f881f717d606dc0d58ab317c6006c01f8cbf0025159639d8bd30b5630621c1c53d0ac90a4601890a2802f1cec5e981d90a7200e400b8ab312ae2c3a00bcbef0e762f4c01c81d90a7205ac1508d59030203741ca8a0f21460b045cb8bf117da005c08281f701822fac0d58be3007e1bba06ec73b17a607645828ab31622303c0c081ab17c62fbc5fa8bf30a7200e40b582a1007214e41c184370f360b045cb8bed002e041406080dd05221bea5facb110e762f4c60781b917ea06ac5f18b05156600fc5f7818103b2006c1cd8c2b197f0a8450782c1172e2fb408280c10ddf017c14886ee985716ac39d801317a5306616380128acb15943c6874f8e9e2c2a607c73b17a6076458885ab197e2c1c5d1c2c716d1) (q (ReplayFast.packedGroup 6 0x375a4d9c0731fc926c626a8f24817302e47a649ad891a28723a3c35f0e7e1d1c6ff8e1d1eb526ae60c82e893432d2462b81e5192d26661b382d69017428471f47f385ea1fcc18582f31015265622e8d331be5262e2668eb08fef01041fb87f6930b0b045b848a78bf628323fcc5fb1da11fde03f809c85eb0bd43fb87f30ff10bd617a88a505fa22ca17ac2f50fe6229a4aac5330436255c1ea821b1ac235640dc83bc829f147c0d0814e929b13641f34943931a0f4c1e484528b1314b40dc85888a0f131c283812e924330241b38cbc903f419463182a519a914ae295858a90271a943538e0d1f3d1bd665e8b830dcb08ec64046b5800a3b92302cc5b054e315a24fcb190dc904960ba82ea8223036c069881e81af001c763407382220494437807301e2035c436407381ae18144258325099a1ad40698871061221b424084ad085234f4433886900b21374203838700e6041c24f84a30dfa1dd43b0885b214e0fb235ac7e1095a255206bc6051096253437a884b0c0a204c43580d3064a133425d8695095a035c35a8eaa90271a5472e8325099a12ec256881301b611bc7298a230d6b1dcc3b684010e1e1f1409786b5010e16ac1f348138d4a24844a188128deb19c43528dd30de90496092884a8e0b05046114125930a21b40888605064a1c142568e4f1a721e443f0885b01a60bbc0928367093104963828125177d04460888864930b181434a8325099a1ac463c87c892bb133478a87e08e0b0444432884b0c0a12b44a6870512ab393c4364705864a133434a88710d621f243e287050eaa1f84069810a929b1a5472e88709287374c4c1480188f23ad45454791868a1262397c4c70f211ade6428e1a8223212c34f8351066618144008943129a044409d459b8ce2123425fc5290d250c761538bc6824b19c435286a70972139407684870c9e146434986b70a810446338831d0972139424a8125097e04447ed85410a52388a25fc6a50da615bc14d86710d4e1a7c2568fdb0a52197c2cd82a8824b12fc5e286a50d4e12e4272849519ae0acc1538c5d19a214dc14d812501f636e428c44bf892a19c435286a70d3e12e42728ec3022e04443978cd119ae411417682a518ba2c6450785370af2169c332851919ca23d425f8db919d207142fd821b19cd25364388605063a1a7c1a88333060633624a1c6050d3e0d441998e1090030d444008605063a1a7c7f6493f89063662400c3510276420433e833b0d3e1a94256872f10021c8c28848018d4a0cec840867d01f61a7c35384b909ca125453f8dc51b72146432790888e5f03ec76182e68e4712246cc459b8af2166a38fcf571c3d1c4609b8c808dcb166c29b865e8c0b1a7c439457798ea095465d44bf897e12b427285490f4515be35286a70972139407d84951d0215bc58785790a82426a149c4352109058620c83c11db63a820a5c0ed1e5500ee01d85ff0c162a0a01dca950c0a2a0200ec45d08be0b9a001c2a10076058400e85770dca052c38c86e905261c440018a29014e350c4d24711953a2a642918bc88dcb05844fe457783e205840018a29212e076414989f90aee1c7a0b0c293000628a4163816102aa1b940fa872f14d615dc12189988dcb05842c7c155106d05860b082c70b1e00ec149800314521b9444f820f0e221c8c09689b48e470a4c01d858f058e05840018a290dca227c1078711025a26e44db853b0a362f247668d748e23299c5358a652132164429d851b1d9e1582372c1d903ea1cbc299816700561b920b0c2c70b1e0a4c0018a2908b61174391816103b21c44397416180761c8c44f81610d0610cc218865d095212e41638003145200ec391889f041e1b123fec4a909721b12397c1f50e4b07e4533472382aa0b1c41b81f514dd1c4629986e702ce35942a8458f810e12dc254858f0e220fa2372c0b112a1163e0018a290dce1514827820f08ba117c2c781f50582416450b896114ba26ec52582e9020a0b4c3fe458f858e29ba293c2d311e900ee01d818b052608f452c403b942e06041498003145200ec2c786e520ae151429390970e46065c52a8725014e2682392c2a10a4635542ff85911f991c8e0c0905713f21c7e121898a8a4f10cc29346e58b1e1b944f981a513d51b960cb819b14a1163e37281810526163c400871f12ba1e64121893e8e3f10d40158ffa8b1f06040d181a714a2415c2c74711896e10c42548d6107560f9a373c4330b3a14cc28c46e58a8a1b940d181a714a11b962a286e512aa06944a646e5800628a40158435008a004403f85450dca26740d289948dcb151414986e504862a32372c293034a090c52c403b8526000c514843513721b9401d8545136a069c4a1802b008a004403f86e680771b9414989b9030200ec4a181a7136a415c373c24313091b960c089ab033626d482b80a71309149e2ce85268b1f029c4ca450983b23f02282c6e30e3d0a4e0018a291f2e029c4d2428f8a9605ec119c00b0be9072e11d8a16818310cc7a24003800608c41198a790182285a00ec01f003a26aa001c00314950306219843518ed000e001812d214a000c0438319039204b40ef825b0396152c06041cb80ea054e1158836818308c44d6407588663cf201dc1ad1b61000e1478a07051e077c03a82a1000626c44f5801d0182054c28281ca80070a3c4d88147051e) (ReplayFast.packedGroup 6 0x175c308855306991ade26584371c1a382475380c71b8a0cec3ba86b69aaf132c3268e3f0d6e0cec8408dc50586382243ec12d10fa047212cc0cf025a21f477c416d9aae3eea05ec097081a096405e861102da01547b34e5d8642249a72dc31b11c138fe19088729c230d4419987751845383623784cb09da1e243a48e0d0eea0cf2706c85f1092365606d8de69aeb36546ba4dd3891a3c0a6cac3511af304ec77a4d758fc21d5c43644038806248c20189110806101448d433d84ce0cf41af4b1b8642206a3bac31b1635137621390b087df025c26e8481021a101c1c386fd0ec20fbc3ba42d982de0b6473f4d7182762b92660c33d1a7d0e2678b83891e7217aa531c4130ec61d64383c48100b2396a10fc4b71472298c10f821d07cd15761758add036a06c4660405d8aba0174383875e9adf04e41b84d6581f2048a6aac32d1b6532d613e89e106522a6a5facb5b16a207ac59b4b358b0209fc7ae466f8cde19922f3cf1f0a6114d620d8bf50a6a179a316cb350c5a27541e08cb499d3176418b4a8d81122c524eac62f07c22a341f348139026275218bcf111fd20c5a673ccbd06d233aa672cfc10f763bfa66bc55919ab0e1c13486ea821f104c0874cd199b2353c1514ccf898e3d8a666c08904da39e24d5d089135532ee197900e996b0f0c2fb4be59d0215fc24a856b17c932b626c832d0ba62b1a64fc32b201d32261a284951e9626ea642c26f09dd16e62dc900498f30c6c181836298ab079c6644c5182f636c4002906c82bf0754534408d811a057a518ca31089a3a0a624cfa3094a3c4261fc3d7045d1f5620a87d4986302245a8449d92c607ba170c3291f110b7e16f82e11831113e3b2849d089d157623f805d0ab92ef62ed85dd12752cee41e83d71bf52cce0188c3096370c84471431d95aa31840d08cf085632c6c62481f918a9060e0c1889e85470ac4151831c8563334c1588bbc9663115422b855095f72bec5528105167508461088cbd204e2d12108cb33194207d459b4183987e2cc41088c45196e060c63e4c45830a39a261fcc5b18a6068c0c58ac3042230fa620cb3118b6314c0d18ac296632cc45688197159d2cc60ce8f2e94d32cc45348fc7197929a67b781dd18a528865108a69188207740fb8c44988331440f58c4094d328847c081fd14d131de03d81d50c721b1263acf6902cd2cf66ce87bb0d892cd6316853f0c5d2cce0ef81dd16a1179e25d85e71d152cb65968b33166a077c59e4b359666327c0fa8b34966707dc0fc81e11665317611d8c6e98af32440f98caa980b311c52f8c52823312542b58dcc82270464590811297ef073c0e8800b001e144c28b817b053a0b8a5eac07b00212f262448afe97733cec17580c7149d2ede5f68dbe9627004c5db8b1318092ede0098bf69627076c5ef4b0992c62c0e5848b0317be07c45894b0997aa401c584473181da1cc257fc4d718e522e619688b9106d2ade0fc8c889173266445c832d1a9a2ada4ffc9ff03be07b45dc49ff95f6078457f49e583a2073c2878d6e92cb259465a49998656212a45cc32d0656279445c8999065a27fc35f8a5f12c632ac0f98c4694bf076c0f08c6a93ff26641968a5913fe3674522c1db03e22cda4ccc99906560d9c1b58bc91f7d26665db836b1332071c1b58a5f1792290c1968a4518ae312a4ccc36b14be2f244cc8c13192209346654c579ae239c2625cc5718a5304e2cb86151b292f2652f86bd0d860dac1968c1294bf0dac664836b14be302c5e44a5f94be0dac6298c9103ce283252fc32d12c5181666786051751279618c8c4b18ba31d44f28a830e121dfc2638fa914bd2a0e044812e94bf192c43849e59896033c63a84e718ba135c1b5832d065604f424486bb0d7e279452f8a59150527960678c631f5e3e846a7808f174e333403d81e103e6279263acc7510da284c3f04c759896192c438830914be3176196883698970cb441b8c4b01b621aa625c32b189603b4509886b1bce21b2625c36b18952ede5db882698972eec5d486bf03e62f3a5dbc32b176e212a4ffc36b065a2e7c52c89fd13fe2f6a5dbcc5d065a09ac41b4bb58112227a5d3cba7176a2edc1568cac976b0acc1528bb4974f312c7718ba698c7003c004808e98bb0dac1968fb7196e364c5414c57992207945a24c139486291468d4c0d9992302e0ff8b4497db001c7d84b9f9646314c0ef8c4694bf0dac1968a5d18b632dc52f81db173e326c5edc6c30d7a346a074c117005203a254ac29315292f261b58c52973f33840f98c5a961f14dc7a04ab786d60cb412e8fb6953b0a6c14c85171f192a5606584c0951b00cc82a4a8397763edc1598d4d18a52a06044844a94f3096c05b80ab13e9296612d88f103e607c45ad4a4b8a1a3b12511cdfb099e120c3d8842300d9285e13788ca941b30dc1b58cc8940f27ac1b649f980ae0be455b49f3823e03dc51d42b589a213f205dc4150176344a157cdb91b610aae15582af1b260ad2157c9f305570aac5038c0d13f20abc58c8bd6940f0a9415182a717b62c645cf42ab9826302c5f682ab16322e724fccc0b181a0ac45cd49f78a2a35e215ac2b518262f6c1598b9e856b27dc5ec82b5173927de15782b117251c363e4870d025d27ce6a78009130927ae13c882693c301cc65849bb8ce201cc36b49b989761b4c1ff49b580e6))) (q (ReplayFast.packedGroup 6 0x87e72185eb01ca20f426783210746120c27084310d0619f44a080fb138e0e1477e8f1b00aa1eac1a6827709c20d44433855908fa104c3758cf110d20cd420c821e8bd7390c03984cf0906138421880e30bd612141be842301c2361c1e28d1107c517ae1a8833306420e8c34188670ab23ca4678435da1020d722f4c9af074515de6e78e908817039c1c0430186420c021f8c40b0bbe0fc22b7c3c5090a0df421280e11b0d140611a8ca0894319f474e8ac0874f128c3ca43a3820e21c2176cbeb1b6104c632786530c8204c2083c50101e2041a098c67100e63f5a083c501020e04c4176434d899e20f409087b1074e01ba1a4cc2b0f4505ce07f817305d104c6437834d0cea1b3407d8d3b09c2133c218848d0262033c41e81210f621eac1d3806f091a138450e834882630c842b787410262194c19088751be226ea1a6c64b10e50cf64438cd5111d0bb628081070ca60cf447a885305da0d3432585e8869b194c429831b0ce226ec039864f06761b5432085d70bd62224132809706b61cfc3b08d21145a220219ec33d069a192c430434d8ca6212418d85770bc2218a19ec577069a192c329889d0eea0cf21a6c5770ca61f5c42c82ed099a0c842678e1f0e3e1cfc3a08743094a12843b087091bd6262c3ac813306f6033c04385ab107a12141bb888707460d3444743a388260e1c75f83ed014a17ec1d145778ca615da366c3510ddd041e083886a8d670a9c60845018d66041c28046b3820e15741a881411c2117a64298897112a40dc47a457786a226ca071c0e3070115be190898a80d710c4035438f871e34da2aec65310d51406325886a8837187c67743938be6025c7e74349890e10c433a846d213e1dec1c94315848e3282179c24719010b0e2cc85d4820f041c43842b99bfe3aca09fc5c91f0609ec55e41078aba03c415c8c51020e157409f82c306a20bca17fcd9510950bce33a89710c6e3b0c2b742c38b3625e4161886d1c0e0bfc179884885870b0c41285e910450b0e1a88f070282293c0678de710a2106c42f82ed1ff90ae62ae80f1020e0ae41a8813f05850ae615c864d10e50ae609f897918a20c8418a882704e20ae43a3885e862b0d44355813f06920c844bc8141183e0cd40ec8107182a314415081030aba17e40c0857f02aa30945ee851f029a1c5438c86e30e7a0c54280866d08e23764436456f82823822161c0fb0cea25c416181411c150d560a0835488370cfc42f4301868209941af87870e81041e2ae80f1020d0ae619086971355041e2ae813f0836041c15c864d0add0ae640a810781aa379c494864d0aee035472f87730e921ccc37688df06820c0415c810706b63a240a3805504b62bbc455461581aa2f1a20dc13f0fd2106c30a8b1b103634543bf8deb0996370230ac757083704fc2ae87e91cba249c40a834108361d0470d441b81aa1c2480686970996159c6f58ff10d660ddc2d583e50836099448d85df0d99157609f83510aba1854270848d141222441a5864d112e23842f48ccd11e922462ae88910c2928262ae813f0c9a21d4504884a999b19d407d8e8105ce0bac31f82931d862a0c0da81209123390c6ed4615912204fc2ae8615125e34543268e5b0f121d241a08e1a9123248c30ac13f09961854133889106823334237859b1e4522464488d9510b133362bb813101b6237a3e5c67520ed1856326855c867b1f0c3e5833c8aef0c6c46f455d90de1854439421f86a2087c2ae846d06760e142bb835e8c2b1854628c13f10e90dfe1f283e706fe3b520b0c4d102c1306618f8ccd106d282606d8a08887b10f41664b338832199a541c46d1b72417a504c31b02611abe26586ae936b0c7c54188368e1b02243868f108d5f1abc7578e5e8f0f37ac3c347e98fd220724d5c2f31b8d1fa63ab89288ba3360c349413184ce0d042e8813106bd1ed674b8e528e630cec75945e981b60c6c2f446158d2e0c842e845e985da37d22f0c5db06821a5c3da45d18bb60d043da413f827e21c22dfc4a50d61169e18c8f8b063d15de77787428aeb17442df431f863e20da21bc4331d350d3620c8ea0830715dc5b9413f869a060c09f43d9879a0f642604339844e2ccc11541838f0a01cc77f85e10bd219c427284370306380c7ed849501f6046406089aa830719c41a880731dfe17942f085e91376169c2728c5f1fb6187430a85751c06125408c80c103060ccc236833904660e4a23ac00d01ee3cb219cc2271f2608aa0c1c33902ca11d40c18dbb03dd11d61138a21030504fe1a680f108ea04fa2d0c1451839166e18d884a827f0d4409f87e1086e1cc22b7cd95100511d632684750fc2397c2b3886d10e61dfc71d447588de11d43f4434d90de10dc6ba834d092a19c427283510ade01cc4dd86d5183228242698649068e317c74089b50c7e373480f85a30b2e16845638331152a0ba481d859b086a31440da81af024232341144c1984ee19c41a8856f137610dc3ba8333068e317c740908905d240ec65e459b875230622b7c6430ce21254349859b0c9a15ba3a2cd21110915be1a8856f0e8a21ca2b7c6710db63bfc2b783468e8b154c24a86710e8a0cec27886d68e8b09dc2eb832106be1d143d0861108021ef21a6c34d10dd1ade7118efe869b21b42378d75092a0d4426584ed0f061e840a08d5704ee105435b8ea51e02) (q (ReplayFast.packedGroup 6 0x1bfc085426184c20c3c43642d985f60b62187c7e114260812186c5591c95098613088c504c2007c4608cbf0fb50c0e07d87230cf218dc17342f7803e242a133c4cd1b810986133886d04c21f82175c01f11b10986102887510e60bac43884cd140a033c15b826085d704e45f29052852f007c484428b803e2432136c4cd1b821efc3e48dff0ee23b2c50f8e6f0bb61f9c435876f0fd5099e13688f31252249c266834304cd09ce00f890484db08143f08139069e21d4318826d10923e3c1b9837104b6085c40f426d90ea18c443984cd04cf266c77d426193b221aa102c01f10c9053e00f89068297007c4064127829621aa092c67f024902f667a87111705007e00f8351017a040c1d1830f0b41041e2eb8448817b25b414586cf0f061e843c487490efa37fc1d187e1003e041c1a880bd10de418c13386dd10ea216c07d867d024e0cec36d82eb0bae3a344338493029e05047b0414f8a96175c4378827150636c4186855b04e6116c1308a50824f02f414586cf0f121d241d1886f04ce081485b8e6506be20dc4138e3f0cb221ac1d1828b08f21f841028155098e1b3c3bf8567063210f43c486f9003e0d440a084151b2621f46f340bd840a0a2c36787890e920e8c00f8351017a053c363834b024e0d0441b8ec104f621cc1978354829f21d4136867d05ee0cec72080bd10ea09b433e82f7067608143f08dc5052e03ec175817505161b3c3c48749003e0d4471f814f106e0cd42dc83550dae06ac0a087bb1841053e1a8827b029e050415f835285ef081414586cf0f121d2485b883719760a2c36787890e9238fc70d426d84da0e8a05ec20505161b3c3c487490746209c1868e65017a39ac19d8e3f0c9e21d2102c84b07460a2c36787890e9231e41a6820505161b3c3bf8567074639bc17b886b09420c82102c3a306060c6c1024321851638f4371431f8282395217bc28b0d9e1e243a483a3070a166c1ae428b803e21b213bc4d51f5d099652581c084c310042958d68843f001c145420586a2416a0a7c26506c5051e34b8f10824f0d0485b40bd84c2053a00fc01f024e0c7c10f886b07460c8417b884b061a209c0a384cb08e619a413b885b0682384c72482050f9e1f4c43381550ace1bdc39387a100d23f8c05e80cf10d210ec1bb8fd886430c7c2f48126863f21bc7828147843e21ac0a387e086031014172c5590c79081641b83a3183242dc2528e170e7d049e43a801f1096049c102848f1db2100434f84d307460994719886f04da395c07d8fc90676175c17287a70e92169c1af42e584e6184430788270ab216ac43386c505923f7a136c351068e216c84082f719b5081613681270746081426983511cae0cec3f08d7110de0d84433420584ca087c43583a308e6051c102880484db049c00f83011a7a049c74384d3003e0e8c172826d1f560c7a180c67d1d0a212a136cd3d024e3a1c269801f07460b947d5883704da0c04190835b0676390422b8e3286430bdc80d4301906e087c43584cb0e7e1d043b08709136a316406a84a3101e204404b909485cb200c46a88db07de23720a3c4cb028e0e8a15bc4730f69049e4398301024d02f62ee80bc85170f142984127824e21ca0a3c0d5061e051a102c66b05ee3302093c875024e0994102867d056e03ec26583a30642123c719886f0516087c08384d1104e0e7c20c83c105ca219c21b8388873f027c434840d0bba025c1cf842319ae219a1cfcb87149635042f84205856e123c7198205069b09dc437420586420e8c239820510b50b962ac8413073e0ddc1f085ab13d90ade37587e085170c343dc868684e316e41f042058cd60bdc1024147828e377a102c7b90d11051e2268e62824f087c435401f87460c0c18d821f003e21ac70f8fdd1cdd007e00f848f0e8d007e1d1830306360a8410f810701da21ac23984cb01b639bc6b382e508960adc3b9876d003e1294093808905161c3c3e28a75136a0d342e98147177e2f0429185b50f261e5c390871320a2300c5d68271040a2e9a1a6c2a10a21087e1a6821f0cb2212a1a6cd210ec60e8c181831b069a219a3b1c4830e8f38cc437463d8bb218443ce87611bfe18f23a2c559110d1d0e02c805b0fe91cce28d88a68e3f0d443f9471583f22c5a25fc675097d1bbe33e8b10829f39b41d140198032053a376c2c1189d1bae71783a28dc738141d140e38912038a367c7790745041e34181068d9b29ec833468d872a3c8232bc4131d79193e34f86568bd71194626436184ee0d8223ec53b0ff1087e10f87b2867f2aa455a80ab15450cf61648484843f1bec10f40a7814e2aba10fc86f099e0e8c10f833d0bd609dc47e889d10c20bdc19f86cf1a7e223423e841d110917ae19e821f1c8603ec6fd84010746120c44e85eb01ca20f40908377075a221450e8c350ec622322f5c3a310ae1dd4181834d0e890cf610f8dfb067a108c19084cd074617ac17b886310ba19a434b855908fa2fca1c2c2f70606212219ec21f1bf61004721848301f60e14072883d02420eb450e80e5107a0ddc19084cd07460cf42f08886867b156461a87c51b820cf22f5c321099a17aa1c2cd21043e0e8c19084cd070a0c0c2f5c34d0e3e1a5c44343858642178442c434d8d1a0e8a10fc8731c8617ac072883d06ee087c242827706420e8c433855908263c4c3a1908106bd) (ReplayFast.packedGroup 6 0x41fc21e8ad504b62bd41018ca118460a1c1228ce68b4f41fc640843d15aa1d4c2d38cf08ea718742968fa521151d260158449076610ac03786811599101620286c48e7f354c2f98db71a961cfa202c4ad1dd9061e0c38283043210120c3c74919021b8c67a8cf300f6081c7aa808f18c200cc013852315aa061c2518cf10c4a33bc05686148e93422c30e8cf3000233c23a3c04f0b0d1d0e2968d6a8e832d04526459f8b3e17ba39fc54907f51c9e1e08fd28e471c8c3938b63048a2daa393c251049631ba391cb7d18fe091c64e451f8a7a147c2b08f9b1f951c863dd86d4883f290420f904c88db168c77941158236045423645478a7e151c349416382c619440b341d183b2074238bc5470bed1c466218d5c8e1f1c3c5b5823116c51c3e11a8c5c84cf099c56980af15591c3601589d08dff1ea417446fd9666115450e444b806200e41f4404d8136112c02646eb88ba12e436a444b8092026a20dc5231f9a2b12133c0b701562dfa0c4c2470dd62e0a0a6cca1049633aa000c00118c208643718ca1029a2b544b58c81048e112a0a6c00118c20864018814d19021b8c65082471e3e2e0a0a6c1ab1fc22e0c056841b050500063718ca10b26079c37b8ad512d632040c4896b190214f43718ca103ce164c28d8247170601047ce83f719de181c2d887930f2e1c6c389878f180605342b0800104ce3aa237bc51b00321c5c38c87530dd22c2c2d88ced0c0e0f5c67746eb984641041228cea8dc7168c41f46018a762b541ed83dd19de33b478686010a3a412c58543638ed60d8a251cad5094633b236ec1b70406169c44f46cf9b2e0d7a363c2550c291a267288b82889730bc5c1439f873e32f42258c8104623284343c20d1b750e7e6788cbd19ea0e7c0158cf3197a01140d6806f072a1a1c0ec8c2720b91a1e23e81a519b11a06020806e88930ecc224464f8fee166a31ec23b1f2e2e0a30aca151705128e7868b0b2026128a307c0b719dd17a61188ca089f313e465045bf81622d422d3c19319b116860d48cd88b3708ec5c144498c361122295c3551fc20c061808cbc89f308c464044df8a1a05ea251c5fb2005111e22385b0894302945c14493831232e47cd907888ff32f45a880b519dd11ce299821b12ad11c61018d4a889f065c66c444b835a1a02224c53f037639ea223c593194110f60c88cd88877090c67a4437849e33d220bc30119411016143907f13d50fbe1288b8287db0b5475443a784d221e21d1c3f712ed08ce1198e30873f08f4640428983b20a221c4c4d3158d08de11b8ca0870b025c43b4363849e32821b0d04117050d7e1278b8286bb07945a840bd846208d411b80bc86b736d426043218e86219a184ccd918c241fc0ce896b15a90c0611b8cf485cb004c5f342618b4a1aa209ac4cb1bba1dcc3b6870f0f8a16fc09a40db8612036c145832104c2040c0ec82e501122d441ad830109090d6e08188e500b22b54186c02715710b960ec82e501122cec5a8430984c2036c081828b01a62f1c0ec82e581ae3b5c618428b84c20764172828b13320cc2172c0db0206034c172828b117235b4172828b11721ecc32580db06123072145c28b04c10c0606b8ed685cb0d7413042b783b2266419b426d99ce308a133c2f119b1036e06d886c824f122463940db84ce098410280db1426049c6ed88b906b61f72093c0db14261f7406d826d142634841728127117219842008419056d0b966908a13090637ec50e8401056f09bc172426d942609b409388b916ba205a136ca13090638cc3f540db84da276409c848f03b2134477a8d731fde13e420080db056e0d7c18042b781b6123c719885281b704e46b98ef510d60adc1b080db027235cc77a84cb1262245c334830c86c3036c6f484df08e2220a15bc139091e35cc7198ef5125a036c2658de9056e11c449b4301942e23b4473830111d50d7e34b8f110f8e1e8418b86130bb2222c2ac887e84db09b4435851101e21f743f787eb01b61a5c386426d899e09b43d28401083203c43f787eb0fce1a5c674426d84da1f72172c7ed0fca0b943f3426d8fde09b43f6435d83b20cc2133c26712510a2e0ec833684cf0a2c40e81391dea284c13343098612249218dc01f1a4223fa133c9d90a2109861308267063608121adc64b024d0d5611a8b8286370c6c425432182060c8218dc837065a040c069831b106e0cb4438830919b10d3632580ec8637192c839426784c2099c436430f9f2e33d2133c34d061e215c42c8697091a03c44298d21135a1ef4426884f080211fc02c831b109219d4349855304ce1d7473b432190d603b430a430f869a0c8469080f1112a22740698103110a01644d6830f11190c861a6887501e234844d6886910ce0c8443743538bb6177c474434d869a215442b8859099a0d4c43580d5056d0d4e42a86690d2e133424084cf09060d4c214885306fa1214067898b17e61f3c2a98edf082e213a1a9c48310aa213437d885314c62874427434d86a6226444e83090cd20d344358d21090622142238e3311290d4e288810b1136348424188830df6224c1908a1d11150d363348f48865f101418dc47f0cda0c6a190c3870826034c2ec8321089a347c37e86ff0ec21c241d383ec86431a5c3b286c90946201c3e7431b8bb20e1c227430f8bb217cc5e88be315c5042e069898b0f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x113c65e401598c2005400080190dc62d440c381b115aa3e5c2504019830e06cc6788cf319ea17ec2c881810032000200ac18700020a3c0008c6119e633d42c88015009e05e467885fb00330064103803282f3061c0008cf314e229bc6cb8c8f128e2e0c56a817900de143c41f823c82f309f40c4889f008b07fc5a8401599ea061c0008c61003e33cc02780150bf6176c67888b50426251c0059042802b33cc67a8591003e00544608207003328dc5a8401583b20a02000ccf314e229bc0c380150bf2000400c8cbd0c1233c40d781988033000400a85f9194233cc5388a6f030e06ac00c804519e900660d585f914e229bc2fd819919e1000600a85f91942007c679818718c2079c0008cbd044e182c30485ff118233bc6788cf506de0e8c5c18da7068a423a000c01519e6061c00c81b3036233c456a85fb0c0e33d4677800116a202943444019994233cc63081e702f600640bc404f98c2013c0c3417b9ffe005200cc019061233d200ccca119e600540c385fb0d9e33c200ac187002a00640d581ad197a2b541d18b831fea16fa00cc01519e632842c9818718c2079c00c8227118e061c6798ca10b26005463081e7003232f4180817b087a0d520bdc1b50c36183c56a4019830206c420d8ad4802b005465081870a5632f200ac17b003232846798a7114de061c00a818f008b25ac7f08ad503322e0c678819d008a086411ec0a516a10116022889e833b07b40008b50831f061c6798ca1003205ec00a818f02f201165388a6f19b2066467881a915aa276c0228db0833314b40378946831f33d46798ca103b207b45a880311e3e0d7a00ac59304fa35644c78251031e33b46788ad516a2005429081ed0ea105ee6798ca1030e31840f3817b197a089c44f819903362b546078cf082f700646508c6119e6079c0c3804f02f327ac44f40a3849a339a027ccd9033a067c02740199942007c0c3801902f206ac0d68cbd20ba2b5446083a304562e0c18080a30c1d05e600c8cf31942164c00f818718c2079c460822d044e06cc0d88cf10dee2b5200ccca1030e006465e81791fc20d520bcc019082e32f2027ccf104822b5200cc019030e093c2a5896b1fc205ec0bc8b8300a2013c66c8ad5003e29c4537838b116208f41b0438b95aa187c0568cee849f093c6504361835233c2127ccf518460934127836119d500666798ca10b26007c0c38c6103ce2304113801912d62b5420d831d0c3a241a00cc01f194233cc63081e71182089c11685230b26061c2d88cf519e6079c3cb8713049e2e0c6cb828719e2189c20f801915a909b63198a8684a715146d4406f8a8a084c0288746808b00ac022870d071601ba128c1ab12ae14346d8423d8a5a161a0c7c18f12a6002c26f41898366084c002c0051509061e6408187197a08f40c441d383b2074a0c4c18709f232f20c3c705190233cc0c3825b031233c41d78ca104a617ec67a8f97170609441364253830209e40198b5104fe096c1f78c6107ee11c467a825304d90fde5c182551f8233d21f7c1ff20f2124c4688719072a10443748cef18461ccc2158ce719ea0fdc1f740338a3636ec69a8cf50066009c25143af9902096c122826c83131c140c38279190206f456a818919420ebc5a880a50c290ebe6dd86c719e90e8e2808cbc8317186c0c5439f80f608347aa430f898202042fa418f84323d520c5c53f0745061e0c38cf3190232f40c58cf1031e0e7c187802b075e227c223822b08fe08ec5c187f70d0233d41ca847c888f32f4678818f113e15f418743af830e32040c58cf1073e32f4679830f0056076482e81f902ce3cfc5a8430f997a063c6798c6103e6227c113823d847608f41878b82873f32f40c7853d073e0ebc44f823d19ea169c0c7863c875f32f467981d920ba07e45a88f3f12a50e7e56a8cf3197a18242b1860e8317061c6408cbd19e615840c5889f073e2b541d7844704563fdc2cd4447913e08347ba8446875f0e7c56a8cf3197a15840c5889f18c208bc2b0851f072a0ebc3c58cec873f0e7c65e8cf30bd216fc2b0818b0c7b15f444f46259a5238a22f4ccf3197a15840c5889f197a089c11e80ab19ea02dc5c1853f074633ba2dac6870b7d169e31e822a8a3f29042cd40478086011a1cfccbd19e6147c678862f0c52063c2d385b5073e2d440fc889f0c9e08aa2daccbd031e33cc63081f3113e193c11345a78bf2147c678862f0a7a32f40c7856315aa16fc0188cbd04762e0c2be8f1e8ac72b54679851b197a31840f98019113e1c64117873d0ac60f5c786451f997a147c2d38ad504762e0c6798cbd0ac2227c7fb8f750455169e11e8cf50c36183a2bec20d0bd115860ec81f903e62d444ad8c608a3f32f40c5c18b19b1111e3878b04887b3e9c04f408f83b2023a0c3c447087a061c34c44478bf2169c341843d030e2d446408cf30a3e31842da875319e214f428d85610f1a1ddc28d80890dba111a28fc5f90d06007c0ff851f113e33c413e86250afa22bc67784111159169e21e81870b4e1a665a88bb513d60a1a2d3ccf3030e2d4421e85a718c216d4015801f1902336429b898512ae3e94669827d19420b4c1238c23114a2e0c82082e28b6b2d4456a80890166227c67782030c3e422a2d3c5f9003e07fc83c8523113e1c6413e86e9115e22cc51b85b50d32375221ecc810b4e) (q (ReplayFast.packedGroup 6 0x10c4928043124e0d9c0448319013a21ac0a7c65b102503d6194818d01ea232c46383290ffe0ca44648329029e344c3c083190d5e05f4435414f8652010c18c88d30d5e21ac19e88cf0ab236bc45f834500b230cc3468abb037a0dca07ac14f01ea24b20a7c18d029e206c2668199033b333c3bf87091bd631220ccc0431029053e13780890632053c263847b082a13ac3c486f90a0e3adc05f414f829e02242d68199082a30dc58a83db185906662d6808900862494194804306321abc61b8b1510d6103c1ed8c1d067a30b417e841311f6196c799418d808604f20bec7590eaa0cf432b88c2829f010c49340f59256133418c80f5029b3fcc3bf87091f46042e2528dd481eb010c49140a78c96044202ec0a7154d010e0218cbf0409010e2688043091a03c427b84fb01ea0dac45c83670216126440b84e706321fbc06d805d06521f6a085c4d10086123427d80f506ce12642738319029a036c08584d1091a13ec45c836b09ee2874078832910de053c41d805d1119053e439805d108e20d434b832e829b010c07a84d1091a13ec1b3849902160164273831901b619d432982bf10d60b9c26580d501e60422085cd2110cd03d66bc80438086053c268841909fa37ec07a88b90a2103d650e84551a6e134420c8dfb078234841948a730bcd010e3f08871029e06643d9836711720dac6fd8427029a1344690804301ea042c03986d70db232c433d86771a3224fc35a8be3150e37e40be818d1055042e3d9836b1bf6109c194891d00ba20ea07ac043029e06643d9836711720dac6fd8427029a1344690831901ea01cc36b86d9196219ec33b8d19127e1ad45f18a871bf205f40c6810b114103d63d9836b1bf6109c2008d21065221bc02e884119aa20e202ec08904de16b45a283db1419010e0a781990f6622e4446814f03321ecc1b388b906d637ec2138401090205342688d21008601cc36b8cb10cee235c49f8be3150e37e4442889510c220c407a805c80871ecc45c836b1bf6109c69083190652010c0ce8837019e022459d8afb058e37e4135826f116d06660a7814d10d60c640cc832d106e2a044cc4199833221ac18c86af123d066643580d51a420c640cc8b5d0d5e06741948510833b20dc044812f0e161d640ce419990d634841b583670332144406a8319065220dc044812f0e161d643b68e95033b24b42068707110906662688d211c66109c22b8198829b21c40a784e706320534195828a829b21a40a78d2109ce0c640ce81a7080e21bc5318707113a1d643cf80db029a0ca442341a7833a34842738319034e244c1458dfb08020ca448b89190bb21a5c18b88c2834f0674690886b1232245c6c88912833b348427383191c66109c241886b01aa069c0ce8377036a1c2c097808701120f942e58836836b1db472f41a790d60c6414580d506320ca441b8089025e1c2c3b68e95122d066636b86db09761a942f285b913a9053e2688199029e1064857414f803e203414b801f034e0c6c0a7890108261c1c3af86f91345069e26e8198833b0e1c02c84070741066600f831902761ecc0c4c86b101a1abc43d418782762d720bacffb0dfd05363a28612808701c427084310906196c205806d008616141638a968203040c3a582f911f101260248100826f06fc0ba8d18826b0c642f040cd8a26145435440bd815e02d455040b381662ba2051c74b05e9027606a81348097132435840198e0a000656a8001013a006405186190c4609fc310827d19ea33bc67880bd113e03347e8804b194231840f28198819b02b45c140bd80320004051862119e2168456a40a38032027400080a3017a365c025831d13d60a0a05ec00100321dac6508b83086e028c04e80010b2e0a3c066814c8147006412d809d000202f47e88ca1026e33d40518c22826f09e40008137030e3a8c2b240bd9706006400080bd06c633d205ecb830032027413c8ad50002165c2a581870be21c4465080bd0e4e092c834817e817b00041ed823c8033006467a819d0179006600c8cbd15aa000430b860e817b2b545c180ab19790066000809d017a062467a8cbd15aa006467881a7016206663008b50831306241b740bd997a2e0c21d8cbd1706027400085970a9608fc11a85ef033233aa00cc09d017a33d400c819d997a00046a18236803333d400c8b82817b32f4000836f18260d1411980bd1941066665083450465063e2828312813b02740c780011fa20ebc650418f813a320465e80010462350c650409d99021bd45c180010ed60c52025c1ab0f32153c28985330436059c0038fe10096063c2ea86230cce02720c7c1ab0436171c14141898b2e152c2f78345026d061e2cb8da2819b152c6bd80cc82f7007c49a417998c604a2064c4e50da60c3a027c0c9053100ce0058f58802b25cc0364001830e000400a8d5f197a00cc0d68ad50b6a00540c380011abe32f467a8243207a2e0a019c18700020a3c0c38015000233d40198b830f32144c4a440339abe00661218cbc802b000400a80190b46301a00cc04f0032005465e818719ea05e40198f6482f300540008cbd19ea090c30a404f98c233cc00a8cbd03e6000400f88c1045e01ec2fa8015003e31846798cbd03e623041178187006633d200ccc6119e6005465e81f30002061c1478cf50032227c117803384863fd45c1401998c2) (ReplayFast.packedGroup 6 0x9bc1d080bf10b6025404982d90cd61b846e4805e812321ac20a846f098e139c41a8269046e19ac6e4812d1072402404880971a4a20ea095c86b08de131c27680590f061e842638837011221bc4388875082a0e847138271012215644348d2510cd041e01e83350fc1037e43788711462209a05cc853065e216202cc86b1b2a016202dc35709d9016601e864d109500f64358d950079015604f8393111d00f601e804b85fe21aa01ec87310d611bc26384ed0f021d543bf870900b600f4438810b106e09f4025885b0cd63a4c34288270aa60554132404b90d621c46f2846f098e13b43c087550efe37ac3be82cf063a21d4146812b204100f602d886b08de131c27687810eaa05f4103887110de20dc6f280cf007a216c3358e931ef2209c02c8866807b21ac02d817d08de131c276820710e2379406880d9019e21bc41b80b910ea1e2437c87810eb21d5400f804b025a00f2025c345082a21ac23784c709da1e0c3d0877f1bd61c24099804b104e1a540838274807b09a407d82cf082a040c05f84ef00aa00f40498d310dbe219c39c8e350626289a05cc46f098e13b43c087550efe37ac3be8dff10e23cdc437405b898e21ac23784ed02fa1e0c3d087890df2037c02d89830aa6379c3c281e510de0da420a8269033a1844490825910d2175c096846901f23bfc5a28ef71371016e0be805b10ea21ac23781b480b71254263886b08de13b43bf87810eb237ac3be8dff0cea0d7c7268e031d02154c6f38875104e219c7f586972042104402d8e8f078604b41d280b91de221a21afc87510de1054435846f098e13b43bf80fb0f121be46f5826906be09646e040df842621ac06f83af1912260c3218c2306ea379c14f80cf059a252c1aa43af875e0ec4435846f098e13b43be8dff10ea18c47c888f50d2e18c46f143b19c12033c1af43af84262f947bf432f8faa2122146c6691bd637fc237842d098e136c6f28ecb0ad21a5c6e0868501a214ec28e84a7065e16543c987290a160a3421743a389aa110a1d0c41519090e2e2ed83b0834f11dc0d34271812e0fc2071c42509aa0df4071864104e10e1e164801886f73f0c608436385f630721b0cc1d18220b4c5f4435f9bce21aa1aad001174906a65538b4d03522d621a0c4570cee366219eca6918ee173a19bce270bb609a42ab85550d3639f219ac6590eae21aa199c5c51f110cc61888263196d04be0448327025d0cbe1938ff30f021d543bf8deb08f2131c35687330d09042e0448327021504ce08580871bde16ac1bd410b898e042c099417980f205e20b1c03102c50cae29a8dfc84a307e4128430b842628ea080c30b02010ade10982b68517084c1454329808635ba046c21301190c761098a9a8637010c6d943178cb22f2218ac21317190c3e0218edc8613010c7c142cd84260b32180c213066d0b9e10983308593084c19942c78426322a162c21319190afe1098a18810b084c0424239842608e215cc2cf13f10aae1508cd0852f37444f9428f8426351207ac0f506e9016602c89bc81c7038c2b7413f808604fa089c43508e900a6014811285030afc54a426b88c62652128c2c50e29093e339877a849b01647a8424382061a32120c2131f6508fe15082aa847b133c49f4237997a308c141801919b2339c0d882d5190108ce78483e88427007c02c832b10c906262ef83f280b321cc021886d00b221d434b83191baa21c43298188836b3a6442d418990d611bc0d3417b91e229646058a0c829f07640a38d9d029b296460688f0828f312c5228b9e826b2cdc0ff8c4681eb053c4398135042603d40da814d028e05ec7608341120d05360da813504261a5c07a8319029a3754495414d831205320dac13504261a5c18c9061102d051e18c82bf0f820cec3e5413584261a5c07a8319026a051c15f90210466069a0c4c367057e1f2a0a3c1350426051c18c801f0ca606220a3c31906521a5c0da8e290efe37ac0a38836836b1ffc0da855c84671f2c3df844506760ae20a6c2c91c1104d6109813504261a5c18c8233065237540a688c884672424109869706323752109c21300b224ba109c01f00b208cc194890c81eb007c02c80f504260ca411b886f0d2e0ca418c865310d608f40da88bc847b1a5c262866d106e051c3df87c91bfe387485486c909d221a42eb8f1710cd084e02c80f5121a23bc329890308de3a6207ac21301e908de4978233829a233207ac059121a1a5c18c8dd51211016600f804310da219407a80590f0a2194109c329106e081e437814d10e507963288502836b130c2d687671a29069e2628dec833b10242ee8abe83330be47de418d86ce0d94589405980b2053e021886c80b3053c02c865302fb21ac3ab87e0829f0cd40a783291212203432987571205053e00f868310ca03d607a8329106d03d643980f510e10536266819c81eb010c18c814d10d902760098c3680b30ca402c87ff0652016446580f511920ca418c86af10d602740a783451ebe307204ec3190d5e21ac1b3814e80b31f8404e818d02fa01620c6c4c701120c640be818d0e5e1dfc3848133094a3754439418d829a245a0bec08906320cf443580d50c49016648a84110e5e01643c486f921250536263814c813b03d4021892502fa010c493808900860c6404e886b0cb62f4c40988f306ca0bf412e8bfc82fb))) (q (ReplayFast.packedGroup 6 0x290a035c05104f2264c09c81551a820b841208fad1a423b246fc405f802a06d4021805104f20dd409c80ed0a22123425f86650c6e03ca00ac1b500a2017c0aa801500d637ec0cc86fb0ca6039c028848308621384690865b030906660aa804304f2036606c883c830b055413c893d0b0a286c6fc406b8906010c09c806a802b014402f8155036a010c13c899306de04e40c280151f5a0d3c13c86711c7225cc764401584f2264c09c804306de0554185834f0012003413c8671002a38e20c2c1b500be01440aa8a4b04f2264c09c81c1051e3eb471c8d211d91017e0da804300a209e41b78185033a0d3c028827900860dd409c84cf198e123427080730ce23bfc34e89730d263e1c02f83491079017e6fd804307ae017c0cc419d836a3e3c028827900860dd409c80ed01e703cc4254185836a014413c804306de0d3c0da80730a22120c2678185068208f436a85150a2e38cc0ccc483143a17c20c2c4830086014413c837502721ad47bd8e331bf610c42708f2702fe288c0df87b7038a09b41d441098862010c270848501ae36246c28dbf03ae36947c441078ae240d2079c2a319b203967008bc2819f19bc349406580ca30f2030c0611ac901ae072829680a3209c067806b06ce084c18c80511376012c06d406b819e06d4083818500ae0144035886b0996035472f81090ed211346ff879110e603cc43a8731153d03ce43a87cd10dd01ae24684bf0cea1a4c09c84e10862133c329864100d6127c620827d06d201bc53f405190e6033c0da8107030a014443880f304c60c4413e8cb681e721c443781a710e9014665a8cb12022014425685d708b203cc27b840110e21c0c4374185819e06d409c87e0820f033c0da8139030a09f40ce8199091a041a0ccc19d030a0da409c8199040e276c02b8ad115b60c44723419d830a0da42a684990333216c09c819903ca20120c2c139046e04e40ce880504c6099465b41078fc208fc13e88f500ae0da409c84e110c6176c121810712c22b6c0c28ebb159106160c282451586080c565424382722b4467180711f723d1c69385f2847f138417c8a5d1d763ef211bc48d04c6138465b8a431d7631ec0838ace83cb09947de419d84c606740f28cb6840f08fc3ef419d85f232da098c673092240ba02dc4c708f2016a083cd2100e1014665886a7097612e4808867d09ca1bbc7f084610a962a0c02885f109ea0fea067c0cf13d6067408340cf836a0c6c09880cf10ea21bc3f080570bb6081c69c8243157630e425588671f723d1c69185f2840f21c4188855b183641bc60b41a78cd20c44240855b0bb608da098c131068a06d402183708263081c0218133040e033c09881a700ae096460e81e5862223da0d3c1e50263033c4028131040e0c6c067823f09c234e424681a684cb0bec40c425989c23ab42468c1d13ba2aec75d807117d20ecc0c98c3282df0bec0b7423f8fd61fb417d87f102df05bc3e183430f5a1cdc3e842378d163b2a098c207019e1ecc435813101aa015c5d28abb1f5a39ca098c805008608fc60e82fb100620642468ab306c20b040984207904e081c02588f2840f012c0678c1d05f220520f2c16f0571033e0da8ef510e207940da831b040e21ac1948345067628140678237126624b40878d73122d08de6f08874840f1ecc0da41e5836a010c099887106c6216a0dac04b10d9069e2548ff8833b010c1ba417d86320a2a099c9eb06e904c65f48be1030a3072095c32115bd043628781590665042e0258926820f012c4554103883a01c207ac4830815016e20a805a81c70d5406d40df9a42109c2e584d10c5903661ea8c3e813332cc04c40d186861f7a048c7ab20e1017e2cb822a80b32f5c1538bd88097016401e84d510e6212c192805f10e21de454788011cc21dfc3f0898b10b6012c43a405f807a121c439805910960c9402f813110ea1a5c048856b01c6069c433409192ba212a02fc87300b2212c192886f082a333c3c187a112ba017c43a807313063bfc2a98ee080bf333c3bf8deb20410166439805f00b200f407284d50912110c1bb84850ca6084c43888670ef210443bf87811e261c242a9855f0216209c41b827f02aa172c117822701160f5c2fa862a80bf21cc273813d007a016432982130fc221c4714877f0e12017c4338485019e0b2c097883704fa172c80583c31f11017e71487811c4a084c263810d0e02216c413827f15260db47b8887480b300f426a80590912194c0728443090a0ddc438886f10ce1de420a85591e261e0202cc03d0ca6139c09e84c70fc2081c71488370f02389406f827901e9012e0678345060500f6025886b08de00f402f84c709da1e043aa805901a202441098c9f10c60d3c7a78e9310650346048803d017f3a8c43a409180b219a401e805f042621ac23784c709da1e043aa877f0ace1df46ff8dfd0d2a12ec365833b08721a147a78377104e3f542af886680b30164438405f90d6017c02c846f098e13b43bf856710e239bc425405f80be0164438886f03b221ac23784c709da1e0c3d0877d1bfe00f43558091195a21d204ac18105f605bc39d8c7c8127105426384ed0f061e843be8dff066d024620a833680bf21ac0838103042600f40958ea305ae0cec6f3886b08de131c276886f082a016443887890df21e043aa877d0e6a036406880910112) (q (ReplayFast.packedGroup 6 0x5461480bb13ca2c3c8438bf88177005466e80d101ae073a02ac04b00be02ac01e80150cb20c5c24480bb063222e478c80d900aa0dca05dc03d0912012c05580bb01be374202ac1b100a9037e01e8015062e19643228ec310960c8c70c40bb809600f400a831709ae02ac05d8369067902ee025803d01f6017c32581250c8a196426b86551b7a02e668b86c48157005441b408383f607a4623405f8106012c01e84d70c96017c00a84e7027a0dd460e8c2305062cf4055889f10860c443ff40ab97f202740f481e30b822c544a98be0810700f402586591096017c01e84890096196400a84d7024e03ec21884e7104e020c191883680bf012c45c8213002a00f43258b69015602ec60e805f113d02ae025803d1172084c00a8e550912038478c80ab06ca02e441b40ab81f602aa06cc33b06ca053c4b180d197c230a40ed8bf8817f052441340bb9172084c00a82b719ba035c76b8a8c817300541098b69056e053c0028963134e40547db86bb0d7e297c515827681570bb402a409984023322049c26f0175024657f81ab07d50176581805d1625020e0008a71055e41fa038c1ef1b5a2882035c49d1441017e18287fb1175017603d8ed680b72f8461b81ff1629015607d8bb905c501261188c7c803b18c440e4015802a015402d832d00d6138424680490cea193425f86930c7e017413e83690039017600a8055065a0dbc03580490c7e284c326848d0cea1a4c25f84d309c2017c0498131020e151403882e901fe03f404c89e300b9017e16e8293049e024a024c01500aa193402a806b00b6017c13e801506d20b5c13c84d3091a284c196864b01da3e3c31f86490156024c33981310d2635ac2a1808300921b1410488590c6202443664049897641141ff8e370091020e42c8631010502ae037860500122112035c06b00b604f402a8015092a12fc74080fb065a3e2c25c84b30a823a2a037c06f055502466818249194501ae02d805f04fa005402a832d00d5020e1a98d0280df0a8c072406b8ba63e2c09e806b092a192432586a3097612cc25c85d309b23a2c6f98131049e1a4c215846901f203dc29f83ff13c629cc119406b8c92192c25d84d907c20f9c78581311d15017e00a832d00d60d3c1b7405781ee0a6200ec36f14fe09e4037829300390156438801500be020c02d84d314263a8c048827d04f20da43f0805500ae336c188882d1ee6043c2f9841d1051015e413805701720c441218fb91e8e095c5bd4055912e20cc05c810300a9024600a832d0106024405580bf10de0cb41b7833b1a42043c43340bf802a02fc02f40ab861204fc08686a102aa1bec3314091802a0cb402f80831426024405585c906123a1c37d86a300e221ac7c48b1901aa0c8455840b980ae3ae2055c015065a017c7518083142602441b7833b09a60cc44168833021e176c13480b91051024604880958df60c3a048c7d904c632dc0488cc50ab6205a048ca4309c236a4129858b0cfe311463d848b18a6024456740939d1616f2041c87110da017c00a8ea3007a1de426b877d1bfe020c835909d06761a5436588748107005475186ab03b221d443784790125017e42d806b00be016c00a8083012a03443f6889b112602ac17782f910aa20bc1a78a2481a30054269809501a20bf406c8343069e336a06cc89700aa36bc20e888681a3005426980950fe21fac06882690bb605bc08787d90fca09e405cc41d1dcd020e02f808281573d0c1b49074810704f402d405f8106017c00a4083802a01ac01e80950106216a04ac34f20d5020e4378871199e1e043aa865908f22a2c425405b802a016c6ed886d002a016c325803c80b700546aa832d0106016c2698ae51e6201c42c5858d0255016e02d886c8107005402d805f942621b202dc0151aaa21bc04a8871002a0cb42ed82690cd211e4263805b00be156c0414095802a355419680ab1126225c75188f5012a04ca055c015017e21c400a8d55065a02ac1ba813304f2156c78e8c32815700546aa8863007a131c51a826913d62ff417886590171020e19d8a0680d732b400a405f882a0e2a02ecf9500ba02ac0588af280a31454332401580a209e40da801500be120c03589d91c66194c0aa84830862138407a8d210cb62a5c6fc80830b0a03fc7644083886212146fc8a9700da03fc2c2406b80a209e40da801500be133c2418431008613841b789d900d6331c320909f097e020c06b8d93088214646df85990cea13844d683c305be0fa401786fe810701ac0da805f0906005425f8051213e19046638dfb04f2010c1b7883d07ae1464021883d0cea133c241843109c226b41c0857507920b7c11581cd0b4a0d6c37f406b836a017c4ec805104f2010c1b7801513c2120c71984831bf610c4035815902ae036406b87a909c2348450e808281b3120c218823d0a2a19e43768173144613846908a1d05be351a035c04300d60362041cbe30b0a0b7c0e2406b82122f8c09b81c680bf00540da805104f2017c65a80de80bf014413c81b5002a017c0aa804313260dbc09c834500d61234083864301ce0b347da8dbf0aea04e402881550086138413c8def044e2d3c13080832165039e0288279036a010c00a805f02aa264c09c836f00d6190c1a2848d020e427c27082db052a296c01981291e8e15d411382610106134426089a50396) (ReplayFast.packedGroup 6 0x5c061860310dd030e10980ab0592192c3608bb704d63f6a02cc059021a0b6c5d24059842603b4769864b087e21bc663860313be1e8a02bc2b705ba0432014c2b7021a15c42c1857f01861624014805705b900a62c1857f0186010c2b88589056e067c166810d00520b4402c843f08824092014c0c3036600a434780ab0c6e15e4065863704260b2414d8a7f0d821aec16c834a81870adc05580c300ae0af4164810d0c96044202bc2131b261a447058dd100ad030e0cc82b70426043416f82930c96030a16fc10d0426047468386048187030c16ec37b1839030e0ab8d0701de030c68e4199842602ac0cc80ed0c960b2216cc4e51a663bfa0ccc2b7021a01640cc81af05b20b6e3598c1c85b32e645ca8231172d044600f8111174900a634782b7021a084c2548431095e12dc25c8281005203b416bc9cf139a0a9c4d44029895e116c22f8e0b00523472168c10d042603b402c42b7808602ac0a040b7822e0512057c605021902a605780a9154902b605682b6816727d405b80b2859f1afc16442cd82a2053a161ce2309810ae60cf822f002504be06a8e5f1a5604ba086c10d04260baa15bca7913ea029459f42b18a6605da00cc019045232f2157c533051d0ab62908d8a8547183467842978a260f0c61d42958ada3e12149c0ab059107660ec8f52851f07646bf413783b204da146c1d91ef901c60ec80708517278c41b428583b23392141c1d9067909f60ec830c84f70764207427983b239c213bc1d90e7d09d60ec872084e30764258426f83b2254a0bcc1d902f109b60ec903082c707640b1426983b23b5a132c1d90aed098e0ec82c284c3076463a4259867220da12bcf8b106d00160ec8004811b023441b425383b231da128c1d91679093e0ec8e9084870764587423f83b23d5211ec1d9185d08de0ec8c6284670764710422f83b2258a116c1d91ac508ae0ec8314845307644ab422783b2373a112c1d91c59088e0ec8b68844307646cf421d83b23d0210dc1d90f7508660ec8f76842f0764600420f83b23672106c1d914ad082e0ec84b4841307644ad420783b22802101c1d91a9507fe0ec8fb683f7076478f41ed83b235f20f3c1d9142907960ec8a0e83b707646ac41cf83b2354a0e6c1d91a9902860ec80a08397076431c41c1844620da0dfc21b106d055e0ab883682d707640b541b5842e20da0d8c221106d06a61068836834f086441b419f843a20da0cec20f106d066610588368117022c41b416583b205920b3c1d902cd06460ec8282831b09ec41b4185845e20da0bec229106d05ee112883682ef07642ea416f83b20c020acc1d905cd05462e9883680ab28a402a81dd03b627ba02aca3303c6279a00ac15100aa005429b8b690542254c25886590c9a3524507804b106e01740b7800102b2005441b8351162a2cdc5808b4d16920da40f5810516aa2d6c168872d0e521ce418981a90322366c595416f802a20dc02585370962254c0a8805d00aa283c509816f16a22cdc5808b4d03d604141418b5b0fea18840d4416f80960054507805502a220dc0b78ca103da0a0c2e38cf282df005441b815983d204b45d9405d95aa2b2c0f48aa680ab012c00a853702ce001c4a9883700ba01520aac015106e01766b1821080ab012c00a853712a6015202dc0150505015650080f28097084c45c805500b6012c02a88b90426005441b815500ba27044df815916062f6c1424159917226fc4e08015106e05e418a86bf0d7639d45894155802a20dc54e829918c60a1202ec055117226640aa8bfb055a2e6435f805c82ab005441b899900aa22e40f890491172005441b805d0d7a1b0c0aa828512d2259c68d41559172017435e8015106e05e416281d512be363a02ec01500ba20da025c21313c2012c0be405b802a20dc6be863b1686202a02acba300b6084c00a863b117226646318055005e353c02c4055802a0a0c00a82130c7622e441b85c700aa171c00a8c63000a2f541b288b9106e05dc17241538b46146209ad08d2046079c09a405b8d7e016a0a8c015140100f600a8837064e00f2035c01500d620da02cc151208e01620a8cb9b173a0a945c9414f81ea0b220a4ca291486077c4c040258a4a00940cf83970bda054209fc2190356254a09bc40f0baa165c35b41338266078c1ae413398c207a45914045808a3184591820118d50116099804519e504ce0fe81fb16b504c600a89e4825704ac09882a704a22eaa098cab7165d04ae4ff81e103da0a9c59c412592ca04ac1538124825732bc5a381df1929049e45c80f4824b27fc5d8410f856232bc0f88b46821b00544cc830082130ac45d482a71639040e1138a21106d03fe2568f9881fb00546ce40f9802a258a02dc015106e03e41b5805a81f300540bd883681b70e5c56c403d807a036a07ac015060103ce596815281b3036482e8c9103d63322073c3db0f79039611688a3106d037e4f4887481b341740ee81f7195502fe81580bf18d607ac62340bf83c607f465540bb963e332c686860d1a110246021831e80bf27144e5823b1311015615b805500262c4c5ef827f017d015602a801512c62c0c13f8bf680ab00541b28b090319012e025803d0156017c2738055027a024405d8c230646212a05dc6590079024600a831904260adc05d833b06e6024466e80d7039e034635f809c8177)))) (q (q (ReplayFast.packedGroup 6 0x1940318f93130a19340ba8097149a004c517406988b611441de80030a7212a40ed822900d200ec1cf80a90f7a03fc0a4417b88a2000c2188539086611740bd41738862000c29c843308ba11440b9817b8d2619720b9c00307aa1ff20a4c14502f502de21884b708b612a42288955034e0f9a046c45b08621144001895503b600ec2b986e6807728a405983dd016d004600181db04b600e429c8433086a11742288a55149202cc046897d07ae01ec008817300ca16040d78059142200ec29340e18006076c2d580390a7210cc21a845d08a202cc046896f07ae01ec51c801102e601942c081af00b2280c2fe8a3e815b02344ba897d03ee25ba046c08d0e4a28ca046c1f5040228f2009c013046a2672009c0ab08b6117422f8451015a08d44cb40038006004c12180130006066421284b70866116c254845107d2085c0f6802b077608942bd85bb0119004e00181990846109425b845b0952114410980e107d214cc0a483bb08e609c405b80691452167407f80128293084c0a481b9051206140f7819d945207a44c041498a6602dc51486e70b3a15cc13040e18426000c0cc83db01c208240dc839f0165048e82c8a6714661d0453585ff102d03860cc83db0062084c001843508b611441dd8f6b016601ec008838d12f502de05b897503ba25ba05bc1e903be28ca046cd770291000e25b84a903820fa40a8843108662dd405b84b7095207041f481bf033a0b34055819908461094046858f000610c421a845f08a203ac09180e1148629bc52e8a91015b069405640b7896e12a40e083e9037e05440558199084607fc05b80351642163c1c38a4314ba068c4b041ff896e12a40e083e9037e10cc0a8843116ea000e52180031301070621a845f051607040318d31086210d4165849a8347068c05641c181560664211812d828a2772009c145086210d401580eb1352004c096839f034e01dc51489c9046a261a096c4b709520fa44b382cd025a274a009c4b70952004c1f4817b0426085a0ccc4b708b612a422883e107c60edc1da820b038105ee4b389d3040207a40fa89d7145227242998fa51fa225140528986802705ec018839f002607ec51485331eda261c10989d303ba272409f8247138505ee0ac819903fe05ec4e941998332004e1cf801313ad07fe0ea8a2883fb2ebc0f48bc483df02ac00084731f890786003822c839b19fc8148550836705e46c74047892e011a0ccc9d7137e07f44e94193964e2d4c12a8aec831f0e6c585801b0de5063616a818f0221062606280ea830f2c1c0554185802a35da029c45f08b610d4029417b83c626fa0b7c4e10862133c0ab4163808a08bc05f4083815631b404180aa8297010c269814a8267134c2298ed88107020c0998b368107020c0554157839e086c6d0872a82ab04344bf41538722108404f412f825e29a204cccbd01322d120a5c21b0d8904be06c8f6d042104ae05582530179034e28980d2824b29a410e821081a7145c06941198a1e0a5a089cc07020504460c983ec8203058c05540ff83a202aa07bc1d3015503c631b851881c306ec3a440df842205ea069c5b701873a2c36240bd83de0612051c2950bed025e051871f012e0bd2059ca29016607740f58a3c816728cc0f08a66815b0d6445440a98a26145c2ce837e813703cc11f8102812f0404410409589a2109c04a83c11a4202b40558e331bf6115469b8a7303f614c204ac095013627c404f80a9012e13442138095127610a45c48407127102a600f809b09a2025443d888d0156393c214825d0fde0624442409b8136134421384f7091e348404f80a91a5e2e243f384070fc902a62138dfb025e21aa04bce3316ba123c72184271bf602544358097013604bc439409b884e134405580a8812f38cc24780970156052a04bce33091e2034719848f1a7a02543f787e7012e34f4719809f0112123c2138dfb09a210a4021832715d609f47858267013609fc5b9409b9c66123c26884290136115c2138b5d015637ec02180b3046e243c06185c317a602f2061c0ab07c203fc1e286d7047e0da403540bd93220c2a059cdfb09a2010c10f83e507c612ec36b836902a902b6719848f030d014e0298010814f344411f409b81e2109c04a8dfb0a21018604d8add00c2029a054c4f7215a13f2053c0a91555026e05680b280c3018453c8adc80bf05bc02f8291000e084c121810d03ca1afc0e683070249017e04d85ab00be084c121810d03ca14dc0e6812a81370a4400382bb00be084c12181e5021a029c0fc809a814f07fc086409b96920a9c580406194f202f202fc05f0d7e05ba02fc291000e1cac109824312c9016629f815280af010c05b405181560812014c213056e00a4028805900ae3a0414c8bef2121016600f8043015609cc05587e301560adc086821301a601641a68ba480b3043485a82f680a302ac02882b704260434149864b1c1e037c1a580ed1742007c0534051856e043402c80f71c16031c16e8059056e03dc70580e1018a3474696800f092a01840c68029059a084c29b81ad0186026c088903900a218cc02f811282231b04783826b0c51030e16682930232178c3144059856e1254030818d0052084c05580c3038e019c02c40c3856e125403082130156055c02cc0110592192c5f68f0e80af00a415b82cd00ae06d429b815700b2) (q (ReplayFast.packedGroup 6 0xf0c0a585a880b7025402d806680cb033c349863f0ce60192033c0ab0086173c03380ab0086057a033c0ab008601c4081800709a204ac5b281d280bf16740bb404f8a6e14bc28780ab00860184055804b8086011201bc08d013100d60868d9319b9005e0a78017009600be0ac80508053003c5f68d811361005e00b81590051005e017803506d6420c00b4035815600bc24a810d0426017c0a786bf0d7622e40278e0b023a294c045846500ce41f4047402f829e00bc109864b0d821afc04b8035097a03146c083e8806b00bc360864b0d76025c35f806b042637341e183e90f3600dc83d8b21133d00be0358213005e1174231814f01ca1a3c3258dcd038e00d407040e5829e00bc035806708c61174109864b1b9a038607780c5023100be0a7907b092a1e6c783806b0426192c3608dcd0d7e1aec070849b058a00bc2f580c501ca347445c82150231039608b8e59078626341f040e1a0f61e6c35f86c11e0e010c81240df88c6117410980cf1be63a2c1e340db81b62b7467b839b19f9036e06d8ad7073a33e206dc39901b503260648ae70306080459240c996522dda060c327015502f626f826e817335cc6b040b79c561e5a03bc51d00ed02ce57c8afd048a2bda053c011014d02be025814e8153017c0a640a18862407204dc043028204346c982dc812302ac0868213008614a405786371f1e198c048814519b9013e08f80fb009d022e0458ba6812f084c5f68269033d023652c808d04b607e40fa805f19e5023652c825b16b607dc02f8b50811704240f881f316960a94087407787360e0a03ac4e1028501ae24a810680d3363459d40659d1602e2031c1cb0d8901860ec80be80ab33841008b4c806716747e2400b8e9e1c72001c0ab0006010c00584570cee19ec33e803301ce1ef41ea820f010614bc26880a103ca093c68b824d0cbd00ce00584570cfa19ec233845d08d602ac001804309ca00cc0028179197e02542688d210f7a05fc13e8d19079a1b441df836f0a6e070c0c84033800602ac005867700c2010c0a5822f02de00ca029c4d102ad00ce6a0865d03a214dc072400b8016143c07f80330a6e01360558043017d00e65c58b8103d62db2019c52f0017025405580430072134c5638e41041e0cec005825b06d219841ed8b15015630a40f48bf8801700e4269800300862b1c690875b158202ac1078ea314261a7c272800b006608fc1084033851a01540d9400b8156002c0198e31038a005402a907d01bd00e6055804309ca014c01c836f06ea0d1409c806b009a142436980f30166026c2688d10809b000c02186d504ea12b4352807301e6026c11b829f00ca3ed4126403981560134268800300721a94031821d0cba01962418dfb07ae40ca01cc04d01560044268803900a6010c27286d706d202ac053818680c702ac029803900c3010c02cc08917e9013601c80ab00a6010c02680e480a705dc14786a70da9013669084d1197e00e40558043009a0da427e83db017d013605586d70db61a9471184f10a96064413e81c2807302ac28482748007000c01c849906d23bd201cc48d143a02542468003050e01346e1867100a60a1c01c8347027637dc74080fb20762fc2029c48d09fe3cd44c6404d8ce21a9435385790d2500e60de869280071344001402d80c213cc19f400380c6010c001803900c6010c0018103017a01ec77f86a703ad000e24686710d2614dc001848d09ee018c02980950ce2010c2728503005a15c435b8e2300b203cc6888a1d009a007c1c283a716f1016623683f5019100b60168537091a13dc0318065012a19c4021849f0446096428a86b70ba211b40c58d26805b14dc3218043091a014c0318d3909ee000c165802d0a32140c2728068805b144c35386b7089201640798031027617ac090400380c6019404a804308661bac6e985290182016470a802d0166163c001874280cb010c1c44063935a018c24684d11a7219c4297805309ca1a4c24c80651c4601a62a08c5f0275019624686710d26025477f8dd71931018e24686eb0a8e01d2029c095015627ec029852f026d014e055848d050a19c402184e500d603cc059809b0a6e04040bc807d0d2615c426882c28073044c016c5a30b2e040a008c02d058e0042016c01108e600b40df803900620f6c0fd845101ce416425b845b07f604f44d48945139e261c01dc1051a5d00e600881bf14de1dac0ce402d802207940df4013807e063a008c011086a0b046a74011896e12a421880031ac20fa400882c51532069c0168a2903d629ba008c02d1452252c21880031ac23dac82c801114fa29544db8a8912b20e6c082880e8023069c00981eb002100b60d380311abe01ec41f81e70a1e08a4029401380860afc15c905906d60512008c94b0862000c6b0845d08be29345308a4714ca14dc7b5813f20b225443a082e914160e6c16988088007000c01c8431096e10cc21a845f095200440218213021a089c05581b1059a0f9c1d6829d01de34c40a282d6802310c400185390866117c2288013005a0eac00880ab00c6199432e82cb1df21ef40964011800610c401685390866089c0f281db011a0b042c081b900760164091801101c228f2008c1f70021018e25c82568027000c01c84b7086a116c22e845102e60ef40bd80690156054405b894d00ee06a4145808b1452) (ReplayFast.packedGroup 6 0x14600a80ab0a96071411e8051009e17ca031c5150af6150c29f83f90805018600680ab0002006467781bb0545017e009884a80b702ac107802e8027003405584d904a2004a023c00d002600bc00a815b02ba0a8426c8a2900b6403c2e38dfd0cb219340aa832b01a62cd402b84b30ada18a438b854901460454023806c80af191c02b405b802621bc12f80aa80af00347458d171ccd0146006801502ba1364272869f158e16ec3238e450a321b546eb854b0a92071408a813c809300341b74013805e005412d827f036e06ac0dc804906d2004c651801503020d441508c9b195231c4565803f00a1004e00680ab002a057400c815b03d207ac00980ab049609145b381fb1655004e56d8cff190634045aa803f07b60f741dc80db19f6004c12389110126244a028c18d05961bc2024c00d005e005412d80ab02ba00640d5815b17d22fe40f48247162a07ec5af402f801a01447e280510092013402b8085005e06ca02bc6b9009101562f98b30809f0f04816404d909600340288fc500920c8c5388a6f0d7206ca024c00d017e0142017c02f1451006e0068fc4802706540c7400b815606040dc81ab00920154005801b04022b846828d0b0026321a00dcb5716b62d645538b2b0a420e6c00d803f1619002e055804d04022d5c5ac8aa7165600fc0058b1502220da45aa404d95c204140f28bce809302ac107800d00ba329464d8c7100862c2c01f80770e9a063c38d82fd02e101165ab81e91949010e65481e916b1010666181dd194d00d604a8d76805f00344fe81e314dd00ae0068c6719de078c6534027801a4062011c00d01b100860e7807f0406054a00bc00d017d003e022800d801a049c017400d801e053c00680d1015500360a78017162a003455d8159004202945af40218d56003455d8017162a00840da80b1181100861668c37001a2aec0078bf9002e2c540208be1004230e47dd87970e2641e40c08fe117fd00861248be91b2e30cc0d085fb0b5d005e006800f0086008400b8159029e067c16686ab17f22aec5f08fe7186e05b4562402182b206c200bc043009d003601a804901360034024804c801b043401a860500ae0b34015819f001e084c0118c9b18b632dc67085931a9e053c00686bb004206040cd8e9f002e337a011c057059a00d4086802318d60acc5e740238092016c1648035175200ac02b819f18a627f40078c47021a181406580270d561b0435d828107b20f3c5e58c650046148415687971ab608d41bc8b61072a0e5c7748c69002f005c048405b821a00ac02b819f001e0acc5dd8bb3032e164c0a786bb0043148c08680350c0a015c01586ab0d820a041e785b3004202da02bc04902b101364a78074806b00ac06e81b0805700d40078213166e013415f802b168a08c459581ad16e1013601a8b4d021a084c59182b3054a2c045a480c701d22c52024c035001e084c08680ab00862d340248b2305660a945808d511341012602180ab057e00ac02f40438156084c1218049001e02ac021836b0139010e0078c05009a315a020c00f028e010a01ac05b0156010408680350c0a015c16e403580b60adc020803480b701040078087026a0b3c0438041001e04d4024c6bf01e9010e166817c8083084c0158b71010e0afc015805f0156003c08681ad0092016c5148c9118e228ac11d8b6f00822fe402b8bb3054e325c31b80cb0086018405a8ca6808702ac02b8043028a005c08d83a31a91018610983ad07a60f247758d610982005c35d83fc80b70afc043802b00be016c15b8c0880bf084c10b80a880b708c40ef81ad056e2fa2027c043028101260078213196e326c0ef82cd02fa00ac02481690a1a08c46d88c7c809306b4024404d801e301452f8c54801f007c00780ab10c900a60268d0d1a1617fc662400f841e003c0e7850903ce05640e8872b045e086c040802904fe02ba014c36b04563c941f3845309c6250c289850f04260df41d58a7701be1a4a007c20f029e084c26c804f045e1cac0078d4f021a084c014808a809f073c113844b07d201ec106404d9a1e33242fd86091995012e5e78bd10bf62f3201ec52f00bd00ce0198ef5006600f4030804b0f66284c076800309ce038a01ec0330f660134001803d11c501360558323009e02ac021804d04da05ac00482aa809b0134055804300c2083c7e2404d8066013c055821d0096016c026406180661ecc02785110cc61454032405b80661ecc055804b00f6018c288404b87b60ad2019c13900b6133c241809500663b6402583d50886035c03080ab04ca010c1168fc4806702ac02d8265009e010c03080330097016c05582650096018602d8139015608dc034405b809e02ac02d816b027203b40988043024a089410e8009044e019c26984050d7201842468d4900de212a033c511091a033a031c04309a6018a030c04f0156016c0b2821d0086089c26984050b7605ac004800709c21ef41e580610142324a030c1071b9900ce019817680b702ac02d806700c21ae41ed83d102f204ca030c05b00ce02ac26880430d8a1a8c03040678156134411b804f09c219942888e150c6a1e941ec8d110251019602184d30185016e02d8a770156010c0e8808280b70254268813901da013c0018043091a26b4032805b0ae217cc03382a91095019e02780ab0c6e03c481f8d170d46))) (q (q (ReplayFast.packedGroup 5 0x2006c0f7008d002e0558003040d001629b826e8007000400580ab09c200cc0ae823f00fa01e426880950006039c228801c800702ac0058003073e008a001c00100660574001800b09c209fc0088031015607ec11f807909a20014053400b8002004c0068369000609fc05587b3037206dc05c801109c213440ab803302b601040ae8263197e096c19d8c290312002a001c03302ba004c1b481ab04fe06e40018dcb0cc2015c20c8054801b000c000800d0156083c026400380060002006c0ab008e073c00c84e102ae009c279802110de09dc01481af001a01fc1c84021808e18bc010820b0059007626086b904c5004e055800109c200cc024815d02b600440dc81b704fe06ac02980130002007404f8a6d09a2287420c83c1090614c200ec01301560104000800310de02ac01c86fd003a00dc01580c1177a0224578403793e20304028401d80021bf401b8139006602ac32c805710d607340f2801d03262e1401d805c803b0004001803f0166035400e403b81aa34ba01cc2af0be627dc1c78d16802701240088001006e04e4001803309c202ac07c81fb046e05e426880a7000a196474580eb00260f6c073804f00a9004e0008037006619644358d21000621bc09c80ab02c217cc025801300722b8c01d8b90807321bc06a8d2f007217ec5c7400580021344001886f09c202ac1318005019a167c37e89f1177a2e4201fc0890155002e0d581810156002c0e481e900b201140218b2b169a2c0401f8105031d003600680c88073003401c405d801a07f202cc00d00b901460068722809b00341084047801a03ca01bc00d06e100ae0068b82804f00341ba4025808202aa00cc00d0159004e0069016800b02ac06080268003003401280ab0002036411780368003009401580190002011c015802501560064020803100260862000c00d0156010401881fb00022e0c65081b7000a02f41794041801a016200cc00d005604c411c80ab0022096c103815702ba006406084d9021500ae006802502c602aa012c0ab041e0034012802b14de29c400082a1015604bc0f7827908e60f7c02680791a2216640398daa80570c8c05540258082014407e8047001a02ac0008a7114de07bc13c847307ba0f6c1ef807918c233b4015859919b20094678862104650146055820f001a0104055821114d2264401881fb008e00046508cbd170606b400680ab03ba1b92023c0c10215010600684d90156017c1418041043207840974041801a017c26c80ab050600542e685bb0b8e083c10883db07a20104030886e808300340558211008e13641418057002a0dd402081dd1486018c02880bb10dd) (ReplayFast.packedGroup 2 0x44000800d000a000c00a80ab0a66059c004800704f60ac4270848d09a234842e8845d02521662006c0050006040401240058156000c00280010156000c0ed824f0022005400680130442011a006c0010156000c0ed824f0022005401a8191002a02ac29b8d4102ce001c00640138156000c0c88011812a)) (q (ReplayFast.packedGroup 1 0x404a800b007a001a005c00300b50026000800303aa00bc1ed83df015600cc65f87a51bf6090411b890e800f000c00d80aa800b02ac00780038016) (ReplayFast.packedGroup 0 0x7c4328001000602ac00b80ab045e0014000c0ab0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22450 : (runProg 6 (evenMask 217) (s22450,get4 s22450 0) p22450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h29 h64 h72 h78 h79 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u17 := (R (R (R (R Z4209 u15 15) u29 29) u79 79) u93 93)
  have u81 := (R (R (R (R Z4210 u15 15) u29 29) u79 79) u93 93)
  have u33 := (R (R (R (R Z4211 u15 15) u29 29) u79 79) u93 93)
  have u97 := (R (R (R (R Z4212 u15 15) u29 29) u79 79) u93 93)
  have u14 := (R (R (R (R (R Z5062 u15 15) u29 29) u78 78) u79 79) u93 93)
  have good : Claims4 f s22450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4963,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z6352,Z1115,Z1115⟩,⟨Z2049,(R Z7335 u16 16),Z2049,Z2049⟩,Z2846⟩,⟨⟨(R u65 Z237 65),(R (R Z5281 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6658,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2252 43),(R (R Z7538 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3047⟩,⟨⟨(R Z559 u79 79),(R (R Z5710 u29 29) u93 93),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1425,(R (R Z6916 u64 64) u128 128),Z1425,Z1425⟩,⟨(R u49 Z2490 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨Z989,(R (R Z6098 u64 64) u128 128),Z989,Z989⟩,⟨(R u102 Z1775 102),Z7140,(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2673,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,Z6420,Z1138,Z1138⟩,⟨Z2083,(R Z7366 u16 16),Z2083,Z2083⟩,Z2879⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5341 u29 29) u93 93),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1307,Z6713,Z1307,Z1307⟩,⟨(R u45 Z2309 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z615 u92 92),(R (R Z5740 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u14 Z1535 14),Z6942,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨Z1005,Z6158,Z1005,Z1005⟩,⟨Z1859,(R Z7180 u16 16),Z1859,Z1859⟩,(R u113 Z2719 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5218 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1157 23),Z6484,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u122 Z2201 122),Z7411,(R u122 Z2201 122),(R u122 Z2201 122)⟩,(R u122 Z2975 122)⟩,⟨⟨(R u1 Z414 1),(R (R Z5454 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 Z1342 122),Z6788,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u109 Z2328 109),Z7673,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u122 Z3203 122)⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),Z5960,(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R u23 Z1581 23),Z6978,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R Z1037 u92 92),(R Z6236 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7253 u92 92),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2771,Z3874⟩⟩,⟨⟨⟨Z175,(R (R Z5256 u15 15) u79 79),Z175,Z175⟩,⟨(R u23 Z1206 23),Z6574,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2235 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u122 Z2995 122)⟩,⟨⟨Z489,(R (R Z5604 u29 29) u93 93),Z489,Z489⟩,⟨Z1404,(R (R Z6880 u64 64) u128 128),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩,⟨⟨Z927,(R (R Z6026 u64 64) u128 128),Z927,Z927⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2650,Z3680⟩,⟨⟨Z1099,Z6294,Z1099,Z1099⟩,⟨(R u102 Z1990 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2815,(R (R (R (R Z4926 u15 15) u29 29) u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4993,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z6364 u92 92),Z1125,Z1125⟩,⟨Z2057,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2057,Z2057⟩,Z2853⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R (R Z5294 u15 15) u79 79),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R Z1253 u72 72),Z6674,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2272 107),Z7567,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z5714 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1429,(R Z6920 u16 16),Z1429,Z1429⟩,⟨(R u49 Z2499 49),(R (R Z7841 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩,⟨⟨Z993,(R Z6108 u16 16),Z993,Z993⟩,⟨(R u107 Z1815 107),(R (R Z7162 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2677,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5199 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1144,(R (R Z6446 u64 64) u128 128),Z1144,Z1144⟩,⟨Z2092,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2092,Z2092⟩,(R Z2888 u128 128)⟩,⟨⟨(R u8 Z357 8),(R (R Z5363 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1312,(R Z6732 u16 16),Z1312,Z1312⟩,⟨(R u109 Z2314 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z5746 u29 29) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1556,Z6956,Z1556,Z1556⟩,(R u122 (R u113 Z2550 113) 122),Z3553⟩,⟨⟨Z1009,(R Z6170 u16 16),Z1009,Z1009⟩,⟨Z1869,(R (R Z7201 u64 64) u128 128),Z1869,Z1869⟩,Z2731,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5235 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1161 23),Z6518,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2222 43),Z7423,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u122 Z2983 122)⟩,⟨⟨(R u65 Z446 65),(R (R Z5461 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 Z1352 122),(R (R Z6805 u64 64) u128 128),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u45 Z2335 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z894,Z5980,Z894,Z894⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R Z6991 u64 64) u128 128),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,(R u113 Z2613 113),Z3619⟩,⟨⟨Z1042,(R Z6246 u16 16),Z1042,Z1042⟩,⟨(R u102 Z1970 102),(R (R Z7277 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2775,Z3878⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z5261 u15 15) u29 29) u79 79) u93 93),Z187,Z187⟩,⟨(R u23 (R u8 Z1211 8) 23),Z6588,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u107 Z2239 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z506 u78 78),Z5634,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1410 u92 92),Z6889,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2456 u64 64),Z7773,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3328⟩,⟨⟨(R Z933 u81 81),(R Z6040 u16 16),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1659,(R Z7097 u92 92),Z1659,Z1659⟩,Z2654,Z3707⟩,⟨⟨Z1103,Z6304,Z1103,Z1103⟩,⟨(R u102 Z1994 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2821,(R (R Z4932 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5005 u29 29) u93 93),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1129,Z6386,Z1129,Z1129⟩,⟨(R u8 Z2067 8),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2865 u64 64)⟩,⟨⟨Z300,(R (R Z5306 u15 15) u79 79),Z300,Z300⟩,⟨(R Z1278 u17 17),(R (R Z6686 u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u107 Z2276 107),(R (R Z7577 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u122 Z3092 122)⟩,⟨⟨Z592,(R (R Z5720 u29 29) u93 93),Z592,Z592⟩,⟨Z1433,(R Z6927 u16 16),Z1433,Z1433⟩,(R u113 Z2508 113),Z3488⟩,⟨⟨Z997,Z6120,Z997,Z997⟩,⟨(R u107 Z1828 107),(R (R Z7171 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5206 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1149 23),(R Z6456 u92 92),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2916 u58 58)⟩,⟨⟨(R u8 Z365 8),Z5378,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1319,(R (R Z6763 u64 64) u128 128),Z1319,Z1319⟩,⟨(R u109 Z2319 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z5750 u29 29) u93 93),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z6961 u92 92),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u113 Z2554 113),Z3569⟩,⟨⟨Z1021,(R Z6194 u92 92),Z1021,Z1021⟩,⟨Z1880,Z7223,Z1880,Z1880⟩,(R Z2757 u38 38),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5242 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1165 23),(R Z6550 u92 92),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u107 Z2226 107),Z7430,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u122 Z2987 122)⟩,⟨⟨(R u14 Z466 14),Z5499,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1361,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1361,Z1361⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7697,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3250⟩,⟨⟨(R Z907 u17 17),Z5994,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1625,(R (R Z7008 u64 64) u128 128),Z1625,Z1625⟩,Z2626,Z3635⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z6256 u16 16) u92 92),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨(R u102 Z1979 102),(R (R Z7291 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u102 Z2779 102),Z3883⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R (R Z5265 u15 15) u29 29) u79 79) u93 93),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1218 8),(R (R Z6600 u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2244 43),(R (R Z7500 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z511 u78 78),(R (R Z5657 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1417,Z6898,Z1417,Z1417⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7790 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R Z960 u17 17),Z6056,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7108 u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2663,Z3713⟩,⟨⟨Z1107,Z6320,Z1107,Z1107⟩,⟨Z2020,(R Z7323 u16 16),Z2020,Z2020⟩,(R Z2836 u87 87),(R (R Z4936 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5009 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z6400 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u102 Z2077 102),(R (R Z7358 u16 16) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2870⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5310 u15 15) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z6698 u64 64) u128 128),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u45 Z2300 45),(R Z7593 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z606,(R (R Z5724 u29 29) u93 93),Z606,Z606⟩,⟨Z1519,Z6934,Z1519,Z1519⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3496⟩,⟨⟨Z1001,Z6134,Z1001,Z1001⟩,⟨Z1850,(R Z7176 u16 16),Z1850,Z1850⟩,(R u113 Z2712 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5213 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1153 23),Z6470,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2176 u58 58),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2176 u58 58),(R Z2176 u58 58)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5432 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1333 u58 58),(R Z6775 u16 16),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u109 Z2323 109),Z7656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u122 Z3189 122)⟩,⟨⟨Z822,Z5816,Z822,Z822⟩,⟨(R Z1571 u78 78),Z6971,(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2558 113),Z3581⟩,⟨⟨Z1028,Z6222,Z1028,Z1028⟩,⟨Z1886,Z7234,Z1886,Z1886⟩,(R u102 Z2763 102),Z3864⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5246 u15 15) u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u23 Z1173 23),(R Z6558 u92 92),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2230 107),(R Z7449 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u122 Z2991 122)⟩,⟨⟨(R u14 Z477 14),(R (R Z5598 u29 29) u93 93),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1385,Z6858,Z1385,Z1385⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z922,Z6014,Z922,Z922⟩,⟨Z1636,(R (R Z7030 u64 64) u128 128),Z1636,Z1636⟩,Z2645,Z3654⟩,⟨⟨Z1095,(R Z6280 u16 16),Z1095,Z1095⟩,⟨(R u102 Z1984 102),(R (R Z7297 u16 16) u92 92),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2795,(R (R Z4921 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5273 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,(R (R Z6626 u64 64) u128 128),Z1238,Z1238⟩,⟨(R u43 Z2248 43),Z7508,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z547 107),Z5669,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1421,Z6904,Z1421,Z1421⟩,⟨Z2483,Z7798,Z2483,Z2483⟩,Z3399⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z6072,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R Z1754 u33 33) u38 38),(R (R Z7117 u64 64) u128 128),(R (R Z1754 u33 33) u38 38),(R (R Z1754 u33 33) u38 38)⟩,Z2669,Z3733⟩,⟨⟨Z1111,Z6338,Z1111,Z1111⟩,⟨Z2043,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2840,Z4949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4980 u29 29) u93 93),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1122,Z6354,Z1122,Z1122⟩,⟨Z2054,(R Z7338 u16 16),Z2054,Z2054⟩,Z2847⟩,⟨⟨(R u65 Z239 65),(R (R Z5282 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6662,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2269 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3052⟩,⟨⟨Z565,(R (R Z5711 u29 29) u93 93),Z565,Z565⟩,⟨Z1426,(R Z6917 u16 16),Z1426,Z1426⟩,⟨(R u49 Z2491 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3436⟩,⟨⟨Z990,(R (R Z6100 u64 64) u128 128),Z990,Z990⟩,⟨(R Z1781 u97 97),(R (R Z7144 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2674,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5195 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z6432,Z1140,Z1140⟩,⟨(R u102 Z2086 102),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2882⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5352 u29 29) u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1308,(R Z6715 u16 16),Z1308,Z1308⟩,⟨(R u45 Z2310 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z616 u92 92),(R (R Z5743 u29 29) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u14 Z1536 14),(R (R Z6945 u64 64) u128 128),(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R u49 Z2529 49),Z3521⟩,⟨⟨Z1006,Z6160,Z1006,Z1006⟩,⟨Z1860,(R Z7184 u16 16),Z1860,Z1860⟩,(R u113 Z2720 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5219 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1158 23),(R (R Z6490 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2203,Z7414,Z2203,Z2203⟩,(R u122 Z2976 122)⟩,⟨⟨(R u65 Z434 65),(R (R Z5455 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1343 122),(R (R Z6792 u64 64) u128 128),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u45 Z2330 45),(R (R Z7677 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3204⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z5962,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u23 Z1590 23),Z6979,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2604 113),Z3616⟩,⟨⟨(R Z1039 u92 92),(R Z6238 u16 16),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u102 Z2772 102),Z3875⟩⟩,⟨⟨⟨Z176,(R (R Z5257 u15 15) u79 79),Z176,Z176⟩,⟨(R u23 (R u8 Z1207 8) 23),Z6578,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u107 Z2236 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u122 Z2996 122)⟩,⟨⟨Z500,(R (R Z5606 u29 29) u93 93),Z500,Z500⟩,⟨(R Z1407 u92 92),(R (R Z6882 u64 64) u128 128),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3321⟩,⟨⟨(R Z930 u81 81),(R (R Z6028 u64 64) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1651 u16 16) u64 64),Z7086,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2651,Z3683⟩,⟨⟨Z1100,Z6296,Z1100,Z1100⟩,⟨(R u102 Z1991 102),(R Z7307 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2816,(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4999,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,Z6366,Z1126,Z1126⟩,⟨(R u8 Z2058 8),(R (R Z7343 u16 16) u92 92),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2856⟩,⟨⟨(R u102 Z283 102),(R (R Z5295 u15 15) u79 79),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1254,Z6676,Z1254,Z1254⟩,⟨(R u107 Z2273 107),(R Z7568 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5715 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R (R Z6922 u16 16) u92 92),Z1430,Z1430⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7845 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3454⟩,⟨⟨Z994,Z6110,Z994,Z994⟩,⟨(R u107 Z1818 107),Z7163,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2679,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5201 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,(R (R Z6448 u64 64) u128 128),Z1145,Z1145⟩,⟨(R Z2100 u72 72),(R Z7379 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2889⟩,⟨⟨(R u8 Z359 8),(R (R Z5368 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1313,Z6736,Z1313,Z1313⟩,⟨(R u109 Z2315 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R u14 Z677 14),(R (R Z5747 u29 29) u93 93),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1558,(R (R Z6958 u64 64) u128 128),Z1558,Z1558⟩,(R u113 Z2551 113),Z3557⟩,⟨⟨Z1016,Z6174,Z1016,Z1016⟩,⟨Z1875,Z7215,Z1875,Z1875⟩,Z2734,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5236 u15 15) u29 29) u79 79) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1162 23),(R (R Z6530 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2223 43),(R Z7424 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u122 Z2984 122)⟩,⟨⟨(R u65 Z449 65),(R (R Z5462 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u122 Z1353 122),(R (R Z6817 u64 64) u128 128),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7686 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z904 u17 17),Z5984,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z6997 u92 92),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,(R u113 Z2614 113),Z3620⟩,⟨⟨(R (R Z1067 u17 17) u29 29),(R Z6248 u16 16),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨(R u102 Z1972 102),(R (R Z7282 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u102 Z2776 102),Z3880⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R (R Z5262 u15 15) u29 29) u79 79) u93 93),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1213 8),Z6590,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2240 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z507 u78 78),Z5636,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),Z6892,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),(R (R Z7775 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3337⟩,⟨⟨(R Z934 u81 81),Z6048,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1665,Z7098,Z1665,Z1665⟩,Z2659,Z3708⟩,⟨⟨Z1104,(R Z6310 u92 92),Z1104,Z1104⟩,⟨(R u102 Z1995 102),(R Z7320 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2827,(R (R Z4933 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5006 u29 29) u93 93),Z35,Z35⟩,⟨Z1130,Z6388,Z1130,Z1130⟩,⟨(R u8 Z2068 8),(R (R Z7353 u16 16) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R Z5307 u15 15) u79 79),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z6688 u64 64) u128 128),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨(R u107 Z2277 107),(R Z7578 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z593,(R (R Z5721 u29 29) u93 93),Z593,Z593⟩,⟨Z1434,(R Z6928 u16 16),Z1434,Z1434⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨Z998,Z6124,Z998,Z998⟩,⟨(R Z1833 u97 97),(R Z7173 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2688 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5207 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1150 23),Z6458,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u122 (R u113 Z2921 113) 122)⟩,⟨⟨(R u8 Z366 8),Z5379,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,(R Z6766 u16 16),Z1321,Z1321⟩,⟨(R u109 Z2320 109),(R Z7644 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z5752 u29 29) u93 93),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6962,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u113 Z2555 113),Z3570⟩,⟨⟨Z1022,Z6198,Z1022,Z1022⟩,⟨Z1882,(R (R Z7226 u64 64) u128 128),Z1882,Z1882⟩,(R Z2759 u38 38),Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z5243 u15 15) u79 79),Z139,Z139⟩,⟨(R u23 Z1166 23),(R Z6552 u92 92),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2227 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u122 Z2988 122)⟩,⟨⟨(R u14 Z471 14),Z5500,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1362,Z6850,Z1362,Z1362⟩,⟨(R u109 Z2358 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3252⟩,⟨⟨(R Z908 u17 17),Z6000,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1626,Z7013,Z1626,Z1626⟩,Z2628,Z3639⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z6258 u16 16),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u102 Z1980 102),(R Z7294 u16 16),(R u102 Z1980 102),(R u102 Z1980 102)⟩,(R u102 Z2780 102),Z3884⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R (R Z5266 u15 15) u29 29) u79 79) u93 93),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,Z6612,Z1219,Z1219⟩,⟨(R u43 Z2245 43),(R Z7502 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z512,(R (R Z5658 u29 29) u93 93),Z512,Z512⟩,⟨Z1418,(R (R Z6900 u64 64) u128 128),Z1418,Z1418⟩,⟨Z2476,(R (R Z7793 u64 64) u128 128),Z2476,Z2476⟩,Z3359⟩,⟨⟨Z970,(R Z6064 u92 92),Z970,Z970⟩,⟨(R (R Z1676 u92 92) u128 128),Z7109,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2664,Z3715⟩,⟨⟨Z1108,Z6330,Z1108,Z1108⟩,⟨Z2021,(R Z7325 u16 16),Z2021,Z2021⟩,(R Z2837 u87 87),Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5010 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z6404,Z1134,Z1134⟩,⟨(R u102 Z2078 102),(R (R Z7359 u16 16) u92 92),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2872⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5311 u15 15) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z6700 u64 64) u128 128),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z609,(R (R Z5733 u29 29) u93 93),Z609,Z609⟩,⟨(R u14 Z1531 14),Z6935,(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u49 Z2523 49),Z3498⟩,⟨⟨Z1002,Z6140,Z1002,Z1002⟩,⟨Z1853,(R Z7177 u16 16),Z1853,Z1853⟩,(R u113 Z2713 113),Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z5215 u15 15) u79 79),Z88,Z88⟩,⟨(R u23 Z1154 23),Z6476,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2177,Z7399,Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5440,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1338,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1338,Z1338⟩,⟨(R u109 Z2325 109),Z7657,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u122 Z3191 122)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u79 79),Z5852,(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z824 u72 72) u78 78) u79 79)⟩,⟨Z1572,(R Z6972 u92 92),Z1572,Z1572⟩,(R u49 Z2576 49),Z3585⟩,⟨⟨Z1031,(R (R Z6230 u64 64) u128 128),Z1031,Z1031⟩,⟨Z1887,(R (R Z7237 u64 64) u128 128),Z1887,Z1887⟩,(R u102 Z2768 102),Z3866⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R (R Z5247 u15 15) u29 29) u79 79) u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1201,(R Z6560 u92 92),Z1201,Z1201⟩,⟨(R u107 Z2232 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u122 Z2992 122)⟩,⟨⟨(R u14 Z478 14),(R (R Z5599 u29 29) u93 93),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1397,(R (R Z6862 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z923,Z6016,Z923,Z923⟩,⟨(R Z1646 u16 16),(R (R Z7033 u64 64) u128 128),(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2646,Z3656⟩,⟨⟨Z1096,(R Z6284 u16 16),Z1096,Z1096⟩,⟨(R u102 Z1985 102),(R Z7298 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u23 Z2796 23),(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5275 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,(R (R Z6628 u64 64) u128 128),Z1240,Z1240⟩,⟨(R u43 Z2249 43),(R (R Z7511 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z548 107),Z5675,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1422,Z6905,Z1422,Z1422⟩,⟨(R Z2484 u128 128),(R (R Z7802 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3412⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z6084,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R (R Z1756 u33 33) u38 38),(R (R (R Z7136 u64 64) u92 92) u128 128),(R (R Z1756 u33 33) u38 38),(R (R Z1756 u33 33) u38 38)⟩,Z2670,Z3756⟩,⟨⟨Z1112,Z6340,Z1112,Z1112⟩,⟨Z2044,(R Z7332 u16 16),Z2044,Z2044⟩,Z2841,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4991 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,Z6356,Z1123,Z1123⟩,⟨Z2055,(R Z7339 u16 16),Z2055,Z2055⟩,Z2850⟩,⟨⟨Z244,(R (R Z5283 u15 15) u79 79),Z244,Z244⟩,⟨(R (R Z1251 u72 72) u87 87),Z6664,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2270 107),Z7561,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z579,(R (R Z5712 u29 29) u93 93),Z579,Z579⟩,⟨Z1427,(R Z6918 u16 16),Z1427,Z1427⟩,⟨(R u49 Z2492 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3437⟩,⟨⟨Z991,Z6102,Z991,Z991⟩,⟨Z1784,(R (R Z7151 u64 64) u128 128),Z1784,Z1784⟩,Z2675,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5196 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,Z6436,Z1142,Z1142⟩,⟨(R u102 Z2087 102),(R Z7372 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2885⟩,⟨⟨(R u8 Z354 8),Z5353,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1309,Z6719,Z1309,Z1309⟩,⟨(R u45 Z2311 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z617 u92 92),(R (R Z5744 u29 29) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u14 Z1538 14),Z6947,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u49 Z2532 49),Z3522⟩,⟨⟨Z1007,(R (R Z6166 u64 64) u128 128),Z1007,Z1007⟩,⟨Z1862,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1862,Z1862⟩,(R u113 Z2725 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5220 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),(R (R Z6492 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2213 43),Z7419,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u122 Z2978 122)⟩,⟨⟨(R u65 Z437 65),(R (R Z5459 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z6794,Z1350,Z1350⟩,⟨(R u45 Z2332 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5966 u16 16),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1605,(R (R Z6981 u64 64) u128 128),Z1605,Z1605⟩,(R u113 Z2605 113),Z3617⟩,⟨⟨(R Z1040 u92 92),(R Z6240 u16 16),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7257,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2773,Z3876⟩⟩,⟨⟨⟨Z177,(R (R (R (R Z5258 u15 15) u29 29) u79 79) u93 93),Z177,Z177⟩,⟨(R u23 (R u8 Z1209 8) 23),Z6582,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u107 Z2237 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u122 Z2997 122)⟩,⟨⟨Z501,Z5620,Z501,Z501⟩,⟨(R Z1408 u92 92),(R Z6885 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7771,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3324⟩,⟨⟨(R Z931 u81 81),Z6032,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1653,Z7091,Z1653,Z1653⟩,Z2652,Z3684⟩,⟨⟨Z1101,Z6300,Z1101,Z1101⟩,⟨(R u102 Z1992 102),(R (R Z7310 u16 16) u92 92),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2818,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5002 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z6372,Z1127,Z1127⟩,⟨(R u8 Z2059 8),(R Z7344 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2859⟩,⟨⟨(R u102 Z292 102),(R (R Z5296 u15 15) u79 79),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1275 u17 17) u29 29),Z6678,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨(R u107 Z2274 107),Z7569,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5716 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1431,(R Z6923 u16 16),Z1431,Z1431⟩,⟨(R u113 Z2506 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩,⟨⟨Z995,Z6112,Z995,Z995⟩,⟨(R u107 Z1819 107),Z7167,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2680,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5204 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z6450,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u8 Z360 8),Z5373,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1315,Z6739,Z1315,Z1315⟩,⟨(R u109 Z2316 109),(R Z7633 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u14 Z688 14),(R (R Z5748 u29 29) u93 93),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1560,Z6959,Z1560,Z1560⟩,(R u113 Z2552 113),Z3559⟩,⟨⟨Z1018,Z6178,Z1018,Z1018⟩,⟨Z1876,(R Z7217 u92 92),Z1876,Z1876⟩,Z2749,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5238 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1163 23),(R Z6534 u92 92),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2224 43),Z7425,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u122 Z2985 122)⟩,⟨⟨Z455,(R (R Z5463 u29 29) u93 93),Z455,Z455⟩,⟨(R Z1354 u92 92),Z6824,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7693 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z905 u17 17),(R Z5990 u92 92),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,(R u113 Z2616 113),Z3632⟩,⟨⟨Z1078,(R Z6250 u16 16),Z1078,Z1078⟩,⟨(R u102 Z1973 102),(R (R Z7286 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u102 Z2777 102),Z3881⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z5263 u15 15) u29 29) u79 79) u93 93),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1215 8),Z6592,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2241 107),(R Z7491 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z508 u78 78),Z5650,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1414,Z6893,Z1414,Z1414⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7781 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3339⟩,⟨⟨Z936,Z6052,Z936,Z936⟩,⟨(R Z1672 u92 92),Z7102,(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2661,Z3710⟩,⟨⟨Z1105,(R Z6312 u92 92),Z1105,Z1105⟩,⟨Z2017,(R Z7321 u16 16),Z2017,Z2017⟩,Z2830,(R (R Z4934 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5007 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z6392,Z1131,Z1131⟩,⟨(R u8 Z2069 8),(R (R Z7354 u16 16) u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2867⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R (R Z5308 u15 15) u79 79),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1283,Z6690,Z1283,Z1283⟩,⟨(R u107 Z2278 107),Z7584,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3105⟩,⟨⟨Z596,(R (R Z5722 u29 29) u93 93),Z596,Z596⟩,⟨Z1437,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1437,Z1437⟩,(R u113 Z2512 113),Z3493⟩,⟨⟨Z999,(R Z6130 u92 92),Z999,Z999⟩,⟨Z1837,(R Z7174 u16 16),Z1837,Z1837⟩,(R u49 Z2693 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5210 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1151 23),Z6460,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7392 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u122 (R u113 Z2924 113) 122)⟩,⟨⟨(R u8 Z369 8),Z5381,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1324,(R Z6767 u16 16),Z1324,Z1324⟩,⟨(R u109 Z2321 109),(R Z7648 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3183 u58 58)⟩,⟨⟨(R u14 Z696 14),Z5783,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6967,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u122 (R u113 Z2556 113) 122),Z3572⟩,⟨⟨Z1025,Z6214,Z1025,Z1025⟩,⟨Z1884,Z7227,Z1884,Z1884⟩,(R Z2760 u38 38),Z3862⟩⟩,⟨⟨⟨Z141,(R (R Z5244 u15 15) u79 79),Z141,Z141⟩,⟨(R u23 Z1167 23),(R Z6554 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2228 107),Z7440,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u122 Z2989 122)⟩,⟨⟨(R u14 Z472 14),(R (R Z5587 u29 29) u93 93),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1365,(R (R Z6855 u64 64) u128 128),Z1365,Z1365⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7711 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z920,Z6010,Z920,Z920⟩,⟨Z1627,(R (R Z7015 u64 64) u128 128),Z1627,Z1627⟩,Z2633,Z3641⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R Z6260 u16 16),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u102 Z1981 102),(R Z7295 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2782,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5267 u15 15) u29 29) u79 79) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1220 8),Z6616,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2246 43),Z7503,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u43 Z522 43),(R (R Z5659 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1419,(R Z6901 u16 16),Z1419,Z1419⟩,⟨Z2479,(R (R Z7795 u64 64) u128 128),Z2479,Z2479⟩,Z3392⟩,⟨⟨Z971,Z6066,Z971,Z971⟩,⟨(R (R Z1677 u92 92) u128 128),Z7112,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2665,Z3716⟩,⟨⟨Z1109,Z6332,Z1109,Z1109⟩,⟨Z2025,(R Z7327 u16 16),Z2025,Z2025⟩,(R Z2838 u87 87),(R (R Z4941 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5011 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z6412 u92 92),Z1135,Z1135⟩,⟨Z2080,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2080,Z2080⟩,Z2873⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5312 u15 15) u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z6706 u64 64) u128 128),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u45 Z2306 45),Z7597,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z612 u92 92),(R (R Z5734 u29 29) u93 93),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1532,(R Z6936 u92 92),Z1532,Z1532⟩,(R u49 Z2525 49),Z3500⟩,⟨⟨Z1003,Z6150,Z1003,Z1003⟩,⟨Z1856,(R (R Z7178 u16 16) u92 92),Z1856,Z1856⟩,(R u113 Z2714 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5216 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1155 23),Z6478,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2178 u58 58),Z7406,(R Z2178 u58 58),(R Z2178 u58 58)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5443 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1339,Z6779,Z1339,Z1339⟩,⟨(R u109 Z2326 109),(R (R Z7659 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3193⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),Z5956,(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,⟨(R u23 Z1577 23),Z6973,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2579 49),Z3613⟩,⟨⟨Z1034,(R (R Z6232 u64 64) u128 128),Z1034,Z1034⟩,⟨Z1888,(R (R Z7247 u64 64) u128 128),Z1888,Z1888⟩,Z2769,Z3868⟩⟩,⟨⟨⟨Z161,(R (R Z5249 u15 15) u79 79),Z161,Z161⟩,⟨(R u23 (R u8 Z1204 8) 23),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u107 Z2233 107),Z7453,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u122 Z2993 122)⟩,⟨⟨Z483,(R (R Z5601 u29 29) u93 93),Z483,Z483⟩,⟨Z1398,(R (R Z6873 u64 64) u128 128),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3263⟩,⟨⟨Z924,Z6018,Z924,Z924⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7056 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2647,Z3658⟩,⟨⟨Z1097,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1097,Z1097⟩,⟨(R u102 Z1988 102),(R Z7299 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u23 Z2797 23),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5276 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,Z6638,Z1242,Z1242⟩,⟨(R u43 Z2250 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z554 107),Z5707,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,Z6909,Z1423,Z1423⟩,⟨(R Z2485 u128 128),Z7803,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3432⟩,⟨⟨(R Z986 u81 81),Z6086,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u102 Z1768 102),Z7137,(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2671,Z3758⟩,⟨⟨Z1113,(R (R Z6346 u64 64) u128 128),Z1113,Z1113⟩,⟨Z2046,(R (R Z7333 u16 16) u92 92),Z2046,Z2046⟩,Z2843,Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z6362 u92 92),Z1124,Z1124⟩,⟨(R u8 Z2056 8),(R Z7340 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2852⟩,⟨⟨Z247,(R (R Z5284 u15 15) u79 79),Z247,Z247⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z6672 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2271 107),(R (R Z7563 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z5713 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1428,(R Z6919 u16 16),Z1428,Z1428⟩,⟨(R u49 Z2496 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3439⟩,⟨⟨Z992,(R Z6106 u16 16),Z992,Z992⟩,⟨(R u43 Z1789 43),Z7160,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2676,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5197 u15 15) u29 29) u79 79) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1143,Z6440,Z1143,Z1143⟩,⟨(R u102 Z2089 102),(R Z7373 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u8 Z356 8),Z5360,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1310,(R (R Z6730 u64 64) u128 128),Z1310,Z1310⟩,⟨(R u45 Z2312 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5745 u29 29) u93 93),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1539 14),Z6951,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2549 113),Z3540⟩,⟨⟨Z1008,(R (R Z6168 u64 64) u128 128),Z1008,Z1008⟩,⟨Z1867,Z7190,Z1867,Z1867⟩,(R u113 Z2726 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5221 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1160 23),Z6498,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2214 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u122 Z2979 122)⟩,⟨⟨(R u65 Z440 65),(R (R Z5460 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 Z1351 122),Z6801,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7682,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3211⟩,⟨⟨Z883,Z5972,Z883,Z883⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z6988,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,(R u113 Z2612 113),Z3618⟩,⟨⟨(R Z1041 u92 92),(R Z6244 u16 16),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1936 109),(R (R Z7264 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u102 Z2774 102),Z3877⟩⟩,⟨⟨⟨Z181,(R (R (R (R Z5259 u15 15) u29 29) u79 79) u93 93),Z181,Z181⟩,⟨(R u23 Z1210 23),Z6586,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2238 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u122 Z2998 122)⟩,⟨⟨Z505,Z5623,Z505,Z505⟩,⟨(R Z1409 u92 92),Z6887,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2435,Z7772,Z2435,Z2435⟩,Z3325⟩,⟨⟨(R Z932 u81 81),(R Z6038 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1654,(R (R Z7094 u64 64) u128 128),Z1654,Z1654⟩,Z2653,Z3686⟩,⟨⟨Z1102,Z6302,Z1102,Z1102⟩,⟨(R u102 Z1993 102),(R Z7316 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2819,(R (R Z4930 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5003 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z6384,Z1128,Z1128⟩,⟨Z2066,(R Z7349 u16 16),Z2066,Z2066⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5297 u15 15) u79 79),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1276 u17 17) u29 29),Z6680,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨(R u107 Z2275 107),Z7574,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u122 Z3080 122)⟩,⟨⟨(R Z591 u16 16),(R (R Z5718 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1432,(R Z6925 u16 16),Z1432,Z1432⟩,⟨(R u113 Z2507 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩,⟨⟨Z996,Z6116,Z996,Z996⟩,⟨(R u107 Z1827 107),(R (R Z7169 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2681,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5205 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,(R Z6454 u92 92),Z1147,Z1147⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7388 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u8 Z363 8),Z5377,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1318,(R (R Z6747 u64 64) u128 128),Z1318,Z1318⟩,⟨(R u109 Z2318 109),Z7639,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z5749 u29 29) u93 93),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1563,Z6960,Z1563,Z1563⟩,(R u122 (R u113 Z2553 113) 122),Z3560⟩,⟨⟨Z1019,Z6188,Z1019,Z1019⟩,⟨Z1879,Z7219,Z1879,Z1879⟩,Z2756,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5240 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1164 23),(R Z6540 u92 92),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2225 43),Z7429,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u122 Z2986 122)⟩,⟨⟨Z459,Z5476,Z459,Z459⟩,⟨Z1360,(R (R Z6828 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z906 u17 17),(R Z5992 u92 92),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z7005,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,(R u113 Z2617 113),Z3633⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z6254 u16 16) u92 92),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R u102 Z1976 102),(R (R Z7289 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2778,Z3882⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R (R Z5264 u15 15) u29 29) u79 79) u93 93),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1217 8),(R (R Z6598 u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2243 43),Z7492,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z5653 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1416,Z6895,Z1416,Z1416⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7786 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R u23 Z941 23),Z6054,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,Z2662,Z3712⟩,⟨⟨Z1106,Z6314,Z1106,Z1106⟩,⟨Z2018,(R (R Z7322 u16 16) u92 92),Z2018,Z2018⟩,(R Z2835 u87 87),(R (R Z4935 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5008 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R (R Z6398 u64 64) u128 128),Z1132,Z1132⟩,⟨(R u102 Z2076 102),(R (R Z7357 u16 16) u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2869⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z5309 u15 15) u79 79),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1284,Z6692,Z1284,Z1284⟩,⟨Z2294,(R (R Z7587 u64 64) u128 128),Z2294,Z2294⟩,(R u45 Z3108 45)⟩,⟨⟨Z602,(R (R Z5723 u29 29) u93 93),Z602,Z602⟩,⟨Z1439,Z6933,Z1439,Z1439⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨Z1000,(R Z6132 u92 92),Z1000,Z1000⟩,⟨Z1849,(R Z7175 u16 16),Z1849,Z1849⟩,(R u113 Z2708 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5211 u15 15) u29 29) u79 79) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1152 23),Z6464,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨(R u8 Z372 8),Z5413,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1330 u58 58),(R (R Z6769 u16 16) u92 92),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u109 Z2322 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z5811,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z6970 u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u122 (R u113 Z2557 113) 122),Z3575⟩,⟨⟨Z1027,Z6218,Z1027,Z1027⟩,⟨Z1885,(R Z7228 u92 92),Z1885,Z1885⟩,Z2762,Z3863⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5245 u15 15) u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u23 Z1168 23),(R Z6556 u92 92),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2229 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u122 Z2990 122)⟩,⟨⟨Z475,Z5596,Z475,Z475⟩,⟨Z1371,Z6856,Z1371,Z1371⟩,⟨(R u109 Z2361 109),(R Z7733 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z921,Z6012,Z921,Z921⟩,⟨Z1630,(R (R Z7021 u64 64) u128 128),Z1630,Z1630⟩,Z2639,Z3653⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z6278 u16 16),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨(R u102 Z1982 102),(R Z7296 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2787,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5270 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),Z6620,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2247 43),Z7507,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5660 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,Z6903,Z1420,Z1420⟩,⟨(R Z2482 u128 128),Z7797,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3395⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z6070,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1731,Z7114,Z1731,Z1731⟩,Z2668,Z3722⟩,⟨⟨Z1110,Z6334,Z1110,Z1110⟩,⟨Z2032,(R Z7328 u16 16),Z2032,Z2032⟩,(R Z2839 u87 87),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,Z6416,Z1136,Z1136⟩,⟨Z2081,(R Z7362 u16 16),Z2081,Z2081⟩,Z2876⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5316 u29 29) u93 93),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z6708 u64 64) u128 128),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u45 Z2308 45),Z7601,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z614 u92 92),(R (R Z5736 u29 29) u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u14 Z1533 14),Z6937,(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u49 Z2526 49),Z3503⟩,⟨⟨Z1004,Z6152,Z1004,Z1004⟩,⟨Z1858,(R Z7179 u16 16),Z1858,Z1858⟩,(R u113 Z2718 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5217 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1156 23),Z6482,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u122 Z2200 122),(R (R Z7410 u64 64) u128 128),(R u122 Z2200 122),(R u122 Z2200 122)⟩,(R u122 Z2973 122)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5449,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u122 Z1340 122),Z6781,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u109 Z2327 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u122 Z3202 122)⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z5958,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1579,Z6976,Z1579,Z1579⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R Z1036 u92 92),(R Z6234 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1889,(R Z7248 u92 92),Z1889,Z1889⟩,(R u102 Z2770 102),Z3873⟩⟩,⟨⟨⟨Z165,(R (R Z5253 u15 15) u79 79),Z165,Z165⟩,⟨(R u23 Z1205 23),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2234 107),Z7457,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u122 Z2994 122)⟩,⟨⟨Z488,(R (R Z5603 u29 29) u93 93),Z488,Z488⟩,⟨Z1403,(R (R Z6877 u64 64) u128 128),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3317⟩,⟨⟨Z926,Z6020,Z926,Z926⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2648,Z3660⟩,⟨⟨Z1098,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1098,Z1098⟩,⟨(R u102 Z1989 102),(R Z7303 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u23 Z2807 23),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5278 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1245,(R (R Z6652 u64 64) u128 128),Z1245,Z1245⟩,⟨(R u43 Z2251 43),Z7531,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z5708 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1424,Z6913,Z1424,Z1424⟩,⟨(R Z2486 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3433⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6092,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u102 Z1769 102),Z7139,(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2672,Z3759⟩,⟨⟨Z1114,(R (R Z6348 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2048,(R Z7334 u16 16),Z2048,Z2048⟩,Z2844,(R (R Z4955 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22450 ok22450)
