import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 9002812826777043746830) (lf 57349)) (node (lf 1946378259) (lf 102261024309283) (lf 9003056039848619868208) (lf 1946378259)) (node (lf 138001260109995) (lf 837764092583575592) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 950367284655325222) (lf 6241820701) (lf 6241820701))) (node (node (lf 40134926016521) (lf 3211625) (lf 765702107344224292) (lf 40134926016521)) (node (lf 1368103) (lf 918813493921382416) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7600977391653600460852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 127557510332520) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080514063) (lf 837759151089598488) (lf 1062977066146562152) (lf 2080514063)) (node (lf 130304812884139) (lf 810731504266543128) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 122608298295304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927441) (lf 6567779555349635563528) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013707411) (lf 107213926793256) (lf 801731996895559718) (lf 12013707411)) (node (lf 64325255864371) (lf 900822184887795740) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 116008409301012) (lf 679959) (lf 679959)) (node (lf 208915397443676) (lf 8781388846397831544844) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 1204363) (lf 3408193) (lf 765699907515662356) (lf 1204363)) (node (lf 1302559) (lf 954875284275494988) (lf 8781587025672157134898) (lf 1302559)) (node (lf 105015844192414) (lf 954863182198259752) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457348688) (lf 1044951123436044330) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 882796797167697958) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 837748703984304144) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 7822338321638029361206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353596925313064) (lf 130856850538606) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 927828394321764486) (lf 10939072540) (lf 8560054952304818077732) (lf 927828394321764486)) (node (lf 8707709974640019669132) (lf 954846690329395224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1004393985764278284) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 8560081958509419560968) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190675) (lf 6442999848) (lf 792726996664057898) (lf 99516071190675)) (node (lf 134702859460757) (lf 113256140750876) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826967) (lf 122607358967856) (lf 1826967) (lf 1826967)) (node (lf 3547567) (lf 8560090967907697573900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 9002749779680795328532) (lf 4630814725)) (node (lf 88521357598865) (lf 8456503331) (lf 1071964470836232248) (lf 88521357598865)) (node (lf 1613893) (lf 116554675683368) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1044957720908464176) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3539327) (lf 801737501433020464) (lf 13624270987)) (node (lf 3959791659) (lf 927825091356753944) (lf 3959791659) (lf 3959791659)) (node (lf 59928551710789) (lf 954865384040333370) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1099008066416705644) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605734408) (lf 109964249595932) (lf 855781796741529636) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 100059182333980) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1099000914021089292) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 8781587002582412951560) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691241495) (lf 954862082686615587) (lf 1071960076816597034) (lf 3691241495)) (node (lf 855784546461073558) (lf 6715389548831227346974) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 130856044986478) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 738678309348737038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9002812830075578630164) (lf 9597689991)) (node (lf 29140078370853) (lf 837748699420655632) (lf 1071964476071067716) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 7600977387255553949740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 14966816824) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 79171280199696) (lf 114359947362360) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 900803493189976088) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 950337595827666952) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 666607515399782408) (lf 15906480301) (lf 15906480301))) (node (node (lf 114910844559501) (lf 107212987236382) (lf 1062952877159186468) (lf 114910844559501)) (node (lf 92487031319405306755432466) (lf 94566456066076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726246480931749908) (lf 950367283044712462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023657) (lf 792721504743063564) (lf 2023657) (lf 2023657))) (node (node (lf 10330573028832560988180) (lf 954863187500105782) (lf 1098975073886732336) (lf 10330573028832560988180)) (node (lf 1414197357163462698) (lf 819742002056183838) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 2056415) (lf 1044951123033391140) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 7231862345302922264590) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 1062927584633225230) (lf 155655)) (node (lf 2080595979) (lf 102265521160250) (lf 882803388063350834) (lf 2080595979)) (node (lf 9224227824150619963546) (lf 94564442800168) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 1098994318696153126) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 103365100175396) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 79173293244432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7822347327737772490804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 130856045215854) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301854223) (lf 927848735823216664) (lf 6494001601647080685604) (lf 5301854223)) (node (lf 130304007577765) (lf 819738703521300504) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1004417075240370184) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040730801) (lf 8560027915313891016712) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220629) (lf 100060054863912) (lf 936839987327336486) (lf 1220629)) (node (lf 31339638464533) (lf 102261024309276) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 1044951121959649300) (lf 974871) (lf 974871)) (node (lf 1720444884563640414) (lf 6494019602851450667020) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597587) (lf 3522881) (lf 103364831641620) (lf 1597587)) (node (lf 1288081172555022350) (lf 112163273293900) (lf 9003074055346641010738) (lf 1288081172555022350)) (node (lf 21475295280) (lf 102261024309288) (lf 21475295280) (lf 21475295280)) (node (lf 827459) (lf 1071979318270083114) (lf 827459) (lf 827459))) (node (node (lf 900803498022609028) (lf 3375485) (lf 1098969579281874982) (lf 900803498022609028)) (node (lf 57727112241161) (lf 927820696531877904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 927841585239539766) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 1044957722250641476) (lf 1908965) (lf 1908965))) (node (node (lf 26939175854093) (lf 107213926793244) (lf 6567833613938326896676) (lf 26939175854093)) (node (lf 7449485355) (lf 774706000279355420) (lf 7449485355) (lf 7449485355)) (node (lf 44535388905489) (lf 116007872430092) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846348531) (lf 936823494652919816) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235077) (lf 819749694678155308) (lf 7231925411090868355114) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 8456503324) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002143725928598) (lf 12617777235) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293449) (lf 936825693676175372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 846770198366470164) (lf 13221568645)) (node (lf 10805821584) (lf 684626310076760080) (lf 1071971067906097208) (lf 10805821584)) (node (lf 97926681115943859833552900) (lf 6862999537914772619308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 116010422566962) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 878288798419763216) (lf 936845490254381104) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 711652306692849688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388872717) (lf 927851482857455688) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 720652915320127496) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 116559171977244) (lf 8781451909986754379812) (lf 114908697059469)) (node (lf 3288703017) (lf 113254932480028) (lf 3288703017) (lf 3288703017)) (node (lf 696403) (lf 1004392886386851854) (lf 696403) (lf 696403)) (node (lf 1103514964915290292) (lf 6124958620587021942796) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282175639) (lf 98962489499700) (lf 9003056036550084984874) (lf 12282175639)) (node (lf 1107989974220062870) (lf 6862999530218191224862) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 1004393987374891044) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 87970460139534) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 936830091722686484) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 711647908646338576) (lf 1062977068025610344) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 94566456492076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 127557509644344) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 83565232750616) (lf 12752224416) (lf 112711552835723)) (node (lf 59926672416805) (lf 83569326489624) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 1004392885984198664) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735147) (lf 765699906710355976) (lf 8523735147) (lf 8523735147))) (node (node (lf 114910844690577) (lf 819741998096760862) (lf 8781532974780047196196) (lf 114910844690577)) (node (lf 102816485367955) (lf 918833285130780700) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 1062965520066510862) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306680024) (lf 882793497290637324) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88520954929289) (lf 100066497658934) (lf 1044938479454978096) (lf 88520954929289)) (node (lf 105016045559987) (lf 7822320294045380313118) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728667) (lf 1071979317867429924) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 8781388847497343172622) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1071960074937548814) (lf 1138821)) (node (lf 10671579275) (lf 954873083104755784) (lf 1098976173398360114) (lf 10671579275)) (node (lf 103916332548268) (lf 900818886352863272) (lf 103916332548268) (lf 103916332548268)) (node (lf 778319) (lf 116009885696042) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3342701) (lf 1044925284241702948) (lf 84122371432583)) (node (lf 126455045701766) (lf 6862999522521609830416) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035269) (lf 954862085505450036) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 122608701390916) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 83569326710808) (lf 7674593222366639472676) (lf 113809185431687)) (node (lf 103915460010125) (lf 7527172385566955733016) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 1062972116733624328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941713) (lf 7674593206973476683784) (lf 1941713) (lf 1941713))) (node (node (lf 29139004497941) (lf 102259078152232) (lf 882808892198256678) (lf 29139004497941)) (node (lf 103915996995749) (lf 954873077803057180) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 1098994317488193556) (lf 1777863) (lf 1777863)) (node (lf 3227907) (lf 8707628891700623392780) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1044923084413141012) (lf 1409359877)) (node (lf 88521357582479) (lf 113262784675918) (lf 127555966140472) (lf 88521357582479)) (node (lf 21475295280) (lf 109957605818408) (lf 21475295280) (lf 21475295280)) (node (lf 876611) (lf 122607358115888) (lf 876611) (lf 876611))) (node (node (lf 5033271307) (lf 3506557) (lf 103365502828586) (lf 5033271307)) (node (lf 31338833158153) (lf 711652306021744664) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 100064014630966) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1071979320014913604) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 107214597963804) (lf 7231916400593078714404) (lf 44533509398543)) (node (lf 2886000655) (lf 900806791724777500) (lf 2886000655) (lf 2886000655)) (node (lf 114912858317001) (lf 116011228561420) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 936852085713534984) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 94568939765804) (lf 882798990016839722) (lf 954846693886673028)) (node (lf 31339772796967) (lf 837756396002148382) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 116011631378500) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 104466222252044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 846773496901402644) (lf 11074183301)) (node (lf 319523) (lf 7822104113566684741648) (lf 1099008059235991608) (lf 319523)) (node (lf 117111478853765) (lf 810742497369554988) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 950367285460631602) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 819734301515366416) (lf 1098975076840013872) (lf 42333143965709)) (node (lf 1053944578930204834) (lf 7526983234382605828120) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344237589254090412032012) (lf 954875279644983372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742797) (lf 7674476113383164837896) (lf 7315742797) (lf 7315742797))) (node (node (lf 97317584773263) (lf 10939531292) (lf 936838887815708708) (lf 97317584773263)) (node (lf 11879678096) (lf 810742494416699420) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 1004396184921784334) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 8781289767206029213708) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 878304194132918326) (lf 8560090987698906873904) (lf 12282224791)) (node (lf 3825655833) (lf 810734800788160542) (lf 3825655833) (lf 3825655833)) (node (lf 1007643) (lf 950357388916310052) (lf 1007643) (lf 1007643)) (node (lf 3440925) (lf 1044923084010487822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 936852086518841364) (lf 13356032135)) (node (lf 125906229502117) (lf 7379409277394614468624) (lf 1099005865178857576) (lf 125906229502117)) (node (lf 15503843527) (lf 819754094670823476) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 134154579509304) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 878288798956634136) (lf 129754989854828) (lf 112711552835717)) (node (lf 97318390292645) (lf 774702705234247704) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 1004396184519131144) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943823) (lf 103364831543304) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674638256168252850312) (lf 918841536971112478) (lf 8781695104366632828964) (lf 7674638256168252850312)) (node (lf 6863008549520194945170) (lf 98964502642716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9002984002601856041108) (lf 1098994317085540366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 1071944681640542220) (lf 1007675) (lf 1007675))) (node (node (lf 720660063086346376) (lf 107214598553654) (lf 936853187909517360) (lf 720660063086346376)) (node (lf 103916399648939) (lf 918821193858514974) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956932425629850) (lf 1004399485067329574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244331) (lf 8781397854696597929998) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8781695092272004923406) (lf 1138823)) (node (lf 1279038238836817932) (lf 109962102554696) (lf 8560172053591711318066) (lf 1279038238836817932)) (node (lf 12685050028) (lf 98964502642728) (lf 12685050028) (lf 12685050028)) (node (lf 1826975) (lf 122608298573866) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499205) (lf 3178869) (lf 792724804620124198) (lf 110510650499205)) (node (lf 31338833174565) (lf 7822239221555506102288) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 837769594705231926) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760168) (lf 127558315655272) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 711647915559436422) (lf 86863767650332) (lf 765702100364902436) (lf 711647915559436422)) (node (lf 6936768500368374268044) (lf 918817895323631640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1004384090159480844) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 792708304966385672) (lf 15638077617) (lf 15638077617))) (node (node (lf 46732801187861) (lf 116559171977256) (lf 8781532975879558823974) (lf 46732801187861)) (node (lf 134702322573477) (lf 954875276826345500) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 122606687879206) (lf 2023635) (lf 2023635)) (node (lf 3293443) (lf 7674638245168773726220) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 6567779561946705330196) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 116554675683395) (lf 127556100358200) (lf 8191210140627843104918)) (node (lf 614467) (lf 112156629106728) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 950367285326413872) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3408255) (lf 1044928582776586282) (lf 11476770955)) (node (lf 57728186064937) (lf 819738698689249304) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 918836585008037946) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 1062977070374420584) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398537) (lf 107214866432028) (lf 8781442902787499622436) (lf 44533509398537)) (node (lf 1360147563826954254) (lf 86867861291036) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 114912858284177) (lf 1044957718492545036) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564533) (lf 936853185225162760) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813060) (lf 878301994975412276) (lf 882808892466692138) (lf 954862087250813060)) (node (lf 11437512781245968597014) (lf 954849988058611742) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14564368585) (lf 127557510103144) (lf 14564368585) (lf 14564368585)) (node (lf 3457297) (lf 1062952875548573708) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3473751) (lf 846774596413046804) (lf 1105927)) (node (lf 1368227) (lf 79167521783824) (lf 129755124301932) (lf 1368227)) (node (lf 8412670172896167502018) (lf 837764097147093036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1071972721737187378) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 918841536031588368) (lf 1044932980823097394) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 774702701744554008) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 116556689047636) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 846754804398145544) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316510998665) (lf 13087260700) (lf 104466222448676) (lf 97316510998665)) (node (lf 63225610002451) (lf 918828887084204060) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135043605) (lf 116011094360078) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023607) (lf 9002677717688710758412) (lf 2023607) (lf 2023607))) (node (node (lf 31337759285257) (lf 918834390481076278) (lf 882802288551723056) (lf 31337759285257)) (node (lf 3825541145) (lf 7527091324072197799966) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 116011094540324) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 6567779558648170446862) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134925950983) (lf 3260771) (lf 9002893894868871446548) (lf 40134925950983)) (node (lf 1026919682631049378) (lf 810727101253877776) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 837768495193604148) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 116011631607876) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 936856485370658884) (lf 918828891648401546)) (node (lf 103915460059301) (lf 7379508360984463310872) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 116007603994632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 1062937482117349384) (lf 1958125) (lf 1958125))) (node (node (lf 3422773267) (lf 954870333990141982) (lf 846773498109362214) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 927841584031383580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974937) (lf 950350790772703252) (lf 974937) (lf 974937)) (node (lf 138004951548090) (lf 6567779557548658819084) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 972865490711134344) (lf 954865381221548067) (lf 8560226095687728234544) (lf 972865490711134344)) (node (lf 138001528610995) (lf 954849990877544478) (lf 138001528610995) (lf 138001528610995)) (node (lf 794717) (lf 116011094556710) (lf 794717) (lf 794717)) (node (lf 3457327) (lf 846773496498749454) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 103363622928398) (lf 90117)) (node (lf 1946378251) (lf 102265520914490) (lf 8781713125362212110384) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 900814488306286632) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761933) (lf 1044951123167608870) (lf 761933) (lf 761933))) (node (node (lf 40134926082057) (lf 3228009) (lf 792723705108496420) (lf 40134926082057)) (node (lf 3691323431) (lf 927820693310341136) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 7822338320538517733428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 127558315638888) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 837753098071392280) (lf 1071984265401319528) (lf 43432789811215)) (node (lf 130303739125901) (lf 6863008534118911098904) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 950367282642059272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040927409) (lf 738665109437841416) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013723795) (lf 98966985670696) (lf 8560090982201348735014) (lf 12013723795)) (node (lf 29140480991253) (lf 918836583665713180) (lf 29140480991253) (lf 29140480991253)) (node (lf 778263) (lf 116011094409236) (lf 778263) (lf 778263)) (node (lf 1711434936395595868) (lf 9002749775282748817420) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1335435) (lf 3440961) (lf 792721505279934484) (lf 1335435)) (node (lf 10551960965571011592206) (lf 112161125564492) (lf 9002947954557074407474) (lf 10551960965571011592206)) (node (lf 12819316894) (lf 100062001020968) (lf 12819316894) (lf 12819316894)) (node (lf 1585320401457315920) (lf 1062965521945559082) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900799099506311300) (lf 3449251) (lf 936839992696242214) (lf 900799099506311300)) (node (lf 57727649128487) (lf 7822320286348798918672) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 918834385984782390) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908967) (lf 134154580115572) (lf 1908967) (lf 1908967))) (node (node (lf 927828394254614662) (lf 4496621596) (lf 8707628904894762926116) (lf 927828394254614662)) (node (lf 8707709976289488437388) (lf 954846692342661144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523123217) (lf 950352989259120652) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 7674647250169005228040) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 13087014952) (lf 846773498377797674) (lf 117108257235091)) (node (lf 134702322458773) (lf 113258154016796) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 122607493185586) (lf 2023623) (lf 2023623)) (node (lf 3178761) (lf 9002812825677532119052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 747678905762365460) (lf 9463472261)) (node (lf 88521290481808) (lf 10939777120) (lf 1098986069003108408) (lf 88521290481808)) (node (lf 46734412161093) (lf 116556688949288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1062965522348212272) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 116561319460899) (lf 96767761121328) (lf 11476885643)) (node (lf 3020251147) (lf 954846689523630104) (lf 3020251147) (lf 3020251147)) (node (lf 42336231399437) (lf 102263037886522) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1099009165123027054) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 112161125400604) (lf 7674647265562168016932) (lf 79724190736521)) (node (lf 401449) (lf 102258474024988) (lf 401449) (lf 401449)) (node (lf 14027399313) (lf 950340894765252622) (lf 14027399313) (lf 14027399313)) (node (lf 16443547861) (lf 9002947931467330224136) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 954862082686738484) (lf 8560172049193664806954) (lf 10268893331)) (node (lf 1107989974220161190) (lf 7822194193255813709854) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777817) (lf 130856850292846) (lf 1777817) (lf 1777817)) (node (lf 3293461) (lf 747685508603494414) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 103364025581588) (lf 10134560903)) (node (lf 24741763391493) (lf 900799095143366672) (lf 1044949475376562256) (lf 24741763391493)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 14161526840) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 107212048171024) (lf 127554087092280) (lf 81000834017453136398098436)) (node (lf 59926403964965) (lf 918817891967893528) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 1004380791356112904) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7674512142180183867400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97317584773257) (lf 878300893987373086) (lf 1071960076413943844) (lf 97317584773257)) (node (lf 102816619602099) (lf 819754091852234780) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704738771093) (lf 1004417075643023374) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007273) (lf 801728703997820940) (lf 2007273) (lf 2007273))) (node (node (lf 10330573028832560988168) (lf 954863182198366262) (lf 104466222546992) (lf 10330573028832560988168)) (node (lf 1414197357163462682) (lf 7822257243650597011486) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1826971) (lf 1044957720103157796) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 7674584203072756809742) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 882808890587643918) (lf 155659)) (node (lf 3959676955) (lf 107214866989114) (lf 936846584397103154) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 94566456066088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832795852) (lf 950356289807319082) (lf 14832795852) (lf 14832795852))) (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 104464611803172) (lf 79791760605869319544422404)) (node (lf 127005875298439) (lf 774698307187736592) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 927840485727911988) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 130856850522222) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 954870333587488792) (lf 6567788577942053109796) (lf 87420906365067)) (node (lf 103915728511117) (lf 7822257240352062128152) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1044951121154342920) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941737) (lf 6494001586253917896712) (lf 1941737) (lf 1941737))) (node (node (lf 15944596496403) (lf 107214597963816) (lf 1044926379994841126) (lf 15944596496403)) (node (lf 64325255864357) (lf 102263037575196) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 1062965520469164052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 765688906225369100) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 104464343269396) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 954876381639639118) (lf 9003083062545895768114) (lf 88521357615255)) (node (lf 2621496) (lf 102263037575208) (lf 2621496) (lf 2621496)) (node (lf 876647) (lf 1098994318964588586) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3391869) (lf 792727003643379754) (lf 1138699)) (node (lf 31339370061861) (lf 954842292282884112) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 927841587252805686) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1062965523690389572) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898509) (lf 98966985670684) (lf 792723698129174564) (lf 44531361898509)) (node (lf 3288653839) (lf 810734797835190300) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395921) (lf 122604942196748) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1044909887320424456) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 900814494413422636) (lf 8560090984400371990570) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 774706000279437342) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 14161510560) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1044912086343680012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 9002776801278559600660) (lf 10000375941)) (node (lf 88521290481808) (lf 5829855753602429288464) (lf 1098992666072973368) (lf 88521290481808)) (node (lf 117111747322053) (lf 7379508371979579588652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 107212047712272) (lf 1044931881311469616) (lf 15944059559947)) (node (lf 102815948431499) (lf 6641539518842936737816) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162573) (lf 954873080621727816) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 6493884492663606050824) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417992841) (lf 116553870237724) (lf 9002812838871671652388) (lf 88520417992841)) (node (lf 3288702993) (lf 116553870016540) (lf 3288702993) (lf 3288702993)) (node (lf 942163) (lf 950350790370050062) (lf 942163) (lf 942163)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 107214464090164) (lf 801737494453698608) (lf 10671546515)) (node (lf 3825655861) (lf 7379508364282998194206) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 950352990869733412) (lf 778267) (lf 778267)) (node (lf 3522841) (lf 103364831592462) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1062930883168108564) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 6346391609265000529936) (lf 1071984267280367720) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 6863008549512073887796) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 127558314950712) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 89620398440472) (lf 107764757299268) (lf 95117487743109)) (node (lf 59926672416781) (lf 83571339755544) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 950350789967396872) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735143) (lf 792721504474628104) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674566190327676371080) (lf 878301993499017246) (lf 8560226089090658467876) (lf 7674566190327676371080)) (node (lf 133603213615283) (lf 927840484519739420) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 1062972117136277518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 936836692819181580) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 100062001127478) (lf 1062952877964492848) (lf 88520954912905)) (node (lf 105016045559979) (lf 900806793335734302) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 1099000915631702052) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 747675607227482126) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7674728318260832927758) (lf 1204357)) (node (lf 12550660251) (lf 954873085252239432) (lf 1062952878098710578) (lf 12550660251)) (node (lf 12685099188) (lf 918833285130780712) (lf 12685099188) (lf 12685099188)) (node (lf 1040479) (lf 116011094589482) (lf 1040479) (lf 1040479))) (node (node (lf 110510650499207) (lf 3162479) (lf 1071946882005975076) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 810727104206766096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 98964503003188) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 116012436930640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 107212585041944) (lf 8560036937906308562980) (lf 113810124972175)) (node (lf 130304812884133) (lf 7822320290746845429784) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 1071972718918615048) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941681) (lf 8560036922513145774088) (lf 1941681) (lf 1941681))) (node (node (lf 46731190542357) (lf 109964249595944) (lf 936852087726800934) (lf 46731190542357)) (node (lf 103915996995733) (lf 109957605818396) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023641) (lf 116009483894820) (lf 2023641) (lf 2023641)) (node (lf 3252619) (lf 792710503989641228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 1062937482922655764) (lf 2483101701)) (node (lf 105014166282391) (lf 113262784921678) (lf 129754989428792) (lf 105014166282391)) (node (lf 1597507) (lf 109959619084328) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 116011094638640) (lf 942147) (lf 942147))) (node (node (lf 2885804043) (lf 3539325) (lf 104465014456362) (lf 2885804043)) (node (lf 57728185999397) (lf 83565568294936) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 900822186498523194) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 1044957723055947856) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 102258473984028) (lf 7674638258362913259556) (lf 26939175837705)) (node (lf 7449436199) (lf 918821190502694940) (lf 7449436199) (lf 7449436199)) (node (lf 14027448525) (lf 122608298328076) (lf 14027448525) (lf 14027448525)) (node (lf 7852679253) (lf 1044938476770623496) (lf 7852679253) (lf 7852679253))) (node (node (lf 954862087250813074) (lf 819754091852234787) (lf 1044928579018096682) (lf 954862087250813074)) (node (lf 11437233557518980268054) (lf 900806791724859422) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510288969) (lf 122608701145156) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 882808890453426188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 855780696156143636) (lf 13221666949)) (node (lf 352291) (lf 684626314640162832) (lf 107764891746372) (lf 352291)) (node (lf 125908377247941) (lf 810742499382820908) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 950373882530496562) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 878301992559493136) (lf 97867272749106) (lf 42334217707533)) (node (lf 1053936882281627786) (lf 7822131139562495524888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 112158642536524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 9002641686692668473352) (lf 7315497005) (lf 7315497005))) (node (node (lf 114909770817679) (lf 6442999836) (lf 1044925280483213348) (lf 114909770817679)) (node (lf 1466419) (lf 819749693805658140) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1004399483456716814) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 720657313635139596) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 900819991971561526) (lf 9002812845468741419056) (lf 12282159239)) (node (lf 31339772715033) (lf 810734802801426462) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 1004400584444756004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 1071944681774759950) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1098981673104474132) (lf 7305658333200028598407)) (node (lf 125905692565637) (lf 711647912404434960) (lf 9003083092232709718120) (lf 125905692565637)) (node (lf 13893165191) (lf 819754096684089396) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 134155384815672) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 89620398538776) (lf 130854501482606) (lf 774698310208405636)) (node (lf 103915728511147) (lf 774702707247513624) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 950356287525617672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 882793497022201864) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 927848736225869854) (lf 9003083054849314373668) (lf 7674638256168252833928)) (node (lf 8929061901273753084066) (lf 837769590141796380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002017000365523092) (lf 116009215361044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 1098966279404814348) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969714099905612644488) (lf 900827140340645946) (lf 7674728336952530599984) (lf 7969714099905612644488)) (node (lf 103916399648923) (lf 927828391100006430) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 950357389050527782) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 846770197963816974) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 8781713106670514438158) (lf 1204359)) (node (lf 1279072873654468628) (lf 109964250038344) (lf 8781532982476628590642) (lf 1279072873654468628)) (node (lf 105015911309471) (lf 837769590141796392) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 950367284923760682) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3228021) (lf 91270202982438) (lf 110511187370117)) (node (lf 22542605918217) (lf 819734303461523472) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 7822320307239519846454) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 129756533604460) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 86865915133980) (lf 846770199440212004) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 7822347312344609701912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 116009215295500) (lf 44535523156041) (lf 44535523156041)) (node (lf 1712305) (lf 846773496096096264) (lf 1712305) (lf 1712305))) (node (node (lf 83418980840614172431630340) (lf 116561319460904) (lf 8560226090190170095654) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 112156629106716) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 116009886548010) (lf 1728663) (lf 1728663)) (node (lf 3318163) (lf 8707655913298387664908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 738671706507608084) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 116561319559252) (lf 936856480001851448) (lf 8191210140627843104910)) (node (lf 1614019) (lf 112158642372648) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004410480854859824) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3441023) (lf 1062942981286101034) (lf 13624254603)) (node (lf 57727649128457) (lf 837753097467166744) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 918836587021303866) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1071984268823871592) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 109955994902556) (lf 9002803831672416895012) (lf 10035244958226898321416)) (node (lf 1450033) (lf 86869874556956) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1062965519932293132) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 7674728314962298044424) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 837768497676632116) (lf 936852087995236394) (lf 1237015)) (node (lf 105015642841255) (lf 86867861372958) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777877) (lf 127558315409512) (lf 1777877) (lf 1777877)) (node (lf 3522833) (lf 8781695091172493295628) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 7231925398996240449556) (lf 1006706695)) (node (lf 1400995) (lf 774698303697944592) (lf 936856487249707076) (lf 1400995)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1098994319501459506) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 954842291477176336) (lf 1098976176351641650) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 810731499300388888) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 116009886015530) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 7674485120582419595272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 86864103235614) (lf 882808892064038948) (lf 114908697043081)) (node (lf 92484965266054652776169490) (lf 927836086473162780) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632900) (lf 122608164126734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 738678309214519308) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 918841538581725238) (lf 936845484885475376) (lf 48932092846101)) (node (lf 11511025036863824265240) (lf 7600878300367170224158) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 122608164306980) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 738668407972724750) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 9002947938064399990804) (lf 13745036271621)) (node (lf 1026915284114751620) (lf 819734300642836496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 7822320306140008218676) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 122608701374532) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 819744752580083736) (lf 1044942876427747396) (lf 918828891447050372)) (node (lf 95119232770189) (lf 7600869289869380583448) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 122604673761288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960209) (lf 1098966279136378888) (lf 16040960209) (lf 16040960209))) (node (node (lf 82814444134824463330082835) (lf 107212987695134) (lf 7674638259462424887334) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 954863182198259740) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 950352989795991572) (lf 729111) (lf 729111)) (node (lf 8255348845) (lf 738667308461096972) (lf 8255348845) (lf 8255348845))) (node (node (lf 972865490711117960) (lf 954865386523361338) (lf 8781587024572645507120) (lf 972865490711117960)) (node (lf 105015911211163) (lf 86869875097630) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321693) (lf 122608164323366) (lf 6510321693) (lf 6510321693)) (node (lf 3162419) (lf 7674638246268285353998) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 936826793187803150) (lf 155653)) (node (lf 3959660571) (lf 102261024383034) (lf 103366038847538) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 918828887084204072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 1062965521677123622) (lf 6241755165) (lf 6241755165))) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 801730904363253796) (lf 79790579942186610048679940)) (node (lf 3691307015) (lf 954842291477217296) (lf 3691307015) (lf 3691307015)) (node (lf 99135164195684672269221896) (lf 918833286473154612) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 129756533588076) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301739535) (lf 878304192119652376) (lf 1099005863165591656) (lf 5301739535)) (node (lf 103915728511141) (lf 7822239225953552613400) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 1004410478170505224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958097) (lf 846766899026231304) (lf 1958097) (lf 1958097))) (node (node (lf 12013756563) (lf 100059182333987) (lf 103365233541158) (lf 12013756563)) (node (lf 64324987412517) (lf 927843783054671900) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 116011228626964) (lf 974919) (lf 974919)) (node (lf 1720444884832141406) (lf 846767998806310924) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1597579) (lf 3473729) (lf 801728704534691860) (lf 1597579)) (node (lf 1288081172555055126) (lf 112163273048140) (lf 8781695112063214223410) (lf 1288081172555055126)) (node (lf 12819284126) (lf 100064014286888) (lf 12819284126) (lf 12819284126)) (node (lf 843877) (lf 1062972119015325738) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 3187075) (lf 1044926383753330726) (lf 900803497552822404)) (node (lf 31338833174537) (lf 900799098767605776) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 918834387998048310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 950373883738456132) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 13086556188) (lf 8781415881189735350308) (lf 1187857)) (node (lf 3288686631) (lf 83571340214296) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412305) (lf 1004396184787566604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283283) (lf 10939777064) (lf 8707655929791062081578) (lf 117110136283283)) (node (lf 846776247694688404) (lf 116554675683356) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630359) (lf 14161281080) (lf 1630359) (lf 1630359)) (node (lf 3211529) (lf 103363488710668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 6567806583544469602324) (lf 10000343173)) (node (lf 88521290481808) (lf 8456503363) (lf 1044949469739221048) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 8456503336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1062972119417978928) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 103365905481776) (lf 13624500363)) (node (lf 3959775243) (lf 83569326391320) (lf 3959775243) (lf 3959775243)) (node (lf 59928551710733) (lf 918844283602698312) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 5239505895649074839560) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992845) (lf 113262784528412) (lf 8560090981101837107236) (lf 88520417992845)) (node (lf 3288670225) (lf 109955994943516) (lf 3288670225) (lf 3288670225)) (node (lf 941365585509941392) (lf 122606285078542) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 720654015100207116) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671562903) (lf 98962489376803) (lf 8560226092389193351210) (lf 10671562903)) (node (lf 1107989974220161174) (lf 774706005782396958) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 134154579869812) (lf 761931) (lf 761931)) (node (lf 3326229) (lf 765699907113009166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 104463537209364) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 79171279880208) (lf 1062963873886077008) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 954857685445673004) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 14966833208) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 89619862372368) (lf 129753110380600) (lf 95117487743115)) (node (lf 59926403964941) (lf 927825091356852248) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 950340894362599432) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 9002677715489687502856) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114909770817673) (lf 819741997224189982) (lf 1098981674178215972) (lf 114909770817673)) (node (lf 100617462112403) (lf 837768490630152220) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206597) (lf 1044951121556996110) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007257) (lf 87970325921804) (lf 2007257) (lf 2007257))) (node (node (lf 10330573028832560971784) (lf 954870335600754742) (lf 882808892869345328) (lf 10330573028832560971784)) (node (lf 1414197357163397146) (lf 837756398552432670) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1728715) (lf 1062965521542905892) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 8560027918612425900046) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 936852086116188174) (lf 77978150488493595035746308)) (node (lf 3959644179) (lf 918844288233209928) (lf 1044932977064607794) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 819754091852234792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1004399485335765034) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 882795697656070180) (lf 79791760605869320014209030)) (node (lf 100066766635142) (lf 774698309201002512) (lf 100066766635142) (lf 100066766635142)) (node (lf 110514274869385) (lf 927840487741177908) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 134154580099188) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431691) (lf 83569326448664) (lf 747687701855387684) (lf 113809185431691)) (node (lf 130304812916909) (lf 837753100017549336) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 1044957718224109576) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906709713) (lf 747672308692598792) (lf 15906709713) (lf 15906709713))) (node (node (lf 46730922074131) (lf 102258474024995) (lf 1071947978161717286) (lf 46730922074131)) (node (lf 64325255864341) (lf 918844280247222300) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 1062972117538930708) (lf 1777875) (lf 1777875)) (node (lf 3162371) (lf 846770197829599244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3178821) (lf 882793497827508244) (lf 1089541)) (node (lf 88521357615247) (lf 954876383787122766) (lf 12752224312) (lf 88521357615247)) (node (lf 2621488) (lf 918844280247222312) (lf 2621488) (lf 2621488)) (node (lf 942183) (lf 950357389721616432) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3416479) (lf 801734202898137130) (lf 1006739467)) (node (lf 26940786647049) (lf 954842294296150032) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 954863183003811894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908937) (lf 1062972120760156228) (lf 1908937) (lf 1908937))) (node (node (lf 26939175854089) (lf 107214463729692) (lf 846773497975144484) (lf 26939175854089)) (node (lf 7449485351) (lf 819741997224149020) (lf 7449485351) (lf 7449485351)) (node (lf 53331750363153) (lf 116011094343692) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 1098953083654176776) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136283269) (lf 927836092177694764) (lf 9002812842170206535722) (lf 117110136283269)) (node (lf 1098981675319459988) (lf 810734797835272222) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288981) (lf 14966816928) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 1062926485121597452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 6567833605142233874452) (lf 11074117765)) (node (lf 10805772432) (lf 684626310882066448) (lf 1071984262045827128) (lf 10805772432)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 116011094655026) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 878300893047848976) (lf 1062946279820984368) (lf 15944059559941)) (node (lf 129205167038635) (lf 6715326495137909162008) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 109959619280968) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 630578718380752904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 116561319460892) (lf 103365099323428) (lf 97316511015049)) (node (lf 3288670225) (lf 6442778652) (lf 3288670225) (lf 3288670225)) (node (lf 679955) (lf 1004393985898496014) (lf 679955) (lf 679955)) (node (lf 8523800691) (lf 846754804666581004) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159251) (lf 98966986276916) (lf 846774598292095024) (lf 12282159251)) (node (lf 31339772813337) (lf 7527082316872943042590) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 1004396186398179364) (lf 1007691) (lf 1007691)) (node (lf 3375389) (lf 104464343220238) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 1098959680723943444) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 6641539514444890226704) (lf 1071986466303623276) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 7527091336166825705524) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 129756532932664) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 83567380234264) (lf 114361827065936) (lf 112709673787525)) (node (lf 59926403915789) (lf 6641602569237720039448) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1004393985495842824) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 801728703729385480) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638247921714299016) (lf 878304192522305566) (lf 8781587017975575740452) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 954862082686615580) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 1071972719321268238) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040507) (lf 1044923083876270092) (lf 1040507) (lf 1040507))) (node (node (lf 119307280490633) (lf 107214598307894) (lf 1071960077219250224) (lf 119307280490633)) (node (lf 105016045559963) (lf 900806795349000222) (lf 105016045559963) (lf 105016045559963)) (node (lf 1663131) (lf 950352991003951142) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 846767998940528654) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 8560226076996030562318) (lf 1335429)) (node (lf 12550627475) (lf 109962102308936) (lf 1098981675117740082) (lf 12550627475)) (node (lf 12685099180) (lf 954862082686615592) (lf 12685099180) (lf 12685099180)) (node (lf 778271) (lf 122608164356138) (lf 778271) (lf 778271))) (node (node (lf 110511187370119) (lf 3285391) (lf 1098968479770247204) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 810727106220032016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 7822257256844736544822) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 122609506697296) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 89620399243288) (lf 6494019616045590200356) (lf 113810124955787)) (node (lf 130303739076749) (lf 900803496814116888) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 1098994316682887176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 846770197561163784) (lf 1908945) (lf 1908945))) (node (node (lf 46732801155093) (lf 112163272884264) (lf 1044938478783889446) (lf 46732801155093)) (node (lf 134702859460787) (lf 109959619084316) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777815) (lf 122606553661476) (lf 1777815) (lf 1777815)) (node (lf 3260675) (lf 846773496364531724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1098966279941685268) (lf 4630585349)) (node (lf 105014166282383) (lf 116554675683363) (lf 130854501072952) (lf 105014166282383)) (node (lf 565315) (lf 927853678659469352) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 122608164405296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3359103) (lf 882798996190953514) (lf 9597722763)) (node (lf 57727112224777) (lf 774702701744455704) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 900822188511789114) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1062965524495695952) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 102265520603164) (lf 8560081973902582349860) (lf 44531361882121)) (node (lf 7449436175) (lf 927828389891653660) (lf 7449436175) (lf 7449436175)) (node (lf 114912858316945) (lf 1004410478438940684) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679221) (lf 1062952875280138248) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 1098971775351849002) (lf 7822230218758660702340)) (node (lf 11437512781245968695334) (lf 918821190502776862) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510288921) (lf 116012436684880) (lf 6510288921) (lf 6510288921)) (node (lf 3326221) (lf 936852085981970444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 9002803822876323872788) (lf 13221798021)) (node (lf 417827) (lf 684626316653428752) (lf 114361961513040) (lf 417827)) (node (lf 117111747289221) (lf 819749696624312364) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1044951123972915250) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932933) (lf 878304191582781456) (lf 103366039699506) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 711652310450946072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939107644646129676) (lf 954876377143345230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 720654014831771656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 13087014940) (lf 1071946878650089508) (lf 114910844559503)) (node (lf 32439284441139) (lf 837764092583575580) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 116008006647822) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 6567707499954620760076) (lf 2023667) (lf 2023667))) (node (node (lf 1253401) (lf 900827140072210486) (lf 103365904629808) (lf 1253401)) (node (lf 3825639465) (lf 6863008537417445982238) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 116009483042852) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 1098966279539032078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3195235) (lf 7674728321559367811092) (lf 1122313)) (node (lf 125906229436549) (lf 711647914417700880) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777927) (lf 7822257255745224917044) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 14161526972) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 83567380332568) (lf 134153036365940) (lf 918813498284261508)) (node (lf 97318390292621) (lf 6715425574329711493144) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1004399483054063624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 936836692550746120) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 954849988058570782) (lf 846770199574429734) (lf 1204243)) (node (lf 8929043885775664726162) (lf 900819985864507420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729171) (lf 122606285127700) (lf 729171) (lf 729171)) (node (lf 16846315707) (lf 6272631652368769122316) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490711134356) (lf 918841538850160698) (lf 8560172052492199690288) (lf 972865490711134356)) (node (lf 138001394393267) (lf 927828393113272350) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321749) (lf 116009617260582) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 8781415869095107444750) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 738678309751390228) (lf 1335431)) (node (lf 1279072873654468620) (lf 927853686511222860) (lf 9002893911361545863218) (lf 1279072873654468620)) (node (lf 105015844192414) (lf 900819985864507432) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738600517712) (lf 950373881993625642) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3277173) (lf 103365234393126) (lf 110511187435657)) (node (lf 57727112241189) (lf 819734305474789392) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 900819987475267638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 129757338910828) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927820697673220230) (lf 107212987154460) (lf 7231889378995314442276) (lf 927820697673220230)) (node (lf 8707655931444491223180) (lf 927825092565123096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 122606285062156) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469257216176) (lf 7231916385199915925512) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 83418980840616371454885892) (lf 6442778659) (lf 8781587019075087368230) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 112158642372636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827015) (lf 122606956314666) (lf 1827015) (lf 1827015)) (node (lf 3326211) (lf 8781442889593360089100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 846766899831537684) (lf 2483200005)) (node (lf 8191210140627843072142) (lf 116559172321364) (lf 1044942872669356088) (lf 8191210140627843072142)) (node (lf 1630403) (lf 113256140750888) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 950373882396278832) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3473791) (lf 1071950180540858410) (lf 10403045515)) (node (lf 57728185999369) (lf 900803493189877784) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 927843784262795322) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1071986467847127148) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750796) (lf 109962102112284) (lf 801730897383931940) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 94560953106460) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 1062972117002059788) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 8560226073697495678984) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080579607) (lf 878304193998700596) (lf 1044938479052324906) (lf 2080579607)) (node (lf 105015642841239) (lf 86869874638878) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 129756533358700) (lf 14564368537) (lf 14564368537)) (node (lf 3358995) (lf 720657313769357326) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 7674647256766074994708) (lf 2617319431)) (node (lf 1466531) (lf 810727101253779472) (lf 1044942878306795588) (lf 1466531)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1099000916571226162) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 954842291477438480) (lf 12617777208) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 819738698689347608) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 14966816851) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 8781289765007005958152) (lf 15906676941) (lf 15906676941))) (node (node (lf 97317584773261) (lf 89620801191966) (lf 936852087592583204) (lf 97317584773261)) (node (lf 92487031319406406334308386) (lf 954857684640038940) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762089264516544363790356) (lf 116011228577806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 747685508469276684) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 927848737836482614) (lf 1044931877552980016) (lf 10330428896601853558792)) (node (lf 1531963) (lf 7822239229252087496734) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 116011228758052) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 846766899428884494) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 9003074038853966594068) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 837748699420753936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 900818887963639860) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 116012436914256) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 878301993096364056) (lf 1062957274937262148) (lf 918828891648401540)) (node (lf 130303739125925) (lf 7822230218754297856024) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 116011094310920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960177) (lf 6125057697579801018376) (lf 16040960177) (lf 16040960177))) (node (node (lf 10134659219) (lf 107212987940894) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 31339638579237) (lf 100062001020956) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 950356288330924052) (lf 680007) (lf 680007)) (node (lf 1711434936395595868) (lf 846766899294666764) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1269787) (lf 954865381221621818) (lf 8707908134668730171440) (lf 1269787)) (node (lf 138001528610987) (lf 810742494416699432) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 116011228774438) (lf 6241820749) (lf 6241820749)) (node (lf 3195187) (lf 8560081961807954444302) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1044913185855307790) (lf 90119)) (node (lf 2080595987) (lf 107214866743354) (lf 104465550475314) (lf 2080595987)) (node (lf 9224227824150620029082) (lf 954857684640038952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761885) (lf 1071972720931880998) (lf 761885) (lf 761885))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 90170691354660) (lf 79791760533807327459983364)) (node (lf 6912663591) (lf 79171279978512) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527523827993837576) (lf 918833288486420532) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 129757338894444) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789794823) (lf 900827138058944536) (lf 1099008062188847212) (lf 43432789794823)) (node (lf 97318390243469) (lf 819738701508034584) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 950373879711924232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958065) (lf 7674584199774221926408) (lf 1958065) (lf 1958065))) (node (node (lf 7748434236364146507923) (lf 100066497314856) (lf 104464745168934) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 954865381221548060) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 950367283447365652) (lf 581655) (lf 581655)) (node (lf 1720444884832075870) (lf 8781397853597086302220) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1335443) (lf 3506497) (lf 87970862792724) (lf 1335443)) (node (lf 1288081172555055118) (lf 112161125810252) (lf 9003056040948131495986) (lf 1288081172555055118)) (node (lf 21475295280) (lf 954865381221548072) (lf 21475295280) (lf 21475295280)) (node (lf 876645) (lf 1071972721200316458) (lf 876645) (lf 876645))) (node (node (lf 900803498022609030) (lf 3219847) (lf 1071947981517602854) (lf 900803498022609030)) (node (lf 57728185999399) (lf 918813497277120528) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 7822347328837284118582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 1004417079266902084) (lf 15638257865) (lf 15638257865))) (node (node (lf 9346855575561) (lf 94568939094044) (lf 9002776810074652622884) (lf 9346855575561)) (node (lf 3288686607) (lf 86864103194652) (lf 3288686607) (lf 3288686607)) (node (lf 53331750395977) (lf 1004399483322499084) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 103363220275208) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 13087260712) (lf 801734195918815274) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 116556688949276) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023575) (lf 14966587448) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 882782497342423052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 765693304271880212) (lf 11074084997)) (node (lf 10805821592) (lf 13087260768) (lf 1062963868517138488) (lf 10805821592)) (node (lf 97926681115941660810297348) (lf 6715425585324827770924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1071979318672736304) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 107212047613968) (lf 882802294725836848) (lf 7453250302387237781643)) (node (lf 7181131819) (lf 83571339657240) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162629) (lf 7822347338732888768584) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 116553869975580) (lf 8707664933691781955620) (lf 97316511015053)) (node (lf 401425) (lf 112155286634524) (lf 401425) (lf 401425)) (node (lf 1728595) (lf 950349690858405902) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 6051171644292049518604) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893319) (lf 98966986031156) (lf 8781695107665167712298) (lf 10268893319)) (node (lf 1107986125593821334) (lf 6715425577628246376478) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 950350791846445092) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 792721504877281294) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 882786895388934164) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 79173293146128) (lf 1071971073140834384) (lf 88255274414894044227608610)) (node (lf 6912811079) (lf 954857687458938924) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 116011630624824) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 107212048416784) (lf 134151156957240) (lf 112709673787531)) (node (lf 26941055082509) (lf 954846689523728408) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 122606285029384) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 738678308946083848) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 819744752982736926) (lf 1044939578161299492) (lf 114910844559497)) (node (lf 133602945179827) (lf 900818886352863260) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206549) (lf 1044957718626762766) (lf 134705007206549) (lf 134705007206549)) (node (lf 1908953) (lf 103364831576076) (lf 1908953) (lf 1908953))) (node (node (lf 84122774184073) (lf 100062001020963) (lf 936852088397889584) (lf 84122774184073)) (node (lf 11585104749883086422042) (lf 837756400565698590) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056403) (lf 1071972720797663268) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 8707601871202370748430) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1062952875682791438) (lf 1106053)) (node (lf 10671579283) (lf 927851487487967304) (lf 1062947375842525234) (lf 10671579283)) (node (lf 103916399665325) (lf 837768490630152232) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 950357389318963242) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209028) (lf 3309933) (lf 936838893184614436) (lf 79791760605869320014209028)) (node (lf 126456052375714) (lf 6715425569931664982032) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595147913) (lf 954862083492184116) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 116011631624260) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 89620398997528) (lf 846768000416923684) (lf 87420906365063)) (node (lf 130304007577741) (lf 837753102030815256) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1062965519663857672) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709681) (lf 846767998537875464) (lf 15906709681) (lf 15906709681))) (node (node (lf 46731190509587) (lf 102265520603176) (lf 1098969576328593446) (lf 46731190509587)) (node (lf 64324987297813) (lf 927851479636181020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 1071972719723921428) (lf 1827033) (lf 1827033)) (node (lf 3187075) (lf 8560054939110678544396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3195205) (lf 936836693356052500) (lf 872488965)) (node (lf 105014166282395) (lf 113260637192270) (lf 114361826410552) (lf 105014166282395)) (node (lf 21475295280) (lf 927851479636181032) (lf 21475295280) (lf 21475295280)) (node (lf 942187) (lf 116010288349232) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3441021) (lf 93469226237994) (lf 2885787659)) (node (lf 57727649128485) (lf 79173293703184) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 954863185017077814) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1071972722945146948) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 100066497314844) (lf 855780697229885476) (lf 44531361898505)) (node (lf 7449485327) (lf 837756396002066460) (lf 7449485327) (lf 7449485327)) (node (lf 12396576851988690042896) (lf 122608164110348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 882808890184990728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 94568939520044) (lf 103365501976618) (lf 810731505810817156)) (node (lf 1499191) (lf 819741997224230942) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 14966833312) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 1098955282677432332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 792714902036152340) (lf 13221601413)) (node (lf 303139) (lf 6715299469142098378768) (lf 1099005860212703288) (lf 303139)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 116011228872754) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 819734300642795536) (lf 1071953479075741744) (lf 24740957921293)) (node (lf 837764100167843978) (lf 7379409281792660979736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947140) (lf 954875277631717452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 846753704886501384) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 6442737692) (lf 104464610951204) (lf 114908697059465)) (node (lf 11879686289) (lf 8456044572) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 950352989393338382) (lf 1745107) (lf 1745107)) (node (lf 7986896951) (lf 7674485122781442850828) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671546503) (lf 107214464335924) (lf 7231925414389403238448) (lf 10671546503)) (node (lf 3825655849) (lf 7822230222052832739358) (lf 3825655849) (lf 3825655849)) (node (lf 614427) (lf 1004399484933111844) (lf 614427) (lf 614427)) (node (lf 3391773) (lf 936836692953399310) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 104466222317588) (lf 11208417415)) (node (lf 99517413499013) (lf 6715326490739862650896) (lf 1099008064067895404) (lf 99517413499013)) (node (lf 13490512007) (lf 7822239241346715402292) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 130856044576824) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 107212584484888) (lf 127555966599272) (lf 112711552868493)) (node (lf 11068532859376786243596) (lf 7822194189957278826520) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 950352988990685192) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182222) (lf 87970057486344) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7674638256168252850316) (lf 900827138461597726) (lf 9002947946860493013028) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 98962489376796) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 1071979316391034894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007723) (lf 1062937482385784844) (lf 1007723) (lf 1007723))) (node (node (lf 119307817394313) (lf 100066497904694) (lf 1098981674983522352) (lf 119307817394313)) (node (lf 138001528627387) (lf 7822338308443889827870) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056347) (lf 1004396186532397094) (lf 2056347) (lf 2056347)) (node (lf 3162411) (lf 8707610878401625505806) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 8707908115977032499214) (lf 1597573)) (node (lf 12550627467) (lf 109964249792584) (lf 1098982774629367858) (lf 12550627467)) (node (lf 103916332548268) (lf 98962489376808) (lf 103916332548268) (lf 103916332548268)) (node (lf 1827023) (lf 116011228807210) (lf 1827023) (lf 1827023))) (node (node (lf 84122371432581) (lf 3482023) (lf 765703206855852070) (lf 84122371432581)) (node (lf 26940786663461) (lf 6863008529720864587792) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 837769592691966006) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760200) (lf 127557510348904) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 113810124955783) (lf 107212585287704) (lf 6567806592340562624548) (lf 113810124955783)) (node (lf 130304812884109) (lf 7822338305145354944536) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 1004380791624548364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1908913) (lf 7674611221371986198536) (lf 1908913) (lf 1908913))) (node (node (lf 46731190509573) (lf 113260637044776) (lf 1062952877293404198) (lf 46731190509573)) (node (lf 99517816152213) (lf 927853678659469340) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 116009618112550) (lf 1728711) (lf 1728711)) (node (lf 3285391) (lf 7231916387398939181068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 6493992585651732906004) (lf 1409392645)) (node (lf 8191075032088930599054) (lf 116559172075604) (lf 134153036005432) (lf 8191075032088930599054)) (node (lf 581699) (lf 954875276826345512) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 122608298623024) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3383707) (lf 936842191719497770) (lf 10403029131)) (node (lf 31339370061833) (lf 810731499300290584) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 7822338323837052616762) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1071979320820219984) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398541) (lf 102259078152220) (lf 8707655926492527198244) (lf 44533509398541)) (node (lf 7449403407) (lf 954849988058529820) (lf 7449403407) (lf 7449403407)) (node (lf 14027448521) (lf 1004417075508805644) (lf 14027448521) (lf 14027448521)) (node (lf 7852564565) (lf 1071960074534895624) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087049461892) (lf 819754092724666420) (lf 104466222497834) (lf 954862087049461892)) (node (lf 11437512781245968695318) (lf 927828389891735582) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 5973286937) (lf 122609506451536) (lf 5973286937) (lf 5973286937)) (node (lf 3375377) (lf 1044938477039058956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 801722101290909716) (lf 7231862348606289805445)) (node (lf 1351843) (lf 711647907975233552) (lf 127556101046376) (lf 1351843)) (node (lf 125907840311429) (lf 819749698637578284) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1062965522482430002) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 900827137522073616) (lf 882803394237464626) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 711652312464211992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082885) (lf 113258154164302) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 6493893499862860808200) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417976457) (lf 10939777052) (lf 1098968476816965668) (lf 88520417976457)) (node (lf 30240126951443) (lf 900814488306286620) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 122605076414478) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 666609714423037964) (lf 2023655) (lf 2023655))) (node (node (lf 31337759301653) (lf 918834384642424867) (lf 104465416257584) (lf 31337759301653)) (node (lf 3825639449) (lf 7379517371482252951582) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 122606552809508) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 8781532965983954173972) (lf 13745036271623)) (node (lf 810742502000967812) (lf 774698303698042896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 837768493180338228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 14966833340) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 107212584583192) (lf 130854635700334) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 6862999526919656341528) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 950357387037261832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960233) (lf 1044923083607834632) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422724115) (lf 954849988058832926) (lf 792724797640802342) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 918834384642424860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 950349691261059092) (lf 729159) (lf 729159)) (node (lf 16846250171) (lf 6493992581253686394892) (lf 16846250171) (lf 16846250171))) (node (node (lf 972861642219094152) (lf 927848738104918074) (lf 8707746005082144538672) (lf 972861642219094152)) (node (lf 105015911276715) (lf 954849988864278558) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 122606687027238) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 792711603501269006) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 747685509006147604) (lf 1597575)) (node (lf 1279072873654419468) (lf 954875282128011340) (lf 8560226096787239862322) (lf 1279072873654419468)) (node (lf 12819316918) (lf 918834384642424872) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401457348696) (lf 1004417077522071594) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 684626317392527492) (lf 3342709) (lf 104464746020902) (lf 684626317392527492)) (node (lf 31339370061863) (lf 837748701971038224) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 900819989488533558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353597059530792) (lf 130856045232238) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 927828394321764490) (lf 2684641308) (lf 7674611236765148987428) (lf 927828394321764490)) (node (lf 8707709976289488486540) (lf 927825094578389016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 1004392886252634124) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 7674638242969750470664) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237060) (lf 10939531304) (lf 8781713119864653971494) (lf 83418980840616371656237060)) (node (lf 134702859460773) (lf 954876376337989660) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023647) (lf 116010289201200) (lf 2023647) (lf 2023647)) (node (lf 3350935) (lf 801717703244398604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 116561319805012) (lf 1062957271447273528) (lf 8191210140077751713934)) (node (lf 1663171) (lf 113258154016808) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004417077924724784) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3506559) (lf 1098971778305130538) (lf 11476787339)) (node (lf 1400875) (lf 918817891967795224) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 954865382027067450) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 1099008065611399276) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750792) (lf 109955995164700) (lf 846774597486788644) (lf 10035389090457605750792)) (node (lf 401453) (lf 98959536488476) (lf 401453) (lf 401453)) (node (lf 114912724066449) (lf 1071979316256817164) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 8707800026287440527368) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 927848737702264884) (lf 1062952877561839658) (lf 3691192343)) (node (lf 135802505322663) (lf 6641602572536254922782) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777865) (lf 129757338665068) (lf 1777865) (lf 1777865)) (node (lf 3178773) (lf 846758103335731214) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 8707664924895688933396) (lf 2617368583)) (node (lf 1351717) (lf 819734300642738192) (lf 1062957276816310340) (lf 1351717)) (node (lf 8412670170696942895236) (lf 900814489917128748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 14161510456) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098442) (lf 79171279937552) (lf 107762877497400) (lf 81000834017453136398098442)) (node (lf 59926672416811) (lf 837753097467265048) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1004379691844468744) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 720657313366704136) (lf 15906676909) (lf 15906676909))) (node (node (lf 114909770817677) (lf 86865915215902) (lf 1044938478649671716) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 94564442800156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 122608298344462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 765699906978791436) (lf 2023669) (lf 2023669))) (node (node (lf 10330573011789929414664) (lf 954863182198259747) (lf 1071953475719856176) (lf 10330573011789929414664)) (node (lf 1414162721943142426) (lf 819742000042917918) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827019) (lf 122608298524708) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 855774098683625486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 747687708834709540) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 900799095143464976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 900818889976905780) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 122609506680912) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 837753097467224088) (lf 1098986071956291652) (lf 1171471)) (node (lf 103915460059277) (lf 810731502253277208) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 122608164077576) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958121) (lf 6493992579054663139336) (lf 1958121) (lf 1958121))) (node (node (lf 10403094675) (lf 94568939094056) (lf 8707655927592038826022) (lf 10403094675)) (node (lf 31339638579221) (lf 100064014286876) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 950357387842568212) (lf 974931) (lf 974931)) (node (lf 208915397509212) (lf 8707601870102859120652) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 2080612379) (lf 954870335869190202) (lf 8781695110963702595632) (lf 2080612379)) (node (lf 102816351084699) (lf 819749693805658152) (lf 102816351084699) (lf 102816351084699)) (node (lf 761941) (lf 122608298541094) (lf 761941) (lf 761941)) (node (lf 3277107) (lf 8707655914397899292686) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p37028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c2ac84488f27095c028839d04fd136e27584db0be1193e16c84350ff509d63c982751e3e095c3cd82d9259a3cec21a864f04f609e4016804d00a23b4477182dd05d63c5c79f8f3125ae1b041cf8f231e861fee372865f0ab21fea327c79b05b24b3479d84350f2609d478f864f0ce219d479f8f4305d60b7c7688f171e62013498180b9073a0e447718f2301f6156401f87fb897a4c14224479b8f363cc23e5c8a50ff51e860f187a10f954bae2f584f8a5b310ec230528b80e216a244ec89511391e6e9458f4304ea3c7c12b8d0725d60e747718f290f360134188827b259a19ac79d8f3d0ab20ae49738c068f374bac1c88f23073a3b8c9458f430f263b4401b92d9259a3cec21a865f0ab24c1422484bd0f36133479f86710d821b92982c71f0f2f20cc3cb889d0e794bae3c992ff1e764bac3388f3f26063b4427b84cd25b23132981c257009a0c4413b52eb84ae09e496cc2f90f354a2e12b86750f363cc41cf82f904f120c603582908f671a2c79e479b9e2e09d478f92b3064e1e6c0358eda8f373c5c13a8f1f04ae4acc19482910d1e3d023c9d28b05b21e4c7a193070f351e4e1bd82570f2609f40288ee300264a2c96c930507ba09d41c38f231e620dc417c92ea8f274a2c981928b05b219c498582751e7e19d47a187b304e6193c31b837b25fe3cec21a82570076133436a888d0f2620c422492b30aae15641488ee3003606da945c37b04ea3c7c12b827904ee19c40268f3f26124a2a448c79f11214b8645287eca5b3094c78b92e104aa3c8c12992d91e2d4c2e970928aa60b0dec13a8f1f04ae4c1416c827904ee19c40268f3f26130bac768530586f6095c982867104f24c1e1898f30a60b1e6c7a1928b25c23c5c3d98f3f0cb20dec97f8f3b26024c0e76883111e614c0605784cd257a0b2297fc25700aa19dc13e52fb8cb210d401d84cd0e761122945c79b1e860dec12b827700a23b8c1c68f288f673cfc1bd82570d5e1ad478b92e1251609da3cdcf3f06f6095c33a827904fa00b4026805500a23b4479d8ee30f361ad497d479b9e7e196c26684350daa223444787930f3620c43d984490332038405792fba5c23c5a978c8890da921f631a879f10f94b0e9618f168f1f1e3c79846bf8d7a1afc2f852eba5660eec79c52e185f23cc296cc37b04ae4b6431c863b1e620fc41bb802105a94b661bd825704fe004400992c306ee191c16a52d7809a3b4400882751e3e095c1758f311e7e0fc4975427584ae4b5c79492d91dc609d41bd837f071a3c8c7988f430cea09fc00984170f1f0fa479c4275a5b23b8c96b825725c24b3479d827525fe3ce4978827b001e0a44146868b075e0eec79e8f230caa05dc798839f1e86156438f878f06bd4bc696c8ee30cea3d0c96b92e1259a19ac25092f10c9e18dc96e8f1725fe3cec01f843504ae0a3c148805900d63b6c0598f3907763c8c0bb871f001a1cf497d878ca5bb095c97e827b0c6e18e496e52ff84ea4b5c12b825304aa3c5c79192fd04f618dc31c828f06c60b4297ec00f00220a4431f82d284eb4b5c9668f3b04ae09e413a8276a5f7229444c478f8ff61e3c44c873ca5f31b0416952f782ee0d6a3ffc7970ffd4b8679c92e11e861c4c7988f3f0cea4b5c12b839f04fe004402680551da23cec27b84cd189a0b9478b83eb059d4bd63fd88a510194bce21d80550cee1172978c5570ab23cec977c43b00aa19dc22f52ed87ee4a42975c6c105a94b8678892d725c23c8c79892e987221062973c5bb0ae14b960cd87c38f361f0a971c8a50fdd4b8612892d91dc64b5c79481770e3e0ec41af87fb0f1e22649668f3b0cbe156439e52df8cfa1a623fec8a70ff9129e12a82a70762129c004835ea5bb0a4496dc01905a54b6696c839d1e614b6602892d709fb095c13b44f789fa176427b52d7860a3cc296ac4b309f1090e11a8242a5a7223c968c8630f654b3e3d8882d914220c220bc72706ed09d60288ee3009a3b440168011086a095c31c864f0ce219d413a8f3f1e8613342ac8449105a1e3c3f782d31e2e094c35a80af05ca0b241ee84171e614b3612b80550cee09ea965c55915dd4b2644687e591421f92963c65d007a09b2962c6cb018a0b52961c3f11e611eb63d6882d01c2066422452c186623b6a43bc79310ee18d295fc6c705a54af636a87ef114a222295dc67b0d31048645b87d6823f047c00c8120a57303142f852b7818217c295ac68f0d761bd241ec89710794ace7888f1f064a3c5a958c2a3052e3c2294ac617252938ee05c82f501e538e671d8e390b5134c66988d330b514abe36482d2a55b1ddc3ba864ca5574a2411f92a9842200aa253c67d05111286253859109414a9e21d85690ce61182362c6c50d8617c2952c5c103ed4a8e2e081f8a543219c350c8ad10a11a7e35086250d3d4a7e42988a30fa14a763e7929b915a219a94cc4ab09a14a5e0d581f68b0716242c18784a52b11ac28a52939e163c641538f20a5231b1c16b528f8b8607e2946c785109b1f7443788be83f708141f141f183f616540f84405905e229c4264403880a17bc201528b80220b4a944c1cb041e08fa943c61503fe49fa942c21304714a0e1e58355076d4a0630785ad0bea187a93fc1c1044949f62fb852b09a1186e2da861aa4f702dc05d85f0a4f306041ba5277849e09a293ac04b01e9) (ReplayFast.packedGroup 6 0x21bc40988b5104e0f943c38329085909de13b93d1a1ba43d41c59088a79f106c94248079146201a9e6c5fb0b6a4dbc0f093cb90d24f2645187c8a78f1d5c3aa864ca78b1dcc9d693c3909a4de29e0c76d26d54efe40f8827116e21bc3eb886d044a172430f53bda65a08929b5d36b26f14c6698c88b4a74b184c2fd93a4a6af4d5c3eb53bb8c1e149c30e52e78a9e4b9a9c4c7dd271210b29dcc33523d94ed62a793b4a76f118c2d453b58c1215ba9d9d22f071245729d8c54f0add15ae225856aa75f433c855833321314eb60e0935ea757209c99d8226a753153c2b553a790de21b29d2c5b5271a187a9d1c20504354e8610d87cf0f8d4e7e0ff81bd1e8208929cec1bd26bd02a623785a8814f029c00780a8a7370d1c216539987a210aa9cbc3d1085d4e561a38426a72718540808228a7231d043a2864ca6f7064c9a1c54926854dde3b8877e915722ac60553678b8607d29a4c61326914d5e45b8864a68b184c9a253498c3e219445b93458fae22d49a2533f8b864cfa768c61326cd22ae59e8607167a3b4456c93771802081439892c3115622c4456886f10421f4c215821b07ae064c5fe8747180d3b4659e873126922ff47688c0703324d5c6044ed1a6ee30042e182050ee61cc44bf854f0c0e4b0c9a9934f11522ffc3a588b70392204c0fd8353078e4d1c5d586191da14d56108810b046d4d2659e8747180e15249bb8c010bfe1d142e182050ee64d54398897f26924b0c9a78bab115222c42bc81c5116e21bc409885507c6157c1a9818903ee0e94023827aa69716c42a4934a901720ac4055377a6f62eac9bb8c0726922cf29c7d281271b10ac9c5c86d271321bc41353878eda4a049bc938590ca4dfe45b88b4a6f730249bb8c070e624a0443288b7116a4dfc5fe876d26f64de45ff93838eb207449c0c36307894dfe59e819926ad4df64329280a6f7184c20d87850ea62ffa9bbc7310eda4ddc2f98c090efe22ac456886711724dc253bc24114ee18829bbc73126ee07f41098bab167a4d1e3039346a6f3184c3a98784a6ef30242fc87430e7e16ec2a7861326aa1cc44bf898125864d4c9b488ab17fe2eac45687590c32106c0e888670b52187c2d98c0308da4ab432685f10d9610229bac41b03a24a129b9c3d708554d569aa8c070e8e10629b8c6130c3e15e43c2536f8b6a187a9b6c78526d722d445b881f08554da630a93678bf24b0c9a788ab0af222b4433861ea6cb082c3b8861503820d541f18815115a1f64112536388d612929b0c8ad11554d7e30a820b04494d7645788530abd4d6e42a886f11621dfa9acc77f25364a02429c8a310a54d566058b3d26b24d545ff5359967a302c9a48bab082a106c3ac81d108320e541e253578c024d462a49350a6ab180439893538ea64d3a9a8c5ad0abe4a84940534f8c261db4961878511564d3645688b8a697157c0f0885190a222b43e353498c021cc40ff93478c261db496188ab115a1f6445c9345844a16243c253438abe214c45187d104354d063bf861f25374a6c455533f839207d253bc52b14ed4cf6398877ea67721bc3ee53398c3e15ec1125333a53a086a3e7c8ad0f9d4cc6943932d88564cae3eb9319916e207a961c76d0efd4b061d587692567011c335827aa54f07fc9438f4184363cfe3eb8f39916e1f32134c04104d13ca6304844b0ad93c5e05c92be8fdb02243f688a50f450a4e12c869105253b462d4869126551fbe3ab92a68f1f192c31f806505211bf602580fa877b02e40794243828e03ca07ec0fd25824aca07ecf3901fa3ca41de40fd84ea3c1c3c78ed1007203f479c824f04860f741fb92c31e2e099405787e1114a1fbc16486b50d6e3cfc37e8f408487090c7984f11818617c2121c24308291e3e12e82430f1e4c6478b92c11e220cc476d92db828e0d42960cf390f1e4cc2794c3e91e6103f679c8f2904ea3c1c14c82b31e224b0479e40f981f2004407e4f438d1e1b1c96d82949dc71b0416843bd9e5209d4783838907163b8c3d98f4284873cc41218f3907d20ef420985c3072607da960c25d07761a2c14743bd838a0ef420e47b384ba4cca121c2431e224b0403587b3265a3cc299bc68b10611ece794825d04ea3c1c15987b305214cb61858ed104ea3c1c01c830d1e7e197416c824f04d21f844528f39265a3c5c1868f3f0d6a0b6413a8f07049e0c2c76880af0fde0b241ee82431e224cc61dd841ea583090c788932d1e2e3b6c19a8f391e821a3c9984243a65a3c5c79c92c104863bd299ac0690b514cce0c0839b082d4cc612e83bb051d090e0a88242a65f08d420e532d85e63cc2995c07105214ca605f82d2a64f10d42668448a64b17c493d84dd01f520d64318834a58709d478382e125854c8e26f84f10be14c8614e8f10a63f060498ec04b035d4c6e33e869ca63302e4167531789da17c298ac6870c994c4e237802aa62310d42ac8446a61f097431f8647052a006c1bc52ed84ba006401082950c820de2959cf1f04ba3c4419592b3065a3b6c7a08f39017e4bb2986c0ad02520362985c5b90b514c260298569036d0a4e0388292a54f1a442d4489f80a64a9a3cfc79f113d220e4508882a60f085c10a802a8f5f229c3d7478d8f1a003296bc23508453cee10a84069e4709441d8835c91371b242f847fb913622844464461887613bc230479b886a)) (q (ReplayFast.packedGroup 6 0x154c39741878aaa061a13cc25704f109ee12b827a852b096414a42cf84b60b3a148c25905210a3e12c828e851b096414645738a9e15ca2b6c54f0ad915c62a78570897710fc25d445b8876116a22ec43b08b9144630b851088ef10f423b42d784b60b5aa4ac25b05a10b5612d82d485a7096c16945138c2e144a287c6170a1d145630b85148a2f185c28b4f0784ea3c1a1bbc25d06ed0de612e837886eb09741ba437184ba0dc21b9c25d06e549e612e9278a9270724947423d8c3208f211bc619046d4a1630c92848473186411c423b8c3208ea9f3c41b27cd4cde12c9336a58b096c96252dd85e24b72944c619251152460e181f2a91f16fca46c6ad0ed108fe30c823ea91711b42d4548988861212a43c2230b9e140aa42c46b0a721292a41c01b0369186e0df85b50c1e078c9e5861aa90316d43d09280a8ff12bc27c47a18f4221c2a3ec043013d51ee1c78ee0a8f3185c23585a8a8ef1db43bf86ad0e621da2a3ac38d071e4532a39c283213951c60fa81f903464f0a9aac61926a951be20d81d107894d7639d935ca8db07fc10d546b8c0e4e8aa34c73b2859519e458884790de211a9aec5490c0e4d72a32c8551161518e3b686070efd4d063079340a8c307240fb535d8efe06649ae52c18c1e4b02a2fc10b021e00aaa16c6072859187e307861ea8bb4e840ee545b8c2a06f411254598c02064c9d154338a4250ca59ec2571679515e9e481e2a8ab06249d8529fa63210a24c0c81f0859228e2d689809077228c41d455d8a92064c9d1929f0ab9514e9e581dc8f931f244518823085551464c0944f8af24db2a26d435084d1f5641587d4a89716d44c05449838a090404e81f2916b0e840fa4785916e184c45a8784a88f0f3c9fa4981840a17ec30787731302187a9a6c77326f12056a20934d102951162fd8773040a4d269a494438af615e494654418ee650fe3098784a87b03b4015543b8a921572a1cc0d1043950de1a18276a697064c9a553dd8c2a4f72a1ac7cf104150ce2328488a86321243db53438c024d0aa17c257074d50b60cc9342a857110c24154298c2a1f5ca1054278332086aa07c3a7281e0ea2a12c38704351e6600688630f31508e2fd81ff27ab18549ea542187aa10aa95fc25b257d507e332864ca83b06f40f0541b852e430aa0cc217096617c2a0bc569094150560c4821aa82715240c4855ea8231c4c0b9540f80a209ea93fc61524fd50362d281f290ab21bc42a47bb90561eeaa05c3d907aa2bb2424c8b710914be602180f283cb096c97c41dd83ca15ec0ee54098ba2171c10d540783c250169e48822a8070d0c8eb54018a4a17ec30784ab27fa1edc3dc88b7112e212443585030aee18729ffc57b0af20ee22b5c54f0ad54ff6068851f02793ca62a78f2890db21b4437882727e94fee0c481fd0435302e2d88c0aa7ef071430c8241046e07e40fa810b27ed4fe63458768a52745f415e9292a7ef06849e153f5868610c29f9c28307714fc629b9294a7df0ce445e87f9912e1fe29f6c19304354ef630a93bc8adf153c2b753eb837a10ac995935ea75718541a38101275610b29f4d36110414a36309928ca6db184c9b641a5835a069401553e78c320744109823ea7cb08145fe53e3895e17c2604c5ed09f50f0e30785f90eda30221e0c3c10b4e0f0a9f0c7d310de22c2946d28d04494f7e2de81f4a6eb18649ba53dd844a4cac21753db8a16047a9ecd31908594f5e04e92a2a79f081460153c3812e024401553858b8207d29b7c8ad1029201645b880490af22dc42b858aa65b4cb49d65345a71610ba99cc5d126f120a64158828a56722f4425c89710953ce603f81e29817064c0f0497f8c2a25fa604c785270a187a1aac35503f515be0d5856e980f0d8c1d44c05871a077a600c5530be12ffe29d851497fb064410d4b3d8cd609e256cc1ff0eda086c79c934494ef086c79c88b492ff1db49e1927e915716cc296861c84ef2cf4605827712fe2ffc53b88ab15b22eae1e893c094ef302c4bf8bff27ae2cf2455cc090bf6170c605861311561db49bc936b116a0f2c45b8bfd10ca29dc9408c05180e06ac9da497f967a2eac6008205181625fc56c861325663024960c5fb26dd4ace6058c038ee626025d5c97f04ee091c4bf8ad90eb2302c0e8841b078a0d8c5fe83d715b24f6459e497f8eb22cf460588ab12fe170c0e4876918062eac0ff876d0c0e4d1c9a288b7103e1f34215821b03120e340fb8bfd25820d8c20a92b307591f5e40f8827116e21bc3eb886d2671300e3ac88ab0b861da40e48b3d1816184c4bf8c090bf61db435686a3180616cc30f93cf180208144c053cf8c32106c10983c9106208fa13bcb3d04ee2ffc9e78ad907a2302c9ecd3a518114f3e13b8bff167a302c9e793d797561f7694387dd10de22fc9e9c76d26f14f3e2e1827717fe302c0e281f50eda4de49b588b5079622dc5fe88650356301c9408c0884ef2cf460586130eda181c13b8bab03fe4d1445b87cd10ca086c0c4933f27a62b6213bcb3d0c0e302c3b686130c3207449e78c01082a08146d5827715b226049e9d36f1811260630993d284ef074430c8759115625fc4c085c3251e07d43b485a9008a1a24247806704ee11dc05181a1022600ac1088236a7ab4dbc0de8871044a1f7e41587de84ef22ac4bf827717f94f4e432886d116e) (q (ReplayFast.packedGroup 6 0x4d6c2af55a98fca1ec2457c5b10bfe1ceca818853115e4ddaad3c6d30f015686ad095a92b4e468aad4c2db05ce3e32ad3c2e11f29568689695a12235569616d82e9237d568e17191eaab430b747be5483801e520aacfc0512b3b19d413f559b80a64b62344c5c70c3d1a1e34486870b5156662fa855eab2f1d4cabed57d0c395656089823683c306fc0f05593888650eaa32d4652585564618181e4ab1f0b34326480b90162302ac6c2050c0e0872ac5c46b0a6e1292ac4c1c12b0f22ac2155585832222b2ac1c80311221b52ac0c1c1272555fe9e48c0aaafb1e1443241b98fa620620d9c1b9002606caabdc193115955e62df86ad093955de2a0816caaeb22c43e9888aaae720fc3e640cb81a2032c222800d906e0032ab8c04d01e5130e261883eaadf02fc015479d90ee1e7203bc87d00ee0032ab6c76d26b955ae0b484f4a667064c30081ff26664b02ab4d29d2581559e05c82d2aacb53b443255638a66144aa3ec06528f9558602492d884470424111555f810204faaaec5f50c39556e9ab9280aab31d4c1e155578d0a199c32653398d96031416948098416089a403c809100e4cec45d9338aaab082c3b99348aaa719b4aa8c6bb0c99553e9678444aa9b040c111554b84f6003c148461b80fa186aaa4c8370fd5551e337845caa8b084408a8236aa8707fc112554188ee16a2a9fc121044d54f633984589037206c459553b896613eaa9cd46d253a187aa9bd3a70c3d54d60e380a2aa6702d40795531839207e2a97c46b0a1d54b69aa8bfeaa57219ca5bc7cf26c252da269c5cd09a554a69d38620aa4f12ac41f55258eaa1cba22dc04f08b5548e2d381f4aa4317b427c53b7a76e1222a62c5f50b5a149c22194c4a99353242af551f88be19bc27c551d80d60a52978c85b25e1546e359883eaa330dbc39755178b2216940fb55158b8607daa89c67725b121ae425886aaa2307140fc550f8a3a5272a86c4410ae1542e2259350aa13013c22e54e5a9ca22f2a83d2b30f15536629b94d8aa0b20ec24255038bfe065439d855eaa03018405054ff90961f6a054c0690151504e3989412a9fb012402184f6a9f7173c26854f9809603ca428c85103b953d6424937f29e953de3ad83670e5d53d628094f38b9a1e2aa78c5d1287d53be228849ea9db04849bf9339a67249faa75c64d29d312d4378850ea9cf0d8c9f3840708061ddc99454e590961412a71c213047d538601081aea9630734a5854df817e4afaa6ed4d126f1536e3768788a8ab1cc4a2a54d988d61442a6bc4b309e953562328502a9a7012422d4f43896217c20e9c1d31e85534645f94cfa67608a2a66c1bd03fe088a950d2a10ab5532e43281210445532635088670c3d531e28392b30f0d5316a1d86a110ce1872a61c841117d53060bf8236a97f072c01554bd8eda50faa5dc23d297308dc109841ea96f50243bf54b5915e1dfaa59c6950ed152c61b28186a95f19cc22e54ad895e143aa55c4ab0a0552a62e78502a94f072c0c354a58d1e0a5242cc79910b1528e334845ca943181c9bb549f80aa19dc13f549d89561402a4dd3a9276206b422e54878ed2110434a8482899f133c2e68780a8e34ea49f9c05308b94dee9bd80dca79b12bc28853bf83fe516a9cfc66908b14dee3c887b0a6b31d643b4535188d6127230dc3d30c354c9e0528045009215c2982c045009215b2980c1d325fb019c2d452f788a64ea2963c2ab21c54ac615990c2a55706242b84f43839a00aa327c3810c9d1eb621a87ac9dc71844a434bff8b7a51c25fec65b26012b662fc9358916f181c56c48ad8c1e4f32455c60f277d229e30a939e914b18049bd47d78c1e1f5a450c3812609225e30c92aa912b1d4c9f948938bea4d42445c60717f9221e30b8bfe90f7183c45542698cc609a243cc25b1dc521d632d932690e7096c7a1486f85424ac2431c25525ed218612d92fc85a30964168482b849e4b1a113c615044d188e307862286bf09541af435d84aa0d721b0c25506c10d6e12a835a8593094c1644445886a1112223c435088d112621a844884cf093c133426d849e09b2281c6110a05157e2a4855e8ab715242ad45618a921582310c60f0c41088e30a82228453185411447878c261e1a3c5c6130f15142630885088a0f184428345018c221402282c6110a0909ae127826a84cb093c132481b9056206a420c86f10811f4e43787d28f2322843c847a791421e9a421c8a7108520be453882e8fc7229c3f1485f914e222a3fbc8970fed1ee644b87b8907322b441c4845915a211241fc8b7107d05ee45b817a902722dc409481d903a221a41bc81d106d11a64318468909f218c42747a990c61ea2408c89510211f0644a87c090b7229442d47bd914a1ef23c6c8a50f19217645288928c6b21e431a485b90e618d242cc87b0c69210e43a86348ba721842e9484190be174a41fc85b0ba520e642e85d28b1721642c544ad908612b23dec83f09591e7642084ac88d320e4234417b8f7a05ea006c79d00191e563ca800c8f231e4400654998cfa0a261288288844b1854112461d8c1e18722b5c5b90c1215aaa4bc1c504711e263098788a8931704a24479b807e1e6a994c25b265120c612c88309e2f096c78b441784ba105a957c25b255d4a4612d929084ff095c13f427d84ae09f222cc43b08b1117e21d845e8e5f) (ReplayFast.packedGroup 6 0x35ba6c6c6170c323632690c125023d33fe69a8d1919fe0c0c69f8cdf0c2e186495a8d210656345c05f95c499ff34d468c833b132a0c8c05c8cfeacd7197434c4dfb8c2e1864ae24cff8c2e18647458cff2cd237ec1958d5b2b8b01840914d359a3234d4ae2832d065e356c30b8619023e0514b248d98ab8b34646f78d3484cf195c33d95c504cd599e33d869a9bdf185c30c8329065a0cbc6f78d512cbb01ac05a81229d73049407a4d3d8ad2566a69acd190676265418c832d065e3484b248d169a3337a44ca82d906f616742cf85a10c32163c71a8d190fc21fac97088911d720bdc17a8d3d1a621974b2e8d212cd234fc358842507760e941d38d3d0bbe175438d86d51a6e13e4263889f1a69597617a86192cba345c02f83371a7e595c69c9499075e1092b2ec6170c323b061a7811e9d7338d430b86191d5a34cc70c87071d420cd4b338d5e9d5b1864b2e84249b1b050c08f4d4180ca00aa68cc24f05b209a41328267006600f432b86610cba3ae46c6830f1a6a337c68c966b1a8136366888d8d1d823ab4b35c5692c653ae675c830f1a71599e0a3811eacbb59742114de9932a37a468f8dcd0c323654124815d028a373c1938d489bd3265468f82f51b9e599cb248d492cd20cbc6f456698c2e596ab33c2f50c2e1864b338d49023e05146ca56679b920cac6e7565b8d8e596ab2bc6170d8e1a1437a564f817e4a424cac99505f60be46974995acae34bcb3396572c9e09c413782570bc6177c2d086190baa163c1898391073e0e7412382491a7a061c9d8809d0122052c0b2845f018e34dc27c8d350056131c4ca5667ac9e168430c858f2cce0e74b325667acae34bab32c1f7048d595e18883072cae38d2b30c6210c461714b365657ac9e595cb3096652ccd59762f185e12cb95996b34966b06221864b37966501de0922b32c6170bc617842cf858f2cca2a04b2885f72ce215143568769073255542058a7cace3185c30c811f1ac559be30b8a83028a356ab36c5770a0559962ce858f02ae057c0a28d630a421474b328c2cacd3185c61f8a8902be03bc0a29669187559ae30b8619176e29a40af80ef028a2ed4b34c51d1ac5599eb3096572c9e185c2ce858f187a2a1c0ab815f01de051461c8d630a3630c4b32c6ad09495986b30964eacc704941245661824a597e30c8248ac371d1cb0d555d8b5a5572b2ec3630815595e1939656acb71a3c37a5659898e30b2b2bc3111c2959561958deeaca7018408d56518c2e2a1c541851d1501593e68e82fb060e36746d083291b86368419383251a8a3664b26c68f1061592e01c8264ac93185c30c80bf00d6048a927d24f1cd638c41578dd6a4e30e248b2524fa49e39041598dcea49f0aac15c8de2a2cf455c92782af23c10ed68b3838b24e10ece1da85890765591e15782b51e3159162df85c301494b2632e964125921b52b21c67b0cae5714b20c03924ed1896312862b0da958fe044963d906e1eaab1dc6ed0f0d58e623285210a05482e3938374a07f40fc83491510706482a82ec38906fe44a281fd03f20ba0e248a1503f86fa0dfc81f563780c6079cb0756358de611c428744538c1212bc29986dd08a613cab19c4970cd2012422f561b8b8606ac9da961b0ae158c62d985210c3958be197833722f558b62d98622ac5714ec1a7871ca9eb16cc23285210dda188ca7a8864ac5315dc2c3861d26ae0892b13c8bd117e212c9d385010aee1872b12c5bd012e06a40f956238bf658869c6861eac3f3e5489682ed23d55876a4a82d701720c8a791c71f1e45586e3ac81c92c331da40fb9617809219a424b845cac2b0bec02680faa423055c0b284f49e1348448a99113054a3c22908d21105320ac478952119e560a6c8c54f0b9e160abc15182bb1df93c2e90882b5053a3c2a908d2111dfd584e8af8fb705ce47a2b08cef7214a0a6c848560f808a0292b06d60d2bf63e341718f7cabf70b94afd560d9f72458417091beac17004401081b0ac13003c00d81b0ac0f009400b80faa2b3478c8ac82e924b15816338827aac071eec438560181a20502affc67504f157f68ae8fb505ce479aafdc2ed223557e602684fca31f46048c78387208557de3e78218abeb1b1ca4a55f385c640ca908c2a92211427eab493e4a0c30a0c84f5057804206da81cd05720c2452c1c69038a0c30e2c1c49060a0af484482b838f227957c63388278aa3b012c0db421f8d1e547210cc2190b92087aaf7c5052bdb171430e55eb83123ca2af4c5f70c394eee2fb93baabcf045c08a802aabcb013c05a80f4abc7221434d55e180a201542b65565aaca187aaefc5b92b1557769d493b100a606baaedc5db0bba1022aecc54325e5575e3f78294abab4a24ae9823f112e17b42398510aba716940e785112ba312dc01555cf8a2a144c2d285ed047d3ca62dc8f28ab9b0cac85355cb8096013c2b6545fab7a517c954d5bd047a08ec0e792a8ab9302d408e55c78b6a187a1b9c63b06e5571634d95c3903a1faaae0c5eb09e556fe109823aaab716542d284a2a4ff556c93f411188e6044428855bd841e072c11c55bb8e76224aa64c5f5299156e6aa48444a94f083ca5340cb819a032aadbc69b011256d63d48884ab6706fcac248ad837e22b2ad8c04301e956be28e95ad89561412a5fc1cf297d56ae3768fd2a69718040df934aa6b7)))) (q (q (ReplayFast.packedGroup 6 0x5e42ef859d0baa163c71c8dc9074e0bdc17a834f0e361c5c3a387410e8a13e4acd8e25093a0a2c7598eb79d6e0af41588de29d6f34341598ce89d6701140514eb18b42167c1e3966902f23ac4b2f8e39069e372271cc25b0bc2167c2c78271074653dc71c4eb18b4218642c783a507520bf4178965f0ec6091c754c71d02ca07da6fbc68b1c4937c66738e7b1b7537269278dc91bee38c414c82b11be137269278dcf1bae0a7c15b8dc91cf633a26fbc29705560ab46fb8e7b19f537c69278df11cf633d2753c06505213a46147828d0d1601946864e2980ca0a326f7cdef1c5139ee0328d518d160a424c5c3291b85249609388a380b60212306c92527862962181c125048905e60bc88a3060603244c58d5106321834722c61907ee108a6a8c8a31aa23ab41a78e449aa335441a7965e9aa30bdc4c5830305b236546a887071b8535466df86b11aa13916b2f8dae9bf71db466ec5f909561474390d6270f0d05e60bc899b0c1b228c73b44c3ab5203620bccdfb0986167c2d081790789130e1d7830313160b641bd86191ba6592c3f38811048e07541ed8e4a82f3186421183dd11463ab41d78dfb13160c0c16c837b0c1a167c2d083a5074e0f1c0c496492cbe04946ed8cdd1ab600e4b2580ad0fc21fa43e592d106ba0d6c06e80d90e4205e425e86050436227c3e684c31cf5387e35892c89bf7228c6d64d518e364b242658db693371864212498b9aa2228c2f185e113163ab4204498b9bf635441378257114618642ea858f0596387c71f839706d20d8c9d88dad048e092472281d5024a00ac678898b13464e1c4cd4e458b4218642c78247049202440fb4e3f8bc617842cf85a10c32101c1e384249c3f17846fd8d51059a09c412b859f0b1e387c3978e39a7f23896148801f0c99387e2cf858f06c64fe41474dfb9aa2228c2f185e10b3e168430c83990816101c1788425078e5924b348e8b1c6a0cbc6ad4d51914633b473b4d4d8bea5552698c8650242265608482269147103c4518995073a185c2d086190b1e108c08f8daf048e34460a581f69147265420783030192178c2ef825705f20e441cf839d018e186468888a3164e2d0c68ccb4f04161dcc2fc93489a23167c2d086191776311461493c51846108c1e248a38baa163c9d886191a222ef45d888a3177134462d085e3030e07fc2fd94230fae10b471f8cf119ff1db49a44cf18b42163c5448aeb134e4f0c0fb4995932a103c30c84231bbd265618180c905b20dec12f80392c961fa43d48cf11a2233fc68c831d0d9e26546a68d529a3333fc6888cf106f60b64181964b0fd21ea496880390c2e18641868d19015e0d3c1248d4500b6049c04480dd08f212f42a296511b6d346616c86171c4a3544056805b024e037404484bd099611e470f834f0a8933fe30b86191d823444181825f081e032418e8d1919fe34c2688c40f05e6344468c4d4d8c32016c093808503aa091c6d04d11881e18642118d111d424a44b3480bf1bfe0cac6af4d11865e0cb46af96491bfd33c6181840f1a2233c405580ad0c32108c6fd8d5e9a2318642118d0099e30c0c064825f1a221b3c01c837b05b2592c3f492d1081e3914678831d1a9a186471c80bf08463a9c25e84cb099a3a547488493081e18642118e912c2e595a71fc6191c7d3a9e30c80dd1c7f049409482491a8938e61bd964b0fd24b4401c86170c3238e406e812502520924b298d449c7312f426584cd1c723a9cb0b80491d6638fc23c845d0c720b5a71fd64325223ada71cc4cd097a38e423c849909263aa4b2192911d6138e630b86190a8a053c21192911abe0cbc7504d4d860600e41bd82d92c961fa49688d11081e391467886170b3a167c2d0858f19ea551c6a684bd0996133471f8e39092615140b28da0acaf167c2c7801108ba595633987689a9b18646a680dcaa8f02ac0568dfb1aa533c61798cf11b1a3672722c6cf04be032430c82bf063a108c6808d351abe0cc419a8dff1d4238660328de98d1e0a4269ac6170c32053408f4d11932a34d47228d111b7e363630c8163049134d618189951a6a02bc1bd82d92c961fa496880390b3a167c2d086190b1e0c3467a8d8d01ba12f46d082470492025c04e81651c7e1324aa38e389b1b18646a6c1250492368269acd3506020c347064d359c8a0bcc7124995881e33fc6988619132934c630c83010846386267fc30319fe032412f833b057e0c7419486171d420c9495a8dfe99ff103c676499588463a72181c303081e16742cf85a10c32163c67f89950606103c1858d199c6e33b630c8422932b0c0c2078ced132a186421186170c32386419383251abe59746ff4cff884634c2676c2ff132b18642118d32860737a44ca82d906f6185c68c833b1a6a33b401982650fd6207467f8303064634fc36086f71a72195c37a86fb0cf2363469b43039a3234d46768de9132a33fc1818d4cab8b017414443038d8e185c37a86792cae02e4948966906f60b6401982650fd620741814d8d89021a6a181c3030b3e168430c8d8d084a0fdc1e34d8d9d3a59ac74c4d4d9a6a3a2a67fc33b06360c6430b86191a9a02d4091811f00d605146cc83251b3933b669a8d190676265430b861919fe0c6c18c8d4d016a36340918cf100d60c946764d4d8c2e38a495a95c51aa20c946a655c5864e5952714ce29064e) (ReplayFast.packedGroup 6 0x33ea4cdcd7512ba05e42f085df0b3e17542c78daf0ed2339c38a86ff0d521ab43518dc904ee266c17b8c5b0726012c0d5872f08be13ccb0380fb004602e46ddc6cd0c9936be6ba895d02f20e7c1d08763249e316c13b82f7133535d64ae837b0e261c1c38b8e99073e0e8462d82f71b4e36546df8dbb1aea370c32e82b3007a368633d8e649b330fac6d74d6b82b251f26b3c065013d33d667a8e249ac718fc1694d05890211ec6824d5f867e09da68ec619084634726abc2db1bb535267438e3505d2376a69fd24f009a09ec33a959a9a670134b024d278c7209ea68ecea11ced345e0ae824899f733ec6ca4d1181720b3a67dcda105b63672673c66b19c7013413d4c5b8b4218642c78e4103e92a360ab824894d74d14940499b9b2a36fc1748da0931701940b5495d92ba262c5358c5b1336354c6ad82e705d635246b5839f18c1266e62d8a6b1336262c5468ce298c3167c2c78c6099c739dc2cf858f1c6e0b9c1758ddf1d3a0e7c630c70b0ed12a360bc85e30bc218646308a8d1d5a38fc7304a8d8b4218642c78a8c98b729ac4cd898b12ba05e42d086190b1e345c6978d3318c22a361ce82471a220922535ca8d133618645358248951b266c4ae8dcc9337262c0bc8d1d18b636845468dac931725744c58d451b5e266c6d08ce31be23662671c17904ed266e6d381790b3e168430c8ced084a34d41b183c719ce4cdc6dd82bd04ed262e30b86191316349c4c5895d1abe345c4cd8d490e263a6438d8d6b0ec61c1c6b184cb19f6387c6b7498b99c6257469f8d531ace355c0bc8619048e262c7608d489acf354c6ab81791ace0ae413b4d3f8c2e186469f814b023d34fe0bc85a10c32163c12381f7073a34fa671c95d19c6356c7568e611cee178c2f086191b9e38fe1cb8ced0816592472284249b9f3ab40bc8d3e99c7597c4ae817902a2058c6af8d5719c6266c6a482b104ed3736b2f81511ab5349e0a8811e9a4b1a2c1474d1f8e3e0d82630cd1f18c234946e782dd15163732692c2e705c22a2c7064d1f9a4e347c16d8d2f151634926f1c425080d34e66978c6198c2376a678c2af1d29130e01c84c299bf00641694c6185ce38d24cdc5e30bc2266cb2f81631cc20e5c676840b25ba38fa4cdc5a10c32163c1ce8d38931705e42d0858f073a3aa40fb495d9316167c2c78cdf1336378c4ae924f12c30e7c3b4495d81fe262c630899b1bc6186412381d5049204942f185df0b3e16842c78ea107d20fac06387690e620e840fb818719e2551c9b4896112ba4f0aaa3c9a3133e4f0a678c9a519e13a860bc84149bc7262c6308619133603fc66f8de31d4205e4754842307d24fe63b183aa9d5319ac75b4ea18c3207ac1234de3acbe1c540b6499b9316337c63080ff1336378c385867102f23adc2cf858f1cc20e8c3b44e618b4218642c796649bc7262c7308cdf1a5e05e46ed8e3505ce3b024cdcd2f1d42597c0bc899b27f2597c2cf85a10c32163cacd839907460f1c21082471b1a3aa24cdd65f02f2168430c858f13360eec9fc95470e3a05946f1959b8b3e163c3b455478c32363421153f98e2a19ac0b68eb7808e09ea750cd2b02f2372413b4d8d8bc2178c20596691c7d34fe67482769a6f0d8c2124cdf99be168430c858f0e263a6438b8d37074234e61238d8d03ed33ee0bc8cfb02c60d4269bc1792cbe058caa38d3719f73adc67d8dd69a6f09dc695cddb05da3a1a66fc6170b3a163c695871b0e0e1c5c69b8d3f1a7213fcb2f816319be129415e8481185d399634c95c304d531866308d3290bb217443f4c61a7f205e471b8e7718c20e7c7328ddf1d2b0b9c13b4e6b9cd61fa2630c6170bbe167c2ea858f0ed21c5438586ff1d2a13e474e8ea105d6132c27f8c60a7f34fe4b2f4e6b8f52021267dccfb056a39aaab0c0890f521fa2aa3c5a10c32163c6f153f994d639da6f1c3a32cc929ae0b185a10c32163cb3283a11d31262e68e898b14d6316e6d78de31b5929ae535898b01fe05e42ef85d50e361c4c74c8c5b02d613e43a287472ac1262e07f8a6b02de36840bc8dad1b5e10541f5870513163672760c2ab04ed3a662cf858f1b671c5c3b44a6b9a3a36b46d98da11d3229ac095871b1b6d3a6668e8dad1b6636846d78de382f210541f587131b3a0b946df4db382f204a45358a8d85ba36746d78a8b87d61052535c1790c3229ac5468a5b151634360ff85fb19fd316e6d98d1d0bbe16742ea858f0e2e1c4c38d8dbb093a36fc27d8db708f6133462d4cf599ea34341568de299eb0abc74c4ce99d8233a46e782b119e933a615b82ab19d13b067188dd7055a33ea732ce650556377a261c4c304d93ab60a5965e9c8309240ab81f69b3336646d04e259b9e33d415a8e409bff1a2c14a4d0187760eaa145c68b00ca0a520bcc1790b3e168430c828b081e108c7328e25060a37fc6ef8d01079138962cf85a11b9238941c883c49be3369c15c82b71be139162cf85a107920f1c7228eac9d330aec6744d0185660ac474c8e7b1a0137fe7328ddf05320acc1588dfe9d631a3c1474d999b320a7c6d34e9180d60a32145c28b1ced38e635886d49c4b38dc732829f056e0ae46ffce911bfd0bde30c824685173ab430c8423059a10941b181791cc23ac414583a507520bc46d08763057236ea145c619084a108c1b185a10b3e0f1c756825b059a)) (q (ReplayFast.packedGroup 6 0x466ab83c4710b51589e2fb9626ae0b4a742a657038326157ab80c0c904315bfe0c4854cadfb005401381aeadf749ec07d4573a76215cc2dc92f2adf319bc96c56f785c642c2b7ac0330cba09aab79d36d2dc75b8c21556f180a206dab77c44314490f8602983e0addb209c9d3962cadd71f5c21656e983921082a57c56d295e4ec2a87c4652c5a2194424950eadcf54dc41356e5904210c2ad5c1230dea0424ad555238342548a02bc5c10352015aa0ad41527615b8e41087cf28115b86090935e8807097412d8402adbf1b841a78322adbb185c25784532c6a4ab42f88111260d5b6e02581b0adb30cec0b956d78c0e1b4cb6193e10f014f3629a93ccadab115427a56958bfe5a52b69c53f089613d299ac06d26694f562fc93d4ada3018401556cf8a8205cab66c42d286a0872b65c03304d5548e10a9522ad93103c13b551faa3e13d2b63c32907c9116e272845aad8b07049ee489990b62262b61c60501ae087274ec20b1d395b062a084f6ad7f4b4c36a52e582ee4b92b5ec347027d572e2a0816e9033210440c52e5a5ca2002228c06b0231015e22893052b96578402b5389a7120892b5dd2ff09ed5ae622585b92626024c24f56b78896128226bc4d70be15ad62ff9376ad671dc49f4877ead634e2cb5556afa5fe0c72b56d3070be15416a828868ad5717e430f553faa7e207a269c4c50f01034e36980d309a65a6ab54c1091c81133e30184cea75707fc9d556a7885a5a9619383e4a9571474a5556a38e2a47caa45c75d29155a8617d9652ad3f4c140fb569d8cde1162b4dc6032b4d4a6628f9298ad334ab42f85467857e0f9226ad46709a91fde3fb8824ad2f1614a4e5313887a4c4a3d7c7af0f491b463688858ad2b065470656938e620ea269bc40b1a6e1022b48c32b085d11d623a8692ad1f2124284568d8a724a52b45c47300e55a260269646ad0f4534902838320c548e62f28516876b0ed491c56858a2e1c142885683816a5a060308118aa270154a89567f80a209f2b3ec0b5023159ee0c08376acf30a34147967780de1fbab3ac0c505ad59ce36082d4ace3095c12d8318a9471244a51566f8ce209f2b36c6c105ad59ae3928778acd3040c28156658c8e0b5ab2fc061013d597633a830719c5595e1dd8378ac4f12ac28e86ed2c4e1e22af4c51d2bd1594e05c80f6aca30b2c204564b8d9e0c7ab24d2ff0941591e33a827cac8714ec289561588e6145aaf1c61708d63a2a21bc4372bc5581e94d9376ac0b11b434955d184de0c8aad6c6d90c99206e40d83e4aafb1db4abe55a388d60432acfc06501454a86293844325421872acdc2c107c9564e2e88226a7d34fa42165591801e004408c5579a9fe140aaadd3bd0ba24db2269c5c709a5552e16a863904fd551e21e85510b5154e607280eb005552462de81a3292147f638a871123f9548e1b48186a3ef16342cd81f29f2f47cc7cb91f509961c2c8fb41878386061aa81c5932a45537612e8259078d51f62cc855306ee0f1a8f7d1e523de1564828540d8b2250324a4c0610086028a047c949129a00aa046c931125e00aa000c08d0002023aa36c789256656b2a1cc96712d600aa9aec5ed046d17f62fe95929bef09646fb4267855e099a964c2ed25914d6e3029438a68f0704a6e4ad98e762b62985c2b32c8d3c8e1c08f22a4e30e3493847bd85b6568a2a6c5fb28d905ee2a6817a895b10e43de4469887212b221bc43708d1493e0ff934687c319cc1f0504181725852785c04709f93b0605f82ce9d5b16c4a814269849e09a243ac03b10e93a861d1959e9c8b06647224e9d87c620649b7933b1172377a74cd389044d3a5628a851308e65742745c54f2615140629084650a013a0e09086150ee24d7c1058581107d3996a3485d126b9398610982369c8f09040e281f926aa4f0a722c5f50b5a54e2720c4ab2c7138fe2da85b1147538de2d387689c4b0a441e34e1f8a8213d2706c73b26b537c629f8dc29b7f40e4836837d208121be7858dbf10de444c1568f129bdf556c9514ddf8416373ea1f8dcd8b1208921fdc3fb0be12876b0e831a941f287428e8527141d287650e85211419370e21d843d013a170424f4dbf9e163c8489a829b22f936be21d843d2af136662dd856c9b1b170c2a8843d0eb207242d44d5b832a06444a64d579452286c2218a3e821b043425b85108f071f3c9b094090f05354e29b935087c315a422f43df87c217441ef48a58b62229269fc7df1182536a695c5c70ba24f52693c8651a4b4dfcb1d4d1d9bde383472383351aa5228e09688a29a0b117c2794cf59c6a355c70a4c5b9a4a33d2230c04f0cde118261ec4e325e530d6345866b2a9525761cb84068b3b0b3ca4a80111a4d163e08486ed1add0bde6958d2e82f30bdc6d6965f05ee316c68e8e8b12ba05e42ce858f02ae057c0a28e7f1ab613fc69f8c35094a1c2c0bc895d02ae057c2ce858f05ee316c73f81451ab6347474584ff1a7e30d42528ce71a9209da61ac617187a09dc6178d050a4e4b3461a84ef1a9134fe6748ce71a7d341630b85df0baa30f461785271a0a30d4279870b1d05347617b8c5b1a3a25740bc8d8d0dfe1be469f959b04ee0e646a44d7584ba096c2054cfb8172564262dc95d02ba597a4cdce1505c63a1a17bcd1d12ba05e46ba899b18c21c2c1cf83a1249e316c13b82f71b32) (q (ReplayFast.packedGroup 6 0x2a1455197df868616ccbeed6e7085954de2bc953691331db42fc85b50c3e0f0c432886710e21d443a6937f26c220a43c387810efe10ac374865907ae226439e57db8e62518abeccaad0eda4dac1e78a84afaf161428457d5a94206241a9873107555a96090881310135a9440457d39e861932be8c31f073a0c729c0c75927015f3e3a996f2af9b1dccbe157cb80e20a42be4c2bf06395f1e2fc85b52dce4e62be2c50710c91a2640f86890fae4dfca78c57929e15f0e1e8936aa887510cac98864ae5b0f5c2da972d085526063c48980ad8b0f2cb6257c1a6c25d1236ec6dd0c9945ae2d9846522d55efe07480f1005536ee2a885530bca179c6dd57bda05243d41c690dcaf7719a422f57b9898e11f422257b7892211623cbc5590f2e4c42bdac4ff0a5d5ece0e485c12915573635a82c8a19f1a2c86754b98dc213da3cfc79f0e79433e149829500de16a27e9d4b908493f0e7e190cf2b9a3f4a7e1cfc3065e0cdc84c4fc39f8e0cb47e157b18032004405157afa18a0a5c84e57ad82563d82bd5c0190022027abd4c17703355e9e38f835eaf4b195c135579587625e52bd1c29904d507861e881e09e7316dc79c53138b824c4c0158095093d5e2e089853b2f155e8603095c8829f053cb14c20f046d214642885fcaaf3042411396292af15e7e0e38241021e08daa6bc09d0b8218242258f290a7e015c24f81a32626039ca6b553583ea54d40f8579d8622339ab8dc19b2e36112293cc39b24f15e6e00d802102395e6626692c88beb17d42fb85fb1731532e0ff94cb0c415db639d976caf2f1f3c433862098b7316cb3c561fa5fe09f433584a2a5634ac4b0f4d5f8686357abcad2e10f965714316835eac7b195423f80012c7a1112bc9d66f063e13f2bc8c0472f1f19ac13e578d8aaa153c0db578b838a4d5411b8171041e4f0ab3fc3a32cfd5e2602d802f024e0222bbbc6630fc620bcbbb826aa58f02fc16b52158a4a53fa7bed2c71ef925761ce895c8adf16f42b746c98d920b528b2d21522ca0df491b4db79b6a36dc2f85213a4660ec490947858eda07fc9c4842d0b121e12283c84926fe141abb1c5ff2ec50ce61418338ad2f4dfc42486ed2d2e1e2a95fd2bf2eeb0064148554b87220be41f8977506ee0084aa55787a256454c151910cac3f420c84382b9212140ee81d838722ad4b1e963961f05ce3ee2963c2ed05d23e527bed1611efa587a958d2b1055e4b1a958d2b121955e163f7954087731d4c1dc57838d9252529a8c191114d14c62989350af0317dc2958620a86312ac28f81050a0a50c49fe577f82fe06babbec54f0aa61d2209fc52d027d141e28385050b0a53cabbdc5a5046d5de6196842eaa0f08a411385870b12173c2e895070a115dde0ca8446aeeb004c00883f105f20b54323c64706ed1eb632d84cd0f595dce0178651099a5dc623f8444aedf0eec10f576d840a50b2bb5d3d927a54fde9fb820f1c8d5da62bc934eaecf1b0499457658bf6187abb1c193114d5d860e4875929b95d56b2a81f6ae470f2c213544384161dcca218622ae1b4dfc0909754aceb08a4113857b2e19557e1a6955eabdf1f6caf7884b0aee141aa7fc5f90c4152a629294a910ca53fa97bc7430b764bdaaccc5ad2b31085610a9722aa331d6ca8c45fd8b5e17f24a4c14312914c3e3659674a5db0eec1fb92ed261e0b5a327c03b0c9d1836490860c8f5b00ec3d647838c0e1e0a67fc5f919fd574e0e595d297fb094c5fe575f89621b32b03c5f92c0e5aaaba8c3992cd31c9c3a4559384164dfc09087731b9d22ae37688aaa7270484ac99392a9ff040c29297510c4617242e28577044e53fcb34575d817e1142ac9c1012b255d6ea76974aaeb31aa43b45655ac660124b2a845eaeaf1494a545755844e08a42e88582aea714b4b1655898b665622ba8c5250c4252a4432574f8ed257b638a870b09ed331e2d985ad198d3b8e353846d0939373629281030b6621ec23288652bda212477147858f0a207a455c8650f1304849bf87870f1217446e64689903e209c455937f274e1a242c1574d8eda0f2c9b55393a6fe04842c193929efb0bac7be574b90ca1882ba4c3e907915d1e3368748ae8b1db43c04c05980a078a7a7cf4f02663feaba1c5550aa60dd2ba0c3cf085d5cfe3b6963b299e22fc2bd93a72d55533ea67963aae7b16d41e89588a99f22fc08494ceae771bb4b9cc76d0f0d2256435850287a70f4c44a5615895e5852b9bd3a72676571c2e4945aa8ef16fca3b57358b764ed2b99c6ad094154a6a9488bea953212409081030452089c2c394a8ae6306f4114572f8b6a5aaab4bc51d2d2d5cb69c58622ab4714e4ad146ab8d565cb2b50c04d2d415cb6352864cae5712cc06357298dc213e427b84b12cea4bfc1905727867e10b2b8bd717117d5c962fc92c2ae470db40c35721895e144ab8fc5f92d565c7694d8780ae371f044195719895e14cc27c5717a74e188aab1c4af2ac55a662a78617095e14ccb1a9698a7c7185c9f1456d88aa15b2039c5a300e55c564178880ae2702042445711895e14c4a97413f80fe04faaf6c7db0242212c43295ed0a05300630b963518015c3e7948aa4ad33114cb4c4c018c9a4ab4600570d8b921872af7c7db0242212c43295eeae1714f4252570988e2221aa82c5cd0a0145ae29095052c613cf679e916b0536) (ReplayFast.packedGroup 6 0xa2c1df840d082957ce7e282e305da3d7c20e8ee900860b6417490ab02b203cc1bd825f30c61974159826b0fd6207434f84792f6103de7e2837b04be618c171841d1dd20bb47af82e92156197436782d9031258fc3f5881d01ee4404159986708f257cc34d586782b2010ca9ad7b101e503de32e82e305d242ac1768f5f083a3ba412f98631f8a0decb1f87e9106a056402186cf01ee61942e19534b0cb0b8c20e8ee90cba097c3678479092e1264c3290b7098e111207bc04305b2029cbd58479092e03dcc3284bd088958fe0ac804304d65e8c159909721720a2c0328d6b0392028c24d81f4abe719e433e8ea7212d3f1616c86cf08325bda20ec2e305da3d7c17490ab0cba1b3c12f82d900ea00cc20e986530c60ac4af998672042012cb1f90b72f7211f441a8fc50fd203e4079826b004212cc1c581b709e6159c85f563f8096058407c80f3097a139c01081b7035e155c2de844903f24ea441a81c90fd2482c135837d215957ce12f986305621b3c20e986500660b8c1768f5f05d242ac32e837b2dea1fa441a97b9216e0584af990150e3242e2af9c2d9254712f407c4fc5824a051c0b08fc5216e016cb1f97b8883b1b3c171986f30d21074af981d9215d42ce0bb8d1e883b0b6436796f705d20b8c1768f5f30de61a4027803300ea42ac32e987104d61f843f3889d083a42fc1d092a2883b1f2c0ea986d072642b438f986b0aae06c4010817502fe05f407997a706c2446c1d783dd083a42cac36c1d5036606bc2ab8181215a61ae38f873cb0d30b8c1768f5f009e00cc03a82e92156197436782d930da4084c35987104d61fa43d49869010961c61bd92a3220e0e2c85752a3809e15a41f081b70366070c951586d85c60bb47af82e921561974c36837b30cd61b6027803305b261b4135586f856242bac36c7e90f5261a4042986b824a013c07c953309ca3f1409790b6b0d3016c7e28243816a090ac33c25f30c607641c482b1031201d40f88adab0cb43f48465863a10e0b8c857586185b257fac2fc8370f56022ac2ec7ab103a1a6ac28d8511ecd441e85f82e3220d616e6cd82e31b7943f687e82e3216957ceaf99020a20342e41719100adef5bdc878577791022214bbb87a9011561662ab873cb0af408485690af30ab15644508874b0a713342ac8b16b0a343c417290b0b09f613c7af82db1eb5613e17382dd210161361c690c2b0975c5434f584985b203e2acec2d9217603e47b750cd873e567285dd0bb05d60b9485550bba1760b748664f6f9ec23dbc16f8f5eae830d34ba0584787ae5612c22c1ff0bf65baac21c3430859610696880dcb07f4b342b854e98d5a11ac6a995e329d2113c9e353e1a7c251aa946c5810afe4a326efc8b90fb21dcc6ef55498cc6111caa48268b07b4264841829b1dd560ee2bc81e280f701ac08e407780f601dabe4c6cf2f9160e61268249038a538ac1bd4bf0b514e261059388b06b4ffc2af54c78dda531abe2d7c52ab95f5e2e697d6b067580caaf56edadda10bab58d6b10859569e30395a6a9e758c4376886510924dfca798500a877064ca1d549daad24e8a959d2b3293960c60de81ff25195b0eb6185d12d355c0e3009702a96b214c2e894b4b05f112c24e582d83220f5cc1682190fa21f3c9e4882103ba04e4218582d826e04d4a02c431280a0772c15c5bb275160a60c498278e8e5cd2c12c1890e625cd2c11c52329a94a6630280d1253134962158d25103d55ce30986010a920814a2c87732ae560863b696969e83181c0ff87852fe2493cc0c8129071a3d04113581f8242550a9b8c7cd0f9e4dfc43393708473084c0e28241047160760e282411cc1606e2e193f6b03307fc10e87cd02424dfcc0bd5430b1252f2c0ac7470add053e0e2824126aa053c9e15813825210b2c08c34325e9603e16090b0b01b0d0c1ed56d3826610c2b5cc41f21d151e62df947894a317dc28e8a50834b60342f685dd0a7e3ca4b6994d702fe5dfc07396b9034960362f685dd0a7e113407684f4b0171f3c9d157718b7e1292b3fd14f230e0a5c8eb55e589ca5792888c6752cfd0f0612e82590781405632a97708017002c00383b106be18b41445013a02644441548f3ca027097c15a8f3c9db7405476d847f20256026304844b09e54bd61c092f4b00f070c0d09366b00b0f64428c19301062142a29d4530c3d600e9c692c0b0030df491457ff84ba096c20657fd8aa60ddabfdc0651d655fe6060811cafef20dc3d58086afeb071c97e57f3afe6420a88ac2e522295fce85582e11ec15b2e33096caafe307fc3b6936d2fdf16249de538388364e0aad2c5bb08bd446e0ae8147046d1ef688d95a50f7a468a88dd12d22c20b7c88d54c1838a07e4723814d298151d61088236a46f48dc8315205a40a0e041c5913ea40b45341c29204a46f51d491b565180564c1cb2857ed8de254babf5c3cb266159262a186ad2c9221baa34c1ff28d2509cb70c57b2dc21f32a13c601284d5fa62f29478a5eb0f6c97a97a6afcf0c1478554e58cba0bb4b20478b8dda0414a72878aafcb1d641e257e38b6a0f0abf0c1c907895f6699f9493008a06daacdc6370d162ab63a48768955706dc0fb4aa38ee2566a542c77103f52946376872189561c8246ec3cb0855236ebec8a9915562ab4768873111ba236c44c8a510bf21d642e187690d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x617cbdc400d807e03dc0f690910516055427e82d908320e4c1d0909506f60b6416f908305ca3d6c02582431f82016c00690850e3e02cc07c80f301761c6402d80350cb61104367908f09e611f409797b90c1220dc0d887ab03aa021a059c04b006a196c0928161211e11f4bdc8833106e22743d5808703aa61640d8400d806a196c21a8253004205d4079814702c23f0484780b300b60034bdc41ed82aa00fc27e828b05ca0d647b681ed086f0e7498141ed85b20134866910521c600d481881d9071a07b497490d883db156432d81ec86b3055401a84fd0cb60a2c17282d90cd61e4c1618f651ea62cf40ec837b073e0e447b98f630ab207b2161c2d919cd07b60bb86d32e35055601f84fd05160b9416f82d902aa07b47648ce71ded07b616c8ea9008e432c7b690e3219a5f9c0ac9105073a0e44818843721b1055601f80f721220a2c16f8717210500fe27e844105160b9416f80f705b2055423c847f08f600fc0f690831eb63b9c1ac804b2a6907b60288ea1073a0b0c7b08eeb2192056c07c80f309ce006401080a1036e07b49d442c3873a3a8402897e71d923bd41ac80f901e6139c01081b7035e098e2de93a8807f055423f847905160b9416f80f7007e407476f8f532046011c0ac848e807f03dc145803f02aa11ec84782df0e36420a01fc15508f611fc27e828b05ca0b7c01f826326063d82131d7e70e363bd201fc15508fe11e427e828b05ca0b7c16c839f007e434477d82631ee500fe0aa847f08f20a2c17282df05b200fc77790c31eca098e0238262807f156427e8391007e055423d847f08f2196c14582e5058614147b188a10da61122282c04d06b210dc776848f8146029c0e39366886f156401f865b05b22284951844886b305640b08ef48587156401f815508f611fc32d828b05ca0b7c3678f611dd64324860815b1142567425e844882ab13f414582e505be03dc16c815521063d840269303219a0dec1ce90d10c5a408a0aac4fd051605541ac417b82b201946b58295014607249c2415588821b3c16c815502f60134981965d04f60dec1ce83910c6e0d4416186950cb6110421a825302b2051c0b084a103e210dc1988505052201642478eef21c2409c86980352f7205dc006448f891e40d477d81d9057a2b82247c62d091e3b7a282d01f0c5a42a221bcfd50c5a3ef20bdc4f70a820d420aac2c305ca1ad416f825305b214141a881551eba19f419883331e8a05347648035055205ea0aac1551e8a0cd47b8868f0e12262c14841558d2a11040a681551d9212847b584371ec9141616c80f905b2013413d863726060e7434a844102b2051c0b081f1094203ec00c82910a0a131c6168b1107b23bbc154909a8a0b428c1988fce86b31a54220828b05ca03dc16c8f5b06b20d440ac816130c63b9c84784a1086f0af4b2c4359897a0a2c07b82d905ca3d6c96d8fc1031a04940ac8ee7006a016c80a88370f56022415e9086831b0b641a8417b8cb610d402e869d10fe220444292e110b61e3441787a92b8a152cbdc9015088e022c04481bf06b21d3c26085b1031a04f43db87b9109205ec28285cb086e162a34ec65b0d3913f636780f721126144026828b05be431416c84fd19ce5974877879f205243d41bd82d91bde18b601f865b1ebe1e5c41a862d110a1a5a3cfc2df218a597487a82d9009a09ec31b8ce721de13f41cb90dd21aa1e7c6f7c47908fe098c778479f85be43142478ef10f3e1a7c1538ea721391e7e38f865b086a1ad4129887f10b619ec38390f2891f196c01a82bd30961b4c222428ba15e1e7c85a865b051611e407b90810d9e0b647b790bf2162123c27e827900a2011c33590211dd237bc85c838d057a076456d4f6f85b2618433a848f04f60134c284f5f807e4c42247c48f073a00fc810479f81ee4204253c2d92599126e0bb9794891f0e741cf9021217e126c988428b81ee420436782d9259a42d432d828b217219ac59e8ce704f661447af8051073e133481090bf09361e6a145c0f721020b64145805109fa0e74858428b85163ba407b908105b24b3485a847f006a196c24786cf2042129cc288f5f2ee6126caff879f217d367602e867d05520a223cfd0211dd242bc0f881d9071a2be224dc39f217e156424d44a7a59a42d432d804d2cba13f485f8559262242c424dc391215a2284857448f85163ba407b90810d9e0b6485d90ab1ede0134858979d259a13f485c90b5073a11fc15d9021215e07c40ec8ae0883b1e7c3e2428b81ee420436782d91d5242e4328828b21620b6402390cd217e42ec7b78ea921724b3427e90b506f60e441ce90ad204242bc38f803f0ab222843cb879b08f612f485b815b2b390a2e07b908105b23aa485c8651008e1b3c7858eb70cea19dc85f90b504c661447af8391073a615a131c1592a6903de17482e321560bb47af841d1dd205640218d9d0d9e616cb7b825f05b2618c7e2837b01ee0014020803d04c643f481083a1072603e40799107215a0064010871f05164404bd884790ad6125434f81b110fe07540f392e10f964bd425383af2bae425a145c4972f6103de7e2837b04be618c17482e321560bb47af841d1dd205640218d9d0cba1b3cc2d96f705b203dc810839301f203cc25980b72be642e4bd897ab092e126c24c848f30ca079c2d484f3106a176c3f497a3212e) (ReplayFast.packedGroup 6 0x1dcc9b583cf134516062c08840929b1cec9a947fb92f61cf6484894d14621dc42fc87fb04164d243eb873d085615ec0e096ab13e221944338d8d10264d840bc83e326ee0e044e747fb8ee2170c21d80170052009400f87fb12fa2194768937f0e624d34a1c8d8d0baa05e49d4896315b225e23fdc5f92c62188490a896f0a32370c464473d8bf21dc410593bd26be4e243ec812126de4d8443283e307ca1e049bb92810c421c7c1c086b505be196428e873d0ff61b52518c94d0866242447885f91462241eb1889070c4128c61058d30920f241c28c8dae929b10cc484843b0bf2253448b88ef040a3b443988a3111fa4d34aac88b90b5616b43e7890b25564e8a518d0d90b56300cb55494d8ee218642e181c52a8e2534432887126fe20a487f934d08560f3c4d3494d8b8618640e295471b1a17e43b8843b250228c43e687d510264dfc45990ff0efe4d343988a3f1eda25341aa89ce946318646c685c3129a17e4b188619038a551c3a5843b2746188490a81890a3228cc9a78a310e6215c44f24a3391ce370c50d4a31838a4d4c398857103ea090446d494d8bf210ec00b8029004a007c4ac894d011a4d4c3988f6d2e9a24b2219c433121128b66ef928d1071230e2a18dae886743f45188433123a43e443392c112f510ce2198619145a07448808a3b1186226451f4a2d802e00a4012801f13ba10ec3039105145a27944f689f1031228cc768510597565f1c5234a31a20a25643b88a31117e58ea882c77128b21f343e7937f10ce4b04b1d8a46a1ff1d2c3ac943f13e143e621d87cf26c25164a3594a121f225e287ec20b27aa4e743ec93610f9e10ec4aa945928d6528451d90f9831228ce39892e694634e9c3e9945925022552516c0170052009400f89ed293a02324fbd435085527764aa97c7011926fe3a381ae92e74e84a0e49458b625a52484d0f9121228c42da8a332d562194433937f0f9e4f4c4ee90ff137e441451690fd12e64e0c4a289f6a1fb43e448490fd1461441687c89091462441487e8972a20b43fc4df8179146643e44848a310b6a5aac432937f27a627740e891018b761d64aa350ffa1f2242451885b52d5621c441493729ee316ec7b84945a8b2251287ed423128943e651890f913ba170c4a285fb21fa25cc30c81c52a8e28cc3a590ff270e28b287fc43b269e5d343988f6d137d43f687c89dd128a10ec0ff97eb137e49fc51690fb8e8e3db287cc5c3128a1d6486b8a331a1a25ca7b6c5bd1ed936fe81c8dbf06fe0e0c8ab50ebadee422286cc75921af18640e89546a18f062499f50c18bce17842d450bf8b6650ca85dc521191904feb01813ea173020ca2e50b5abc25e3a856c15f01f142ae36f95aca15319b432650a5a5820644a954f938cea5d427c5c2352d011e761788eb688cf1194233879c9ef73e4c7bd82db1f1542861cf9646a11f06ac9ef508d8e765662845c8670f9e5632840d6ab0af252f2830c191204d40c6a17940e86e70dcc13e501f9e0a0a8488744fd89fa418280ac32924993f560c894049f8b0a648ee4fbd8ee63b227b9c5ed09e53dc63a38570913b2274bc04f6f81a25e0494e82189edb06ac2b84f698ea6589a7b1c78926f93d862168f5dae1a0cbc3c44e9983fe3a627adc1ab304d3cfe30f857b26bd201e0e0880707713bb60e293d69d934f643c34defa98651026c9c579076d0cc68c59007066246ca68fc5a30eaa53aa616d28b2f092c461e8934a931707fc2a68f3f0449227694e935a90ff07fc94387d90f9e4d6a419d10d07064602316c5ff0c5920be39392788ffb176c36647c3a14a0acc83f47b7873e57fa1e9c1bf07a51e7e78c8f0d052e3c0a3cbc80525051e4e05a92748e9f00d480a469da3160abc8bb462d8b5e157a30dd1791ff20cc48d145cb8d5a562a2a5c6092d311416303935089fb0a3c748828d0c86003c954448f8a6e54ba21bc52b0c350d66a9f842685831f3ca2c428ba79607820f6c3470dda50c20bac05b08fe0d6404440f787025e9a059c65508f61114b8a8696800b0b6407b80b32112001420c415589ca528a01fc5110de900360279324800b03dc14582e501663d6c006908d009e618c16f908321120b6401f908f02aa04940ac81471dce3f041608004810f19a4a84400580b6021c84a81ed066a424c0ba837b000a00c480e83931a3e42120bdc481057a1a7a0bac17b02ea1c0c044909106b31eac40e869e83db200c40e8335212605ec0ba87030d3e42420bac48102e905ee15e81758e064242043c05b06f60e541d09085203a05dc0ec8031066a0cc4849907f02ea20043d487c3010a021c0cd82bd08f2155cbdd909082eb0d6c1d78eb082ab03dc14582e501663d6c006908d009e42246ca8d9305b203e407984ed24f610541f7908a8167003414582df0166129c86381550e3643e20aac2e51ed210dc16c82df218e0b947b48ce721f6013486690ff21be1964816838d260609ec1c8863721ae1c7c0bb81551de605ec850867d054e05d20aac2bd02a905d61d8869906be1ff4440415589021a7c43f87cb216602ee1ee84148167003416c92cd21d500fe0b084e501f100360aa803f05160b7c07b81ed2106618c848800d203a0764059907f266e3f0405d8719211d02ee02d80350cb611f4bdc812f2fed02ce80e81d905be420c01a865b00ba0a9438c908f08fa)) (q (ReplayFast.packedGroup 6 0xa2e2fb851d1186286c2d98643003e27c414a89050482187448b828b12b124162fb851d1186286c2d98649004a543c30e88651092390407f8335066e3f0c84b834f05a50a2e698828a91fb0a0c8c648f18206282a46cc0a10446233448488d58dda37ea283c5072e95233646688c3141d2336514890911862834b16886510924dfc37695052c751c8604e92a4886f088c05089091186283c21b87210dda25f2463c76d2d351c8648480a10446230c5078720918b0ae41598efe8e43230c39085b3118e57a443288492d5110de21b88c52a1e231e2ea8a28918b230c390c5d5143510de46189712a1e25ba111c0a11212088c21b8721295225f2390c5250baa1db429289710dda17dc39048aba74e485221bc0a11212040c11188ab0bf21494310886522ae4dfc46388c524ea23344f88437134d233629285f90c42608443248c58c3224242e181c52a8e1d2c08288c4918f28a49e989da918b2424a5e8959068e5002455c5f913ea485443387cf108a4d8449c843b01a24a649ad82190ba206243bf87310ab24b9c4ff4223844623622eac1090dda57bca8342239212088c464851d0bee12ac46381ff2af1088e08188d51212239c08d8f6911a5046e30c93751b1a0932050c0a10446046c46489092e7e239a122d35729fd046e2ea8223023623142da843b2d56219c43486a12792091446981bf03c20f440c489b911b6302c46342458c32074488088db27063ab4466411b8c3210ec6c688e711a61d4cba683c3119a16b487d88da8143088c05082450492007c1118025048a046c48481051a8a36342128fcc90af241450d4245921210cc12281050a4a188443887bb120a286caaf89a6848b1494219862110ca4dfc30c85c3038a551c3a594bc8143088c05089bf1216091412685d50b5a4dd447e9559122d09164848525137e242caae88652eae23c2050c9050446007c2ea8245004a441c48489bf0446005c01481b1003e0284012885713aa02344f2807f0326093476f48578b6a1494219861d10d24f244328611002e00a4012801f037e22ac04789410a92119442b875312b122ae0df85b503c2064c50983d11e7109161118909086626fc48285b50a4a18744328121002e00a40d88245003e028445581bd2a9a37340ff8940915725bc48e897900fe22aa2eac223020624144f985d51271241629e8dae8bab235400b8029003e11e42ea8905137e0284126807f036227fc455c1931dbd17562fd887b10ca4dfc2e18a0b1a1a4f4c4b690d913a1088e11181030baa24144848017005224e44df81b113fe064c21d88c31eda15044f984150a4241c22eac223020624246f889f30b66148449c84330c3a2194433937f0f9e17544e893d3141517562e190d90baa5bfc4b64223921210cc51982231be2241c4ac8941115658c2483c9dd0446241c2eacd8d0baa07242e1843b087e4cfc90881f6920f27744c984331466088c6c689070c86192437a8025003e048c2ea843b087e28c427a84f319f63472518c18908661464b828620920f0cec0ff96ea844724242198a331462241c43281211b32088a518ca33086624245188959115618826ccc6ed0f11088e11189169467264c4ee8909002e00a448e8a331b32387c47889bf12f206c40c988c30a8225bc290902e9c3f10ec21f8d8d0baa387a6ccca331326277448480c9123a10cc6cc88f1137e241c4bc8867032657da6ccc43f1be23634a49896f0baa17842f1815b0a4236da519c99312fa27744848247146637c46c6815f01de25bc0bc8521083239fa519c433087610fc1238df11b1a25bc2ea85212c5a13ec43386cf2f81277648480170052009400f843313ba366421989092e7e28cc4f881c10212532a6ccc993002e00a4012801f12fa50e43a98d991be225bc87bc5b30785366648e88f1137e06fc1e8957b12f126fe21d8017005216ec30493a9137e26e63048d9893272424324864313721bd49ba8433002e00a4012801f132627765188959011a1d4c3b694f32b2e25042da8df111dd264e9ba801f0c860a544c989f10eda1bb487b90a721e63b2419283eb2179264e8b29375086649d46f889931466269c50d83cf06865bb24c9d5590eda4dac2d983cf132526e621d8241086624244dc96c10d9e277448388670f9e4d84ba28781122e34c4a044907a582241a4eec43314622564a7f876d2e3926e61208433002e00a4012801f019205149f392751372277293ac90711fa245c902c86523034dfc9e949b9a582219c3e782190312064c0c88d311372609c5d589e493732eac4dc4d31832234c44e74223837a07fc111516587a2600a8abc025003e441e08e93e6a20b17ec9f650ff83121cc487c50fd90ce57a2776c2411dd943e69f094a0a07720a49cd5039aad251627b8d6ef14753db62a080ef2971370e2d692a09b7f43644f64d31887606240c98f71147d28ce29088c3143528c629088c3128128b66df903907020e1481d49638a425f12420d20522c91feea94934c8e7b0e2486944338bf2181c4aa410390821fec39e89090206291c3b984ab041618443018a2c82071cf451288410ff61cf44aa843312260f744848025003e258c124811b11c6040c7e68d451b1a10824b1c43b087e1504303896313da363452385d509ea0324c0c4963a75a1f7c46093d3148d210639e84330c32244c6c68a4713da) (q (ReplayFast.packedGroup 6 0x11f406e8e1d08863b7a005c37b07120e2c1be8d7b1c56383c3b18e210566010469185552612067470d800b19dd0106025978c8017351471187631c4211fc17683fc80130a0470b800906f60df475289d11c260fa470740099c2e0a642a78e6b0fd21ea400486630cba198432b8e1b1c4638ac71084612c66348c677803900ba25b4044808508f207641f08d7a8013385c00483b11c1e154c1d7855506f20fa470940098016348c735808b1c3601043f487a90fc21f2c9708e170532384c004819f19de0174ae2867f1c4e05246a7832b03b505266778e1b0292075c0edc7031c15075e0ed81d727b5076e6778e1b0b2e163470e849f08fa04e453f4149824a0524044847d1c39067e0cf8e0b0656353c50781d7846a366a0cfc30b02b20d42004c5990b36388433e94992b8a002402f8cef1a9e39fc12e94dd1c1e3b941ad400b9cd6022c70d80410fd21f9c3e087e10f964b8470b8299049e002c297419d8a9e1554022839b036d002e7098d9b00ea10d441a8cdb0aa6151c2aa8e411af6002c1f48f1306f238ac1d7879b0ab23bfc06884c9033e06740eb81db00120a24a4c86830d02162c41e848913e9002e14085990b360f1c70783b1001605dc431879907ba017c9978d4e9e27154c2aa83e9072a0dda77fc54f0f36156426488db02ca3872720c54f0aaa0114720452f9cd6022c70d80410fd21ea43f087cb1c2e0a64140854f0b32166c677805d12da14bc0428d7b03aa384c0d983a1072638ac1e38e0f1e463b961ee841e9dbf054c46d408b8fd21ea40458d231dbe1fac40e82990a9e3b94677963325be3882772c0391c2e0a642a7855500ba25b429780851af607540d8496d824e25b276fce17053201240298cef1af601740ec852f124a25b60998d4f1b363664705408b8fd620743f487a90532153c02792df1c4258ccbdd8cef08f200cc02e808b12da075471f8d7a9cd739ac33086571c561d8c7104e6baf4600b4019803d19de35ec7358d9a9d4b0dec1be97431c1d39fe02185510aaa02d4b684e6b8a9e1554720c1eb036138fe2a785552db5387e6c181d919f9383667581d91af137ee6be81d919e514be14d80330712076473597a2880b1114202852e9be3182427c4de589922a026e6d1eb1f2a0b948d14dc39b860b9c17582dd2245370e6e18f7f05b63e426e1c2df05d23dd26d7c2e705d637926ccc23502a209226adc38b3001355e2668ea49a8b19b4bbe4d3387d20f1a698c4cb1d553476b8688648a1b185c2cb850d0be131be7d48c6f1f59339e91b9271207a0e2c8394c6f898e3e9a1fec4cd12990fee1fe83fa98171d6c98a4bfd9ef62ff489582dd22312ff617382e12341142ec2797f280f702d40a4850b00f52a6601a963c929b01044a64925805e249214ac5ad052928ce3039744946302fc7c54a2980825522512c5b12875286e2fb8dc293a315544e849a785ca269a224c6630891285e1c390b294270524af24a0f82865a0a506c5b12e05282e25a97ec93eb197c7af49f3860e339a4eec3151a65276e30492f693ab20c431f9328819710d406549d18b3651f24d3c6b517f9268e07796de93270e7402881ae88930104224497db06621ea4bdc20b0bf25baa4bcc0432a6525c6580819316e11dd63ba951892df010c05c815b01e525b60ec808a929b198cadc8268922f197493b4913922656a4a7249138072132c09580dc830b0e541f98185082d242e8a982a922192426c1e879f121241fa3cfc2a1053e1e7a2b6c6090ad92426155909a920f241c484929305720adc7894909920e3c348bb82bb2315241e483890905420a8c7954909920e3c6415491dc920f0a7c15382a51e411a7634e89072f0e0a7c15391348d3b242434e82ab056645f2484d10d22120ae48894907852e0a747e24905a44641ec1bf924a91fb3cb4772837f1e4923c67ab8f5907023d52471c8e3233e0cbc7f748e3865a0cac80d48d985d62364196832b1ea123667c3832f1e9123368bf9203066e3ffa39ec3830e79192632490a70652425a324c32d064a42f2321c2b90d31187623c84768b1f163c30e8a990bf64e6c40f882726fe4e9c30f8579288232ba30ecb05195e27844f28773288a2f74c0d8c6f18420f54a28458fa89632ba21bc0ef0dc215047b6871d2c6605b2083c0ad020e4dea219c5a32ee10a560c994c8844f60e4adf422383fe089a081c5ff129902860508a4704460284081897b121219240128643003e56aa111c0a112aa040c4bd89090c920094321801f048e088c4f68d8d02461bd42c742238142040c3ee897a8207028430c822311c6040c4898d8d148e27b408dd3d320762302081c0a10446040c503811b13da2eac523428b851610c2111c4331212040c05082230c92190c00f8a0726ea27b437a82950dda268c1e788fc886702841118241122610cc5d589ec886702844aa82411226040c5038909044610cc25e843b002e1924014864321b24e0c2dd85bf139606bc37a8a1703221bb47b89076886710dc1208a07144a244c4df843312aa38fc51d81930eda38345d589cb270627b221bca0726ea27b437693d3175622f448987f9303a268c07f834306710a2eabf88228447291c050c9090876005c32480290c86028411184370c32233428e88d911e2230c37a828b26ea43649c193e71b1a16ec4e781af02a6245c6ab8d5b20e9) (ReplayFast.packedGroup 6 0x22c2a9854f0cea0e7c3a4405380a63842042c4cd1531014e6778e13000e372c2cd858d073635ec0fb81d9010a38841fe81db1a460134188826b00a6433457c838d1c55076e04280071b9616342a7859703b6544cb8592ee83b7076c7058cef02660ff40428e21000e372c709839b1af607642c6859b03ee0adc2cb8e1b09462a6423f84cd15f2388c1c68d451c550ff604280071b96384c1adc58d0b322582042ccef000e372c709839b1af607642c6859b03ee076c70582b704ae17942a985510a9e175c335835b1a4602143458ae70c9a0ff41cf8e2b0ab2386ca8992ef259a124436d84f887fb348c70980071b9617942eb8b3d25fe0c4c70d84fb1c461334571439b8a9e1554028839d036d02166f6805d005e076c7058133056e384c0ec80850f460e6c1fe8e0f06fe126a1fec5530aaa16642cd83772e920dd21cdc1db1c160adc70980071b960dec1c8849b1c1d0d6e0038dcb2f3a384a144c4bd2a2509ae2a785970b1a128c25284e52a25099e2a785552de1076e0038dcb03b6001c6e582670f6e384a133ce2b04ce001c6e580510b32163413d866b0ed1099e70882671af6166c2c681f704ce33bc0ec80071b96153c9668e1b0ab22b9c15282bd1bda30d47104267800e372c0ed80071b9616642c68eb71d52093e33a876883b70c1470941d78cae0a7498d419f88f2029a0a4c70f0e0636ea004c6850011014e2a781da801715642668c62800f38440038e128013154c2a886652aa1001e6cd800700120c2c0ae83508013001c029800b1a4600e40a48cef0562002471097a50fd21ea40cf8d7b03b224946a78d9b1b32385a0cfc5990b1a075a004c14919de0ac4691803900a6002c0048ded0a9e1a2c99b8d4f00b602b40cf892503aa07646bd96090521067e12787a30f4a1f8c13596cb0c5238ac3c683950742383c0bb8d7a829300246f6806502920acc6a88e208293001c0048ded1c32348c12c85e50a9e175c6cd8e411af60524710868b2c661c3c6dd8e1b09f6388c33384cd033e30da0a4c0091bda3864713803900165e943f5881d00f719ec32b8698800f366c70582ab001600246f6854f000e01ec0328e410086055c6bd803d02920b6417480f91c4612f42308e1b0cc609ac3f4883501b211120a4ce411af600f40ab80091bda010c03282ab0016153c13287eb103a05241338e212c6609dc0518e1b062e12644a68e23098e3872133c2ab0d3d05260048ded00ca010c0ab80d988f2028a03dc0071c160aac005854f19de036403d8e210292076e23c847f0902386c22d8e1c829300cc00582ab04ca1fa43d480091bda099c0aa8e272c9a353a06cc0330a9e0b641748e2308c2076c70d8e1d0cc611f413587e9106a1ea42228155097a353c0a280f880f733bc01982ab001600246f682590aa2155413287e9106a1ea406c81551a9e01ac05a802b009635ec03d81d9029101ee2a8855504b201ac05a802b009635ec34581db1c461974509807b1c3636ec2238667033f1564715415580b604b404440d999de00cc00582ab04ca1fac44887e90f52014c0048ded0a9e11e406c8d7b074238fc0258e2b03aa5eec70d847d1c3a076c71181551c4e01ec4518d4e82ab057c33086b10daa12f407a80b5033d0366677803300160aac13287e90f52166c2c6818903b207dc0aa80d91c35076e18b84e92159036623e8e1d02be0932003ce0b055600246f680070d16382c69182e704b2097c2a9855104ee42ac18e40079a4600e40058e0b05560b9c13287e90f5220d4968805304be17a42f385e50bae388406c80071c8235ec0ed8e1b05120d6c3cd894d1c5611ec1ca8e1d02ca0924388831d09f610540cf823508190d6e26484cd1c3a1c4471142899c420b9c2cb858d08f2127413387051c4d076e0048ded00ca195c691803900160aac17382650fd6207444882590bd217942a88555009200ac06381db08f2099cb268e2683b701242a794d308be12f43378e230c4a1a62003ce211c16348c173803904be153c677813319e20214000831d000e11e423f80dd1c3612f4b4e40d99c42382c02985990b1a036467781d91af6075e1d0876881b3075469180091bda09642f485e50aa2153c2aa806501b2075c70d80490056031c0a5950111b6124c09b8e1c83af195c691803900160aac17382650fd620743f48835145221d423d8e231c3a1bec0ed40d99c8235ec0ea86570072002c15582e704ca1fac40e87e925a2014c0048ded03264c346a7814b01b2012470d85591c560e540eb81dba576389a0ebc5990b36087c1e282352b21036601c800b05560b9c13287e925a24c346a780091bda019412c85510aaa00aca8080ab08f203640708267026e389c70e84930df6386c2668e22833f17942cb96850a89014e0cf8cef00a635ec01e800b001237b470c8e271cf6388432b82b31b41067e0298d7b0016166c2c68075056207640fb8ada82ab153c02797bb02aa11e40a4ce1d02720002045c5990b1a1da2029c00b0a9e15540208d23007206dc0d9804500a607546778e1b0562198c13587e90f5224946a7808b1c36198c0058d2300720ac413587e9106a00246f68e232ee64cdc710408b8016153c0d981d50b3616342aa81b7008a07e467782b100a6386c33180411a4600e413587e90f524b4420c89251a9e153c16c830d1c1604cc0428001000e)))) (q (q (ReplayFast.packedGroup 6 0x87e01b854f2a264bbc25e8479043e03743d888830f4e094c67b82b703b20002129c4790a9e58cc72a82b90d3d087e09b81331ca6124c67b405380a60ca410f405381ee111c029839b072a0ca4761405381ee111c12c82bf0aa615442a7836104a60e44740868b0cd6014c6dd864d1cf2544c36d92cc84a703dc1b0837b0652094a20ec5530aaa0fa4b2b425384b20b7405785530aa239bc6f38ebb03b61a2c3f092e304a61abc35a864d0cca3af21b0c7310b321634a59425385920f74129435d8cf6194c32142538aa6155472c96571d3d087e1928e0681ef0d741ee835308b60ca42cc859b064e03dc1e2821e81ef0d741ee80f704be0d4c1d283ab08b6096419482bf0676032412983611b81094e193835d07ba03dc12f8353074a0eac22d825906520afc19d80c904a635b41b0c68f06c20ff62a985512aa5094e1ae83dd25ad03de07b846101ee094c20e4361863a1052129d64d064e351a07bc361065212641ae83dd015e094c193849b075e15141cf83fd1a8635b46b8803702ee1a3c07b87ff1a86166c2c682911d4e01640fb8ce10f2a0adc0ec88f487fb0e7c1d7964d1b1e3b0c0bb80f71006207420a831310623af433c868b0cb20ff22a3c235048d1516744964d1ab1126e20f821f9aba087c74f449986ba0f7422dc3530b32166c1e38325064e37f46a5932f1b2d0d8622d8329064e39bcb268d5486bb0d741b0845a88c30c946e3441d8652379a1b0c35d1b020d741a982dd015e00dc0bb836106521264737436182ee00dc16e80af04a60dec1b088630c6618bc16487f10f220ebc02c828c86bb0d4c16e80af04a60dec20e84610fc2076c1ae803702ee126450b836110c618cc31783af07620b243f8879100b252940a4449984a616642cd88010ffe1fcc16483270c620c943cc80591bd20f1c6cb8dfd1a9608d4212435d86f60b74057841d08c21f840ed85530aa2360c6bb8257073e0d743ff87f32b9a0b246c586af064a19c46bc868f0c990d766c8871f06f63c8c1ae8d79075e087c1938d4288c34b8c3e582c9064e18bc192835d06c20ebc0bb8d43043e35e220ec32905ba02bc1bd8d8f1d1205dc20e8de703b61f8497187cb059218bc1b0441d85ba02bc2a9855104ae0e7c7618a1710061ffc40e87f32b9a0b2475e86af0c4e18ac19286710c9a381c34583fd8c863aea0edc039055609920a4cdf91c120e7c6e3407980a6076c00380af0cd6094c0a482d904f6014403c870307f901e62c6859b03ee197c01d843506f6153c6798e2f1c6635f40ec83910ab22b9c716817711425ea44fa87bf00f21e321fec58d0b3619ac16c827b00a207dc32f803b088210d405780c906f617942a785d707fa156420e83911cbe387c56180cf01ae36ac46d956b162d10762c6859b0cd609ec02881f70b3230d41e384611bea38346f997a90e3e1072230c25308c233e47378e4900ba1adc33f871f02ee2162230c25308c20a946898cf70d6e19fc38f8177076221f440180f688c3153c5738c2103b20ec467b43fd8cd609ec0288d8f186a0ff20a4c05303b611043358149093209ec13b8051093615142ac846119c915162c6859b03ee153c2cb8aef0a8a33e4041807d18ba369446d8169093d15162c6859b03ee153c1ec8aee893716342cd81f70a9e38bc6be8dfb2595126618983091c65052602981db09320524679830519f905260ed8053093203242eb84410bca13ec2a7859b0b1a05240fb849b0a8a38bc7218dfb30a5151606485d70882179427d854f060a3a14c2981d91cbd05260ed849901920e74be883971d0a197c01d8007015e133435a8e4d0e3e05243d880dd026a1c6c73e4149886a19ac12b800704a621dc33c8148893735f41828d82893319ac2cd858d04f609dc02881f7001609ac230cd81054a30d46bc426b8192175c22085e509f6153c2ac8aef18c607642668e6c801703242eb84410bca13ec2a78d0f00163392029c1db0882032433580070bca153c2eb833b05ba09ac27d84611a1e1334029827b18c601442ac8ce480a7343c26680c90bae11042f284fb063e5f441c88ce500a633da230c0c9000e0b7419d865f0a9e166c2c6813308c20c7cbe8839103ee126415b849b1b1614be2ac81d915cd126e16e803b015e133435a96bf01b9126606485d70882179427d8e6d1b02392426680538ab2014a230c0c90bae11042f284fb0a9e09ec13b8051056e36040058e6c88b70c946fa43fd866635e2135c1db04ae0024003826b05ba0e6c1ce83131b02339415b827684d70b742a7859b0b1a06242ac81f704d60c4c577827707b20ff2135c18904d50ff61948e6e84d716342cd81f70a9e397c67e8e1f056e2b9a0edc26b1d52076c1fe8006888f0ca472c43fd84ae00241848e3307370ca4744426b83b63aa40648717063d076e7548441019217942a785d7060a0e741c8831309f639ec0ed8e491cae35fc6f98e2d099a156414f8c3683b716642cd8e7b078e03242eb84410bca13ec0ed85591b0235f46c584cd1af20a7c1d88c1e83b703242eb84410bca13ec2a781db186e014c1a18d7c83b7153c2cc859b099a390c7368e7b078e381414f83b11841014e32f854f186e1e6c45083431c5d001e2a780071b96384c02981db1d525e44b19831106260e7c1ce83911c36348c7118e2b1c2235ec707865f30a9076e0038dcb1c26) (q (ReplayFast.packedGroup 6 0x9ae1808a8a80f702140298009000e096c2a985510b2e166413586c104da01ec1d292ed0d2642a41d6407b84da0dec005808501ee022c0ba82650fd620740298e9f00f63a5a136c0850ec60eb2135c00b010a022c19d80c9064609da129c4cd1cf1076e33497b682eb02140298009000e05d46ec8de7081e0cbc6a380bf065a0b5c6e3863f106105d60428dd9010a014c00480071bce0cbc6a38ec107d63772045c2e7010a00240038daf05b2014c6f3976704a5021604580850016014c004800702ea09dc17e854f1d0a3a2474086b10cf6194434c888110be017c36a82891cf105d62cb859905b209449668d831d0219c40ed8e79006e09ec349804713aa33f46ac813302e9097e12f8e07065635b212fc32d065e352a128c2eb1d090526737832f1aa9022e1ad808580160024003808501160be41cf8ea902920bac13b41498b1a166c0fb80c9043e153c6c58d0f1d563afc2978e6c811703242eb80850bca087c27d800b0a9e3a146c18e79099a30dc2ac87631d1902163358009000e03242f285d70d820bf438692cd09ea1b92005c00b052e0a7c6ea800b05460a8414f8009000e33e472f82f91d5239a2005c00b0012001c2a98d79010a097c04582d905d64b346fc81491c0a3804aa586c10ce237cc3278df48117021400580c90bca153c2eb808b04a2544c977821f09f2380c24982bb19d50946005808b1c0a021412f8d7900a6381c700865b099a017c446882d0f360522045c0850016014c00480070b2e16640ed870b0d2502160058dc7055637d202fc6b1099a1b52005c0530012001c1bd854f010a00dc005808b266e1a2c02f8daf04d60aac15682512c6639b4415826d0fd235b475792d1015a04a426680dc84db153cb19837b0cba20ac35887eb11221b542668e6684a30944689426ba66e379c129c32f1a8d017e12d85530aa2017a045c00b01160aac1578e688117378415c8dd48017022c7538009000e022c0ed825304d633f46878d1505f20bac966800b1a0509ae1298009000e022c0ed80850b36163415b8e5f05f24b3473881f71cda399c175826a84a70e7c67e82b71cbd09461978ce0843f17942a785d72a264bbc24884f883b7096c2a985510d8219c4326408b8d16022c15b82bb1cd1022e345808b1a160ae467c408b8012001c31b804704f615442aa825b00ca00ac05f82f91ab200240038637008e09ec17c8053065e3a22042c0530012001c12d837b0aa215546c7808503b61a2c6c482bb19ca011c032802b017e022a0edc0531b1e3a9c67282bb1b124cdc045c32f1a85021612d85530aa2153c07b8d7705ce0abc1568d8919ca4cdc34596331a86361c05681290cc609b43f492d101ba0e6c02fc6c1283d014e0298009000e017ca6f964f081e397a02fc05300be0cac6aa405f80be014c00480071cbe103c6fa868f2eea4a4202fc0530012001c02f8e5f1bea094c0ed405f80be014c004800706760a046ea8e5f05ce094c9fc836080bf002400380530aa6397c17c954b29be076c6aa832b1be9014e00480070d8e017c16c94df00a657d416983eb003235646f4808a80a70024003805300be0b642f485e7010a0e7c1cc84072be90216004800700a6017c16c94df05d60e4404283a91bf257d41b18872810b154caa581db0df2381202fc0530012001c2a9808505f2552c1cf94df03b657d42cc859b078e002400383dd07d637f46ae8d851d46393c12880ad00be00dc79183b102ee20044d4879883b716642cd841c810b014c00480070d8e096c2a98551010a1a3c32682710cea3ac460395f4810b014c00480070d8e096c2a98551010a1934138866b043e09da042cdf903b61a140298009000e0214a6f83fc810b087c004800704b615442aa82fd04de0b2c01583fd00c216342cd81f7019217942a785d71d023a1467e8e1f1b5604cc0428a4d1cf2054c27c951283b700240ed800687fb0cac6ac43918656357210fc29f0572380a029c053043e0e94004800707ee39d210fc33b0012001c12d8053075a087c064832307fa1a3c0edd64f1ab2022e1958df880a7022c0048007043e103cb27830105b203dc363825b06760dec1ca8053088e1a741c885990b360f1c003825b0d8e014c398964f03b61fa43f592d1103a116c0568129261a0374302846109320cac6f94461983608142304499897a153c1d88e05099a3804948867300224b62230cc1b0ee2206c9bb445b9a9635a46b2865d25bd111e004800704b61b1c2a8868f27210e6e6c584cd1b0d087e00480070d8e096c2cc859b29be087c12983ab0736107643983c507d657d21cdc05306760d8417383919a8e0cac6e3425387e257d210fc009000e1b1c12d833b074a0eb4afa836310e6014c1b082e71bb1014e2a985512aad0026004805304a6087a1b0c69d04ed094e0048053064e094c347841d10623572129c327064a00246fe8d4b07d24b5c6cb421f864a0c9c73a8df92ede3562045c6ff011503de01c80371aed01e62648d308013014c07b8d7f1c9a0b7401b82bf015e01e46e882530fd24b442a785970b1a087c3828e53026e037425e84cb1cae5be4b4e801500920024252425386f6076c724421f857e02bc16e80791ba200dc1bd8e510cc609b43f492d1043e037409b87051ca5087e26484cd1cae1bec72940798b3216341cf8e491cb6087c72880790ed1) (ReplayFast.packedGroup 6 0x3bc4c7894311d6243c48088f9122a17ec1ea807a928709641ec8943138e288c4a88a030c0a0644102945d2c92020c50a494387b2250c4e68957076228224a1d3a5126a250c2fb807a931f26944cf88f31242512c4c743cd982630b44c38983079a23ca616c3d5079e26d2609d6fd04ae096412e8c1b145a1d8c4378c129837271c4e688f9274a24aa608c015022614ec30c8c1102d605c41858c1b0b36169443a85d90bd612bcb7d4c11977e044c29d8c110e0e05ba60dce61082130465df8c1103a2056412b82590dfe1a74609c9a5130e5d344c14c118226301e11b8e61047a17b420f88750b4653725dfc1130a76144c44385ed2ef52be6089802b2ba64d740884aef8bba102a545cc171822149c6094a7f801e006407d4a2980ba19f4adb46938b22164c3494a17a3820cbc7f9494d887e2532509c5d90bba031a4fac2dd2379274684490b105b643124d4c43d087e143c050496d86d23cea4b0c0b905a9253621e8875014124968ea905106fe4732489ce351c2a0b7469748f59b9a23d448982dd1f71244e8df88f585d60b7c7c648a3865645d2450c38d212921de6288c5316a23124a228bbe90eb14ec2884873802a009c0db4863877e0eec3978df690bf006c00781b6908f15ac567483d83320644585482b8226590a170cdc305c1206e1678ec1018608da40cc4af2c691fce0cc819116451f9e3f39047236a0e1c8d347e78fce412c1bf91ac8fcf0e341c0904485c30b843f382ed22291f9e7bb82e31f111a1e3f786870d391f8e3f187e7209e0e0c8e547e787120df482647e3a256417481b47e18022415a3e9c1eb008a06ba3e5c33b027204b47a747c38f961f0c84d47cb8f96438c14c90908f970a7415390868f8b1fbc753463b8f9618ec9e887b30f8918ee31d87cba1ba43541be838106fe43d4844911120511f1686e9089071240a231dc63b2f7a105c009864e8c770144b3d863b04f91f06304982a8f7f1efc15882b722691efe8ee82ad22a51ede08294c68f53196497847a3a97a1d343a8857f0eda184c30381ff249e1e14c0b98190fb24d8441c8a330d66196417584c525e1066e0cd8bbb17622c9c5d787998f322ef21aac35503b623723ccc2050bf2183c3b88753297a1fecaac9371117215d42d985ad28d6563441c8bb31772062425f8f291769066e110819a88b325fc622419b88b21e643d1841505b21ea40cd92870fbe23049e98c44833707fc4bf8c2b02ef07044c593ad0fb24dbc54281770f9e563401b877103fe0f94090886526c2181cbe394ff24fe4ddc3c084cb0336196435a87a58daa22443e247a38f461e943d4cb431a322d323d3d555169d1e963d38c29250e1f649b78a8506a64d8430392a703121e923d3c1ff12fe30ac0ff860703821dc49d6898b0fb206249b7936107c60d4c3d2d69326ed1e8e22c8c17181e17e4aaa8c1888b31e64bf584588f332d046118c1b0c0e5554612445988b22d0a3cac6092a7518c631986308f231704a42478d8dc23db4077854113460c7c977930f1be11dbe2f685dd01da14d408984f5009205aa3b5d4090f011c7e3b7951b0f011c3e2dd93588d6f0f641ea8aca85c3370c89b91a505c23e6a357c0d10fa6211ca7d935a8d0b10b4341c81f104e1a069bf93a7210119fe61683c6842f0b4c99c9495042e17c2334c2ed1225199e93d86fc8ccb199433391d306fa44ea333c38b070244a2332d1e122560e148e546638b321b149e346618c0e52da327c3992c8d111632d803b0889190e05f811c8c6718cc09881391da918ce775812f1f8d18c68648ef502663daa317c309259918ae32b82b524ed18a60a395c88c4f16ec2d446258c1251fa2c5c3d720c115462fd979704311516a99800f2b9114c63e6857b303d14be37080ef09f1126ebb089e889331f4c9ad44618022538222dc1052c71116659393651681111e2258530883b020ca4044078cd2199c9d443fda53a0e6a1d8c5fb213d04fe09f839a873f004c051439b8bf621ea1c8c177006e4b94bd3436195ee0f6460741b9a8d606e454241f3a78607ca0cac19515890a26144876886b71da40fb8289af22339a136c2052aea5282135c6070ed6176c3e79361043651543bf4265a2f20cdc8f6425f87aa0d348ea41db9026207a0bac5552ff905261ea91d481ef4a7c9e9408b985a0f2203dc77300f310ac9b69537104d002e03c8d571d69002603d8009000e09b41f5800b082902163b8820510320f92029c23502a60922005c07b04da002400383eb04d60dec005808501ee022c0ba82650fd620742f485e70bca153c2cd85d700a6108c11b80bf05ae18e43578dbd25925e6425e84cb1b62116423c869f1b6e076c6dc405380f609b4004800707d609ac1bd800b010a03dc045817504ca1fa441a92d10fce204402992d704be1c5420f837b0b3216341d787690676153c0a483db03aa093421b854302ca54f41ad812505110d6e6b48ce11ac25dcc6b24289815a0cbc06e8ebd099a3aba12fc009000e09b403d83eb25ae09ac029833b04be1d8c38e425f80f609b4004800707d60214029841f1a02097a136c26b06f6002c04280f7011605d413287eb103a2244029854f1d363a7c136865d0d624b2425e84cb1d26076c95d8e9684db3a6c74f8e8f0cba017a135c07b0012001c360830126520024003807b04d6014c6ae832f1d3d))) (q (ReplayFast.packedGroup 6 0x249457689fd13f22264660492595da2494602938303664e0c20d89c1077f0efcc0149c197de270c4e08898980b2bb4602942317f13016a11897712ea22625f7c19107ae41925ccc8672ec92c5e6868bb895db24945858aed26ea4f9c126811316362c8c428c76d0dda21447644aed95a62b6e6868b22924b2494be389df13c622646574a8b81ce50f250fc5a529c5264e2728322924b21443428b2290a30d0c57345f58b6a10ac4c997c2872317d41c88bef19a221446678b9919a2287ca258cb68beb249450f8cb719a2333c3b98b990bea08149b8821b03124cfc58b8a2398064b0250fca1f07222fbc9ba8924943f33441c88bef143e320c51183d710a32c5c120885111b5288e6688ccf14431a0c2154a1f87222fbc9c189249327171cb734925924a32823cbc3cb2c4610ac2bd85790f2e207a4c7c137085924966688ccf124a1a1446d834d186d24964928cd092871dc41aa492587222fbc5108a1f17565d3458b981b1905243e24785bf2fd123e63568859813a1e421c8cb99199e34346684209909a1e8a103c205150a181ca50946b2b1a50941c84031837a1db49b987350e720f5c40f882110464db49de81210f124d849e485790ea2081c10497312e8a3014a0e86b100b600c442c4851868e1a1466747f3a6f20f4494f46f7869a0f6403e8573885a4db441185890af2515a286c0cf02750f363d49744877f0f441eb8caf270632421b0d26922be0bb47db4331853a3c32119c06d0b2e17c428697f882d7044c19883cd02d608cc4a6853b0e260efc3f988f90dee3ac41b0857310a2263a47cc53b02261c4c3f9894d2ac64fc444382930ae61c2c1b08851181a2a2c56d83d1200a462419b924890a3339c504920b2d0d1fce0d787d3009605b21dfc3bf066115ce12b85732cdd1bce37997088ae757c40238992877f044c0e8870b0df2221c2c885a308e611c43b493e7082e38921b0c69d120e011cb374331879a05ac11983310e2e0d84089894d0a7605b41dd86ff2ac6144c9f888870bb2164423987632bba06cc67383bf04b654e499c43bf8f7a0c6c627827715da2d44625980518990eee026978e86c3058c0ab87d32f223df419186ff02260d8413b940b2f22253429d95630a264fc44438e950bb216443b1930519ce304c6284361803a005405286ff2d190cc61e6816b0466044c4a6853b0c32250c1a7962b0de2243c12b92ff1eda0cc4948831f02ae03acb44953913261284aea95d3035e04442398c110bb217941df83bb0ae616a42d58361124a1f9c3f9885107ae0f545594851864e400a3f9c8510fe6418a428c3d707aa2b7c5748a2315d50d8647c885107b20d8457f8b01156e288e1028c0314290cc6119816b079a250c1a7811327ce30445118331177f28244c74a23a3aa46141959002921f0d3c089894d0a760c8c18d8a1d02ae096c9f3890e9287250c5114af9853a46124a1c53b06761c7437986f105a62efc0ab894315f12efe19d88f5286d288e089853b1446058c38e86f30de23a9c169861a944714ec511815d12861c743798f1715f30a44afc886f0f7a09da511c1130a7605b438395630a264fc444393390b22168c511960d2bfe1da241ec5272c591fce303883d0fe606640c8807b1641288e13b940b144610bc41393a715f22efc5788c5f01063f525dfc68530062bca57ccab516be2d645ab85b52775288e13b940b18a2314c57693a516a10f36089853b177e0f343838a22879b14ec0898233079a169443a85eb129a2be42f68d7503a2107c11d43cd8a76044c4a68c0715f105ae089894d0a7609040e28237047a17b443a816b15f25d847e9416b812e58940b5951d281908ce08982330a7625341e68af914461c1c5df4a2382e2010c0b74233920208ca50ac5f50c3d0e0e1e893a48467044c20993e7048208cc4c783830466044c20993e7048228545118c23184a4e945a04a23837e5d345a795851889285656e974d15d50e0e119811308264f9c120838314130f5c1e58adc921f30444c943838466044c20993e70482263a119c11308264f9c120823306630f3c1ea8a08846714ec089894d079a106420993e71822264c3e98157070608cc1988a23142a0fa43f18833052e3f6c8aa8335223120ce419904286635e4402395d507d2428448783310546463a4c9c11302da03aca9c95d32d1508ce089841327ce30441c18419079a253429d899314461a741198c0f02da5a2ca9c4c0f82ae303a4c9c241079a044c4a6853b13260c4c18892ff02da13dc023802b2142044404985d90ae621466098c8f18fa32145b7885115fd304e2158827274e17d49c7862118f6149c6414c119d620a4c4434c0f8e160c72511c113129a14ecaea95cf01d63ac450ac31d0dee1a721c1c4190226104c9f38241079a253429d830105fe0be41f583f102da5754ae787d3013253f4758838294130f6457a49b5899631ba1c1c6ff0d3a0e0c4c7cc19181a2eac56d4383a07e0e0c6118c1f0a4e30721c1c3cb20ca453c1c19206928704442578a7e921f413c8f08387239523e66078c1915b62cfca258c16879b304412083cd11f224061a7841891f3104c08993e70a7605b403a88f9121e0f5c48089ef12ae56cc521490f936a0f4460d490187ae5d3449789e90c0e06442da945291f323e448a974d11f50f36120815d02ae044c1e693e70822) (q (ReplayFast.packedGroup 6 0x18042a4936f26c220e454283e526ee1e0405897a705ca2002698c3cf266134be2d697dc9a47064c2d887c89a334a241ba4d159ff24ee48d1426584ca3fe207ac0432f6203d2689c3d507962eba687c31b07760c7a685c01b0386550245ac8b51b5523ee1e7938e91e723ec1e788f2816719ec0594d0395fe0f2c5834cf999f22c1a680c3d1079e2b7a67cc3cf15d133de2d685b115a914c60ff94270a6250b2547cca1151d33ce216881f1042204c3e7936118f533c6158912c99df0f3c1e58c1699d708143e34ce583321cec87c4ce1831e604266dc5e9046d33460ff860104365b849a14ccf879e0a0c7319679230d331e6598cbd090e5c842218cb8996f2eec5d68ca1833256ea3e3d427286a5c8a3b5c113279907860c985b10c0207843e387cf26c21daa64dc3d90855325658397eb15fd1f261e887c903c1320eaa28117005531ee54297d528d531d608993e698cf1b8438e4c6383fe5b3262fc2052d993176102821c98a7208c2c49456989f32b45d58cd8989b163c5d5916519b1163e64a858f1959312e11985a8986f12d4366481b90362fda608d2052f012fa69b087cf2d8528ae66587dd1935263e3ee8cac903732b43ee8cd889fb48cc174914c88d31f34454936f040d108661396aa87c75a9443241db83b60f8a208c6192ec23634c0d41fb8b861da40fb8e7b079105de4c781fb02ee13f421083dd082a0ebc0e2861903aa11a446d824110365d846c6981b0c761042210c4fd07220f740fd81770842236c4c783af03aa11a69cd881f08d22082163ca2b0f9e4dbc16343e78f9e51ac9b783dd06f60e1c20983e69457219c45c908088230f74208980f189d263e27e817703f60f7451584150b1e08142fd83dd0ee22c4c46d898f18ce2f0e067834b2d992c4e12096b88f4b19641f283e30d6a1e94bd44a2b872213f40fd81770b1e0f742108a2b11b5263e10285fb26f21fec9b888c1043a20a44c744218dc207142a08f6d01de0904210417783f613f40bb83909547176c2f584f4902b1f343e7812110ce3cfa210c34f27ae108440a417782ee2a8c5898bf917de2f0a589d44512f60d246334aa397725114621439b90424e6a0bbc1770736092446d82050bf6170c3ac9493267e062410d87cf0faa219c459861f0c42528429287310ed21ab437f8eb3198e288e030961487370f741cd442182e605bcb198420873703bc1a7854103921b84511839b013a1c84356816d2fa21086b27871c87371d642e18f6d01de0d3c2a081c925de59544d194932a2a05b41c992d7078905de16c82050bf60f742c784211626236c12485c3154643a43e688651152104c10d839b29420dec0c481770e62540ca464b138b1e0b6410285fb07ba170c511837b15461f3443288a90436187ca5081890b661cc40bb87210d5a38da0bbc17717d12a8e2c78121275a3042511c41313812056977831c9003610440043e7840a312c1f347ff90ca219c234c8130f9e0b1e9b0820683f730dc0fd84fc858b19643b8820515462a141f297a7058e560a0fdc1fb075e1d6440a92c110ce1f3c10285fb0436062c43285b506f6183c162962307b2310a162d37f10261dcca20878707ca58ec1f1857f0e9a1ba4162835f107e1ffc2344815840a17ec5918c030c3e15e42d99441162622e49b0947683f708144928a23124a1dcc10285fb15fa01ec60193710436187c1bf8579102a07ea625c2bf128d30de61b84fc98932a8c0ed9726986f163c8b285fb16462bb603d83cf15cd249664883b1164513f61c8892509fa2bb45c34c27a07621c2576caed11b60d1c3428ba695db2bb46138b37186b09049ba4c27974e150457681c90eb25cfc5cf84af2c6a04446138b6d06c63892613c5f90d1250845a54aed96f62e9c60788db0ea62bb459b981d01fe044c5a58b9f05060d0ca6d86ed27dd2bb6a7688652d561db4b9f85b3268e2e7c5c880ff095e11ac43a49e58442153412490c689fb27944928aed17c613f461388db181e3302613c5c313fe27ecc0d824118ea309c99f83d50686530486144fd95da2f8c64a85fb083e13f446d8a11184d13f664a89fb048213f46134aed9a1a33024f2c92507222bb44f246dd8dae1b72610c0f12ba130465ee8aab97f21db49b583cf177127964f28aab27063082555c7590b86072461093e7083651bc1e4836f00d6566c1484a2188364e0ca3783c906da0dbcacd8aaa86a3103c1a849e59442279446d834714561a146574a2b868e17ec50886851885284614183cf18225d024f2ca1113c327944f0981b17b92846a918c2104260714bcf8eed04824d54c0e93670226069c050802b147a28ac508875329e930865fc8bb9183f0d0c3424c1d8e621982510ca2111b617ec6078caf1922310c1e58c1b91ba304e1418c11903e209c40293a727fe187a607c3470d0928866038241303a08e47488c05083228846579473188528865108c15189e2fbe1a4868494432fbc5104c058dc23012603cbf917ba5d345e74c0593820d3c7b680ef07d65aba5f7c3d507963082127c66b049d0d6e2e187cf26c20d6a58bc34330892bb60ff85fb0fae10b41a18221162e310a555c2911d4e003c55549c39a1a32ba4e0cf6d25fe268a4a5c3432d89145e28b80a0928f1f3c9b0821d0f020324b25435b84364b0c0c4873106b524964928ac31296251c44c8ba6924b) (ReplayFast.packedGroup 6 0x4fdc2858a27270e276207bcc1718e20f3c07b450b814209042e193f72a2219143258a4313d2267c517814d0dea1bb46bc44c18a82017c11c82132f3e0a346d0981d048213046028419213a43b42858eed0c69000634f95b5000118d631a8c7f19423332285c50b0c6b355431a8c0d18e22fbc62346359abe5daa285c50b1942157665882831889142e85d8c928983028407f82410b86155c9fb8eed2a2218f400a825704b625240a6845f0a163db44d689ab136226bc37689628873340458142c18a520204b00428b949e358452641e18eda35820efd44d274504fe35685bf1aa5017e145813f03be017c0f08d470b5a5aac6508867058a2bda02fc5570366104c0c990290eda251402f8c77040a516483787cd0f9e08d440988212d4e3efa0efc97103be16b4b558ca110ce0b0463c41df964a324c66185b12ed904fe145813f08724a040ef93cf1a464a0443393610c024b0c39b873314661db4432937f0b5a0dec47f890307864e3cbee87870ea21ac431a88113019077e145813f0872017e14a86012502219c3508a250cbe1f3c0c9886927924d84432937f0b5a1db4519910504321334101803b2fba160c3c382eb03be017c0999841111d10e6145813f1a46184c1bd86010a921db421c8b0d058a208445c842d27361e1cb1d8a53010b1b9c1948b1d010a14ec08984a90a250b16102876d0c2618042a487cf26de4d8441c958d28d64ddc1628a3288731db430986010a92064c2d88a0d0e6613043ac8439141a1cc4a478cb30aba208421583d9185115760c987cf2e02064c3b686010d424d8451285fd1466110465c86cf2d8213dc54f8533068e32f43768ec88983283439985b10eda184c3008549192e27ac4f3820528b255cc2ae87cd0f9e1f54409937f104222cc260413f9a460dec3008549027e2c3c59282050ee2183c2d696ab10ca219c409883f0f9e4d84ac6946b26ee1e04162c4c5058904fe30081930b621decb558295116e219c43887310eb21f3c35093611052523ca2c9409043228943c08cb51aca032422086cf2d822a84c098347027d1dee2d886011962330c3ac820528b2157445287cf08821cc4410948f199a110c669820518924e6c6348f6d155d0a2e145877b10a92bd63768d8f29b5215642a876d1902351c2d68ca12d562bd443293e726ea4dfc12681132c762bea6a3cd5515fd320642a876d0aae06cc1ee8601032616c44a28d472d562194433937f0f9e1a849b08219144a28cc0648441099a1b3c4d38c81049a40a481083eb205532063b696c118da4f9c089963b1901351e2ab81b318e2106c9f39375049a05448298343182d215642a897196023284592485592e218042d88e65192631ccb5593e726ea219c12687cf0d424d840a2815328120864512878108821b3c26684f7190d1dee14581e183c2351c42a445b87ae56ca0f0c1e1194221520f0cc93164a07844a2428b9a464e0c22d828b0ef635d45838c0f149d35d6399876d270618040c985b115ba5aac432886710e24dfc3e786a126c220a410c8a25146610d4266939b0d0a0f0c3c388cf1b812b769c18a9b068e35d4611428ba7060a2c58389d78d0a0d0c56e428b8b62064c9c186010eda2834399828b2d562194433937f0f9e1a849b08219144a28cc06484cd086a110436796c113ae5f741e187871b830cfc3a886e90f510a2e0c9938318460d0c1ec96f30b120a2a6dcc76d067e10b476488210dce1bb45f48ca9194614ec089972088b718046588b090b5a5aac0c9886510ce21243e786a126c2502410d8219144a1e042e780c9099a11043678ca52d8213dc54e85330a7a32ac22d8c9e9a47348c5d593d3278222fc1e793a725022ba2691cd23164a36bc9c74db798d20d246224daf87a20f3c57544d986a6076a07cc4d901f1312e62593e69b43044cc0e4d9ba7364c64a204d91868e16b430097dc99d7330c6498ceb196119fe0e286190b860904723867f041e56526c7d7d70f0d362e3ac97e09b131d640e481fa940f35dc1e341db840a1dcc0ed4a039406281cc0d4d87955e290c5238e4717f536161ec90c2916f32c481c8c988beb0f442fa42c5831e0b1238fd24f2fe21c7c45b4d81869a35d266dccdb2fe935fe102876d26de4d841f297c9146535f63dc8825085935eea0983a49af30f3c1a191de9aef16a43f797ca941b180445294b5141935d61ec807d28092a3e08185ad2ab22a3a081ca9302062a6a6b8ca7325023434432918114dd29ce54d87dd14e525c60cc897099ef2eac3ee8cf7162135a60e285c32a224d9c04b8873083e517a6b2ccbb0bfa32d26b0c3cf26d519fe0e285c30eb2104499f97d91dda15540c0867e9abb22dcac98ddf032e063c454883910021314519471f9d3a063c97a4439840a5164ab9855d0f9a1f3c3ea81b90872204c9bf882111660954260c3e5297a10b4519871f05be1d4426087a89aaf4c64a104d558c021cecbb4956c9a9f207c41088050d4260d26a5d30703920d8ca9183c700563a9c16586912182102a2afd4650abd351e0cc83cb2f9d350e0ff8d4312fe34346384d43992649fc6394b1195aa2b5caac8acc90ab348c580938715fd1dee30088550ef622c42e8877e8ef718044528855161222c496141e18eda2c940f0877b162121569d388552502283458346b98d720f920edc1db085920063b881ff0c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279409281ff0c0208740c7819726c221942d683af06f65f742fe8e830ee20a122fec34318550ece3e68351188a330c0e487590b8618042ab83b319a617f40c4933f03ee0d0c1248163013a055c0b296b329a61cc42ac87690d2a3e5a2fec601274633443e8873110a6523c2fe8ccc876731143ac86010aae0d0cb598c63085a1cc4064881f1042523c1d988130f9e4d849778c7a8f9b0d443e681ff0c024a043eb842d24fe219464c812110261dc440447cd86a2330c658932d079e066a3ccc19300be0d442e186010aae15245f38bfb040a1dc4307928110ca219c41f87cf26c251acac693770f0206240648731098a2fc43cc875903920ecca4797548f332f9c5f0938f079e1e623e3cc731a623062298c3eb07e20f121a8c3510f8e14c42d696ab194221c460c8829308514c6649873b0a62324a1a8c7cd03921d641b183c702f21f1c2e18d770bca165c4008c4506860d443ea840f069e38ca1a8c2491b3e0d446d5480183fe18042d696ab308a219c3e7854d043a062400447d59b6e3a6407f810910ea335a3e6c7c70f9a16b4b55886502424a1c58b8c248f9b32c46988c448f8f18045fd85ad2fba0d0c5de463d8eae1d5485542c197562f7a14acd7707910a163c084c51001064e02f82c1050a34340c98c1f1591064e300928110ce1a845128435052a064c9b087cf10ca4dfc2d6876d2e8a1ccc10c84cd274a1a141e1878707b20bac3a886b112b61ea2142c05f05820a143ac863d2ec62ba43c1c3430f0918f6123855715aa2eec0c98a0d07b2409c3989609291e2facb0785b181063bba142c05f050a0b02162c3cf15910b0616082c526662c5c57542c595ae2ef41ec9802858318046228bfb164a0f640ff81930b6225ca142ccf717be5d8c583419987aa3092081ccef18460f5463840f7848207142e181f52a2221cc04b81b70052040a067c2ed1ecd032e19f97dc80bf017c06580cf01ee364407b85ad0aae3284b55886510ce4dfc0cc93d3058a0a120cccca10aae27340cc89cf0cfe18f2142ca9118d626ec4de867e81ef03dc3e3811b050a0b046aa87828f8f324c6728cc289f708149b79467128d040e33f8d6881ef155c0818d551396271c549867f01ed040e2ab8a4714862abc33f8c45068633aa067c0cb00be033c27d82010205192e0408e3d276d040e940810308224f3c1724467898a119c15b848685cb307c53e4103a502219c3e7860105ca107c120810289f7033c02f80cb09f60dec32583af0f060b02286c5d709f10b063ac876d0b8618045008a05068e10b4764881f1042208c41286e70dd21bb4375937f26c220ec3dc94bd28c628cca3b85790b0a1d34398873719661da442d86950e2a222461480810582331c36a80ff0a19192e1bd864b02361e0e162839a8c97046c64b462d838a1864aa28c8319b600aa27dc0cf00be032c27d8773040a0dec0ea86010ac20ebc20888e111be0b1441088b9085610b43c394bd06861ba437583290e9a0f6c1f2880d1026216c454873728c5158620f856113da27a4c0d8a9a8ac34f4c9e088b9079e1f3c0818241150d0b96940886726c2518c3998a3310ca4dfc9e9876d0f9e204c2d686130c0215244678a9711a20f0c3c3820518ba1d44358883907ca0b9426287a889f7280c54f40cf8196033c02f8411075e075427d85ad2d5621c4414939b0b5a5aac438882910ce4d843e7886510261804550962327464ddc2168ce1150913ee300855719862abc1a382050eb2170c6798bc32d665b346348731019203441378769291e334cbdd95ec89831cc4b5944218bae179427d43b38eb2170cba740cf8196033c2d6805f0c025aac43387cf083e040c120864a82070714a4b93fb26cd033e02f80cb0b861864658841f199e3112065c05f0196155c9c1841b0eb251bc1b785c3038a0f24acd883127cd032e26080cf0196040c940887110524e6c547410382060a1608d8d5518e1032e0658199040316b4210419999422a52065cc93155e2904658873b0796066430083472e461f1c4108d4f04021f3c3508783050a08642b0862d0cb6032a067c4c100be0ecc067928110ca21c49bf882927a64e6c3bdcc1f14f5033e2e1876d0cbe0d1cbb58c2313d6279c2168ec9103e208441188250dd21bac9bf87cf26c220ec3dc94bd28c628cc3a585790b0a1d343988737291e1da442d8c9d0d2a222416080810daa121c06785590431197e54381e11535142e9ec94da8767155c32f850b0c96548c0e285c30442334c6c38cb101a231141e7834d0506511c40f8821104a20143e787b907660864160835303123334a8a86ad1aa6026ca8992d90e8a0eaa32fc50b0c9612bc29996352a46170c1108d8719620d1c622828f079e0a0c8bb83512309142e285864b19623a4462283cf0506461c11a909a8a170884285864b8b5a1804b55938f2fba21c44148635079e0d3454e4635a7362a22285d5230b86361c6588cd7068e041462283cf1fee0d4480144c180be130428540f79aaa305c1a180f68a1760746d086350a16192c6aa864b0cbe303460f8c708cbf4f049c38cee8c9718f43258ca11961192e1e581990c02328439d8c450506353ca23463d9926306447d8c728a17028412081c50b864fdc9b3850b1dda06242d694c5143255644e946358c6a18f46aa8c85270e31b231eccd31942321a31ac0a10b86) (ReplayFast.packedGroup 6 0x157474893552c4a427401583e90346061a06acc930b76153c30c8b2507ae03543ac81d126ea4f9c0a8814b188a35dc1a196491faa020c66640d599262c940c883d7148a290465881bf01a90d9e66c8367048230d4c0e8c431d2232bc1418343213a240484c4367877e2c8a1abc60727060d5c2a785bb03ba0d9c22a8b091b5e2bac609842a88ab4b04438882922ca0ede64d8c2486cf4e0c30c8cd319622c941e8842b10422fa4634834f081e3114b3c855d068645e21abd383147e336451e8caf303645945914287990e32ec1d88b1883bb0714120908e81ab23743e4881f1042208c2bc88050f9e4d8433093c9076e4ffc445821928121ce439a81dd06ae0174143820301aa1b443c0427f8a220282136c3d107b2308a0efc34917d25b920d6ccc3188a333410286072171022e02f84bd050a16ec04581ad0826077c0e2824126aa5ae43ac90d72ec22ffa0efc4bd050a150440483af03be17ec13692c10d662c3c79490ff0ad509b6432886710261f3c9b0826d2e6a1cc433085af0322081c587426d83121184209860913b61f3c9b08661043250249d1873101921f04b94878108aa09fc16795fb18b1077e2098cc3164a09b464982050c0e1cc40c883d703be31242b5833b0f1a31a20d6c08b0c12276c2dd854f0a821864c138747035a3d6c0c4856b137e1ae43ac81d129ba1da435187170e1635dc1e3835306ce0e4c1cb864d0f1a12c427c8d110f7a06e462c46b9883e1c7c39087d50d72044caea47d58bf61f52404c801101a20240c885fc901b2c3c5848797160120263e68c99076231ca400ccc31962250c64947d5a5821f34433980b19311ae62fd8b0f163e2c549d1929d2c61022e2dd854f0c32084c04581c504823d6c61a82391b425e7cb12967926aa30140508419213a06940138bfe834b1ae4015408b8b76084c2a785410c321cdc0d2875903a24dd420d93e70932052c04586ad2d6d06964df81a51e521804390854b0fa31f543e88b09032231ca3e8c5fb22ca1f42300cb251926064438f41a5937e276c2dd81892dfa152c3b587d50ad6112c300873f255a06923eac7d51612327c6558c730a425cb23eac5fb0f9a1f4658a8b1f160258c49c588dc8f9b0f44456476b9962324c38f88dd0ad630744104737937e084c9c198270e8e06243e0856b08821c7c2fd87210a961cdc5848c9f19563094041916a8e6f17ec6d788ad162a5f7c5754721922a45944f7471f964a32c466685b70f911ae64f7828313490d561aa8c8e8d6717ec960861f0b662c52308c66103224ddc63c41a58c12276c4df85bb0a9e3ca422586012dfa19340d28f428c0314fc77145fda2ca31ca2d7d4a118f109b6661826d192515260bb8b208933044c50f876a850b05dc66c4209b0321e1409482090445065e3089526832758a40b541079af60e9a058c7311435017e142805f0326041c0cb80b125022194b868f630b5a180419797dc88cf5d843ac85c30eea1da435486a30e2e1c2c32682cd1a1d02c62e184990eb235540ff86130c0215244e289c9249e1e143b697f130321e8c39887330e6e22e445d948f0ed21f3c9b08839107631f434a821b2e8a1acc05885af182e156423344999aaa350a0cbc197196d076e04e85432ee1065e1a186851aaa2f420c7c499117d041e0c7837b050a041c1d78759032e076c0ff86130c02152492787850eda5fc4398834d30320ae415b948f1aba493c68681ff0c0228045028cb30f4616bc45c88bb117e1f3c41d933b0436550c2ac8587090d076e142819303aa34343b6871f1851065e02f8193031e041c14281970846076a256c1c90eb2523c87f872083b7307c0e48759078a0d4c5f2834303b5065e02f8193050a063c08383af06f6184c0ea86010a922ec44ad895f177608143b985ad2c464a0476883c307b6219439987370ea22034409883f0d72216a083c18f032e0a143c28107069a0a140c981d51a1a1db43ee871f192d065e02f818f050a065c6b8819b069a07843428bde832f0a1402f818f0326170c0cd876d0c02155c0f08bd517be16b49408ed10d0a4dc41e1886510ce21a439883490e96204c9b0883b291e2f0463d87cd25de3db20c7c193050a017c2fe818f02f207242e1875906c60f1c6bb85e70e62493a0c7c28500be064c2fe818f275635c20c7c125020f07fc30986010a92343492787850eda1cdcc0c87dd13ce27ac3d188b9117e1f3c9b088392676086cba280b10d66088c0cb818f05d6131436a8107095a22222fec5fd02f2170c0e4875906c60f1c6bb85e70fa2092445a45e783921d641b183c727025d842e185e68fa305e42e181c90eb20d8c1e38d7727025d842f285970bce1cc43b68ed10fa1179e2f383630eb21da435486a30dfe1c2c4318dbb07d60b3481847d197761f441a1853b1d921bb45f947d197760d0c76486e70dda143c5f947cd8b5a1804aac946307862f64398874b0b0a51dc3b48bd70d2a149ca1547998dc215041a789a31eda1c7435692ee8bfb17f49408871105221949bf842d27a60d0c5d745fd97be0d469e083cf17750a160c9805f050a0d442fe87990f9a16b420981ff0c02391494097dd102a2194433833b043a1dc440984fb07ca0b7443b47cda8d2324a3ccccc3194231e22fecbd319422fea1d9caa72e8230ea142c05f03260d443cc87cd07664a0443387cf0a9a)) (q (ReplayFast.packedGroup 6 0x22e42ba93a318ba08143fd936f26c220e401b83e5146612fc16e87a483c70ebc0f146d18da217ec39a878d038a090461a8da126aa02843e4880d0eda01e2406cbff185a261a3e4c1c504824d540f0974d13062ffa3c6c7350da216ec2a786190e7217f44eb4739875e4f040f08bbe8e6b1b440ee938313ae07743a385fb0b761d4c9e083cf11e623dcaac93d30b6622e457093610ad651dc356854315c6168c3ab849d2c4e113c68f8ae48da31b4461a93e702261db458e86ed1d920d0c57446d18da21c7c6d081030856207c9bf93d32e7632a238fcd0327822c1a368c1dd27062c1c0f1ccf92781065e02f808b032e078ca2593a507b226344c88898847b17740fe941483c703dc0f1876d047a1cc4a3188a91166204c9bf88290f0e10ac21683d718ee0814b63423d8b76163c3b686070c2610ac11e936d103e20840c481910afe1f3c9b093b518ee3214ac68a33040a131441f46b99756325c63885b78ee60d520f1c0f70b76153c30c87470d7206e63ac81d126b216a434a948f08c635dc1e3835303c60f646148c31150a06e42db88170312076441d85710882121a0f1c76d08564db440f88230b1215e440993c903c62a14614808319651ae607b84998c26181c3b68bab192e0814136842b047a4db440f8821031215fc41f87cf26c2609c62e8a33098a328a0cbc05f0116065c07b8619093218460e885d3883615263ac85bb0a9e0a5224cc499258221949bf876d0a92160cc2345498bea26dc4d9889889334e0c96088711052326c2fa8989130a22620cbc08b032e12642a4858f87ae0f6460b45498eda4f9c089842b047a207c0c8937f2c76322a086c10d02d512665d583bf98e206b60c883d72dc608f20cbc05f01164e0c07b85bb0a9e18645d5876d1b723154207834f184659e41a191791d9243148f18337046a3fe20a7c7470b764ed40c4826d0eda08f207bc14f035a163c0cb83bf093215242fd807b01ee2bf41ea8ae68a9327ec4ff867f1615126651d8a370cfe2c821dfc197029e06b42c7861308222c2c2a48b21040a1dcc25e860526e231746018a150c4215d42bc84bf1bdd065e0cb814f289627f44fc889886ab06441eb823da6da10ac2c48579280d065e0a78cbf035a163c10287590c0e3124632823d0722065c1ec8c40832f1dcc309842b26da207c2bf937f032e20fc3c38cd509521b9c415423d869e1dcc0778f6d047a22e43c3963b0dce33540898436847b181c9b08d7f28ee4bba0d6c14f035a0d541d7841f0bf61d4c1df85c3038a090411e93552b7a044c24c80a1079e266472344998bf601ecb7989fb13fe06240f943bf95da2c2a1aac1ad029e28ec51b8b21197e606c3b98354835b0f44c01814f2f9a32fa0a7c3bf0722053c24c81ad0ba630d49f3811310a22c6a2e9c76d195a2c146d08a51194d06b63b684d327ce044c0d692c110ca5a5cc0183d7191106b69f38113035a323a2bec3d71a49134e4ef8cad13c6226224cc14f03c25d3460a414f84424e0c0a789df13c232b44f188991609053e5d583bf072218143b6814f27a607849b888b9117e4d849d387810c42132c10c818915ce07141209366877f12f40bb876d029e323cba68cad186a106c5908499035b0f5c6928cd4829f28dc51d981b270603566278b208117022c30c805f01aa053c20981ad077e0714120935516261216bb08d8d17fd0efe06a8607057e0efc5878b0115d608143b88c490686508457996b310420d3c1f343bfb0060f5c1ec8c18876f4b0443393610c210afe6498cc3164a4f941eb89f6835b28fc66c8a3d1922330449287970cfe32ba0a7c05f011603543038619029e153c2dd874703ba06b41db875903a244043b4948f29ba1aa435186ff0e161acca4d886510e217642ed8813105253dc3268d770d9a0f1c15f835308560f7c58783d918550ede30381dd034a0efc96088711052600c6d783b6877f183c5878b09040a1dc46d783678856588c41088290aea1f3c9b085d309a656321abc7d527462c3a0d6c08b0c0e017c06a814f03ba06943a385bb19862c9410287712dae31a41a7835719621d643b4948f199a31141ec8083035a06242b883432c2e3c621abc2050ee25b5c634834f07a210ac40f882110261f3c9b083e52b1a4e8c3c082bf0192062436784cb063a15c49798c450a860d0c8ed41a58e8e16ec2a7861919a632ec58c92c10b6a45944338869194a1f3c41d875903a24e8c2d48769291e06242318695198a15c461d84410106121a0a7c285147e336451e8cc10c1e606c102877116464b042da8c4d10ca219c43487590f9e4d8441d958d29421e0439884cb099a1314a47883f199615f424184852c460af462140d58c0e084c1ab836701aa0efc0e28241186a60746d0979f1d224d54b1280a10d72053c4f78c73184a32ac01583d5068614740d196ed2892327a0a7c0a1038a0904b129355029e0f2c46e881f104e20149d3861f0c4216cc9ff851d199206940d19448829f02840e282412c4a4d544e68c8d183200ac28e82832922053c85146b99d22289c6528c3b00560a0c1a19491029a42621dfc5bb0a9e18641df85fd8eb207442d7c41b052911864358620877f035430383bf16022c241e588dd103e209c40293a70c3e4ffc1418aea877f17f41eb980281ab084c3038a471486334c06a81c5048230d4c0e82392f3e) (q (ReplayFast.packedGroup 6 0x7142dd854f0c32140c54d418bae9a2a4a0a7c11b075e197a03bc0cd049a4dd40d28b07077e09349ba876d0c0e2c1c4f589e7032e16ec3a3814f068e4e6c6518add1d92207c41080d103da06240c586e70dd21bac9bf87cf26c22fa410e8ca9276250fca318a3318aa080c2ec874d0cb2103c2478077014e3bc20d2c24d26ea046c0cbca5317562a6a066c8db019a035607b8176819b03340e285c311b6046c65687591441033646d824d26ea03540bb978110ca4dfc9e984d31609015e02b8085032e0afc0d280cd04d6104c0e2805f07620f9c102889d07660edc61d85bb07fa1cc487c9607031216cc7948c3287fb17ec9da856b03120ff461943b3840a22742fd83b287fb0ff49d143e780be021402b8197057e06940e280cd076209ac2098c7918560ede1ea825f0e261c1c38d8717246648d491792310ca21ac433d852d0a4a1a5c42e86ee876309ac0ea85fb15422a741d88aa70ffe172a1d8c41315422a543ac85bb0c120ec439893b50ed22a2431d90b503d61c5c1ea914d1e4e0ab40a443b1a1f2581c0c485b32e1d09aeb0d90fb1eb62a742208287194903360428057032e0afc0d281c504d617ec02f80cd076208143cb889d0767321c1cd87cf26c24e8cc1293768763017c04280cd082631e41e583af083e48b2066c1d50bf60dec87d8f5b08820a1c65d8771040a2f0c61d83b3069a207c4108c5f2d66204c3e79361019a4e8c3d28780850f0344bc0889d10ce173c422927c84d717ec5508797152a3d6c2bf8aa6834b021402b8197057e06941ab824d04660ec41f38551040a08cc1438609082636a42dd86190ee209ac31d8b0084d717ec30792c1076e21944338731107e1f3c11e826a8aa317ec5878c790b6a4b04c16819107ae21c42a8945310525b4a1f3c7590e8e523c61386b287632c244048ca530521f521abc24d1542295454e83b10eb22a543a38a89291e0f6455280a70b6106960428057032e0afc1f383af0bf620243a38233034a609c2b581890d664a741ab43e7af8e295215fc057032e16ec0428aaf057e16bc658961b19261d6466187710c0e08145e18347273631a4b5988210e6236cc1f345af955e330c1d7860710023d6c66980d118be0d3462242bf80ae065c3038085155e093459285af19620afc2fec5bb0e8e4d646228717069a36122d7c3af0c0e330c1028801273220843e7935b27461576c148cd2895316d4bee41dd8b761d1c0d581dd21f5101eb0b876883bb3d6cb0c419780ae021402f88db050a336466080d10a56422ca7f413da71a5e0209dc7591895015e02f8085032e015c09e813b046607740e285bb0a9e18642818a9c83bb04ec126937504662a7209dc1dd095203fc09d81c50b76153c1098619080e140e3ac85ae880f16ec2a789f113de32944ed8609080e1b4465585a90a4a1572254c13b038a16ec2a782130c324f9c4f889ef194a276c3048407273632ac4558826827707142dd854f042618645538a9d11ca239c3ac841b28de0f241b787ef027507762dd82130c3209349ba89f1153a2c244f78ca5258218244328867109209ac2a584a9195603fc292850329aa118c0ee8c9e827b065c2dd854f0c3217f4658413b8a9e276c30492ad2fa5015e02f8085032e015c09d80f7027a0714302857f8afe172e47388e50b76187c31085b30a32147455294e9155115fe4388829288e18d209ec13d0467034430285bb2f023dbc43381890f9e21149b0935b0b9e174493e8441267a15c209ed16514a904ee02b8197155e03442dd823301fe0d1c21688250f724ff409e813b19ae14a403a85cb199908ce55780d10c0a0d1cb66842d0ba2208441387cf108a4d8410c877f03121cc42b893b10882176494c86af19ae14a4a6c8ccc80af065c11980570bf615fc5088c3a8aff065c11980570bf616ec109857f0a3214b429288570c02152c50c86ad2a1518065088c3e8aff17ec61386208abb118c2ae44a9937e16ec1098e610b4a1c8439b854b0fa20776356853d305d015e2fd85bb0a9e084c30c8aa711ca239c0ee89db0c12152c0e28f5b0da22aa42d48a9508c60f2c25480ff0aba14642908aa50ad63ca4225805708da1cfc0d19313255a1b7493d87948abb17ec31088650c02219a254c21311ce23942a58aa9038a39842158827274e1884b1885190afe2a92119c19719a61864109854f148e290c4ed86090da2152c66b8aaf0b76157407f84a9038a3d6c64983cb0b5208cc1a392ad086211b440f8821199a212413598228da31d5c9e392ad1e851806424826b0a0515fe3568f29089607ac25044a9875e12a22aec213148e290c2a58cd7155e0ebc2dd854f0c3204142548f5b19260f2cb3c855d1fd512a639b86012bd61daa230c51d08c256ba135c54f0b9e12a413585f0880f4f8c3bb92ad278e5c1a0eecaaf154e29540df87cd308e0624c138a94832f236c1428cd901ef309cbc0408b8e8e526c2039358810b022c02f819701ee1b440ee80850c3207141209355090a10e62098b12810b03dc0ee80850da21ce439a40858da2104c3098b0d040a1dcc3038c4915e20d3c27d8821117210b4a1f87872c7615fc04241dd81ee1b440ee843909b21cd61638c1f15bd13662dd854f0c322c34583875903a235dc57483c70686136221cc37b03c60f962fd83af0c261db4bb593c126a64f4caac93710872) (ReplayFast.packedGroup 6 0x153c5e88bfb040f2eec1ea8bbb03921d641d781d50856207c41088130f9e4d84103946317ca1cc43b48717068638c48ea91d71aee34ca1a8c5bb0e865d6203cc05701ae06b402b8078857f0a4cb24426b8a8214ba03cc2bf0bf609ac3b68d1300f10afe2fd8bd317c22ef46898c1a835b2f445ef974d17f506460c881ad1a1a06b42fd81ff28462c04a148aea835b0afc0d68aff15d20f54bf841ad8b1e5fc20cbc1bd07ae4ef20c8c247035a06442fd876d032e2b2435b8078832f4e9435b83d7175906462fd8ad717a62ef42da819107ae5aaca29886710e201d404187cf10522fb410c84310a86065a162c51b29a906b65e88ad5035a2fea111c2231a1a0b1458097eb16110b160de973d308e31ca15fcc930a0a2c92111cc950a0a08120cdcad717a6116c5f040d780ae046c2dd81790e8e035c3ac961b26b2523c12387170d521c540cd817102e603fc06482c503120afc11195f70fb10afe1238759291e077c15f81e0858b1d1c2dd98272a1215c215fc76d0bf64dc410c41e195ae2ef40dd8bec83bf2b545f58bbb0377020c1ec8eee8337153c980932681af046c3a3805700be0afc0d58f5b21f6181c22082c503b64bcc1d680d703fe34340cd8c9f194a16cc29396ab10ca219c3e7884526c22fa410e84cf18ae13142078e831931066e9438d310fb2066c61d8be92d91035e0ea81bb17c22f643b682c701ae2f542078bc083b70274356951703b5035e36980d72dae569c2e784d4837706ec9e9875303c222fc1e18bb5274e16cc3108bb30a3a02743568791176d06ee5de8bf1079e077c5e281bb08562f9c40f8827081e20149d383a90c3e0d4c2bd8d92858b3d6c162860703fe18541a88cb113ce27ac651876d0f46606445c88bf26c24cec5199543098a16021a8c1ff1a621162162cbdf06a22fea15fc05700be0afc1628d0d0706115458443839b5e4cc2172cd0d0d6621940909287277e2c22162c2e5058a2f84566836792d2259444c42c587a20b121adcacf0b662c42172d803159a4f0456b42c18312609c5f842bf80ae0a2c136c26d03fe5fbc15f426d84da33e215fc1ff057e0b046588b070eda60c2160c3d112fe2c9215fd7f1266232c2145cad505822fea143c6ad03b50a165f6974d17ad09ae5e98bc703c22eb2112c1a90ad9081663887dd192506ee3b882050bf6183c1b3419781925b6208dc05700be046c0cb82250375097e2a681e393161f3c0f1422583fe17ec6868c912852310a101c98b0cc2078e2bd8b98837717ec5e78bf90eda2ee40dcc3d500f1069612381a51a1a2c8c0c58c90834b06cc5e7858b15a5065e6478a3514722fdc66c818f8c0e07fcbf8924f0f460e3453b418b837a611a08dc05700be046c0c58197031e07541d781a51a1a330425687ff199616ccbb241a597c60b1c5fc418f831e065e0c5811b075e2fdc65f819719b2564c2348dde832f28d451c93bf0fbe23043d18cd88317046c3ac817906c6062c0c785c303920f1c6bb85e70e623b445fc8b171885063e0c78d0d28462c8a0c7c97512ee2fe444c8ad283170d8c3ac817917ee28e451a8cd903fe181cc0c87850f4622e445f87cf2676086ca2d822503122c840dd80090b86281a08dc81b0316046c2e185fb15564a9c943818902422194bb286210b661464515809d0d5a545c252411b8236062e4e18bdc8237046cb9e8ada82372b4c1c18bf881ab05dc142898f17ed02161e8933080ef06446c0405780ee015c042805f0236303c06a413bb05a5cb206ac0d5031e062c0ea82c705c9035660780d50276062cb0d877a83170b94a258734827703541d785f502763d6c0c5418f83c25d3453c418b83160b1c54b418b8bf6184c3b6955927a607849b88575117229f4540958d040a1fec25f883882770dec2fa83e48237017c042805700ee035408d818b031e07140cb84130c0e04ec3ac81b9040a06941ad839a83731d6420985bb18ee4e6c410936128c61cc43b48c290e2e097a09dc9e713d604ec64b419788262a7c54d8a93040a181c3ac835b10425084543418f8316063c3b68197034a06b4488890d027506964e489c50275065e586835518ed063e54f8a530b6e2a4a0c5c11b031607140c7418b8e8e046c2dd854f0c3206940dc84d88237062c0cb83af0c0e046c2b0418fac363d6c0ee8a9b192e328c3a58205031e52f20c5c18b0826181c3b693d32ed65d3445c833b069631dc27d8c50834b2c1c24c81a4832f0ebc0cb81a58d721c7a0cbc3af0932078a06ac8db01aa236c65f8a39146a04ee303820517860d1c6cd939b2d663ef4b6687510e9a208437480d10f525f02066c2130c3204ea03bc057010a017c0668077032e303c0d241edaf020a1c7b78867088206249b097db0ae106960d281c50b76153c30c85030ef506962fd93d32ed607849a9974d117e1cc49d386210a320d1c53c81c5042606ac87d95231eb60774847856f2a2a10ec2d185d90bb601240d28511022e08d408a97ff005506965418f691501065e0cb8085049a4dd402b805f00ee303c46788d11132293a0cbc085049a4dd402b876d17565dac1a3828a80ef03342dd8077029e36fc0a7849b032e07142dd854f04261864281876d0c0e0d1c9cd8ec9103e2084376937f0f9e21149b08ca9297a518c2a5874b0e62328caf180d126b6327410c85cf0a520624a8684d0832f)))) (q (q (ReplayFast.packedGroup 6 0x403208cc12502310fb612d92ad0d910f9e0af90f087cb0184314971112910efe17a956681b708d450740ad805e02b4bc487af01b50ece5ac851d16b50ec624892f2875701ac321439b94b214ac5a34155806a19540aa8383ab6a599a1b3d85d2f110d6e33883091d6d0d6601d81370992553c071435780760bac2668203259e038a1aaca59156601fc5a243538ea6556a172c74525b10b5e021965e800b001487842c785ce4222067d0f1019e4222162c76d12890b066e48d7683db34fc4ca40d583da0352145c34f01de572a142c3ed07e60f1213cd4fd021e02920d6c537035a578a136c6ed0a3e0414a36423da3aa0b9c8a6423383a6578a112c0a102262532111c1a106ca529a10ecf1b024e3fe210dc34f01de5b3a10cc4b32a3d085611885a8841314b44be418b93523a52073c0e70315081e0568668840b00cc3154203899a11120ffc14312f107ce0a58a3083db16f411241e38a6e282a0f0c6412b3500f601e977683bf1d5c68f41bb869e10da0dcc075202506b62d1875b29d5069619183190db20b5a0c8c1050321068e1b494a68333068c10a41918dda0d1c9cd850b1d92207c2c285cd2d1d063e1b1946e81ab14f406a980880f3529c03c418b8a824b520bbc6f1059a30da09dc6170eba5c1a08dc5250dda141a081c6ed08c103562598f29089614f40d1931281a312ac16240858b665aaa03cc1c504824d540f94077887a10fc28b405f9aae4f4a02bc05700be01e4042811b2756015c02f8079010a034408d80d5020616ec2a78759049201dc0e4933f06a206a413e8c0f17a62ef41ea834d1b4e430c38b8d770f8501de2dd85fb00ee07b40bb813b15a22b2435b834d086220844139361274e518c43d8731108d05de5d68acb0d6e0d349a292c080ef2f4c56b80771779046e06880d50492046c0cc8d0d0316295499f89e50312078a08dc0d101aa17ec5368a750eda06e4534410381aa034412488db02ee3dbc0c4933f0349035606880d527562abc46f88e1031e2a4a06ac0d50b76153c0688bd117f6040c1038ad482072fec3b6835517a1035606888db17ee323c7a08cd881a31d6412480d1020603542dd874701ae4d64a4787170e2a029c06b87470b7607fc2fd83af1a1a1acc432886702421f3c2a6821d03120324c13857104064bcca6683ab01fe0d8c318835681ab07fc06a410381a21d6412481030e8e035ca4780a703c2303c0538a4b14d206ec538410391b6303c5fc40d18492040c303811b0322035c0688911121a082459240d18c0e17f445397f1303206241ec80d1304e30e20c8c607147228d41048cd88237236c55780d72fe2294c1ec8a8682071d645fb874701ae523c05381de81ab064446d408580f2015c02f8085020603549d581992fd6046a0cccd0d1529040e06a8279040a3d0453940d581aa06b460385fb0b8607540818199178e25ac4b38be1058e07b45ea8bd90446219443388490f9e4d849618731276a15ac3e0823d03120a14220854b043608642968bdb0b9e5354093916a844721ec90a8bd703362f6a0ccc5fb0b8606641e5974d11ba04f44138bf1274e21ec90a8bed17ea066e356844683332f4c0f68ed12ab22f3439885b30ad62f2a081c10314dd046e6868a9c820729d4ba68a6c81ab088c14585fb01aa2b345e38be1214a1cc408d40d5833617d4ba68aca810b015c03c824900be021406b88db03320354081881a81ab2f745fb8c1101a906665fc8cd9020707fc0c84085810a040c686826c8207021408187470237040c2dd828b02362eac1b3411b85160d6c525856b03da2b42081cad317562f72042c103023606643a381ff05ca15ac1018085153a2274652420394aa227458c4199964a32c4557860710fe1574453411b83fe236c08d8191913a05da08dccad010a2c82081c103051629d45f08ad704660b043e6410395a62f748b28bf681af170c3a381ab1eb643ec0f89503080d01e602b805f0236035c03c8103032234340cc97f107aa26744d0818e83331e0c60b419183220d4c2fd81ff0fae10ac216835907aa0cfc13b81ff0bf61f5c21581c907625d840cc83830312080c398836e870707241d897610b764cfc0ed81f7042a025c048815702964f0c98382cb1426031c25994ae86df1d641a885bb0eea1da4a4786a30dfe1c2c956864d059a0eda1acc34318310d4e0e4875903fe16ec2a78c930c0e31141ea834306b2109c07f81091042335c3e78617043635dc2d4818907920f1c99f951708460fdc1f481630c3506662fd83af03aa06641ea8c2b095a1ffc1c18c32833331e42fd83af03aa12b43ff8352820701e406b81991a1a040cbf8419980f207fc06b81991962324c4a58c4486a7187c2d98c7e833317ec0ff87d708561f1c1e5819884f332c4bf58c9280f3017c02b811b01ae01e40c8835307360ebc0ea82790826108c1d9922c84f31d641a881c90b76153c1b781c907621d641a897610b76153c76886850e620cec3ba8769291e1a8c37f870b255a19341db83eb07ee0b341e382791aee37244208bac876f1b34baf85d928e24ec21b7c75907920f146bb836f1cee0fc41db87311da10ede2f085df0ed2318437f86cd1bed0ece1638bb107aa2f221d8c0a10c2e44021cdc5fb0eb22f4c5de83d510da187c31085b30a322fb404e86ad03b6505ca4743838b66187a1a9c1910b76) (ReplayFast.packedGroup 6 0x806100840f041a015c3bd8c0f14b50836100840f041a08e4c0e8da1186a0fac050824100ae170cc0d951104ae249c490892f029a07fc1e78bfc841b080420780bb27061dec02b86af0d99080610080570176303c5304201827a015c05d8939126a606a09ec057017604f42ab8933126e226455d413d8176015c5c38abb250221c4414805719362d0a05dc0bb041a04f402b8b3b048a080412480d7174d091602b8b3b04022e9cb0d81ab1eb62dfc0ed8b9d275a2e542938244840325ec105877107c504f610685c3017618640e2805712ae25649fb8a6706ba2dfc1008ba71eb62e7409e835f879e2d3a100c0570b8625644ab93f70402299a1aec0570b861d64b0d8ba70b5a4a0439788690d2a1ab441d8b4f172a1c5c38a834d0a5a192a05dc35d041a0e7405d85f92aaa09241af80d70b5a19821cec35d017608342fc955500ae2cb49a688bf274e4a0433081ab1eb6076c59987fb0a4e2cc205dc20d2c361d641ae85f92aaa015c05d87711232246c33085ad00f61a143408ed10e5e4a041e1974528ee1ccc34a886510d216143a88b31164e4dfc41d82b70f0e121c24486b1098e0f321aec20d00ae0f74342835d09890d7e34280572ab2297c1a68b4086bb10540e2812504821044c039367034e0e742e19511038a015c1a793550c1a024404683cf051a107cb3f4255838a10443ac948f2ff60f1a106c20d00ae2b1c2da96ab10e220a402b8ac719362d3a106c0bb0ee217e41bd807b1da21a1434097450cb20d742da97c307b25aac1e188650e9616143a6875126fe51dc3c386b110d220ec432881300ae300c194820d07be09541af88031122207443e86d50d3210d449f852709050d7602b837b06ba2ae41e78ab286bb015c47488ed1da217e434097450cb21a141d7875928ee2af42d996ab0786219443485850e9a1d449bf883b0f0e1ac41e688430a4e203c44083db06ba0adc24447858dea1c723c1c70b0d391e0616c841481770b6405d468191521a04458477b867e1a123b5c05717511d7602b8b388e9f1774604473580ae1cd23a0c42d0e73207c344812126fe17242e38dce8e6f16d41e893452d5518360e293550c191cd65c4840f16bd07ee0e481fa89530cfc25443e387c64a02397c5c30ed21cc4b03472184b655bc44b471f8bf24d02378c54f0b7635da377c7470e1d1bae3a094f68dd316eca4387c08d9b2ad42078aba81a75e0494d97810a56219c42280d28d930d2cbee46698cd2560235cc34316851ace359835501022af235bd3e71a310e5604183948d67075403e83548d5f2eac5a9467d8eb207241e34669a6565c8a071d4dd1a82038a1cad44f0729061e0d08186872b10ac629936c83f7362c1ca81fa8cc3015c59b465f80ae2cba321c05714ad18d602b8b308c63015c531462b951613da07ecd0701fa281a314ceeb21960ad48414233ab4608ca1e2c3930789133e4229361099d06b622781ac8c4f5a6c19f93e88c43048407f9730879b0f34961461b8c064d4a2afc5ff0abd185609881371d89181e09a8f4a88a34e4c40f939a823f1204ab082048183047c22880c10a1d15362a686068c27015c4a8460f82865e82303d2631e6211fc92d443f8c1e181c309443d839658a213fc43d087e09fa307c60f1e99184e7fc812b23cd183e7ca81311f690dc600983708c0f04dc094900c8c0b376471982e71a59116e22d8e328c030a7c15192308bfb0f741bb4427af5e422214dc29b084e45e22f3c1450bcd17ee17d8d10888b111468a45e780d608d4b3e4447888e47a48ea82bd1e3510c6218912d1e360ad48f444d5846a5d721f9c3f309aa3c6a2f0c66b04f6003c02894611bfd16be2d78ef08b9f1a3c95f45cb8c6e18e466f82908b6f091c8784459808e019424c97b301450b4e16c82d2843b116410e40738b4e01ca26ac4d523cd16c623f984b0e9d16be7b381271f95163e03192fc8937126c30d458b808e591a2c0c15721e103ce16c80f28aff17747b9429b884e0a6c89645758b7616fc97745718bb64baa2b6c5dd2a4115860e2823e8477093411d455d89ba4c5a2acc24921d5145e70f8e5e8a07140c28b92310532457a171d16305c647022a8c06b0c5115362a6925d09023cba2a6c47b08fa3cca297c52f227e0dfc81e452f86fa0e2482c45178a2e140a26cc4d924c9146e28d915f1e0a0af48a6451b8a360ac41598f328a3748c415a8f268a2f0a9c14e914c8a2319f432b86992b865902176d00f1e9a0bb47ee450b851a0a3c00c8d628a0f3f741718ff28a0b153c3134503a32a443c159918489f749948ae82ed1f6913668dd82e322b90a6e14d8f1a843b08747ca44d5825e3fe20f4c1ef03d216a2269c01900220292268d2f30c4a4bba262c3470686296225fc2d9292912b630c98368937126c7f983251fd9126e19388a2807f593c363930f007d0fce1f98f3102623b621bcc4010e5a0de224cc0471acd038e0e983c681bf037c00180e288d30b7c92c4461872e1cba22dc0091a59116622c8ecf02523b6222cc12d02663d32053c0a3014e170cbfa44559d1a39e42ac8d82888f111c79982b72461111e15d82b91e4d111650b8329064e404221bc2e924d110c62188f050576457a218c2af055a3cca213d01f055a0a5c78741f383e643c2203cec126521144109889a87fb11e422e415588fe05521f9c139025a)) (q (ReplayFast.packedGroup 6 0x8cc08285f929fe5d6c432886716a64dfc3c4970d0d421d642e1961b06c60724a5e86e701fe0f1c3b885790baa041c5ad840f2d1a558c3b48b5701622d62119cb51020a24a4493859316a61df459485d516b61e0424785ab0b5a16cc3b88b570eb216d4119853908d62ad404b94ee8f031df459487390af2188c7b088648efb041412a972d1569164e5a8805f04ed123e2fc957c820b04145ab8a5b16be066e6139752820b296c2df819b10ca0414594939316c104162df810508d6164c30b8929124e123c0e285a90aaa0452247c5bf033621c44148a5b068e041423585930c2e2ad4126939716a607442d485e51b3e1c1c247459396c21d2c5af859321ee2d5a2c9cb610eb22d4c2c9920503372d7c0828a5b2f024a045ac819b0ee11dee3b68ad8820b04145ad45c7ac762134a83410594b604145af85250ef64e6a08dc5250236171c2e287b70b0a1e2a1d9cb5b124e149429083b314b6535c5ab477b903e209c42493a72cc11dde21583d504ed1dc602b8b5c8ea3123424a85a88e9b015c5cd473780ae2e5a39ac05712551cce02b89208e5f096cac7471f80ae2c9a0dcc1b91e7a4c8478344bb8c7e04ec25d44a98952409a37bc385210d06a62de81a881db153c30480ed2d5913f627e91d4877b3df41de87bc8da716d42d98abc835306a4b4f46d18eda1442366c54118cd1b262fc876d0d021df2357c7a71685098e30482628d131cfc3ba464b8c961a721b2cac71d5a2dc20e6c555039a0d94503467f8202041459a466380ae2dc2330c05714bd18a602b8ab886e70eb40c083a686e338c47178d7684df0dc41b941a58c522d32075c0bb002209bc07581a48c930a0c5bf462997522df41e98ac486eb18a43248ee705764242147c4e313250a36147828d0c82006c1ba43d387a6202c9e9464b9c52316a324c629055e0ab477b463b8cd637da310c1ab0b7a1d1c306c3ad0c1a0ea2201c4032ca118361cb983e8bc313cc67d84f48ba742141bf90868b3f0bac8f345118b6a1c7a1cfc01b073d133e05d896c896f44442c581f089530e2c80e419183220a42244c5b32ab1121e0e286190ba512160e2952c822b170c356958b013602540158115096e536208dc1050235120e2e1822527ed11460d5874721f63d6c97983ac886b02ec610428184ba095c1d34255838a09049aa86190502363412a42c98c924eba0c9c6b5257a0b22086c53b032616940e5810c8327044c9aa81928833106c20c4339867a0ce220cc2130176539a20ac0bb0c7209c436f8a1c88270a7428840ad824e02b213fc27f2ba5104613f95d4881f3aa42f043ef9c320f920aac2bb02a90f8e328966682ef1ddc0bb413d867604f216bc14305ad0ea605d83a8875b02ec1d643a781760e9a1d2c0bb07490f7e05d8418879b02ec20943c581763512020c0bb008103360e880cc876f166436843a18c720eda1cac1351bc90a261bd8288872702ec69b41038bee040a083c0bb020d0a060e4848484ab5d8433f42458aaa342a10cc2a9145107ee2cf866283c30904bc541918eae0782045c5bb0115053e1bd863a827b0a043cf40d38b5a16d456140bb81a602ec3b540d38176034c13c814f0e6a0cfcbb540d38176053c39a80d30eda0b640c880bb082a0d7c0fd8249027a015c3138b9a827b07ec3ac81c90a62548c2e1821907424d64385813c84331504b0d97610b8651840ed8097043107ee0e4875906c60f1c2e1933f29260e840328d5126b106469c18414829f053c05d824500ae29942288b38829f091406980bb0322053c13c41918b86586c0fd8255046a015c5328ba5068e06447de85ff17421b9cb5993f12ac61cc45c98b9b26b214a42218717273e5a8a12ad33f29260e841c98254848b034c1ee80bb048a108c0fd827900ae4f1459c435f80ae255213cc05716f907ee0e48759078a07ea122c5c3044a184c9fb40d381a6015c3b680bb158a299437b8b4c81a7034c02b876d01762b14be18b7c81a7015c05d8ac501a62ce412283dd0e6a06f43b6833f299e189c4c0842d17422e6c373881f0c42558a122cb3917124fac1ec8b4c81a7015c05d895512a21db49c18b8901a61cc43a38ba52d6a22a49bf87872c761b9c5d0882b02261bcc25a939081a71d64a478b93158a2d341ec839481971b8410d828b0a8209e205dc05701a602ec1e685f9048a103c5b080cb0492299c06b83da819702ec02b8245081e2d841e680cb174e06ac7ad90fb03b62e742208b950da616cc29396ab099e219a065c0bb048a015c2fc83cd081e2d840658b7f06be4e3a065c0572c362e9c2d680ca8433055c0a593c3142608621e6c0bb0bf209142078057158e12a45b0439d80ae2cea122c245017702ec207877b286e1a1209ec5c303920d8c3ac935927020f1c29886a90dfe0fbcbaf8862817704f406980bb0bf2015c3c08b2f0d124da4342868108565d141ce8b73079e2d0a1cec0570b8624dc49987310eb24d64b0d948f0d2a2e1c5c08b430b5a4a047b18733056e0f0c43486b10b0a1d4441d87a90a4e122209ec0d30bf2015c09e840f0ef62ad459495c706bb2194100cf5d0d090036276800c81a708041ae840f073a015c5b083cd14ce015c0698b9d0bf23d6c1edcba70b5a1b221e6c05712ae2564c0d439d84020d7402b840f16c22b1c9c18b7f067e1cda1aec201048b02ec106c0571715) (q (ReplayFast.packedGroup 6 0x100c045400d85b2003220ac4150115032e065808a8b9f0b642e745cb85b2172a207c2d9081d214616c8ce28a170b64285440785b2101a07cc2d901f1213616c94f887db0b641f6417782ee022a145c28b0115086e10d808a86df0dbc04547a38f46022a31ec63d0115119e233808a8f331e6404541e585b20792423c9c10115211616c8a7e90873014045466785b2199a41fc2d92ae1085e16c821683ff0b640ff454585b2151241cc2d913a9209616c967290370b644b741bb8376022a3c8c7910115205e16c8b3c902b0b64bb348139eda022a121c2d90485204616c8eb6901f0b64a4f480d85b25e0a405c2d9267120264d1808a90070b6443c480185b2594a3c0c78101151ffe16c8ea88b3b0b642ce47fb85b257d23f9c2d929bd1f7e16c95328fbb0b6478547d985b257c23eac2d91d411bf616c86fc8fa30b6478b47cf85b24b123e6c2d910c10b4616c82d08f930b6495746db8db6022a189c31301150c5618a808a86130c24045430d861a022a182c30501150c5e18b808a86230c4404542fb85f6022a17fc2ff01150c1e183808a86170c2c045430f861e022a078c0f101150c06180808a85fb0bf404542f985f2022a178c2f101150bd617a808a859b0b3404542f385e6022a074c0e9011509ee16c827a859f0b6416746d98db2022a1a7c34f01151b86370808a8dcb0b6437240fb85b203ea16ac2d905a90c8e191808a863b0c7404546e38dc6022a36fc6df011509ce139808a84e309c404543198632022a1efc2d907bd0396072808a85970b2c04547c783a2522a077c0ef01150286050842a8f7b51d401547b98f2e1da216dc0071c660b6c6ec47b782b24be20cac19516dd10ee21d9117224e0e0488c47afa4ca457417491e68f5343c484482e9218903b63ac81d30791005e00b80ec8e5f005c3974485802e121203cc01700f11e9e00b97be8f4b005caf34115802e0452201c01708051c8600b872081c7005c07141ad802e06b21f6c01707d912b600b84ac81ab005c06a436f802e0dba316c0170c591e8e00b8d4a8c7b005c31e4467802e119a1dbc017076d1e7e00b8a8a8dbb005c36e4797802e4f1a0fdc01703f51e5600b8c0a8f23005c85541df802e077a3c6c017297d1aae00b86aa8f17005c600454b802e152a3c0c0172a71074e00b81d28efb005c9834777802e4e423b8c01727851cf600b92ac8e6b005c44b464d802e1932015c01700551bce00b85410c12153cb6e46eb856a421a315c62b05662be2315d10f054e453221bd15f086e47a2311c0170c5517566f4871c8ba70f5450445ab80ae2cca034c0170b42166c0349307256e00aa254c7ef078d0e3e254838f071222821c7d0e7071e421a2c9c5930e7a174a2c9d025204e0df480e44a9895240d22c8c2472561162633696688b070f541e58b408a730aac15b8efc8a232c9c5a79369169912d62e18768891f123c7d783851f3d123e1be838b1f4510ee21d91b506fa46b221dc38b070a469a20ec30725991066ade83e9294d0d7e1af8419241e0e1c928441986be0e341bf922886bf41f482f838120d50c6e2b3860a84bb450c8b7838122a102363ac841e804f009c39a80572e9a255a013c057004e075400e4027adfa097200ec027002a008c00e88eb2ec2023212ec6130e6a095c12e831b06be3b421dcc5b507ae58821d9c7310a210d7e3988a2c8693015c49a4321915e226218dc05712ad08961ea8261069244aa09fc25b04ae59c4ad0808a81630c6c3de808a8143208c9e4881f26fe0484a2d94f12839023e36283a080ef176cae04029802e096cab7402580ae2dba00bc0171186015c4a0805712b2009402b80a1002e089430b835f0b6623bc6c685f9123a5594498402580ee0d7c00b8057044a009448e401786be00a400b85b500ee1db404788d7004a5aac464886526fe4f4c469858321b216ec46d80b11195023e607807780ae2562014c0a1087604fa012c5b52e6e34ac45f87870dce26a403b851901fe34743114017802e015c477401f8eda1fca00bc35f002e009400f80a10c2e36340148057011a256421d95592e9a16b419090fb011d0c7e47a831f01150c8602b892c84ef0c84b06808a846712c435f84f284171d1412783ac83fb4e34b5541e18a865cca082c739085502c61ec841c8117015c5af80b101162d540828b29041633fc5b0410583fa0ee40828929124e17e4b5597dd10e20cec41481e108562ad41ec827683fb2d6c11981fd16c1022e0588b6101162d6c0fe82338b5a16d43b883b3156907f63b68d272d55022e5b080b1020a0ee4aac8b5308322ad40458c751651022e3b683b92d5621949bf87870dce21c441481212ab22d4c1e185890a3224a44938cff045208cc9b981fd01fe1dc45a8854b27e2144c2ec808a883302c41dc96ab10e220a44328b61020a36843bb8b2916a208cc3108770877304142da85b3156a23e45ab42338a3204147b1970d0dce03fcb46972116ae149c5ac40b196c204144948927046602c459483b930362ad21dcc1051252249c2da862310ca21c4402937f10525ce437383b916a610643768b5516b6510408988870de620ac3a585910bd612d4375864d27225d621dcc1bf07a25de41dc40b1844202c455a82470b6a5cdc6958623117e21943c3970d01fe1b9c08285d5066a2d6c29d8513267242da058d44316aa) (ReplayFast.packedGroup 6 0xd948fe91f886cb0d94388919a86cb0c04192832d238a1bec8e3435988f619541ac413d86ca02ec1db97470e4a04f4370830106260c341e68213081a106c1e287310e161d9402b864b168e2d3c30d8b40876f0c4c2dd830d0dc20d941e2813d0176009c39f8791076e1a8c32580570e621b3c5a786c916fa186c3a643b783a25f9420d83cc827b1c4409e43b3826204ac76541a3825e068a1b8cf4f0272181a09ec025027a091c1898592827b0d941e28313061a02ec013813d039218f42e18a071b920d4a09ec31306e20c4c18b830d027a38a43c18352827b00943f1816d1d220d4c09e853910650dc601282490b250d96012831314590d4e02b82bf80622c9a094d167025251ec78141298f7e04a415a912a84ff439c37b90d281c300ec3cd88370f6a015c0704221a4920df4910421ba38634f48e4412985761efa050d0c91ed604a47e7403180620f741e64031804a015c0828b4d07aa0f34050803103921d640e085c30442086c12494931b4e36943e2421b83921d640e0802500ae2d341ea85c306860dc41ef834e83835d241e3419583921d641e485c326b215246c4885f1aa104161ef80a1079a088402b80250176009c08283d5169e14443bd873106de2d2a082c5f900ae04142158821104e1f5c9b093a70ba25aac3bf85b30e621d64a478b948143070413c8057004a2dfc2c18104806300c40508057032a086c56141958142015c01280bb2502219c350877b06c9028602b802501761dac5628ba507ae0654050403184fe0afc01882bf032f015c5624031804a0f5c215882126c2065c2e885c900ae1dfc4a7895300622ea216fc05716fd0afe10d805703822ae41ef80bb004e2b1c9b4873106dd09fe02b827e850f015c5b9427f81a62aec10dc0250b6a06f41eb95868383015c01283cb038204145a7802507960704082805704fe299c10d973d158d09fe012834d0cd1086e01283cb038204141d7805704365c8c40f8827100a4e9cb55864927fd086e01283cb038204141d7805701760cec10d8b95013a0afc143421b804a0f2cac481c1804a0f2c0e0805706a62ea2068c057158d009605d80d10049082633996552efa1d420e5c5ff2585034605d8057039617e41e686630eda0b7c5b4821b16ce16cc293883d2b2e21945b1884927ce03fc0688b6b167e044c1048a5c8437072c05d80570cc6088410d85bb0a9e186401386ad07662dacaef85371aa6078c2358049089e1e5c0d28c0f095a09fc0858a5c876702ec02b82df16d2235433142df80ae02ec0e583cd0cc61db4110821b04260f7c01386e10a960b7c06a856b07662ada16fc0bb00ae2dac01381cb0442086c30483cd042618644ed83b70bf22d9c2d9963108ca1484433886926c220ecb9287310dd1072e05d81cb00ae2dc439c842d06862cfa145d28116d9086e1e680570176086c14585ad16c65564331428b80ae02ec5b6421b80ae02ec5b681cb00ae02ec940886510e221249bf88290cc6086c135d39b14b9086e9f380ff02262bd45b541cb8176015c59541bb80ae2d920d1c7cb1e9e049c7cc40d380ae2e22065c1a32962107a000c0cb0a8200041a780ef02da0a2c12088130cee1e6412b861901a6134c97780a50f1a1824033826b096206963cb850481a7000437080ef069e204c97f80bb063e032c2a0816d0516090433b84410c32112c24a848d092e06ec37381cb0596039c2eb85f304361cc401f87c700ae0694069861f10ca219c9bf86a12e72156c5d3421b84ae1b1c3dc41cb81961504000834f01de05b4409844b01261b8405d831f0cee1e6412b802b0de6086a000c5410002129c0e582df223627742bf42df8002129c38996c083970004253854104ae073c0e587130c45000606587850bd600049f38eb080031e1437c854101961e142f5868f1d4e05c412b879907be1fec208822f02da049430c84bd0dfe111c36282df1c66479c8f48f1b23aa16c4240800103b247942ba905085bf0b7c23446c584ae12f400391bb237a3c548d785b1090200040ec91b9209215d627686770aea1f5436287b888d3403c19391be882310448db91e3256a11a22f5c0cb07be1e1424d87d10df217aa3c2c54101961e143ccc04d008e05b23c2c85704f608ce335871c8197042c11986e103ca032c3c2823502a213c442a4785819608cc27886e10ce2150440894108bd7129cb6042338466129c2a08233022613dc0a38851058618dc31c87848467042c08782571026015401580cb0c124bbc33b80ef069e4bfc05d86f3063e086ea4787990d8e1e5a065c2570c321edc0098555041e072c42b8233069e09ac40980ef0bd612c497f867701760c7c96384cf2a4608d4065821b076e1d42119c7b70026215c10785550226150430c84a704f613dc11986370cd6051c3c248578ce209ec37047b78216043c2a0825700561e7c02a84f70e26150412b810f0f3e042c0158055008e204c27b81e50fb202ec0b98145046a1eda42ac3df0f6f478c7d882dd236d1bce1d18f93294d114e32a847f0431005e30484530a7612bc08896350c2e1cf437980172da91d161278745074d18362dd87470c190b6616c87b690a70b644b0472f85b257e2045c72f01151b36366808a877b0b641de40eb81d6022a310c2d90c411e9e3d3808a886b10d4045426b84d6022a306c2d90c190a3e147808a8807))))) (q (q (q (ReplayFast.packedGroup 6 0xa06140802681fb342407e4385817e101a1bec1090dda171a191cf7d06450dd62ed8aee86e3015c5c7436f83ca56821b6c12500ae1aca1b2c4a710ae13da18bd5a10e2609da189c81325de2022186c00110110bfe97f872f0fb213da174c8530f9e18e468242c79bb23a141748e328583013c079429780c200a2050c0a1052e3d1409b8fc6852f04c4bd642958c6643247e7812d1de9069694a839f0315068e0d18275034a0ecc76b41a383460dc2146cf351e360ba47824285a18a0b1c7b3425d904a0bf2119c6710465081e05a806b005506d63be840a834b06943e58274834b1f2c30a417b86c60e9209ec1c90eb2170c14a40b38eb212d2029c00d0f8100e60d28039027a000c42082ff08760c2c332832522160c9c7ec90850bce450201cc003108202cc064803908760c740299145036a452442080b3228e452c516834f02f61c6c12e417b8cf619642658e39111a220c199817b0d2e442c78084792ff506d642080b3019200e4383831c80a7000c42080b3007210ec064831d00a61c0c8a44053866a0ccc7ec9337221500e6001884122820fac1e64003800604f442081a50166356c1be838b145a00e48e982f30876014c800837d0716436c6cc921680a70e2c1be80b31ab600e48e9837d0716014c1598717076d014e103833524461c2491540398072197415596410fd24b440da828500a6015c9869000850b04cc86d82691e49014e32e82ab2c821fa4968805701be436c90b84cb00a6488a0dac65d055659043f492d10072049402b80df261a436c265900102a6488a001c841034a0df41c58a2d06160bfc332843b000606d41939001028a436a0dac793064e4002001c841034a0f3442084bd0166356c17f843b0d6a0c2c33282ab0cba0f7436a8193111a000c3f28916834b0f7c420419d833a0e2c1be8e5c833b37ac1c08dd2827b123c09e41299ce60e146eb4121824221943ed884b2bd215dca554041879a02ec2e181c9036a1d6401281c1008254c499f819d008a5e340948d76808309241a780cd03921d6429880bb0b8606d412481a5008233a41a941b5a222162c0fb40418392070429880cd034a07dc18e80411aed06960b18157063906761fa83e906da1c9c3ac81c9050a070429885c30176009ca98933f096e5f6403280450ace06743a1802b034a177c146830b1a6a031a0d2c5f10fde12e4326418580ae00c43ae8ab10da20e72094cd951b4e0df46d140cd816604a405d8185019a16242dd83c50e160c4c186864b06a5061606680bb036a02cc09485890b760a5c1e2870b06260c34146859106a5033606680b302521c9c05d8027036a1e442c48297078a1c2c3708313061a186405d80270b761c9c1e686b701fe061490580210026060c20c84ad0fde11c4bcd814b10de015c18b41858c3207442a440cd8db202cc09487270176009c0da81a50f2216242dd8297030a0f1438586e106260c3441781812cf6159c16086190d6e074406685f1021612ea160c0bb051a0d4c12381af008a0dd2146c1c907920b041a941958bf20ee40ca421b804a2ea4ba68b7c832b0094314974d158d04a638580b306260c3405d8129051a015c012869d169e5d345a041298dc20f3405d8027036a086c02b86190e160c4c186802526ea4f9c07f81950472044c0a5831707aa04a41b781b2862f2d1c5a68b4f02062d220cac0bb032a093210dc1b50e160c4c186802504360d4a180c02507aa500a110c72d0ef1086e1da821b05720acc897421ba29e0abc8eb40a588f202920dac0b307d20f320d2c3f50ef104f67bc83811f0502ce37c80b2807711ec01d8655044102ce0d2813d0dc20c041898317004a06d47ba843b224a227c88e803b0e221c2c88f80b3224106d61898317034a0d947c0813d0dc245240129155070245cc44f81b506021c44385916d22e2015c10d4365865206d2134c1eb04990886264840484370d6488e832922d106d60d2813d0dc20c4c18b830d004a3ddc388870b0df244cc89a91390cca227c898803b0167132405941a5804a0c4c0d2830108760c343328317091e086c194813d0176195c15796410fd6207434a86df0dc2009c31e8769096a523c20986990b764fcc33c9483052206d20d2c21b027a1b84180830d004a227c0d287110df20884134837d248246c419491d884d3473c90d83292351088632b82690fd6207434f869908f619ec11041b58e221be48ce8f8707ae46620d2c0bb027a0f1410d869506260c3434e86951b924c2c0da81a4843704f4189830d0176086c3858365081a0f146e481b5034a1efc79582ab1e410696370889f0dbe1b6401380451d4e190434897472c8a0694b1b87110939103601283b722ce0e1490643658e160d94012840d070a0c34900830123920ca437c9272881b1c2c180830d23a246ac19486f924490ede1be838b244d0d96385813d0dc20c0418b830d004a227c1db837d23a246ac1b286fb065248921dbd1dd247a3eac8d983d7248a1bec80a4365a43e3e8490c83d723a10a5e013863c836b009c03781b50fde35dc3918790836b006c00785630b8606d210dc70b061a009410d91d106fa477210dc0250436460c1be918a84370d9409e86df0dc20c040128297076e0f5c19291ab070a086a1ebc137099209a43f4805725a2037a1dbc301062e3e3c19986f91f750d96385830d0d9e) (ReplayFast.packedGroup 6 0x9aa105cecd1d8e0e34769408386da082c318805701060d521d2d00f098e402a133c267074a04321f5c71b0e2613ea1e3c2a920fd087e10f8a6685c70b8c93643c1aa2a169c25a43918bb21ff21adc3a702190d5e008827a864f3b9c15e909084e30a9c15e8efc84cf14bcb434253849e0eda128c84b0a11093e36386bb0161082e02b8a4882f7170c3ac820b03925454bb0836302f619f4023881100ca1e8a10fc057098a1a12082c3cd020a087c12693750062190a10fc05714be087c02b81050bea2922082c057004a041452f805f14b104161e6821f020a190c01284870ef6236a10fc05714c9080e02b8635172a3d8c5c9417580ae2afa003c0070a9e05d405d880f0622033410f86770aa616642c68aac82eb080c3b18007094e001c2a785970b1a0944252951304ae15540ba824f0f4e02541fa41758406001c33b85530a9e1d241d1817504a3080c00384930b3609441d192a5000e153c202951284a3001c2aa9309000e153ca89853f0926166c95283f482eb002c2a795130bca175c317830709f1001e0ba80070746080e2cc948e801334b41288e32800f05d42cd8007254a16342cb849f04a602ec7198dab02d20932003c25302ea02ec003835b1c65001e00486751022094c0ba80090cea02ec23c8e791c663a14183879d0cb634b400384cd04061ad441a888f0da9094e0ba80bb04ce094c003827104ae39fc208427182ea0cec005425382ea0cec129800a84cf00242c685970ec6128a004c26700120fac2cb858d13e60c1c25181593091099e0ba8267017638ca133c00902ea02ec22a826704e2057c6d5427184ae15542cb858d093e12743ff824e84cf05d405d82570a9e165c2c688db04ce127c73e8e7f02623562133c54f11b6094c1a0800702ea02ec12b85970b1a0c541388327085a356473f84a284a70fac820424f81261e02004c175001616342cb842b02ea00241ad800b8176116a004c17507d602ec2a7824f0722094c69d800900161c6c721425384a634b2127c175017611520bac58d02ea011c2cc824f04f905d61e0826702ea104c1ab80cd05f2001c203858d0b2e128c335977c86af16342cb84a30ec6099c0ba91f706ad0f062c68597102e128a0bac58d0b2e128c3b182670b364a940ba83578a9e115428b83c082eb16342cb84a30cd6099c20c8413102e033413e800f004a16342cb849f094611e42f485990b364a94123824d024a054c11f817506ae174c6a883c686af34a47368e2f1cce015c1ab417587d205d2216c7010d4a36ea20cc5970b1a1064215c4a30e32127a20cc04704fa16342cc824e880f346c6de8db1099a101a209c5970b1a104c4f983070fba128a209c04d0b2e1634b0f85970b1a5e4424e815b07d6612418896a1000e095c73f8e33062210461938d58881b001c69682dd1c65101e68d8db11b8a35cc05780e087d714f41f544058a7e0fd61268daa87d717942cb85d70b1a13cc27a849f093a1ffc18a43c180ae2b0a1b9cdd71baa17c211ec23d1f490dbe1868373030221040864039807244f219cc2bd11890c361d6828b99ce0432135c7070a2508a6283900e842349a479a82bd2465080636086710dc9078e405880d1e220b3a0d6c12501e5066e274984882431a044634111895614740848121045259d42c38894821b015c5b7805716e2044455b810d1656066c080810914ba2dac0d688652d5616cc47c8b66835b015c5b8810d04022caa0cdc10d00ae2cacb86811590ca5aac840857b29a1044602b810d16562dbc39c8c9b167d043602b810d16c62dbc5b8875302225f8c55b4111822a015c0868b6316e21d4c5b78111004a3684c0e8b6b01fe1bb4b1394db16d222f418687f906722cfa08ac0570336045455b419b80ae2dc40868b630bea2dba08ac10d0872044602b8a5d021a2d8c5b785f914222cfa086c05716e2015c5b78057021a2dac012811b14ba04445b293e726ea03fc0a281510216040c5b4800110120dbc191411180ae04345b5811b14ba0094088851d16d20004404833f0dda3ef2088c77300ae04345b58111156e16d41e0411180ae04345b582550221043602b8b7116de015c0e8810d0336045452e419b822608fc944821102d5045602b811503362d9a08ac1d1004e015c0d68b6d250221949bf828b16ca4f9c9ba8113049a1d64a3c8555022906b60f181ac821b0744013805708362dc40dd810d16ce2dbc1358b6b03c60a2c45f93a725022db40d6c54f0b72578c09d875b035a1aac6a9428b8ee650fc3c3874b0dce243a135c05708362dbc5b881bb0ee658ec45f93a70516015c5b8841b03761dcc0868b6716de58ec45c93610dda33745b4856b0e6217e43bf411182362972086c05716e2106c0dd877303a22dbc1f5810d16d61bb4b1d88bd117e212c9d385010b8a58c2086c057022221c4414810d04d50446aa2802700ae5d4c41e8a5d16d2044c29a84af046e10f4088876f00550fae02b8b6f0b665aac02b8b71083606ec3b98b6f0b660fac5b5823510ca21c49bf88290f0e5c9c373826b004a20ac1a7930f08890fae29083c1ae2e58ea0dec1bd085e4f7440f88230ba24dfc9e4983b287d03ae1a780ea81db0f0407643d785021ee21e2d79306310edeb0e80b0876b00d422943b3869e1b321cfc2410909081e12c820682ef1b640bb42e185c20c7218cd5a10631)) (q (ReplayFast.packedGroup 6 0x59dc01641b78d7a1b5c18d86668107000c67d87d50cda1b9426f82db09e233d4385804b039e19343bb87250e7e020c0db41cf84b21a7439941c1849207020e5c00321dd0016001800480171d8c00541c1800627420d9c1c70b1e07da0d7c0570e8e1cc40d785f91da20f6c53341af94ca2e945d4834b27d2072a067c003019d0676001884106b5006e001801b031a014c058800b03271f4438e405380060634191401b8006146400d83eb0645006e38d801a80a3000c3d4401b800602c405c884d0619003600190ea8017000c356828100160b0c186836f0312012c38a87610ece1c5c6a480b1058e02e4015858f051a0034b6d81b7077a1bf4241801b05d200942f9836d0e3e097c357401b80060e9c05883f722b1003600186a30d5202e41f682c3061a012c140836f00560034086884100360ffc02986fc801b02e41d386fd0f82182400683ff03c5002e00580030d52004c13d881700a20ea41b1819280171aa40ce827b102e002c02883a8833b000c009c7170645002e35482810d4609ec40b801300a205e4306819d0e2e064c1bc800b07fe0dac32686cb0be21c5425384f70c1506760018717063d064e38b8192832b000cc2841938006167418f404180823c240c983311e05064e15a890a8323438c3758eee830b1e347304183835e098c0db416b848e0004126411f8066047a07ac4e5009e200206ac3690055033606688d904c9033647188cc817703d40b840799f6e27d48f4405f80064312018d0f1218a0bac7b3402d8e161be423a86dc804b13f415b8cf080230eb4145800380061cc402f802d0309000e1ef807900be00b40088025079a033405d841100064c7c0184025879a02ec97f82f90622033401283dd048e03540d9816b21ca3d9485789a721bd05ae38785d281ab091c01280d521a2613481140d580ae0d0c15f407980f2009402f83d506a501e61ef82f30616033402f802d00221c6c1a7824b00f102be63784c9136a48fa03cd0e5079a091c1ee8f6521c642bc8708651015e132c0c9405f805a00441e683df019a017c03c81d10eb24dd49f381c1049a054c0a8810f0ba901e602b81950049017e1e68057004a2b145d482c5174a086c30c861080833c24159827080630fc418e402d80ae0044012803107be00b40208b2d2e9a2cea016c02d02d6086a016c05f005a02ec013839e805b017c1ef80cd0176009c03c802d272a209c9d397812ea6303c5ce80d5172901e60b58025079619846078b7e80bf05ac2e183df079a02ec01380250b06060c6d0823907d2210c03c818903222d2c5bd805f174d06462d6908d0e76157c3508b9d21fa2e8a0c1c4c514d62d2c5bd88db0bf228420b5c3cd0eb202ec0e281c1090e4f9c094c06b0b860642082c7310165010602080b281eb1fcc38e40e185de1fdc21440df80ba1fb46ce40dd81ba2e0c5c58753021a4f4cbf183c3117e2aec2d685b3274e2e1c5c097810356076c53040dd81ba2e1c2d69559171503765c587532e9a5f8c0868f5b1575023e32d84cd0daa4b4c06f401b8032006c32382d48073006400d966506ed00b602b81048007000c012401180221aa405d8027004a1d8c3b387610dfe1c2c38b86ad0d460f341ef873d005a28b401c95250c9a022c047804b05c100b61e686a30d5a1c5c38586ff0ec21d9c3b180110d5202ec01383f107d236ec17080e1005a4c7c20880dd250a0514a71402d879a0fc417083e90176009c016861929c616a44a483f500da07dc0c0804b005500b61e683e9005903861ef80bb004e16840c180e1038a07240e390cf0f4e1e041a9824901ea2422070c1830176009c98f841101ba073c3c040dd804a09341c7408382fe17c201bc1c52dd1004601b80bb00221d9cbc8978f00a207dc0e4826f07d20f7c0e28305005b0c041a94011810602ecbc780130022003c97f83df060a0c4406682f92f221aa401387670ec200b412386190e2a1bfcb9986a302d605b46dd8477042900b63b180bb25fe5e3c0288083024a00b41ef830506220be4bc880cd004a037481390af1eca439486f90e7015e038206ec0dd206a3bec86882b703b2015c55940dd871a3d4c8109033205a02bc26680dd0f6220b497d4083849a02ecbc7805125fe0f7c18880cd05f25e4401287630e2a5ccc04183cd04163ba477c8ef307ba269a047c3910252023a01bc0bb006e0144bc74129874230dc12281b6811f5e34bbf808f036500de1e683df07ba1d8c1828311019a0be405d9791004a04a41af87e7015e57343f887f525c620b49688037033a3b84836904f005e04cc97d80dd20ce12f426583b120d1067601280cd06be0be43f38311025202bc18280bb2f22101c0ce838125f64bfc82d419d91fa00bc09980dd097a132c2668905076241e201bc02505f21f9c1888129015e03341af80bb0f5a00dc1c6837f25fe487201bc025062204a401b80cd06be0be43f380af060a02ecbc8819d11fa4784921813301ba12f426583b11209067605d8025070e4bfc9044129880a23c201cc19d0251000e123827f0072000c84a4411804a091c1c741298252392a070c4cd01c10e2e197900e80730e2c1c08038880f101c1c6837f23a5101e82a8381209910162028fa306fe3eba202c38d070e3e7a1fac0bf016a0b82061c0c3257104160828a6686db015c5a6435584ae096c058426b8f4a) (q (ReplayFast.packedGroup 6 0x21c17891be810f000c04340ad80020632043c087066a403a051c003010e00d480740878006021c79a80a303b647aa051c71700060844043c013010e1b9c00080b500c2011c051860f2e2256c2043c003002600047428e87015a000c009808700060004023965f00c2028c2e08e851d0e47ac18f802903861f148cb829f246502b641884591d21021e000818d05e2021a02cc32d23d5004e001805923d6004c0018089a1e2366492c4087a32e01ae19991be80bb013c3ef405980060cec1918013039e000c92c85e721e1004e001900f002600d619791ea8027000c009900f0002063400182f50159004e0019161064609dc00980338006021a009c00304b6403c7dc86e70002499409584ff00663cd400992690076497c0249233056606945414013800600cc79a900f1cf6004a019c003201e49947dc80350cae19ec15a848106cd00be0e0925e80270cdc8cb400b85860bea000c0030002004c02e8f35005e497c005803324ca11f402c91eb1aa2128403581471f72132402b8b8c80d7000c009800b00b247ac6f4926d052218fc01780331aa249a492f9265024a403c27f803b1f720cd41df91be80b300cc00580131aa20cec2ea4033800600bc92f805d1e6a1c54934871b0e0a47ac9368155201e054c878400b800600bc92f805d1e6a004c035900f00661c54934871b0e0a002c8f5403380060174009806b006647ac932900f00e200bc79a80590dfe49b444384ff01be02ea02cc0031e6a497c932847d24d2128415d817c8067000c02e8f35005e497c932847d002601ac8078071024a0cec1a787170e0e49a4250926d110e13fc01d8c2f056a0af4070402f8006017479a801300020494017816724d201641a7841d028e05848b0900f24ca00cc15a865700b6120404487ab103a1a6c33c8845052101660b3801300b206dc2ea4059800601740b391eb005e004c000812500b201ac038806f201e07540018f3524d247ac15d8e8724ca07048b080b10326047a0e0d2f32a2610cc74541b780060f9c017416780263544001871723d61bfc936801300d60e2a06fc003056e48ca056c335237d00be001805d002602b401792690e2e4cdc0b640ad800600042a192f3010f1c6c191402f80061a54009802f201e593438e834f094e20e413b402f8006017479a926509023ee40178013024a03fc02d816d069e129c8b08277056a195c2e78089070649b202ec00300260004092806500ba058c0ac834f029a38646a88167052238a43c78fb9201e49b493492650c6e13fc40882770f9a0b449ba803b24be117404e81b680bb000c02e816521e1017602e801300ca354438e405d9c32004e001919700263cd402e81c123d50176001919700263cd40a6900f0e0e0cdc93640138006004c15082a923d600d638b92688027000c000803500ba11e4056925f25e6004c934848124ca1c6c1f383228027000c00092f3010e004a056c003024a0ed423e92690e2a499201ac003006a00cc017925f22c23ee4820841d237e0c948f5405d8006017409280890f5620740569269076a075c10c80df24be4584329805524de193c90940ad8e2e000c05691ea83b3000c87841d5865e1c1493641c18656403c0a590f0815b1bfc196926c801705549364001800600048b081c11e6a00cc404854124ca12f4092800b1f720c8c13b871724d2120415a86570432465c02b8839015a403a005c00300020704404854103aa47ac058800b028a403c0c986ff065e49b20eac00303823cd400091610a82499438381470e2e49b4ab1900f24d213fc15a80bb80ae2d22005c00310121504058800b0175070600181c102c643c20e0c003000216041914001800207640e040018006000425e812504163cd4253925f2d820b0c0db926903aa084454c420b8006011c2a0858106c9076600180011026076410592692c661824c0a81b68417000c00081d9069e47ac077831f1026150434a871d0416403c1958e19232d082e03080bf024606dc42c84d083b3000c1a791eb01de3ee42a09265024a3cd4abb802f03b60764934871d090259348cb80df075e109492c41d980061bfc99b81d883b7000c15082bb232e4cdc93441c18006070442341d9a4da073e19691968383150417f41b7800616da041c3dd0ff5012e00195fc805b000c3ea802d06321b0433686e50c0a34e4388804b08f20f8455181c100061f5401683190d820b4c00187d5005a0c64360866d0dca02fc3f080832aee06ba025c0030faa00b418c86c10e2219b437286051a72012c1f08aa3036e07062b38216836f000c025802d0faa1c2cb09823d01060ce40bec0571689020e00187d5005a0c643888083102a07940b781eb2c15012e00181b70096020c01687d50e16584c11e833902f906de00187d5005a0c6436087110cda1b943028d390ad2159c551821682fb1cc40c4836d00ae224c5a5408380061f5401682690509012e00187d5005a0c64360804b013a582c169404b80061f5401683190d8219b437288152aed00b60018cfb0faa33d416d81b70106073c322866d0dca012c3af87652cd600b40be802b0f3e02d40d781c1263a089c20d81c52bae126a0bec0030faa0b6c67a873102fa0604254868706da17e402b8b4126a62d3a016c6450c8200b20e7c6450c8219b40db86e509e2012c991927b02fe00ac3af8765005b) (ReplayFast.packedGroup 6 0x170c2288b9104d200dc0fa928f006a069c2d68d4d04c60f0c31a874b0906029a03ec3d900fa06f2081c057020602245c041038206043403dc0350bf201ec08ac3d5002d040e081803500ae11445c885ad1a9a5ac431a82410c620d3400b410380ae2af401a81018b6a07f4075c3d9002d022602b8035172a02240758b750ea60f0c2d686d308a22e42075c0350112015c5ca876d127a1d649c1863501d61144a91817b172206240d382032502224c1be86e710ca1cc41b8970d096a03fc38a818a81d7015c5ca8089270618d401a8739157a326c00b408980ae00d42fc810d01120ee455e408980ae2e54086974d16ea00d476886850e620cfc1a9408580ae2e5200bc36d00ae2d3c044871f002e29649c981010229005e1b68057169e247c49180851696005c44c8ab2810b015c044871f169e0db41ae9280802f015c044871f169e0db43998017168e17dc088955516922d0c29d808510ca20f447c8b44810b5c343c494ed01fe1b9c1d08513039206642ec81a90315005e02b80890e3e2d3c399808510ca564cb868b430212005c5a4408586da015c39994d7010a2d12044c057169e02241d0875306da1cccaac93d32fc65d342d688bf156604345a593a709063d6c1cd94fe8113015c5a7810301121dcc3ac836d04aa2acc2da891f124617e444c972f06421a04b58971f0aae2194086833b067e1314367937f01d651dc20a963b0f0e117c1898b49065e2d1c089853b074a0b6a081c05704aa2d3c1b6937527ce093407f8151022605145a48103168e05ac18c8323102a0e5212ac057169e0db412a8c0f14b10f3610d81b708fa0ba2185c47f06150f2e021804706450ef639c842e8743015c5a042e385d61c5411e83230a864bcc17482e300ae2e3423f81b702ca00c2171c323097a132c1de95d901bf037c000424b82ba092a114c229074213fc17143c5838606840fb42bb878a0a8415d919a878b47e4154917a877f48ec92384cd18dd0ef626682eb05d100b6133802d0339000e001854c819b000c066402580060092018c00300610e9600183a4876f000c20643b58006156203cc00300f10d56001835484cf000c13342538006094a163c003058d0ec600183ea875b000c489424f8006093a0bdc00302f50ea600185028627000c18942ed80060bb2171c00305c50e9e00183f2851b000c14643a1800613621bac00306e906d600181b4862f000c18b439f80061eba1cac00310110e3e001862a871b000c28d438b800610da09fc003027d0e1e00184fc8707000c1de43818006109a147c003051d0dfe001840286f3000c3004377800610fa1b7c0030c090da6001844686cf000c218421d800608721b0c0030b5d0d7e00191ee86b7000c3d143538006119a1a5c00306c1053e001814e8673000c1e241498006052218fc003063d0a2600182888647000c19143338006378a114c00304510cc60018d3885ef000c17b432b8006266a194c0031a910c960019612863b000c1db431b8006576a18cc00306310c460018f84861b000c6ed430b80063eda182c00323290c06001925685ff000c7d942f98006402a179c00324a50bbe00191b885d3000c8f242e18006464216dc00320190b56001926085a3000c8f642c580063cda15fc00324d50af600190f28537000c8b1428b8006456a13bc00304ed0a1600190888503000c782427f80064532058c003016109ee001905084e3000c719426f80064952134c00321d10996001907084c7000c6d5425f800633f2125c0031b5909260018408848b000c73b423d800647a211cc0032461089e0019178843f000c896421b8006479a10cc0031f6908560018ece8423000c798420b800642720f9c0032309076e0018f0e83b3000c77841d5800648ba0e7c00321b907060018f94836f000c78d41a580063d320c9c003081505f600190b082cf000c78a415580063b620a3c0031f9504c600191d4823f000c79340e180063fe206fc0030b3e3ed2004c0030011036e0018fb08183000c7db82eb23d102ee0018444815b000c87640a380060c6427480b08113015c5a1408780064eca035c00309350166001829a8027000c9339193065a479a000c013000200be02b821f14c9004e001801324da1c14017403b8006013407887f3016100be001802f23d6499409b8fb90262403c09c8f3521e2036c92c403580ae2e4a017c00300261c1c9364013805e00040c68003005e028c932808700261b9c000871d0ffe0b0c79a84a71f7257b41ca925e805f000c0519265015a3ee401a802f026e02248f5402f800600d400980011d0a3a1c0178f35008e00ec8cb84992b3e20c42e084592cf100ee001803a805f000c03a802f232e00ee02c800300260bc4035402f800600d40568fb90146021c3738001266e20c474886910182074401786ed151100be00180a324ca49a404380130dce00047438a83007652b401740358006004c8078335237e0bc401a40ad8006004c18391eb05f602b2051c0030e3647ac0e7800301463cd438d91eb017604b480781d90002037c92c40bb810e000405d40df8006179c26a831e8177015c52c40a380061c6c8f580a3015b0ca48df40a3800602b40519196815b000c00980470e3647ac0008e851d0e019424c959f0b820cbc807802903861f12051c003066e49640f9900e810f000c0518013015a)))) (q (q (ReplayFast.packedGroup 6 0xd2054c25d06ae0bf203dc367002d01e602b8b2c809b0d3c38987170e36013403d80790006058c0ca40798e0e0d3c03c92dd0036058c0a682bd04160cdc0a34079869e0134389807880f70d3c389804d094e01e6067801a80bb0034551403da3e611fc8fc401b807a006c02e871b0005017638b801a806f04bc01b403b842200ec16d403d802e006c2538717071900ee09781270431006e00d803b007a13bc026984880b7015c5d0403d807a00ec03d81e1006900f601d803d0e16000a01ec03b0336006a01dc05b00ba006c01e82c3028600d401d853d00f2612400d405d807601e400d84e53091016e03c8341005d00f603c802f068202c400d80590fa20b4401d807901ea0ba410f80b9051a0ca41638001309203e442684e7070a09ec070805b00ba050c1c58367007a0f8a02ec11f0076006c03c9849051a02c405c884d04f612f4000821f01ea0ba41c383892dea1fa441a84490ec60d7a01dc079005e006c1d3805d30921f7c01d97110a89017600d8079005e0e9c05a803500ba20fc1cf405d80f20174017801b074e02d409c883f0519017601783a7003601741e64079809a006e060801b000204dc03c80a9006a02f4b6082e30e2a0c2c17f40bd815200d403c801b000204dc06f83cd08fa0bac17f40a980f204c4b9940798036129c191401b80360c640548133187a04cc01a801b024601e40a180bd08fe03ea099c0a90263150c06041238e1a02a638580a881f7085416e8166817b0bfc16e82ee8153006c18c867101f6000ca8992f30b720edc1d680c102da10cc054936302e61b9405e86bf0aca523a05ec0bd045a048a07dc00d0005006e07d80c10e22006a07dc0c1102a1c340b640c1805e057418f80c1005e087407d8533075604c2060c16106460c7c000802f02b6087407d8715026203041d58537026504c6098800102b603ec38a8017055203020b0c02f02bb1c4407d4133806a4bcc0a1847f02660bfa0adc0fb026e1c4400041458a7a00d20a1c1b703fa08f209bc1b705d60852098c1db044e04cc188401b82da205400d40fb81f604c410d8135038104c609c8133043103ee0db8211026e0852050c16f014200ba026c15b0286055c00b80fb06d2002c0a2806b02b6050c0ab801701f60da4098868b058603941dd8179001619ac02683550ece1d8437f8dbb035d056e0a180fb002e055c08f413193ba047e08f8131036e0ac410f4131856e0aac140411f823e09fc15681308287005c07d805f0286277414282ab039d050e07d805f002e05740ec815b02861c740e582a31c32082a0a1c0fb02ba076400b86ff057a050c0058e7b0701050e0a18147066a05f20aec0fb00be005c15b81ce81f705740ac816103b2005c114834f0e2e001400180b9009e003407d422993ba0a1415881ce842f0de4182420385720a9c11341f3847204c415181f283fb11fc174405980b2005a0f6c21b047a11ec174407b8e1601ea0f1c2c505aa11fc15f41bd8a8600d20d4c43d0f7905fe18484f681e711ac01a40e7801a1b8205bd65b07660eaa057c057166902760d5946080a7011c75387c50c6e05e413e4037826a0692012c0571745008e05783be80371c743f9831e802b584415a83c6801b00342ee85e90bc617bc011801509de1b5c253821706310056011800d002a15b4191853d101e19dc02a845f064618840b58030802b008c00685e30bd2177425380b1002a014c00d40158046129c0068037002a005c05b809d02fe1dc4012828c813b02c404e83ff04cd027605885e30bd217740f140538426078a01bc00d016e0b02011c4a7001a008c05b804f01e61c5c0118159071a005a011c71300a6003200ac0370e26095c12d8037002a008c12c800d0bda09dc27287170e0e090c16c8513045201044cb40538e3615b201bc35509de04fa00dc24700a1003600684a700361504271805280370034253801b006e063438b8713062e202c27c80170bae1824073809d0b96033c02040e7802e53f43e68040813b005c38984a70e2e0d2c1d883170e0e063409284bd005a117c23c809d021a0984000829b0ca219ec34b8885109e5ed4176814d1072010204ec0170e2e0634073809d0719039e00b831704b61c4c17b871706961c1c0c680e703520b3c0de80cf0a160102067c163019d06f63ac836303a6281a0d4c63f002e0064148838e81cf096c16984bf0f2e582c133836306d6142cb02864c806f0cc4191836f09b5006e00685710e26006a016c5bf2b49006e0068571094e0c6440184010059003627684ef0352006c07384a7006e05743e4800c835f0964b3c81d31aed00de3e480b08037129c277804f070613bc00d81a9009e38ec0d7856901e6006c01080b5076a00dc133874707f2105a0d7c4ef0352006c3928673035e1d220d4c4ef0352001c163818d035206f4003c54f000e4bba0dec4ef058e057413141a989de137427685f102f2203c194824b02f2203c194804f061a38ec19541a78d2a5c4c00b4199813a00d20c5c907002d05463bb93588007000c084c4a10069040e02b8b84814f0df42e8810906fa26540f685cd0fb616141284089895e54bc01a40858d3a005a03dc711000500de2b0823a806b02140448035021a015c03d8b80806b015c49f893b006e2af405388990069029e02b8abd006a03ac9c7403780ae2e0449e81790206) (q (ReplayFast.packedGroup 6 0x133c118810f0e4106d603080a4818b08a4062415d80aa19dc0eb81c7252d03160778055009a05bc07c88570ada03140b540ff8db61e5a062c0ef00ba05e402a8677000e095c0cc95230122085c1bf802b01aa182406283fa81ab06d4b9580d480bb08e433b82570e7a08ac0ae817900aa001c120885702fa017418380e90e3a1a3401680ff095a00d404f87a72cc6601a120c145045717bc2ed80550cee095c10b80170456152c11c808103a609d43a3856f0e3606fa115c67700aa085c115823981de08a402e422b9eb6067a047c001034a0be4358808e80af015c261422580ae0d6200ec0570039088e02b867e842b015c5cf420d80ae2e92105c057174d060e0ca81fd024906060c08182840b598c05641d38a46074a101c18d0159075e05a85bd042d06fe0c680a08137026c04a802a810f0664043417b838e090a0aac6711021021e0df808681cb05ec01140438a32010c115805b00cf303c01240438a32010c0e980d900ce1452032c7170a46147c0aa8203060e0bd46b68d6f20323fa47fa86510d6a1b5444687e5110608140eb8edd1fe209640328e291ad6039475342038a4a015c3768ba882ab0c1c38b90171fce005c159900882570854095815483a714b402d41cb82ba00d20ddc4e307f9053e8499103053a429a0a3c5950b4a080a08fc28304f1039605a80e50fdd040e0ad803481ff05842c780348143005c005c103001603fc37f82c88017002c0ec810304160a9415090c28017002c08f80a12836421a09cc0b91d71047e00580a10206426a050c10301424264155907e81430a7c14c90828017040c050800b1b2e367c14f8da481431d9c07f400b81fe002c023979102f2047c09c811b052e1c54050413981fe02943b0858e823f065407f411b8342070c0fa410381fe39ec07f868b106203fc38a810281cb010c0e481d3013e0392081c29502e103fe07f805e811f015c04740ff839e0ae40e540fd81de01341148247005d039e293819481bb05f411740d3828a1c74073810880bb15c402e86e08047008c08080d2813b02640498734808b019406c402381a604e4011809d01ba0a1c01181c5008a040c3ac85c30166005c0ca87150a5a020407e409d81ba0a1c0229663292501161128045013a586c0dd87590b8603fc0f5828902071cc4768820c81ff0894022809d2c36053c0dd40458472186401182250b5a5aac43887bb10d220ec432937f0eb20d24106877b0eda06ec111804501fe046c3c3852d0a56040c373809b028e1e94ab140ff841a008c2d6807502365af43c3810301fe1b9c08f956303d209040a340458eb2170c1a4933f008a18b43c386ed020508e601182250eb2170cb31933f03120114add889303761cc40bc80b3032a1c5429680d91b6a163a112c0dd050d058e2c785a901b2068a085c1950471027602b8b868047015c01180dd050e042c04e8b87002e0d0c06985f91a5d042e0dd805701ba0a1c0698023002e0f541a1810b170e16f4a9882190cbe0ef4106410b86860f5453580d2820b06f4084409d8b7a0272054c5c328c1021e077802e8047021c0a3819901a617dc41e886510ce4dfc9b080230d2a08349e992c3020a0a1a011c0750332008c0698087028e20f4434883b217e089c08140878452008e011810b0376005c0a7809702c6055c043966f2d75021e11286e10645008e0698147021606ec00b81990a4e0f541268251012e058c0f58339010e02a497f802284a3051c29380ac849b06640a3852702ae02b2085c34901ba0a1c085824d0cbe034c3a0820c849b015c35c410b8392024404b8219044606a4085802a849719cc10b424382c216a2120c463291203ca06ec0d3041a015cba680dc84770654351861c847307f4079820280fb0d3403e422f82ba080a116c05f02ca07b2115c0f30a2904960ad80f30069036609280d8813f049404f411d824a04720cfc125033d0636092824c82e704940c6402f82e600ba0b7c16f005d05c60b8802e837f06fc0174099813200ba0dec1bd005d024e049802e8333066401740ef81de00ba114c541005d089e29d802e82a7054c017415f82be00ba0b4c169005d058e0b1802e82cb0594017415982b200ba087c10f005d044e089802e8217042c01740e581ca00ba0abc157005d0246048802e843309040174097812e00ba0a5c14b005d0136026802e841f3b6c084401580ea0052065c20f019503862eb80e0815319c4054420184020bf210bc47908bd00d625280348407127401a41fd8a6e00d20f9c49100690786249803483b7112c01a41cd889a00d20dfc53f0069026604c80348347123401a419b891600d20cac6ad006905f6353803482db125c01a4093812600d204ac0950069026e04d803482cf16e401a416188de00d20aec46d0069056e2df8034804f009c326414d80ae2dda0a3c057170504e602b8aba826f015c560413380ae2de2098c0571739049e0bc81cc82475cbc2da81bf07a21e82083c17b06c619f408383a30eea02cc31d840f02ed047e2cb9238814f1bb405340fb834603e60b6802e810f021c13240e18bca001c279403d894200d407080f9007a3c7a07cc47b09023c72070c4a101c200d207ac2ff05160b9c17440df8456037a070d1f91e4211f48fa40df845a08bc39a40cf8a5a14a43a640c1a88e005a05ec1f30406085c11e40b58b82) (ReplayFast.packedGroup 6 0x2dc0c54031809606342e180050dc21c6c18f804f084214ccb318619006202fc99a811c80630014025818d2cc618640e281450dc21c6c38a8323006209f41e5821c8063170c0258435096a0e8ca8a81b301b100262c780d8800b1c6c00d8031008e012c1a080750a3200140048087019235f40a040878e220c7a004c03102aa012c018818d103614cc0179663038a07bc00480530e0a0332018c0a31036021a002c0050e2200c2002c04b035a02e42748004809708a4026804a80a307b406d830104de0894179404b8126014404f800d09ee57b402581550035024e0288093009a027e370809e805700ac00b4099800e05fa049c04d00a2003427b80c50e160c6404c8105028e0794401880b102a17840498199004218240d880c7048e05ba063c72107ee099a062c051001a57b404c836480a303bc02881570035014606380c501de034c0b887ff0e160142069c0ef03fe006a063c0ef02b2006a062c0ef001a013400b80c5067a00f2062c04d0189027e04f84f6818b055c050404b809603d423d83248187056c06e409981320734084409f800e0c8a031c063038a027a058c1d903220ac4193404f809e005a046d3750045017605883f70639013e003804f03c207cc38d8366809f001c039804f02be05a4043404f800e0174027871b010f1c441914073802e1c6c0054015802a076202ec0730e36001c147805c80e719bc0dd405d864602c4027813880ab1d1c125402f817e00a6030811c800f4bfc00382f1061200a4a89802f0cee01541fe8167302a1d1c0ca870707220f5a003c0292a2600bc33b805507fa059c0bc800701ae1d1cb0d80172cf20174b3181c500e61d8405e405d8052544c33b805507fa00bc0d58747033206541e0402f8052005c02e802f031a073a02ec67700aa0ff4a8983d9079e18a40ca86ee805f00a433b805507fa544c017801702ce01340ca81bd0dde01743b580d105be048c03a8183006a0094149851d0575017600b805d032e1a0c9fa405d802e0f4c13c886d2e5d00be0ba874d2e5e21949bf81950dde05349e981308057091c0054029805605ac014802d809a0282014c029014200ac0c64029805606341788309005600bc014817900ba015433b802d000e095c0cf809f03c2163c2b887970e0e5d7a02ec26900aa19dc016800700ba0d82039c769033616a202ec17904ae023499a841f0846074450381270b520e643d2823b0ed100be18381be805705e402a8677000e095c0eb8073005601740f08199012a021c0f581a103ce00bc3d38163096603fc27c408784ae0154039802b00ba02540b6819903c219dc0eb8179000e030c18a83070f4e1c740e1816326ce021c0fd40c3805601740b681e100e619dc02a81d704ae215c27c856d096212cc04d818707320f5a02ec67700aa3d6c10b402b80e619dc02a81d702f2001c12b8857018e017410b81ab02ba07c41e281f70f4e00ac0e280c32cc6013418f405d818e015442b867703ae00a40bc800704ae051402e87070dfe031401a831f0b4a0584077855d03f2021e06f966280bb051402a885700e619dc0eb805d060e1c5c27c84b3010d031e02a88570cee075c11c80d3042e05142b88307018e0172069c1ab03e207dc0e29662818f17bc02a885700e619dc0eb802902f2001c12b86c3044259ac3bc81870ade1ca410b814502f61e9c2b840c585f6593c07d408784ae00d40b083c5005501ce33b80550bb613842758609042e01cc17880870e0e19dc02a81d72ebe095c38b8797006a072c2d2864d03ee4444230408780e60bc401485db09c213b42758609010e19dc02a82170bba17640eb8179000e095c0d187072ebe03143cb80c70b52070c04d40c5aebe1e5c28785a9038a3482039c02909c213b42758609010e0c7c03996330e3a593c1bb4073863e19dc02a821700e5021e33b8055042e0664026831f00e703ecb27805d832a034a017c67700aa075c08d80c48053015433b800704ae017401781d7010e0c1c17880290bb217741ba860906360e5c1b182172a4605e4b3c80fd018e035404d8073036503f66cc81f5038a0e4a014c08705e200bca91867700aa075c014805d02f2001c12b9419005603140e396630426064c1cc83970ade07dc10b809a810f00bca91805510ae021c06280e905960c7a062c67700aa075c12b802b038e07e404d908f042d021e02a8857005e548c33b81d7005201740bc800704ae598c109855d063e0b34165802b010e138426b408782f2095c04387970b1d021e043823501f5021e0e2821312ba07da017c029005e06fa034c18d001500be017802900ba0c1c18482f100aa19dc0c68069042e1824b8c871b03a6080a034c7072ebe095c0a2856d015a064c38b836b06c619340e581d90d2604bc09a8e911e8900be014805d00aa067c04f81e100c60184017830706120bc42b6824903260d8c0c68fd2805f00a402a809f00c2006412b802f06060282017c18d030900a6062804d0052052c0504029805203bc02a80c510ae013418f82cb0452017412b802f00d200ac2a384ce80d300a4062810f01f900a602e80ef018a0134114805510ae0c7c03482cd0ada05e433b800704ae06640eb9523010e00a410c806d266a00d40be87950c9a1cac199406980aa19dc12b82170c1206d40eb952303560a5c03481f6836b06d40178547048e))) (q (ReplayFast.packedGroup 6 0xe06280830e390006001870b00120134000832302ae0162000c0050e2a1bfc3858007000200343a68013098e002a006c017032a16cc1a196b080170b54170832d05d1002602680030e2a002437f870b0d161aa43b38761001603bc122400b800a0a44038806f218200640078ea7002e096437881af0c1617942f48dbb04e2035412f82b7055a0dca004c68b10623a9c07c4003809a002c0048003001a0212004c04d0006002c0ab8323063203d4010813f001217f43e98266801b1904753400b8006013403d40038016001c0018007009a05940ab800d002a004438e86d902b6011c026816504ae055c0a5814700221c74b378199005602740a88ee48023013437c8011063d005602382570c6e1904004827c80231b1c37a80f3007d0036006804702ae0594003804d00a201cc10c827d008e08cc19c80a50032028a006c257009a002432080448017001c0b281bd02be054c388870503c60134047832f02850026004804d02ca055c18f83190f22001c00b80c3068608b2004c04d01ae0024363864d0d1e013405e801680130014004814b02ae0594026871d01ea0804055800b06f6013400680110cae015c0e0832f0349004610f8005065e0cb47f18fdf1e8e3f5c976822504ce067444f8fe0801b01341bd80170022003489c4011855e195c02b8f9c801b0ae415791548017005c006800b23fe45c4155924c801b3f947fe82ab200d002e197823c8013005c0268368800b002c0068005013e1c1c00a800d0dc200140258017040a080c0048081005253f406c8a23002100a600282108023071400686e10016001404f809904ee15b427b804b005e53f406c82370ac207ac1338011010e015401c4009800a012c00a8205001a1b840048203038a1864005809f002e026413b856d011202d40188035005e08dc014856080630034002800b013e026437084f70012168c2cb81a31aee06e2014c0b5001a1b840058005013e026413b8009006a07ac1338011010e1d7c063850d03d1005600680050016027c04c80090096005400b9663005234841118fc11fa20acc7e44029801a1b840058005013e026413b804b2ac652b405f8036802b0034370800b000a027c04c8277067615b427b804b002a5c840e981cd03b600a410685ff0062018c11f8237031a07ac13380110982021a018c04b000a002c01840298a4a019a00ac00d000a002c04f80170dc2002404c84f70096005440c80890c4a045c418802908ae03640204029801a0014005809f002e1b8404c84f70012085c0248040802b0034370800b000a027c04c8277017e002402581d3005e047403681028017003401d804b00a6074c01e80e9002a1b841aa80f1037e00a404a809b002e070c1a2800b03521cd40f580cb02920432029c03d000a002400a8819008b005c75380bc807b002400a800d007a010e003807a807b0054004800500960d1c01e403b800a002400a800d00960814021803b00f6001c13a803d025a083c11a80ac807700140048015001a1b8401d804301d203c41aa804b040a1e3410180450066014c127805d04ce07ac042964d2975014e02180050096003410286e1002a080c07480f106aa1e3402280330126001c17d80770116014c1cb882f0301014e0068005009608143708015040603a407883550f1a4d9c002804b001a08143708015040603a407883550f1a010c17d80e10b86014c11a806a808b170c01d8015001a002400280df1dca001c07080530cfa02cc05b89b91f25010e002826e8077001400a80090e3a0034370403788e6046200ac00d060e0024002804b002e00dc0c6803b05ae00542a88819106100ee006804b006e06341838009007635ac0588016807700340258037031a1c1c00280ad002e0c3c1838009002a053c02184ff00c900de01b800d002e0c1c004803b1c520e3201dc00d002e0c1c00483a8806f1c1c0068307067603a4078800903921d640598731006e186401d80451b3204f40768555040d011630c8017001202e4b5983a90bf217fc378820c8077002405981c9001a03a4078928f26ce02341f280b7087a038a01bc1c90e0e003418780050096345c1028037251e0fbcb9080430446019201bc00d002e0c1c0048d170f8500360258173001200140068037021200ec05a8095002e08bc14880bc807700ec025818d00bd00ee1a0804a806f012c1a08005001a00240f64031807600dc09540098e2e001402580310c321aa40ca8017010201a42e18045043614b40e9861303be06dc138870b29fa0022022c345009500c60259663014100160258017028a020438d8345036e012c018800501e21c6c00b81450e2a0112011c107004503ee0c7802281eb0f74b3640ef87ba33b201cc3dd0071037e1ee825281bb1a2401140db82ee008a06bc3dd082903561ee85fa807f0f7401f40d386b6008a066d383004503263c58022818f0f7498740c587ba200a05cd3e7004502de1ee87b281470f7494840938426008a045c1930045021e1fb802280eb0d8c011407387ba108a019c41b0045002e546800a8063012c0a2800500621b8c00b80810a6600cc1a2871b063e00bc0db4033800a00c43718033000a00c400b82730cd6012c0a2871b043a011602280bc806301cc00286e10e360c7c38a804f0e9e14cc0259663031a00c43ac87570eaa022c20f8561005e) (q (ReplayFast.packedGroup 5 0x9e2001c005001a00243a680010006147c02d815b001e00140e480f30c2e065400381250eb24d64024850505ca0822007c00900021dac0cb800f0eba01f400b400f800a00240cb800f04f200040c6815b0e9a000c28f805b01e6185c0e8875904c616a2007c00900021dac1a3801e80070024001805b01e600340ad8195000e04940248001068e0024309800d040a000c02d800f0c32005c03185a90f8a1d6413c811f079e4622007c5550bca09ac71e4003800a00243b5874d00060002006c00500121dac3a680010a3200340fe805b00071bb4136858500050036004876b00020d1c3b6800d032e01fc0758572801b1464006800500121d343b5876d0002189c0278347022a043487d820d08861c6c174400d800a170c004876b0eda1d343018001068e10a440f882110464dfc9b0883b27a650fc96182790af2161439881a726b100260048c0f0001002e3ac861903a2023407d80b9006615240c6812907910026002800101ee04c2001d2b32e7100060168009001a0004001862901a21a0c0604003800a00040048219084a002c0018131004a089c008852704dd000e00480010432002c00180af00f2122400840038012013410c80010016003c0908425000604cc1138011107a149c4328f5d23e1000e00485f92aca16cc001400f800a086400485f9029a16ac39b80132ac9002e002800b11aa5cfc2d5400b800a0e74088813080030034004800f0002002c10c801502220e7200ac009001e2354000400b91aa0342000c00d0002002c10c80b9022604da005c00f048e0054438800b10520094b938009002a219c35085c3000217e400180db0b6600641058a1b00461cec08640198392170c3ac854f03ba03741a8813b004d002e0078247001a0ebc00e80090242170c3ac8001009a00640488097002e034c005810c8033002409080030a4e01340548189298a005c0058343021a086cb0d82270429000e0268199032a010c0014015800a0024a7f883d01ce06640598003113e02a2007c005001a00240ba8131043216ac0538737001e22fc9d396ab002716cc008c1990305003e1ae9080801b0404004c04d0012043400b800b86860522004c0050012091c005827903921d64309876b0b861d74000817901ca01d4b0d81eb0cfa1d14305801b014e35dc02d85e50bd2089c06d80c88017002c1e78016801700243b5876d0eba53b440f93472d22201a004c219032e1dac3b680092f8609e2004c0010ed61db410c819701720334089810d0afa016a003c15b0215000e0ca810480030134000801b02ae000c19180c50631000e02680010036055c0b2814b0ffe000c18f86f90175) (ReplayFast.packedGroup 2 0x28001001a000c0678203000e005c00280010006033c00683470002020438b870b0dfe3c7c8fd8e7b079658bc06c80611ff5001e002800d0002000c067820500121d341a38017000e0f3c13c80b30016180c2604007800a00340008003019e0752001c0090ed600041a380032ed6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37028 : (runProg 6 (evenMask 217) (s37028,get4 s37028 0) p37028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h32 h56 h62 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s37028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7126,(R u1 Z3 1)⟩,⟨(R u45 Z625 45),(R Z4533 u112 112),Z7680,(R u45 Z625 45)⟩,⟨Z1510,(R Z5316 u84 84),Z1510,Z1510⟩,⟨(R u45 Z2336 45),Z6374,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z160,Z3794,(R Z7294 u16 16),Z160⟩,⟨Z936,(R Z4791 u84 84),Z936,Z936⟩,⟨Z1856,Z5625,Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R Z6582 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u23 Z308 23),Z4078,(R Z7388 u16 16),(R u23 Z308 23)⟩,⟨Z1130,(R Z4990 u127 127),Z1130,Z1130⟩,⟨Z2017,(R Z6000 u31 31),Z2017,Z2017⟩,⟨(R u120 Z2872 120),Z6782,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u84 84),(R Z7512 u92 92),(R u65 Z440 65)⟩,⟨Z1311,(R Z5139 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2218 43),(R Z6194 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z6943,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7175 u16 16),(R u65 Z28 65)⟩,⟨Z724,Z4628,Z7720,Z724⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5357 u84 84),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6430,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3854,(R Z7313 u16 16),Z189⟩,⟨Z995,(R Z4858 u127 127),Z995,Z995⟩,⟨Z1886,Z5681,Z1886,Z1886⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6620 u31 31),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4126 u78 78) u84 84),Z7418,(R Z351 u87 87)⟩,⟨Z1146,(R Z5042 u112 112),Z1146,Z1146⟩,⟨Z2054,Z6048,Z2054,Z2054⟩,⟨(R u49 Z2911 49),Z6824,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z488,(R (R Z4295 u84 84) u112 112),(R Z7568 u92 92),Z488⟩,⟨Z1352,(R (R Z5173 u78 78) u112 112),Z1352,Z1352⟩,⟨(R u107 Z2237 107),(R Z6248 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,Z6987,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7200,(R u1 Z45 1)⟩,⟨Z808,(R (R Z4705 u112 112) u127 127),(R Z7751 u92 92),Z808⟩,⟨Z1731,(R (R Z5403 u84 84) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6476,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7332 u16 16),(R u65 Z233 65)⟩,⟨(R u23 Z1044 23),(R Z4914 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1949,(R Z5742 u127 127),Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6696,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4156 u78 78),(R Z7436 u31 31),(R Z379 u16 16)⟩,⟨(R u23 Z1204 23),(R (R Z5076 u78 78) u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2091 120),Z6096,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u124 Z2976 124),Z6871,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4445,(R Z7602 u30 30),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),Z5210,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6282 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3417,(R Z7053 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,Z7246,(R u65 Z115 65)⟩,⟨Z894,(R Z4757 u78 78),(R Z7779 u30 30),Z894⟩,⟨Z1782,Z5481,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R Z6536 u30 30) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,(R Z4031 u112 112),(R (R Z7356 u16 16) u92 92),Z272⟩,⟨Z1101,(R Z4943 u84 84),Z1101,Z1101⟩,⟨Z1980,Z5958,Z1980,Z1980⟩,⟨(R u120 Z2776 120),(R Z6754 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z395,(R Z4192 u84 84),(R Z7457 u30 30),Z395⟩,⟨Z1279,(R (R Z5101 u78 78) u127 127),Z1279,Z1279⟩,⟨Z2180,Z6142,Z2180,Z2180⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6920 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4490,(R Z7650 u92 92),(R Z588 u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),(R Z5257 u127 127),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u109 Z2320 109),Z6330,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,Z7075,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R Z7133 u92 92),(R u1 Z9 1)⟩,⟨(R u45 Z633 45),(R Z4550 u127 127),(R Z7690 u92 92),(R u45 Z633 45)⟩,⟨Z1516,(R (R Z5322 u84 84) u112 112),Z1516,Z1516⟩,⟨(R u109 Z2360 109),Z6394,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z164,Z3810,(R (R Z7298 u16 16) u30 30),Z164⟩,⟨Z960,(R (R Z4798 u84 84) u127 127),Z960,Z960⟩,⟨Z1862,Z5632,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6590 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4096,Z7399,(R u23 Z320 23)⟩,⟨Z1134,(R Z5001 u127 127),Z1134,Z1134⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R u120 Z2876 120),Z6788,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z459,(R Z4267 u84 84),(R Z7525 u92 92),Z459⟩,⟨Z1321,(R (R Z5143 u78 78) u112 112),Z1321,Z1321⟩,⟨(R u43 Z2224 43),Z6214,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3236 u31 31) u64 64),Z6959,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7179 u16 16) u30 30),(R u65 Z32 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4648 u127 127),Z7728,(R (R Z749 u16 16) u31 31)⟩,⟨(R (R u32 (R (R Z1647 u30 30) u31 31) 32) u64 64),(R (R Z5368 u84 84) u112 112),(R (R u32 (R (R Z1647 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1647 u30 30) u31 31) 32) u64 64)⟩,⟨(R u49 Z2493 49),Z6440,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3873,(R Z7318 u16 16),(R Z193 u84 84)⟩,⟨Z999,(R Z4888 u127 127),Z999,Z999⟩,⟨Z1890,(R Z5688 u112 112),Z1890,Z1890⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6636,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z356,(R Z4132 u78 78),Z7423,Z356⟩,⟨(R u23 Z1152 23),(R Z5058 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2062,(R Z6062 u92 92),Z2062,Z2062⟩,⟨(R u113 Z2930 113),(R Z6842 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z500,Z4323,Z7581,Z500⟩,⟨(R Z1356 u92 92),(R (R (R Z5186 u78 78) u112 112) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2241 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,(R Z6995 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z7218 u30 30),(R u65 Z65 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4733 u78 78),(R Z7756 u92 92),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1756,Z5432,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6494 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3984,(R Z7337 u16 16),Z247⟩,⟨Z1067,(R Z4921 u84 84),Z1067,Z1067⟩,⟨Z1956,(R Z5801 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z6715 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,(R Z4166 u78 78),Z7441,Z383⟩,⟨(R u32 Z1212 32),(R (R Z5081 u78 78) u84 84),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6112,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2997 u126 126),Z6887,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4451 u112 112),Z7625,(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),Z5236,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),Z6296,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R (R Z7058 u16 16) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R Z7251 u92 92),(R u65 Z125 65)⟩,⟨Z906,(R Z4768 u84 84),(R Z7787 u30 30),Z906⟩,⟨Z1807,(R (R Z5502 u112 112) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z6550 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,(R Z4049 u78 78),(R (R (R Z7362 u16 16) u30 30) u31 31),Z283⟩,⟨Z1108,(R (R Z4947 u84 84) u112 112),Z1108,Z1108⟩,⟨Z1985,Z5972,Z1985,Z1985⟩,⟨(R u23 Z2802 23),(R Z6766 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z399,Z4207,Z7471,Z399⟩,⟨Z1286,(R Z5119 u78 78),Z1286,Z1286⟩,⟨Z2201,Z6154,Z2201,Z2201⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6925 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z596,(R Z4494 u112 112),(R Z7655 u30 30),Z596⟩,⟨Z1493,Z5279,Z1493,Z1493⟩,⟨(R u109 Z2324 109),Z6340,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,Z7079,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R Z7142 u30 30),(R u65 Z20 65)⟩,⟨(R u109 Z659 109),Z4598,(R Z7695 u92 92),(R u109 Z659 109)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5343 u84 84),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3817,(R Z7302 u16 16),Z172⟩,⟨(R (R Z985 u84 84) u87 87),Z4827,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1875,(R Z5642 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6604 u31 31),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,(R Z4103 u112 112),Z7405,Z333⟩,⟨Z1138,Z5021,Z1138,Z1138⟩,⟨Z2044,Z6016,Z2044,Z2044⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6800,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z471,(R Z4271 u84 84),(R Z7532 u30 30),Z471⟩,⟨Z1338,(R Z5159 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2228 107),Z6226,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,Z6967,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7183 u16 16),(R u1 Z37 1)⟩,⟨Z755,(R Z4656 u112 112),(R (R Z7736 u30 30) u92 92),Z755⟩,⟨(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R (R Z5385 u84 84) u112 112),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64)⟩,⟨(R u49 Z2500 49),(R Z6456 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R (R Z7323 u16 16) u30 30),(R u1 Z201 1)⟩,⟨Z1003,(R Z4904 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R (R Z5701 u112 112) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6644,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,(R Z4144 u78 78),Z7427,Z363⟩,⟨(R u23 Z1160 23),(R Z5064 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2076,(R Z6070 u31 31),Z2076,Z2076⟩,⟨Z2946,(R Z6850 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4366 u127 127),(R Z7590 u92 92),(R Z507 u78 78)⟩,⟨Z1362,(R Z5197 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2246 43),(R Z6266 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3375,(R (R Z7001 u30 30) u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7229 u30 30),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4745,(R Z7764 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R Z5438 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6506,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z4003,(R Z7341 u16 16),Z262⟩,⟨(R Z1090 u87 87),Z4929,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1965,(R Z5827 u127 127),Z1965,Z1965⟩,⟨(R u62 Z2742 62),Z6725,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z387,(R (R Z4170 u78 78) u112 112),(R Z7447 u92 92),Z387⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5089 u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6120,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3016 43),Z6898,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4472,Z7638,(R u107 Z557 107)⟩,⟨(R u32 Z1419 32),(R Z5242 u112 112),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u45 Z2311 45),Z6306,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3454,(R Z7063 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7259 u30 30),(R u65 Z130 65)⟩,⟨Z927,Z4775,(R Z7810 u31 31),Z927⟩,⟨(R u107 Z1827 107),(R Z5593 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6562 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z4056,(R (R Z7366 u16 16) u30 30),Z292⟩,⟨Z1122,(R Z4961 u112 112),Z1122,Z1122⟩,⟨Z1989,Z5980,Z1989,Z1989⟩,⟨(R u120 Z2816 120),(R (R Z6770 u16 16) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z404,Z4224,Z7480,Z404⟩,⟨Z1301,(R (R Z5126 u78 78) u127 127),Z1301,Z1301⟩,⟨Z2205,Z6162,Z2205,Z2205⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6929 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4512 u127 127),(R Z7661 u31 31),(R Z612 u92 92)⟩,⟨Z1497,(R Z5291 u127 127),Z1497,Z1497⟩,⟨(R u109 Z2328 109),Z6356,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3521,Z7092,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7164,(R u65 Z24 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4618 u127 127),Z7713,(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5351 u84 84) u127 127),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6420 u31 31),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z180,Z3842,(R Z7308 u16 16),Z180⟩,⟨Z991,Z4843,Z991,Z991⟩,⟨Z1882,(R Z5662 u127 127),Z1882,Z1882⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6612 u31 31),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4121 u78 78),(R Z7413 u92 92),(R Z347 u87 87)⟩,⟨Z1142,(R Z5035 u127 127),Z1142,Z1142⟩,⟨Z2049,Z6036,Z2049,Z2049⟩,⟨(R u120 Z2885 120),(R Z6819 u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z478,(R Z4290 u84 84),Z7549,Z478⟩,⟨Z1342,(R Z5166 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2233 107),(R Z6240 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3325,Z6976,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7191,(R u1 Z41 1)⟩,⟨Z773,(R Z4675 u112 112),(R (R Z7743 u31 31) u92 92),Z773⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5392 u84 84) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),Z6466,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R Z7327 u16 16),(R u65 Z226 65)⟩,⟨Z1007,(R Z4909 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1936 109),(R Z5727 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2700 49),Z6676,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z372,(R Z4148 u78 78),Z7431,Z372⟩,⟨(R (R u23 Z1173 23) u31 31),(R (R Z5068 u78 78) u112 112),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2082,Z6084,Z2082,Z2082⟩,⟨(R u62 Z2964 62),(R Z6857 u31 31),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4424,(R Z7598 u30 30),(R Z511 u78 78)⟩,⟨(R Z1385 u31 31),(R Z5202 u84 84),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2270 107),(R Z6274 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3395,(R Z7005 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7239 u30 30),Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4752 u78 78) u84 84),(R (R Z7772 u30 30) u31 31),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,(R Z5463 u127 127),Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6522,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z4020,(R Z7348 u16 16),Z268⟩,⟨Z1095,(R Z4937 u84 84),Z1095,Z1095⟩,⟨Z1973,(R (R Z5856 u112 112) u127 127),Z1973,Z1973⟩,⟨(R u120 Z2764 120),(R Z6739 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z391,(R (R Z4188 u78 78) u127 127),(R (R Z7453 u30 30) u31 31),Z391⟩,⟨Z1270,(R Z5094 u78 78),Z1270,Z1270⟩,⟨Z2175,(R Z6134 u30 30),Z2175,Z2175⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6915,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z579,Z4482,(R Z7645 u92 92),Z579⟩,⟨(R u32 Z1430 32),Z5250,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2315 109),(R Z6314 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,Z7071,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z151,Z3771,Z7276,Z151⟩,⟨(R Z931 u84 84),(R Z4786 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1837,(R Z5607 u127 127),Z1837,Z1837⟩,⟨Z2575,(R Z6574 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z4070,(R Z7377 u16 16),(R Z297 u78 78)⟩,⟨Z1126,Z4982,Z1126,Z1126⟩,⟨Z1993,(R Z5990 u92 92),Z1993,Z1993⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6775 u16 16),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u1 Z423 1),Z4232,(R Z7503 u30 30),(R u1 Z423 1)⟩,⟨Z1306,(R Z5131 u78 78),Z1306,Z1306⟩,⟨(R u43 Z2213 43),Z6178,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3153 u126 126) u127 127),Z6935,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4529,Z7673,(R Z616 u92 92)⟩,⟨Z1505,(R Z5302 u127 127),Z1505,Z1505⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6366 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3540,(R Z7109 u30 30),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R (R Z7128 u30 30) u92 92),(R u1 Z4 1)⟩,⟨(R u45 Z627 45),(R Z4534 u112 112),Z7682,(R u45 Z627 45)⟩,⟨Z1513,(R Z5318 u84 84),Z1513,Z1513⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6382,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z161,Z3795,(R Z7295 u16 16),Z161⟩,⟨(R u23 Z941 23),(R Z4792 u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1858,Z5626,Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R Z6584 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,Z4079,(R Z7389 u16 16),Z309⟩,⟨Z1131,Z4991,Z1131,Z1131⟩,⟨Z2018,Z6002,Z2018,Z2018⟩,⟨(R u120 Z2873 120),(R Z6783 u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u84 84),Z7517,(R u65 Z446 65)⟩,⟨Z1315,(R Z5140 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2221 43),(R Z6198 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z6944,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z7176 u16 16),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R Z4630 u112 112),Z7721,(R Z746 u16 16)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z5358 u84 84) u112 112),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6434,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z7314 u16 16),(R Z190 u84 84)⟩,⟨Z996,Z4870,Z996,Z996⟩,⟨Z1887,(R Z5682 u112 112),Z1887,Z1887⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6622 u31 31),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4127 u78 78) u84 84),Z7419,(R Z352 u87 87)⟩,⟨Z1147,(R Z5046 u127 127),Z1147,Z1147⟩,⟨Z2056,Z6050,Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z6833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R (R Z4296 u84 84) u112 112),(R Z7569 u30 30),Z489⟩,⟨Z1353,(R (R Z5177 u78 78) u127 127),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R Z6252 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R Z7205 u92 92),(R u65 Z62 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4706 u112 112) u127 127),(R Z7752 u92 92),(R (R Z824 u78 78) u96 96)⟩,⟨Z1742,(R (R Z5407 u84 84) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6478,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3950,(R (R Z7333 u16 16) u92 92),(R u65 Z237 65)⟩,⟨(R u23 Z1045 23),(R Z4915 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1950,(R (R Z5746 u112 112) u127 127),Z1950,Z1950⟩,⟨(R u113 Z2718 113),Z6702,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,(R Z4158 u78 78),Z7438,Z380⟩,⟨(R u32 (R u23 Z1206 23) 32),(R (R Z5077 u78 78) u84 84),(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u120 Z2094 120),Z6102,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u124 Z2986 124),Z6872,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4447,Z7613,(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),Z5216,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6284 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3418,(R Z7054 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R Z7248 u30 30) u92 92),(R u65 Z116 65)⟩,⟨Z895,(R Z4759 u78 78),(R Z7782 u30 30),Z895⟩,⟨Z1784,Z5482,Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R (R Z6538 u31 31) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,(R Z4032 u112 112),(R (R Z7357 u16 16) u92 92),Z273⟩,⟨Z1102,(R Z4944 u84 84),Z1102,Z1102⟩,⟨Z1981,Z5960,Z1981,Z1981⟩,⟨Z2779,Z6758,Z2779,Z2779⟩⟩,⟨⟨Z396,Z4204,(R Z7458 u30 30),Z396⟩,⟨Z1281,(R Z5115 u78 78),Z1281,Z1281⟩,⟨Z2197,Z6148,Z2197,Z2197⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6921 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4491,(R (R Z7652 u30 30) u31 31),(R Z590 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5262,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u109 Z2321 109),Z6332,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,Z7076,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7138 u30 30),(R u1 Z12 1)⟩,⟨(R u45 Z634 45),(R Z4552 u127 127),(R Z7691 u92 92),(R u45 Z634 45)⟩,⟨Z1517,(R (R Z5326 u84 84) u127 127),Z1517,Z1517⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6402,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z165,Z3811,(R (R Z7299 u16 16) u31 31),Z165⟩,⟨Z982,(R Z4808 u112 112),Z982,Z982⟩,⟨Z1866,(R Z5633 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6592 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z4100,Z7400,Z328⟩,⟨Z1135,Z5006,Z1135,Z1135⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6794,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z460,(R Z4268 u84 84),(R Z7526 u92 92),Z460⟩,⟨Z1322,(R (R Z5147 u78 78) u127 127),Z1322,Z1322⟩,⟨(R u43 Z2225 43),Z6218,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3237 u31 31),(R Z6961 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7180 u16 16) u31 31),(R u65 Z34 65)⟩,⟨Z751,Z4650,Z7730,Z751⟩,⟨(R (R u32 (R (R (R Z1648 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z5372 u84 84) u127 127),(R (R u32 (R (R (R Z1648 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1648 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u49 Z2495 49),Z6442,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3874,(R Z7320 u16 16),Z194⟩,⟨Z1000,(R Z4889 u112 112),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R Z5692 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2666 120),Z6638,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z357,(R Z4138 u78 78),(R Z7424 u92 92),Z357⟩,⟨(R u23 Z1154 23),(R Z5060 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2064,(R Z6064 u92 92),Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z6843 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4334,Z7583,Z501⟩,⟨(R Z1357 u92 92),(R Z5193 u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2242,(R (R Z6258 u16 16) u30 30),Z2242,Z2242⟩,⟨Z3359,(R Z6996 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7225,(R u65 Z66 65)⟩,⟨(R (R Z828 u96 96) u112 112),Z4734,(R Z7757 u92 92),(R (R Z828 u96 96) u112 112)⟩,⟨Z1768,Z5434,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z6496 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z249,(R Z3988 u84 84),(R Z7338 u16 16),Z249⟩,⟨Z1076,Z4924,Z1076,Z1076⟩,⟨Z1959,(R Z5806 u127 127),Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6719,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z384,(R Z4167 u78 78),Z7442,Z384⟩,⟨(R u32 Z1215 32),(R (R Z5082 u78 78) u84 84),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6114,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),(R Z4452 u112 112),(R Z7633 u92 92),(R u107 Z551 107)⟩,⟨(R u32 Z1414 32),Z5238,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2305 45),Z6298,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3439,(R (R Z7059 u16 16) u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7253 u92 92),(R u65 Z126 65)⟩,⟨Z907,Z4769,(R Z7788 u30 30),Z907⟩,⟨(R u107 Z1815 107),Z5587,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z6552 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,(R Z4050 u78 78),(R (R Z7363 u16 16) u30 30),Z285⟩,⟨Z1111,(R (R Z4951 u84 84) u127 127),Z1111,Z1111⟩,⟨Z1986,Z5974,Z1986,Z1986⟩,⟨(R u23 Z2805 23),(R Z6767 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z401,Z4208,Z7474,Z401⟩,⟨Z1287,(R Z5120 u78 78),Z1287,Z1287⟩,⟨Z2202,Z6156,Z2202,Z2202⟩,⟨Z3105,(R Z6926 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z602,(R Z4495 u112 112),(R Z7656 u30 30),Z602⟩,⟨Z1494,(R Z5280 u112 112),Z1494,Z1494⟩,⟨(R u109 Z2325 109),Z6344,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R Z7085 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7152,(R u65 Z21 65)⟩,⟨(R u109 Z660 109),Z4600,(R Z7701 u30 30),(R u109 Z660 109)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5344 u84 84),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6414 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z174,Z3818,(R Z7304 u16 16),Z174⟩,⟨(R Z986 u84 84),(R Z4833 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1876,(R (R Z5646 u112 112) u127 127),Z1876,Z1876⟩,⟨Z2626,(R Z6606 u31 31),Z2626,Z2626⟩⟩,⟨⟨Z335,(R Z4104 u112 112),Z7406,Z335⟩,⟨Z1139,Z5023,Z1139,Z1139⟩,⟨Z2046,Z6018,Z2046,Z2046⟩,⟨(R u128 (R u120 Z2881 120) 128),Z6801,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z472,(R Z4280 u84 84),(R Z7533 u30 30),Z472⟩,⟨Z1339,(R (R Z5160 u78 78) u112 112),Z1339,Z1339⟩,⟨(R u107 Z2229 107),(R Z6234 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3322,(R Z6972 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z7184 u16 16),(R u1 Z38 1)⟩,⟨Z756,(R Z4672 u127 127),(R (R Z7737 u30 30) u92 92),Z756⟩,⟨Z1678,(R (R Z5389 u84 84) u127 127),Z1678,Z1678⟩,⟨(R u49 Z2502 49),(R Z6458 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R (R Z7324 u16 16) u31 31),(R u1 Z206 1)⟩,⟨Z1004,(R (R Z4905 u78 78) u84 84),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R Z5720 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),Z6656,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z365,(R Z4145 u78 78),Z7428,Z365⟩,⟨(R u23 Z1161 23),(R Z5065 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 Z2078 120),(R Z6072 u31 31),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u62 Z2952 62),(R Z6851 u30 30),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z508 u78 78),Z4421,(R Z7592 u92 92),(R Z508 u78 78)⟩,⟨(R Z1381 u31 31),(R Z5199 u84 84),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2247 43),(R Z6268 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3378,(R Z7002 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7230 u31 31),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4746 u112 112),(R (R Z7769 u30 30) u31 31),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R Z5442 u127 127),Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z6510,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z4004,(R (R Z7343 u16 16) u92 92),Z263⟩,⟨(R Z1091 u87 87),Z4931,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1967,(R (R Z5831 u112 112) u127 127),Z1967,Z1967⟩,⟨(R u62 Z2754 62),Z6729,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z388,(R (R Z4171 u78 78) u112 112),(R Z7448 u92 92),Z388⟩,⟨Z1254,(R Z5090 u78 78),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6124,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R Z6901 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4478,Z7641,(R u107 Z558 107)⟩,⟨Z1421,(R Z5246 u127 127),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6308,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,(R Z7065 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7263 u30 30),Z139⟩,⟨Z928,(R Z4779 u112 112),Z7846,Z928⟩,⟨(R u107 Z1828 107),(R Z5597 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6564 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4058 u84 84),(R (R Z7367 u16 16) u30 30),(R Z294 u78 78)⟩,⟨Z1123,(R Z4965 u127 127),Z1123,Z1123⟩,⟨Z1990,Z5982,Z1990,Z1990⟩,⟨(R u120 Z2819 120),(R Z6772 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z405,Z4228,Z7486,Z405⟩,⟨Z1302,(R Z5127 u78 78),Z1302,Z1302⟩,⟨Z2206,(R Z6170 u16 16),Z2206,Z2206⟩,⟨(R u45 Z3121 45),(R Z6930 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z613,Z4520,Z7667,Z613⟩,⟨Z1498,(R Z5293 u112 112),Z1498,Z1498⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨Z3522,(R Z7098 u30 30),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7167,(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4620 u127 127),Z7715,(R (R Z694 u16 16) u30 30)⟩,⟨Z1610,(R Z5352 u84 84),Z1610,Z1610⟩,⟨(R Z2456 u64 64),Z6422,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z182,Z3845,(R (R Z7310 u16 16) u92 92),Z182⟩,⟨Z992,(R Z4844 u112 112),Z992,Z992⟩,⟨Z1883,Z5674,Z1883,Z1883⟩,⟨(R Z2651 u56 56),(R Z6614 u31 31),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z348,(R Z4123 u78 78),(R Z7414 u30 30),Z348⟩,⟨Z1143,Z5036,Z1143,Z1143⟩,⟨Z2050,(R Z6038 u16 16),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6820 u30 30),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z483,(R Z4292 u84 84),Z7552,Z483⟩,⟨Z1343,(R (R Z5167 u78 78) u112 112),Z1343,Z1343⟩,⟨(R u107 Z2234 107),(R Z6242 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7192 u92 92),(R u1 Z42 1)⟩,⟨Z774,(R Z4676 u112 112),(R Z7748 u92 92),Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5396 u84 84) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6468,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R Z7328 u16 16),(R u65 Z227 65)⟩,⟨Z1008,(R Z4910 u78 78),Z1008,Z1008⟩,⟨Z1939,(R Z5731 u127 127),Z1939,Z1939⟩,⟨(R u113 Z2708 113),Z6678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4153 u78 78),Z7432,(R Z374 u16 16)⟩,⟨Z1201,(R (R Z5072 u78 78) u127 127),Z1201,Z1201⟩,⟨(R u120 Z2085 120),Z6086,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u62 Z2965 62),Z6863,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z512,Z4426,(R Z7599 u30 30),Z512⟩,⟨Z1397,(R (R Z5203 u84 84) u112 112),Z1397,Z1397⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6276 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3399,Z7028,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7241,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4753 u78 78),(R Z7776 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6526,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z4025,(R Z7351 u16 16),Z269⟩,⟨Z1096,(R Z4939 u84 84),Z1096,Z1096⟩,⟨Z1975,Z5903,Z1975,Z1975⟩,⟨Z2770,Z6742,Z2770,Z2770⟩⟩,⟨⟨Z392,(R Z4189 u84 84),(R Z7454 u30 30),Z392⟩,⟨Z1275,(R Z5095 u78 78),Z1275,Z1275⟩,⟨Z2176,(R Z6136 u30 30),Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R Z6917 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z581,Z4484,(R Z7646 u92 92),Z581⟩,⟨(R Z1437 u60 60),Z5251,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2316 109),(R Z6316 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z7072 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3773,Z7281,Z152⟩,⟨(R Z932 u84 84),(R Z4787 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1849,Z5619,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z6576 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4074,(R Z7378 u16 16),(R Z298 u78 78)⟩,⟨Z1127,Z4984,Z1127,Z1127⟩,⟨Z1994,(R Z5992 u92 92),Z1994,Z1994⟩,⟨(R u120 Z2869 120),(R Z6777 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z429,(R Z4236 u112 112),Z7506,Z429⟩,⟨Z1307,(R Z5132 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2214 43),Z6182,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z3163 62),(R Z6936 u92 92),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R Z617 u92 92),Z4530,Z7675,(R Z617 u92 92)⟩,⟨Z1506,(R (R Z5306 u112 112) u127 127),Z1506,Z1506⟩,⟨(R u45 Z2333 45),(R Z6368 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3553,Z7112,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7131 u92 92),(R u1 Z5 1)⟩,⟨(R u45 Z628 45),(R Z4535 u112 112),(R (R Z7688 u30 30) u92 92),(R u45 Z628 45)⟩,⟨Z1514,(R Z5319 u84 84),Z1514,Z1514⟩,⟨(R u45 Z2338 45),Z6386,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z162,Z3799,(R Z7296 u16 16),Z162⟩,⟨(R u23 Z953 23),(R Z4793 u84 84),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1859,(R Z5627 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6586 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4080,(R Z7390 u16 16),(R u23 Z310 23)⟩,⟨Z1132,Z4996,Z1132,Z1132⟩,⟨Z2020,Z6004,Z2020,Z2020⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6784 u30 30),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4265 u84 84),(R (R Z7522 u30 30) u92 92),(R u65 Z449 65)⟩,⟨Z1316,(R Z5141 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R Z6202 u31 31),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6950 u30 30),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R Z7177 u16 16),(R u65 Z30 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4632 u112 112),Z7724,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z5362 u84 84) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3866,(R Z7315 u16 16),(R Z191 u84 84)⟩,⟨Z997,(R Z4875 u127 127),Z997,Z997⟩,⟨Z1888,(R Z5686 u127 127),Z1888,Z1888⟩,⟨(R u120 Z2660 120),Z6630,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z353,(R (R Z4128 u78 78) u84 84),Z7420,Z353⟩,⟨(R u23 Z1149 23),(R (R Z5050 u112 112) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2058,Z6052,Z2058,Z2058⟩,⟨(R u113 Z2924 113),Z6837,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z495,(R (R Z4310 u84 84) u127 127),Z7574,Z495⟩,⟨(R Z1354 u92 92),(R (R Z5178 u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3352,(R (R Z6992 u30 30) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7216,(R u65 Z63 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z4707 u112 112) u127 127),(R Z7754 u92 92),(R (R Z825 u78 78) u112 112)⟩,⟨Z1754,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6480,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R (R Z7334 u16 16) u30 30),(R u65 Z239 65)⟩,⟨(R u23 Z1056 23),(R (R Z4916 u78 78) u112 112),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1953,(R Z5795 u127 127),Z1953,Z1953⟩,⟨(R u113 Z2719 113),Z6713,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z381,(R Z4164 u78 78),Z7439,Z381⟩,⟨(R u23 Z1207 23),(R (R Z5079 u78 78) u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2097 u112 112),(R Z6108 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z2987 124),(R Z6885 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4449 u112 112),Z7618,(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),(R Z5221 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6286 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3420,(R Z7055 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7249 u31 31) u92 92),(R u65 Z117 65)⟩,⟨Z904,(R (R Z4763 u78 78) u112 112),(R Z7783 u30 30),Z904⟩,⟨(R u43 Z1789 43),(R Z5494 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z6540 u31 31) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,(R Z4046 u127 127),(R (R Z7358 u16 16) u92 92),Z276⟩,⟨Z1105,(R Z4945 u84 84),Z1105,Z1105⟩,⟨Z1982,Z5962,Z1982,Z1982⟩,⟨(R Z2785 u126 126),Z6762,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z397,Z4205,(R Z7459 u30 30),Z397⟩,⟨Z1283,(R Z5116 u78 78),Z1283,Z1283⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z6922 u16 16) u92 92),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4492,(R Z7653 u30 30),(R Z591 u16 16)⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z5263 u112 112),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u109 Z2322 109),Z6334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,Z7077,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7139 u30 30),(R u1 Z18 1)⟩,⟨(R u45 Z637 45),Z4592,(R Z7692 u92 92),(R u45 Z637 45)⟩,⟨Z1518,(R Z5340 u84 84),Z1518,Z1518⟩,⟨Z2382,Z6404,Z2382,Z2382⟩⟩,⟨⟨Z166,Z3813,(R Z7300 u16 16),Z166⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4812 u127 127),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1867,(R Z5637 u127 127),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z6594 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z330,(R Z4101 u112 112),(R Z7401 u92 92),Z330⟩,⟨Z1136,(R Z5007 u112 112),Z1136,Z1136⟩,⟨Z2035,Z6012,Z2035,Z2035⟩,⟨(R u120 Z2878 120),(R Z6796 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z463,(R Z4269 u84 84),(R Z7528 u92 92),Z463⟩,⟨Z1323,(R Z5157 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2226 107),Z6220,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R Z6962 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7181 u16 16),Z35⟩,⟨Z752,Z4652,(R (R (R Z7733 u30 30) u31 31) u92 92),Z752⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u30 30) u31 31) 32) u64 64),(R Z5382 u84 84),(R (R u32 (R (R (R Z1649 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u49 Z2496 49),Z6450,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R Z7321 u16 16),(R u1 Z195 1)⟩,⟨Z1001,(R Z4893 u127 127),Z1001,Z1001⟩,⟨Z1913,(R Z5693 u112 112),Z1913,Z1913⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6640,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z359,(R Z4140 u78 78),(R Z7425 u30 30),Z359⟩,⟨(R u23 Z1155 23),(R Z5061 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2067,(R Z6066 u30 30),Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z6846 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z505,Z4342,Z7586,Z505⟩,⟨(R Z1359 u92 92),(R Z5195 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2243 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3372,(R Z6997 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7227,(R u65 Z67 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4735 u84 84),(R Z7760 u92 92),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1770,Z5435,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6498 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z258,Z4000,(R Z7339 u16 16),Z258⟩,⟨Z1077,Z4925,Z1077,Z1077⟩,⟨Z1962,(R (R Z5810 u112 112) u127 127),Z1962,Z1962⟩,⟨Z2731,(R Z6721 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z385,(R Z4168 u78 78),(R (R Z7444 u30 30) u92 92),Z385⟩,⟨(R u32 Z1218 32),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6116,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3011 43),(R Z6892 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4466 u127 127),(R Z7634 u30 30),(R u107 Z554 107)⟩,⟨Z1416,Z5239,Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6300,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3451,(R (R Z7060 u16 16) u31 31),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7255 u92 92),(R u65 Z127 65)⟩,⟨Z908,Z4771,(R Z7791 u30 30),Z908⟩,⟨(R u107 Z1818 107),Z5590,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6554 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,(R Z4051 u78 78),(R (R Z7364 u16 16) u30 30),Z286⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨Z1987,Z5976,Z1987,Z1987⟩,⟨(R u23 Z2807 23),(R Z6768 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z402,Z4212,Z7476,Z402⟩,⟨Z1292,(R Z5121 u78 78),Z1292,Z1292⟩,⟨Z2203,Z6158,Z2203,Z2203⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6927 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z606,(R Z4496 u112 112),(R Z7657 u30 30),Z606⟩,⟨Z1495,(R Z5284 u127 127),Z1495,Z1495⟩,⟨(R u109 Z2326 109),Z6350,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7086 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7158,(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R Z4602 u112 112),(R Z7703 u30 30),(R u109 Z663 109)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5346 u84 84),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6416 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z176,Z3823,(R Z7305 u16 16),Z176⟩,⟨(R Z988 u87 87),(R Z4837 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z5657,Z1878,Z1878⟩,⟨Z2628,(R Z6608 u31 31),Z2628,Z2628⟩⟩,⟨⟨Z341,(R Z4118 u127 127),Z7411,Z341⟩,⟨Z1140,(R Z5028 u127 127),Z1140,Z1140⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6809 u30 30),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z475,(R Z4284 u84 84),(R Z7534 u30 30),Z475⟩,⟨Z1340,(R (R Z5164 u78 78) u127 127),Z1340,Z1340⟩,⟨(R u107 Z2230 107),(R Z6236 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3323,(R Z6973 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7186 u16 16),(R u1 Z39 1)⟩,⟨Z758,(R Z4673 u112 112),(R (R Z7738 u30 30) u92 92),Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5390 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6460 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R Z7325 u16 16),(R u65 Z221 65)⟩,⟨Z1005,(R Z4906 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R Z5724 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z6658,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,(R Z4146 u78 78),Z7429,Z366⟩,⟨(R u23 Z1164 23),(R Z5066 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2079,Z6076,Z2079,Z2079⟩,⟨(R u62 Z2953 62),(R Z6852 u30 30),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z509,Z4422,(R Z7595 u92 92),Z509⟩,⟨(R Z1382 u31 31),(R Z5200 u84 84),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2249 43),(R Z6270 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3380,(R Z7003 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7236,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4750 u127 127),(R (R Z7770 u30 30) u31 31),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R Z5449 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z265,Z4008,(R (R Z7344 u16 16) u30 30),Z265⟩,⟨Z1093,(R Z4932 u112 112),Z1093,Z1093⟩,⟨Z1968,(R Z5838 u112 112),Z1968,Z1968⟩,⟨(R Z2757 u56 56),(R Z6732 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z389,(R (R Z4172 u78 78) u112 112),(R Z7450 u92 92),Z389⟩,⟨Z1255,(R Z5091 u78 78),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6130 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6906,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z565,Z4480,(R (R Z7643 u30 30) u92 92),Z565⟩,⟨(R u32 Z1424 32),Z5247,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2313 109),(R Z6310 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,(R Z7066 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z7272,Z141⟩,⟨Z929,(R Z4783 u127 127),Z929,Z929⟩,⟨(R u107 Z1830 107),Z5602,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R (R Z6570 u30 30) u31 31),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4059 u84 84),(R (R Z7368 u16 16) u30 30),(R Z295 u78 78)⟩,⟨Z1124,Z4979,Z1124,Z1124⟩,⟨Z1991,Z5984,Z1991,Z1991⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6773 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z406,Z4229,(R Z7492 u30 30),Z406⟩,⟨Z1304,(R Z5129 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2210 43),(R Z6172 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3150 109),Z6933,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z614 u92 92),Z4524,Z7668,(R Z614 u92 92)⟩,⟨Z1499,(R Z5297 u127 127),Z1499,Z1499⟩,⟨(R u45 Z2330 45),(R Z6362 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,Z7104,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7173 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4624,Z7716,(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5354 u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2457 u16 16),Z6426,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z185,Z3847,(R (R Z7311 u16 16) u30 30),Z185⟩,⟨Z993,(R Z4848 u127 127),Z993,Z993⟩,⟨Z1884,(R Z5675 u112 112),Z1884,Z1884⟩,⟨(R Z2652 u60 60),(R Z6616 u31 31),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4124 u78 78),Z7416,(R Z349 u87 87)⟩,⟨Z1144,(R Z5037 u112 112),Z1144,Z1144⟩,⟨Z2051,(R Z6040 u16 16),Z2051,Z2051⟩,⟨(R u120 Z2889 120),Z6822,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z484,(R (R Z4293 u84 84) u112 112),Z7554,Z484⟩,⟨Z1350,(R (R Z5171 u78 78) u127 127),Z1350,Z1350⟩,⟨(R u107 Z2235 107),(R Z6244 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3327,Z6979,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7193 u30 30),(R u1 Z43 1)⟩,⟨Z775,(R Z4690 u127 127),(R Z7749 u92 92),Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5398 u84 84) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3884,(R Z7329 u16 16),(R u65 Z231 65)⟩,⟨Z1009,(R Z4912 u78 78),Z1009,Z1009⟩,⟨Z1943,(R Z5733 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z6690,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4154 u78 78),(R Z7434 u92 92),(R Z377 u16 16)⟩,⟨(R u23 Z1202 23),(R (R Z5073 u78 78) u84 84),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u120 Z2087 120),Z6088,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2970 u60 60),Z6869,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4428,(R Z7600 u30 30),(R u43 Z519 43)⟩,⟨Z1398,(R (R Z5207 u84 84) u127 127),Z1398,Z1398⟩,⟨(R u107 Z2272 107),(R Z6278 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3401,(R Z7037 u16 16),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7242,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4755 u78 78),(R Z7777 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5475,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6528,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z4027,(R (R (R Z7353 u16 16) u30 30) u92 92),Z270⟩,⟨Z1098,(R Z4940 u84 84),Z1098,Z1098⟩,⟨Z1976,(R Z5918 u30 30),Z1976,Z1976⟩,⟨(R u120 Z2772 120),Z6745,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z393,(R Z4190 u84 84),(R Z7455 u30 30),Z393⟩,⟨Z1276,(R Z5096 u78 78),Z1276,Z1276⟩,⟨Z2177,(R Z6138 u31 31),Z2177,Z2177⟩,⟨(R u107 Z3045 107),(R Z6918 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4488,(R Z7647 u92 92),(R Z586 u16 16)⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z6318 u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7073 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3774,Z7288,Z158⟩,⟨(R Z933 u84 84),(R Z4788 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,(R Z5620 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6578 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4076,(R Z7379 u16 16),(R Z299 u78 78)⟩,⟨Z1128,Z4985,Z1128,Z1128⟩,⟨Z1995,(R Z5994 u30 30),Z1995,Z1995⟩,⟨(R u120 Z2870 120),Z6779,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u127 127),Z7507,(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5133 u78 78) u112 112),Z1309,Z1309⟩,⟨(R u43 Z2216 43),Z6186,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z6937 u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z618,Z4531,Z7678,Z618⟩,⟨Z1507,(R Z5314 u84 84),Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R Z6370 u31 31),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3555,Z7113,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7132 u92 92),(R u1 Z8 1)⟩,⟨(R u45 Z631 45),(R Z4536 u112 112),(R (R Z7689 u31 31) u92 92),(R u45 Z631 45)⟩,⟨Z1515,(R Z5321 u84 84),Z1515,Z1515⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6390,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z163,Z3800,(R (R Z7297 u16 16) u92 92),Z163⟩,⟨(R u23 Z954 23),(R (R Z4794 u84 84) u112 112),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1861,(R Z5631 u127 127),Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z6588 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z318,Z4088,(R Z7393 u16 16),Z318⟩,⟨Z1133,(R Z4997 u112 112),Z1133,Z1133⟩,⟨Z2021,Z6006,Z2021,Z2021⟩,⟨(R u128 (R u120 Z2875 120) 128),Z6787,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z455,(R Z4266 u84 84),(R (R Z7523 u31 31) u92 92),Z455⟩,⟨Z1317,(R Z5142 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z6206,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6956,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7178 u16 16) u92 92),(R u65 Z31 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4646 u127 127),Z7725,(R (R Z748 u16 16) u31 31)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u30 30) u31 31) 32),(R Z5367 u84 84),(R u32 (R (R (R Z1646 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1646 u16 16) u30 30) u31 31) 32)⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3868,(R Z7317 u16 16),(R Z192 u84 84)⟩,⟨Z998,(R Z4882 u127 127),Z998,Z998⟩,⟨Z1889,Z5687,Z1889,Z1889⟩,⟨(R u124 Z2662 124),Z6632,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z354,(R Z4130 u78 78),Z7421,Z354⟩,⟨(R u23 Z1151 23),(R (R Z5057 u78 78) u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2060,Z6056,Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R (R Z4312 u84 84) u127 127),(R Z7578 u92 92),Z499⟩,⟨(R Z1355 u92 92),(R (R Z5182 u78 78) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2240 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3353,(R Z6994 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7217 u92 92),(R u65 Z64 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z4708 u112 112) u127 127),(R Z7755 u92 92),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6484,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,(R Z3980 u78 78),(R Z7336 u16 16),Z244⟩,⟨(R u23 Z1057 23),(R (R Z4920 u78 78) u127 127),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1955,Z5796,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6714,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,(R Z4165 u78 78),Z7440,Z382⟩,⟨(R u32 (R u23 Z1209 23) 32),(R (R Z5080 u78 78) u84 84),(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,⟨Z2102,Z6110,Z2102,Z2102⟩,⟨(R u124 Z2988 124),Z6886,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4450 u112 112),Z7624,(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),Z5235,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),Z6294,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,(R Z7056 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R Z7250 u92 92),(R u65 Z118 65)⟩,⟨Z905,(R (R Z4767 u78 78) u127 127),(R Z7784 u30 30),Z905⟩,⟨(R u43 Z1792 43),(R Z5498 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),(R Z6542 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,(R Z4048 u127 127),(R (R Z7360 u16 16) u92 92),Z277⟩,⟨Z1107,(R Z4946 u84 84),Z1107,Z1107⟩,⟨Z1984,(R Z5968 u16 16),Z1984,Z1984⟩,⟨Z2787,(R Z6764 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z398,Z4206,(R Z7463 u31 31),Z398⟩,⟨Z1284,(R Z5118 u78 78),Z1284,Z1284⟩,⟨Z2200,Z6152,Z2200,Z2200⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z6923 u16 16) u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z593,(R Z4493 u112 112),(R Z7654 u30 30),Z593⟩,⟨(R Z1491 u30 30),(R Z5267 u127 127),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2323 109),Z6338,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,Z7078,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R Z7141 u30 30),(R u65 Z19 65)⟩,⟨(R u109 Z657 109),Z4596,(R Z7693 u92 92),(R u109 Z657 109)⟩,⟨Z1550,(R Z5341 u84 84),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6406,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z167,Z3816,(R Z7301 u16 16),Z167⟩,⟨(R (R Z984 u84 84) u87 87),Z4826,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1873,(R Z5638 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z6602 u31 31),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,(R Z4102 u112 112),(R Z7402 u30 30),Z331⟩,⟨Z1137,(R Z5011 u127 127),Z1137,Z1137⟩,⟨Z2043,Z6014,Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R Z6797 u30 30),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z466,(R Z4270 u84 84),(R Z7529 u92 92),Z466⟩,⟨Z1327,(R Z5158 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2227 107),Z6222,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R Z7182 u16 16),(R u1 Z36 1)⟩,⟨Z753,(R Z4654 u112 112),(R (R Z7735 u30 30) u92 92),Z753⟩,⟨(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64),(R Z5383 u84 84),(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6454 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R (R Z7322 u16 16) u92 92),(R u1 Z200 1)⟩,⟨Z1002,(R (R Z4897 u112 112) u127 127),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R Z5697 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6642,Z2681,Z2681⟩⟩,⟨⟨Z360,(R Z4142 u78 78),(R Z7426 u31 31),Z360⟩,⟨(R u23 Z1158 23),(R Z5062 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2072 u56 56),(R Z6068 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R Z6849 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(R Z4350 u112 112),(R (R Z7588 u30 30) u92 92),(R Z506 u78 78)⟩,⟨Z1360,(R Z5196 u84 84),Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R (R Z6264 u16 16) u31 31),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3373,(R Z6999 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R Z7228 u92 92),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4739,(R Z7761 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z5437,Z1771,Z1771⟩,⟨Z2522,(R Z6502 u31 31),Z2522,Z2522⟩⟩,⟨⟨Z261,Z4001,(R Z7340 u16 16),Z261⟩,⟨(R Z1089 u87 87),Z4928,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1964,(R Z5823 u112 112),Z1964,Z1964⟩,⟨Z2734,(R Z6722 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z386,(R (R Z4169 u78 78) u112 112),(R (R Z7445 u31 31) u92 92),Z386⟩,⟨(R u120 Z1243 120),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6118,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3015 43),Z6895,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4468 u127 127),Z7636,(R u107 Z556 107)⟩,⟨(R u32 Z1418 32),Z5241,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 Z2310 45),Z6304,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3452,(R Z7062 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7257 u30 30) u31 31),(R u65 Z128 65)⟩,⟨Z926,Z4772,(R Z7792 u30 30),Z926⟩,⟨(R u107 Z1819 107),Z5592,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6558 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,(R Z4052 u78 78),(R (R Z7365 u16 16) u30 30),Z289⟩,⟨(R Z1121 u30 30),Z4960,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1988,Z5978,Z1988,Z1988⟩,⟨(R Z2808 u56 56),(R (R Z6769 u16 16) u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z403,Z4220,Z7477,Z403⟩,⟨Z1293,(R (R Z5122 u78 78) u112 112),Z1293,Z1293⟩,⟨Z2204,Z6160,Z2204,Z2204⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z6928 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z609,(R Z4510 u127 127),(R Z7658 u30 30),Z609⟩,⟨Z1496,Z5286,Z1496,Z1496⟩,⟨(R u109 Z2327 109),Z6352,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3517,Z7091,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7163,(R u65 Z23 65)⟩,⟨(R u109 Z664 109),(R Z4604 u112 112),(R Z7710 u31 31),(R u109 Z664 109)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5347 u84 84) u112 112),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6418 u31 31),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z178,Z3830,(R Z7307 u16 16),Z178⟩,⟨Z990,Z4838,Z990,Z990⟩,⟨Z1879,(R Z5658 u112 112),Z1879,Z1879⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6610 u31 31),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z344,(R Z4120 u127 127),Z7412,Z344⟩,⟨Z1141,Z5030,Z1141,Z1141⟩,⟨Z2048,Z6032,Z2048,Z2048⟩,⟨(R u128 (R u120 Z2884 120) 128),Z6812,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨Z477,(R Z4286 u84 84),(R Z7535 u30 30),Z477⟩,⟨Z1341,(R Z5165 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2232 107),(R Z6238 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3324,Z6975,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7190,(R u1 Z40 1)⟩,⟨Z772,(R Z4674 u112 112),(R (R Z7739 u30 30) u92 92),Z772⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5391 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6464 u31 31),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R Z7326 u16 16),(R u65 Z225 65)⟩,⟨Z1006,(R Z4908 u78 78),Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z5726,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6664,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z369,(R Z4147 u78 78),Z7430,Z369⟩,⟨(R u23 Z1167 23),(R Z5067 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u120 Z2081 120),Z6080,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u62 Z2963 62),(R Z6853 u30 30),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z510 u78 78),Z4423,(R (R Z7597 u30 30) u31 31),(R Z510 u78 78)⟩,⟨(R Z1383 u31 31),(R Z5201 u84 84),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2251 43),(R Z6272 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3392,(R Z7004 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7238 u92 92),Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4751 u78 78),(R (R Z7771 u30 30) u31 31),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,(R Z5453 u127 127),Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z4016,(R Z7346 u16 16),Z267⟩,⟨(R Z1094 u87 87),(R Z4936 u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1970,(R (R Z5846 u112 112) u127 127),Z1970,Z1970⟩,⟨(R u120 Z2763 120),Z6736,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z390,(R (R Z4186 u78 78) u127 127),(R Z7451 u92 92),Z390⟩,⟨Z1257,(R Z5093 u78 78),Z1257,Z1257⟩,⟨Z2155,(R Z6132 u92 92),Z2155,Z2155⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6907 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z568,Z4481,(R (R Z7644 u31 31) u92 92),Z568⟩,⟨(R u32 Z1425 32),Z5249,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2314 109),(R Z6312 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,Z7068,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3769,Z7275,Z146⟩,⟨(R Z930 u84 84),(R Z4784 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,(R Z5603 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6572 u30 30) u31 31),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,(R Z4060 u84 84),(R (R Z7374 u16 16) u31 31),Z296⟩,⟨Z1125,Z4980,Z1125,Z1125⟩,⟨Z1992,Z5986,Z1992,Z1992⟩,⟨(R u120 Z2867 120),(R Z6774 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4231,(R Z7502 u92 92),(R u1 Z414 1)⟩,⟨Z1305,(R Z5130 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2212 43),Z6174,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3151 109),Z6934,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z615 u92 92),Z4528,Z7669,(R Z615 u92 92)⟩,⟨Z1503,(R Z5298 u112 112),Z1503,Z1503⟩,⟨(R u45 Z2331 45),(R Z6364 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3531,(R Z7108 u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R Z7174 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4626,Z7718,(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z5355 u84 84),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6428,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3849,(R (R Z7312 u16 16) u31 31),(R Z188 u84 84)⟩,⟨Z994,(R Z4854 u112 112),Z994,Z994⟩,⟨Z1885,(R Z5679 u127 127),Z1885,Z1885⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6618 u31 31),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4125 u78 78) u84 84),Z7417,(R Z350 u87 87)⟩,⟨Z1145,(R Z5041 u127 127),Z1145,Z1145⟩,⟨Z2053,Z6044,Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z6823,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z485,(R (R Z4294 u84 84) u112 112),Z7561,Z485⟩,⟨Z1351,(R Z5172 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2236 107),(R Z6246 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3328,(R Z6982 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7196,(R u1 Z44 1)⟩,⟨Z776,(R Z4692 u127 127),(R Z7750 u92 92),Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5402 u84 84) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7330 u16 16),(R u65 Z232 65)⟩,⟨Z1042,(R Z4913 u78 78),Z1042,Z1042⟩,⟨Z1947,(R Z5738 u112 112),Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6694,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4155 u78 78),(R Z7435 u30 30),(R Z378 u16 16)⟩,⟨(R u32 (R u23 Z1203 23) 32),(R (R Z5075 u78 78) u84 84),(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨Z2088,Z6092,Z2088,Z2088⟩,⟨(R u124 Z2975 124),Z6870,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4444,(R Z7601 u30 30),(R u43 Z522 43)⟩,⟨Z1404,Z5209,Z1404,Z1404⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6280 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3412,(R Z7044 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7244,(R u1 Z100 1)⟩,⟨Z883,(R Z4756 u78 78),(R Z7778 u30 30),Z883⟩,⟨Z1781,(R Z5476 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z6534 u30 30) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z271,(R Z4029 u112 112),(R (R Z7355 u16 16) u92 92),Z271⟩,⟨Z1099,(R Z4941 u84 84),Z1099,Z1099⟩,⟨Z1979,Z5956,Z1979,Z1979⟩,⟨(R u120 Z2773 120),(R Z6748 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z394,(R Z4191 u84 84),(R Z7456 u30 30),Z394⟩,⟨Z1278,(R (R Z5097 u78 78) u112 112),Z1278,Z1278⟩,⟨Z2178,(R Z6140 u31 31),Z2178,Z2178⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6919 u16 16),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4489,(R Z7649 u92 92),(R Z587 u16 16)⟩,⟨(R (R Z1487 u30 30) u31 31),(R Z5253 u112 112),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u109 Z2319 109),(R Z6320 u31 31),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R Z7074 u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3793,(R Z7293 u16 16),Z159⟩,⟨Z934,(R Z4790 u84 84),Z934,Z934⟩,⟨Z1853,(R Z5624 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6580 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4077,(R Z7381 u16 16),Z300⟩,⟨Z1129,(R Z4986 u112 112),Z1129,Z1129⟩,⟨Z2006,(R Z5996 u30 30),Z2006,Z2006⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6781,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4254 u84 84),Z7508,(R u65 Z437 65)⟩,⟨Z1310,(R (R Z5137 u78 78) u127 127),Z1310,Z1310⟩,⟨(R u43 Z2217 43),Z6190,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),Z6942,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4532,Z7679,(R u45 Z622 45)⟩,⟨Z1509,(R Z5315 u84 84),Z1509,Z1509⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6372 u31 31),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3559,Z7114,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37028 ok37028)
