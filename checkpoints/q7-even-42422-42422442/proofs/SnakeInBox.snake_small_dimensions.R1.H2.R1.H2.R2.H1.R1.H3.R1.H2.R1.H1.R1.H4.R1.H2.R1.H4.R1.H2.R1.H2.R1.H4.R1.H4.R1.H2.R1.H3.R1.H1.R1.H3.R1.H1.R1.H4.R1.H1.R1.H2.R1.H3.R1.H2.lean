import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s21629 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135030264486920288) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 9372026952319524274228) (lf 128104447385737) (lf 128104447385737)) (node (lf 1777863) (lf 936856487249707076) (lf 1777863) (lf 1777863)) (lf 1139548161054572732)) (node (node (lf 6198790635083801870468) (lf 9298167898639304491024) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089970077883973778) (lf 1728700) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2089183) (lf 3309863)) (node (node (lf 14027071633) (lf 1008893184392282140) (lf 14027071633) (lf 14027071633)) (node (lf 21475369022) (lf 134149814779916) (lf 21475369022) (lf 21475369022)) (lf 13282160193960349040680) (lf 3342701)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 100949364644900102929432590) (lf 1062957274937262148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107217) (lf 107212987154460))) (node (node (node (lf 1597587) (lf 810727101253779472) (lf 1597587) (lf 1597587)) (node (lf 15906218155) (lf 9298086860234290741312) (lf 15906218155) (lf 15906218155)) (node (lf 15101272277) (lf 127556100358206) (lf 15101272277) (lf 15101272277)) (lf 3162371)) (node (node (lf 1155085) (lf 6641539518842936737816) (lf 1155085) (lf 1155085)) (node (lf 12148056213) (lf 10738532360) (lf 12148056213) (lf 12148056213)) (lf 942115) (lf 3408193)) (node (node (lf 83418980840614172431630340) (lf 12080021532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1663171) (lf 1062937482922655764) (lf 1663171) (lf 1663171)) (lf 7449960491) (lf 3375485)) (node (node (lf 106113677910161) (lf 8264952085320225423400) (lf 106113677910161) (lf 106113677910161)) (node (lf 53331750363153) (lf 855787294299766820) (lf 53331750363153) (lf 53331750363153)) (lf 68727329300565) (lf 810737553727979550))) (node (node (node (lf 10000375941) (lf 92368640737296) (lf 10000375941) (lf 10000375941)) (node (lf 1564839) (lf 116562057658446) (lf 1564839) (lf 1564839)) (lf 1007691) (lf 3326221)) (node (node (lf 43432789811215) (lf 9371720692151699734552) (lf 43432789811215) (lf 43432789811215)) (node (lf 1384601) (lf 12617580552) (lf 1384601) (lf 1384601)) (lf 7047258181) (lf 3440975)) (node (node (lf 10671546515) (lf 16107044892) (lf 10671546515) (lf 10671546515)) (node (lf 1646665) (lf 747687708834709540) (lf 1646665) (lf 1646665)) (lf 139104127639725) (lf 878288798419763216)) (node (node (lf 1400995) (lf 109962706092076) (lf 1400995) (lf 1400995)) (node (lf 1080978823360086160) (lf 8560090982201348735014) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 139104664330421) (lf 1008905283517022260))) (node (node (node (lf 1122313) (lf 7822284257551779889168) (lf 1122313) (lf 1122313)) (node (lf 1974417) (lf 9372026969911710318676) (lf 1974417) (lf 1974417)) (lf 1810525) (lf 3490077)) (node (node (lf 44531361898505) (lf 116558433779736) (lf 44531361898505) (lf 44531361898505)) (node (lf 532543) (lf 7231862344203410636812) (lf 532543) (lf 532543)) (lf 16443547813) (lf 3408225)) (node (node (lf 10805780617) (lf 94568603549726) (lf 10805780617) (lf 10805780617)) (node (lf 8560262142083443769540) (lf 1044928582776586282) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735759) (lf 878300893584719896)) (node (node (lf 1384489) (lf 8265006135112823734324) (lf 1384489) (lf 1384489)) (node (lf 102762974726246480931749908) (lf 104465013653546) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056315) (lf 954873085252239432)))) (node (node (node (node (lf 1138821) (lf 1144052856904466556) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8265042170506912530496) (lf 1400875) (lf 1400875)) (node (lf 1827015) (lf 1062963873886077008) (lf 1827015) (lf 1827015)) (lf 14093884496544902529118)) (node (node (lf 7379454317793767399556) (lf 711652306021744664) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 29140480991253) (lf 846753704886501384) (lf 29140480991253) (lf 29140480991253)) (lf 12986944728738600517712) (lf 3195179)) (node (node (lf 10134659219) (lf 864783491727163420) (lf 10134659219) (lf 10134659219)) (node (lf 2621505) (lf 10738581518) (lf 2621505) (lf 2621505)) (lf 15638257865) (lf 3342703)) (node (node (lf 10551960982613777367054) (lf 9298086841542593069086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8191291231262545068174) (lf 13959954512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194321) (lf 109964249595932))) (node (node (node (lf 2483101701) (lf 927820693310242832) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 9371900858127027437632) (lf 11611185293) (lf 11611185293)) (node (lf 15101272265) (lf 129756331606096) (lf 15101272265) (lf 15101272265)) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 8264852997332330070040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702859460773) (lf 6567788562548890320904) (lf 134702859460773) (lf 134702859460773)) (lf 1990885) (lf 3522881)) (node (node (lf 810731505810817156) (lf 12885426204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681115941660810297348) (lf 8560036929110215540756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 3506557)) (node (node (lf 123708011454617) (lf 7822284270745919422504) (lf 123708011454617) (lf 123708011454617)) (node (lf 12396716465226540187664) (lf 1062952877159186468) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 13724936101521842143284) (lf 954870333990141982))) (node (node (node (lf 13221666949) (lf 8855211853688846254096) (lf 13221666949) (lf 13221666949)) (node (lf 1958079) (lf 123159530176596) (lf 1958079) (lf 1958079)) (lf 1827037) (lf 3326223)) (node (node (lf 87420906365067) (lf 9297969744653746339864) (lf 87420906365067) (lf 87420906365067)) (node (lf 1414197357364723738) (lf 846754804666581004) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 7315693605) (lf 3342673)) (node (node (lf 1261021641035644936) (lf 1135020364117164060) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 57729796874249) (lf 882795697656070180) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063399416036) (lf 954842291477176336)) (node (node (lf 88255274378863047984037892) (lf 113261241024556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 696403) (lf 1098981674312433702) (lf 696403) (lf 696403)) (lf 1040503) (lf 12885426211))) (node (node (node (lf 22541666230281) (lf 9371810759746200797200) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174817453) (lf 9372081019704308629600) (lf 16174817453) (lf 16174817453)) (lf 8389369941) (lf 3440927)) (node (node (lf 9731956877) (lf 139648178307096) (lf 9731956877) (lf 9731956877)) (node (lf 8523358271) (lf 97865930522636) (lf 8523358271) (lf 8523358271)) (lf 7449927719) (lf 3514795)) (node (node (lf 1269787) (lf 8264952079822667284510) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443769480) (lf 855781796473192498) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114718443) (lf 13087473688)) (node (node (lf 57727112224777) (lf 109963242962996) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117540287063797563540) (lf 936852088532107314) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040507) (lf 13826023502)))) (node (node (node (node (lf 1138823) (lf 7600743184681767469072) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 113262583201856) (lf 1417261) (lf 1417261)) (node (lf 9076798002143725928598) (lf 1071984267280367720) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 115457101795695841518534718)) (node (node (lf 2885804043) (lf 900803493189877784) (lf 2885804043) (lf 2885804043)) (node (lf 1387172460461703188) (lf 846758102933078024) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 123709622460577) (lf 3359031)) (node (node (lf 1220629) (lf 1080956277062172700) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 882808890587643918) (lf 1581245) (lf 1581245)) (lf 15638241449) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 9298167906335885885470) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1712209) (lf 15839002732) (lf 1712209) (lf 1712209)) (lf 1085498367919587536) (lf 116561319460892))) (node (node (node (lf 4630618117) (lf 1134986279256293392) (lf 4630618117) (lf 4630618117)) (node (lf 15906218125) (lf 9298239982621621616704) (lf 15906218125) (lf 15906218125)) (lf 14564270233) (lf 3211529)) (node (node (lf 9887652997286160605188) (lf 6641584554839210524696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1396180759831953430) (lf 846774595607740424) (lf 1396180759831953430) (lf 1396180759831953430)) (lf 1892547) (lf 3227973)) (node (node (lf 954862087049461892) (lf 1080969471201902620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1026930679425286276) (lf 1044938477575929876) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15772246187) (lf 3408255)) (node (node (lf 1008911880453079184) (lf 9371810772940340330536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 132506252353743) (lf 104464611000356) (lf 132506252353743) (lf 132506252353743)) (lf 139104664576213) (lf 1135014319085289502))) (node (node (node (lf 2617368583) (lf 7600869285471334072336) (lf 2617368583) (lf 2617368583)) (node (lf 1581229) (lf 131956428636256) (lf 1581229) (lf 1581229)) (lf 2056415) (lf 3277077)) (node (node (lf 13892722831) (lf 7600923333064909127704) (lf 13892722831) (lf 13892722831)) (node (lf 139101174472877) (lf 747685508469276684) (lf 139101174472877) (lf 139101174472877)) (lf 15906709733) (lf 3490133)) (node (node (lf 1261056275853246472) (lf 1135030259721961500) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 128107132035271) (lf 11007164452) (lf 128107132035271) (lf 128107132035271)) (lf 1135039063399366828) (lf 1134996725959720976)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1745107) (lf 97867943788586) (lf 1745107) (lf 1745107)) (lf 2023655) (lf 1008913531800387648))) (node (node (node (lf 79790579942186610048679940) (lf 123154966773776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16174817425) (lf 104464342736958) (lf 16174817425) (lf 16174817425)) (lf 16980386013) (lf 3178789)) (node (node (lf 14026940559) (lf 9371954879332323426328) (lf 14026940559) (lf 14026940559)) (node (lf 8523341855) (lf 1044938477039058956) (lf 8523341855) (lf 8523341855)) (lf 15638257831) (lf 3178857)) (node (node (lf 10671579283) (lf 7379562407478526738462) (lf 10671579283) (lf 10671579283)) (node (lf 15772278987) (lf 114361827065936) (lf 15772278987) (lf 15772278987)) (lf 1974385) (lf 1008913529116033048)) (node (node (lf 11342766217) (lf 131953475846196) (lf 11342766217) (lf 11342766217)) (node (lf 729159) (lf 114361155321906) (lf 729159) (lf 729159)) (lf 17114816755) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 9371630615761105649680) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385241) (lf 15839232108) (lf 5973385241) (lf 5973385241)) (lf 1148555360443547838)) (node (node (lf 13624254603) (lf 1008889885857382424) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 103364831543304) (lf 134702322573477) (lf 134702322573477)) (lf 1013431976714698912) (lf 3391803)) (node (node (lf 46731190542357) (lf 900814488306286620) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 104463134605326) (lf 565315) (lf 565315)) (lf 15638012073) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 9372080983420424912926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 62128917192783) (lf 91270471270436) (lf 62128917192783) (lf 62128917192783)) (lf 9224480056519836713138) (lf 131954482479132))) (node (node (node (lf 9463472261) (lf 86871082516496) (lf 9463472261) (lf 9463472261)) (node (lf 1400999) (lf 116561655005256) (lf 1400999) (lf 1400999)) (lf 1007709) (lf 3178765)) (node (node (lf 94567664820362) (lf 6641602569237720039448) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482921) (lf 882808890184990728) (lf 1482921) (lf 1482921)) (lf 1990851) (lf 3424585)) (node (node (lf 204823) (lf 1144024264971190300) (lf 204823) (lf 204823)) (node (lf 15503794375) (lf 114359142055956) (lf 15503794375) (lf 15503794375)) (lf 68727060930605) (lf 734170311808974864)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 132505178546321) (lf 114360215797796) (lf 132505178546321) (lf 132505178546321)) (lf 16443547861) (lf 13087637548))) (node (node (node (lf 13355786375) (lf 9371756716550672252944) (lf 13355786375) (lf 13355786375)) (node (lf 1384593) (lf 139654083887216) (lf 1384593) (lf 1384593)) (lf 2056395) (lf 3522841)) (node (node (lf 7600770206283894702214) (lf 9298023787849274884120) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138551351550124) (lf 1062937482385784844) (lf 138551351550124) (lf 138551351550124)) (lf 16443613413) (lf 3359067)) (node (node (lf 10268893321) (lf 1144052852273938460) (lf 10268893321) (lf 10268893321)) (node (lf 128107668906181) (lf 11141382182) (lf 128107668906181) (lf 128107668906181)) (lf 13503521126143666995278) (lf 734173610880778264)) (node (node (lf 8412526040113556504708) (lf 9371954890327439704108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1744981) (lf 1044938479052324906) (lf 1744981) (lf 1744981)) (lf 2007273) (lf 1135014321366990912))) (node (node (node (lf 84122371432581) (lf 8265096187314162008080) (lf 84122371432581) (lf 84122371432581)) (node (lf 417811) (lf 14966620196) (lf 417811) (lf 417811)) (lf 1040479) (lf 3326245)) (node (node (lf 114909770817677) (lf 756691601501437980) (lf 114909770817677) (lf 114909770817677)) (node (lf 140200686117023) (lf 104463000387596) (lf 140200686117023) (lf 140200686117023)) (lf 9076870068535266164902) (lf 3342697)) (node (node (lf 10478164980977407000588) (lf 8265006123018195828766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 61028197556295) (lf 1540256) (lf 61028197556295) (lf 61028197556295)) (lf 62129722695761) (lf 1143997876691820568)) (node (node (lf 1384613) (lf 9371900851529957670964) (lf 1384613) (lf 1384613)) (node (lf 974919) (lf 936853188714823742) (lf 974919) (lf 974919)) (lf 1711436586065690716) (lf 1008922877850550356))))) (node (node (node (node (node (lf 90119) (lf 1144037463741677664) (lf 90119) (lf 90119)) (node (lf 1384585) (lf 9372080995515052818484) (lf 1384585) (lf 1384585)) (node (lf 2023641) (lf 1044942878306795588) (lf 2023641) (lf 2023641)) (lf 1139548160517701820)) (node (node (lf 7379382255801213173892) (lf 9371954874934276915216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089970077883973778) (lf 1827004) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1826975) (lf 3326247)) (node (node (lf 7674566190327676371080) (lf 1080950779503951900) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 21475369022) (lf 846758103335731214) (lf 21475369022) (lf 21475369022)) (lf 108807456308923179341512744) (lf 3162479)) (node (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 131405666967695) (lf 13154648132) (lf 131405666967695) (lf 131405666967695)) (lf 16175194349) (lf 107214463729692))) (node (node (node (lf 7158066364012550996100) (lf 864770297587531792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 8265096213702441074752) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564368585) (lf 129755123646526) (lf 14564368585) (lf 14564368585)) (lf 3187075)) (node (node (lf 15944059559947) (lf 7084261376612771282968) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443154597) (lf 846766899026231304) (lf 16443154597) (lf 16443154597)) (lf 106994141370981130044981282) (lf 3440961)) (node (node (lf 117108257235077) (lf 1008905279020367900) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 10738630676) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3391869)) (node (node (lf 123705863954577) (lf 9371756729744811786280) (lf 123705863954577) (lf 123705863954577)) (node (lf 62127843385361) (lf 882808892064038948) (lf 62127843385361) (lf 62127843385361)) (lf 68727329169461) (lf 878307491057238046))) (node (node (node (lf 11074117765) (lf 7822176171160722800656) (lf 11074117765) (lf 11074117765)) (node (lf 1368207) (lf 123159127523406) (lf 1368207) (lf 1368207)) (lf 614427) (lf 3211535)) (node (node (lf 9961593089371192508422) (lf 7084360455804573614104) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105565197238424) (lf 104462731952136) (lf 105565197238424) (lf 105565197238424)) (lf 7047258149) (lf 3457359)) (node (node (lf 10671546503) (lf 16912449564) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874309) (lf 765702107344224292) (lf 57729796874309) (lf 57729796874309)) (lf 139104396091621) (lf 878300893047848976)) (node (node (lf 1466531) (lf 7822320301741961707564) (lf 1466531) (lf 1466531)) (node (lf 1080987069898670224) (lf 855787294433984550) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9298262528114529304756) (lf 1008913530995081268))) (node (node (node (lf 13745036271623) (lf 8265006115321614434320) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611218065) (lf 9372081013107238862932) (lf 11611218065) (lf 11611218065)) (lf 6510321749) (lf 3522845)) (node (node (lf 44531361882121) (lf 123155503644696) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362592287) (lf 846767998806310924) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3440993)) (node (node (lf 14563942553) (lf 9371720695450234617886) (lf 14563942553) (lf 14563942553)) (node (lf 7969930299079227113608) (lf 1062942981286101034) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114734831) (lf 864780748853870616)) (node (node (lf 22542605918217) (lf 8855301945472603127860) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 114360618450986) (lf 121510330671253) (lf 121510330671253)) (lf 8523849851) (lf 1008916280780783688)))) (node (node (node (node (lf 1204357) (lf 684626310076760080) (lf 1204357) (lf 1204357)) (node (lf 10994736873683535806474) (lf 8855337980866691924032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2023623) (lf 1071971073140834384) (lf 2023623) (lf 2023623)) (lf 14093884496544902398014)) (node (node (lf 1138699) (lf 774702701744455704) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 7231754255613330292744) (lf 64324987412517) (lf 64324987412517)) (lf 1585320401457348696) (lf 3244331)) (node (node (lf 10403094675) (lf 11274616860) (lf 10403094675) (lf 10403094675)) (node (lf 12953575613) (lf 846766899428884494) (lf 12953575613) (lf 12953575613)) (lf 15638257833) (lf 3375473)) (node (node (lf 86441664369572064459407374) (lf 8265096195010743402526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8781650092566125297806) (lf 1062977066146562152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175177961) (lf 1335324))) (node (node (node (lf 4630585349) (lf 954842291477118992) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 8855446067257749012544) (lf 15906218149) (lf 15906218149)) (node (lf 1843417) (lf 134154378182736) (lf 1843417) (lf 1843417)) (lf 3350935)) (node (node (lf 9887580933094851559428) (lf 8855148807692109463576) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702322458773) (lf 846767998537875464) (lf 134702322458773) (lf 134702322458773)) (lf 1876163) (lf 3547567)) (node (node (lf 954846693886673028) (lf 927847081589604380) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953940565910645915652) (lf 93468420816916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846282987) (lf 3539325)) (node (node (lf 123708011454609) (lf 8265006128515753967656) (lf 123708011454609) (lf 123708011454609)) (node (lf 123709085573321) (lf 1071960076413943844) (lf 123709085573321) (lf 123709085573321)) (lf 16980549875) (lf 1008913529518686238))) (node (node (node (lf 13221798021) (lf 9371720687753653223440) (lf 13221798021) (lf 13221798021)) (node (lf 1958031) (lf 131955623329876) (lf 1958031) (lf 1958031)) (lf 1810635) (lf 3522833)) (node (node (lf 113809185431691) (lf 9371756720948718764056) (lf 113809185431691) (lf 113809185431691)) (node (lf 1414197356559417370) (lf 720657313635139596) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 7852564549) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 1008922871206674460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135754527527676485877768) (lf 936838893184614436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080994218402152620) (lf 954842291477438480)) (node (node (lf 88255274414891845003001860) (lf 116559775957036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 12617826342) (lf 680003) (lf 680003)) (lf 974951) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174653585) (lf 9372081028500401651824) (lf 16174653585) (lf 16174653585)) (lf 6241820701) (lf 3473695)) (node (node (lf 88520417992841) (lf 9371900836136794882072) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956063) (lf 855787292689154060) (lf 69823350956063) (lf 69823350956063)) (lf 16040927463) (lf 3539297)) (node (node (lf 2080612379) (lf 8855247890182446678046) (lf 2080612379) (lf 2080612379)) (node (lf 8560262142083443753096) (lf 11946688562) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452495) (lf 954852741401444376)) (node (node (lf 1333088032240467976) (lf 113261777895476) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9003002018649834406036) (lf 1098981675117740082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114833147) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 7822104113566684741648) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 1099005865044639848) (lf 1777753) (lf 1777753)) (lf 140204578889967)) (node (node (lf 9597722763) (lf 10200776728) (lf 9597722763) (lf 9597722763)) (node (lf 12685058227) (lf 738678308946083848) (lf 12685058227) (lf 12685058227)) (lf 1013431976714764496) (lf 3408183)) (node (node (lf 15944596496403) (lf 1134999473395925020) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559201) (lf 1044938477173276686) (lf 12953559201) (lf 12953559201)) (lf 16175145161) (lf 3359091)) (node (node (lf 8191210140627843104918) (lf 9371954882630858309662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 53331750412361) (lf 16375873652) (lf 53331750412361) (lf 53331750412361)) (lf 7852679219) (lf 123156241842204))) (node (node (node (lf 2483200005) (lf 1143993478645252112) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 9372026958916594040896) (lf 103915460010125) (lf 103915460010125)) (lf 1777817) (lf 3227913)) (node (node (lf 774698310208405636) (lf 7084306412609045069848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953493673) (lf 8560090965708674318344) (lf 12953493673) (lf 12953493673)) (lf 1990891) (lf 3260741)) (node (node (lf 954862087250813060) (lf 1135012667535654940) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1026937276495052932) (lf 1098981673104474132) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941613) (lf 3441023)) (node (node (lf 8265006124671624741008) (lf 7822320299542938452008) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 123709085573265) (lf 7674728330355460833316) (lf 123709085573265) (lf 123709085573265)) (lf 16980549861) (lf 1144021518340046878))) (node (node (node (lf 9597689991) (lf 7822230214356251344912) (lf 9597689991) (lf 9597689991)) (node (lf 1417361) (lf 138553498501216) (lf 1417361) (lf 1417361)) (lf 1728715) (lf 3375385)) (node (node (lf 10671480971) (lf 7822284261949826400280) (lf 10671480971) (lf 10671480971)) (node (lf 139100905971885) (lf 103364831576076) (lf 139100905971885) (lf 139100905971885)) (lf 16443580645) (lf 3539285)) (node (node (lf 88520954929301) (lf 1144037459110920220) (lf 88520954929301) (lf 88520954929301)) (node (lf 128106595147913) (lf 765703206855852070) (lf 128106595147913) (lf 128106595147913)) (lf 1957999) (lf 1144021517400522768)) (node (node (lf 8412526040113757855906) (lf 9371873825534146887724) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 855787294702420010) (lf 1728707) (lf 1728707)) (lf 17114783987) (lf 1080969474624847936))) (node (node (node (lf 79791760533807327459983364) (lf 131951059927056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1080969475229286544) (lf 1826976) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 16980353237) (lf 3195173)) (node (node (lf 9731940489) (lf 9298239960631389061144) (lf 9731940489) (lf 9731940489)) (node (lf 8523341855) (lf 1062952875548573708) (lf 8523341855) (lf 8523341855)) (lf 16040911047) (lf 3211625)) (node (node (lf 10671579275) (lf 105563719991326) (lf 10671579275) (lf 10671579275)) (node (lf 13893197963) (lf 127555966599272) (lf 13893197963) (lf 13893197963)) (lf 62129856946281) (lf 1080953530968047640)) (node (node (lf 15637749927) (lf 138550545711156) (lf 15637749927) (lf 15637749927)) (node (lf 974937) (lf 129754318340146) (lf 974937) (lf 974937)) (lf 17114816747) (lf 17046986878)))) (node (node (node (node (lf 1335435) (lf 711647907975233552) (lf 1335435) (lf 1335435)) (node (lf 11611234469) (lf 139650862661696) (lf 11611234469) (lf 11611234469)) (node (lf 6510288969) (lf 15973449838) (lf 6510288969) (lf 6510288969)) (lf 1148555359906676926)) (node (node (lf 11476885643) (lf 1080947480969052184) (lf 11476885643) (lf 11476885643)) (node (lf 12685058213) (lf 936836692550746120) (lf 12685058213) (lf 12685058213)) (lf 1013431976446263456) (lf 3506491)) (node (node (lf 46732801155093) (lf 11543085084) (lf 46732801155093) (lf 46732801155093)) (node (lf 614467) (lf 765699907515662356) (lf 614467) (lf 614467)) (lf 8855486620552901755048) (lf 3449251)) (node (node (lf 88521357598865) (lf 94569274638376) (lf 88521357598865) (lf 88521357598865)) (node (lf 53331750412305) (lf 846770199440212004) (lf 53331750412305) (lf 53331750412305)) (lf 2007157) (lf 138551552344092))) (node (node (node (lf 10000343173) (lf 7822131135164449013776) (lf 10000343173) (lf 10000343173)) (node (lf 1564843) (lf 123158724870216) (lf 1564843) (lf 1564843)) (lf 761883) (lf 3195149)) (node (node (lf 94567463469188) (lf 94568200896536) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482905) (lf 936852085713534984) (lf 1482905) (lf 1482905)) (lf 8929278100447367282850) (lf 3539273)) (node (node (lf 253975) (lf 13825064988) (lf 253975) (lf 253975)) (node (lf 13490512007) (lf 127553281785876) (lf 13490512007) (lf 13490512007)) (lf 13429734148749317144620) (lf 878285499884830736)) (node (node (lf 352291) (lf 8264952087519248678956) (lf 352291) (lf 352291)) (node (lf 132506252353681) (lf 127554355527716) (lf 132506252353681) (lf 132506252353681)) (lf 16443547829) (lf 878307492533633076))) (node (node (node (lf 13355835527) (lf 7379562399781945344016) (lf 13355835527) (lf 13355835527)) (node (lf 1974441) (lf 139654889193596) (lf 1974441) (lf 1974441)) (lf 1663131) (lf 3375389)) (node (node (lf 1187857) (lf 9371810764144247308312) (lf 1187857) (lf 1187857)) (node (lf 138551150149804) (lf 1098966279404814348) (lf 138551150149804) (lf 138551150149804)) (lf 15906676933) (lf 3391835)) (node (node (lf 88520954912905) (lf 7084306415907579953182) (lf 88520954912905) (lf 88520954912905)) (node (lf 128106595131529) (lf 801734202898137130) (lf 128106595131529) (lf 128106595131529)) (lf 13503584176538450182222) (lf 878288798956634136)) (node (node (lf 6912548903) (lf 7379562419573154644020) (lf 6912548903) (lf 6912548903)) (node (lf 64327135043605) (lf 1062952877561839658) (lf 64327135043605) (lf 64327135043605)) (lf 2007257) (lf 1144019869408149568))) (node (node (node (lf 110512261111941) (lf 9298113855443775946768) (lf 110512261111941) (lf 110512261111941)) (node (lf 942131) (lf 14161362986) (lf 942131) (lf 942131)) (lf 778271) (lf 3162407)) (node (node (lf 14026940557) (lf 810734797835190300) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 114358605185036) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3178861)) (node (node (lf 1279072873654468628) (lf 8855301933377975222302) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100949364644900102929465414) (lf 936853186835775550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657386792662171728) (lf 1143997876692082712)) (node (node (lf 11342749833) (lf 8855446060660679245876) (lf 11342749833) (lf 11342749833)) (node (lf 581655) (lf 1044939579771912254) (lf 581655) (lf 581655)) (lf 139104664527037) (lf 1080980471888609364))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135039060579942512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908905) (lf 109964048269376) (lf 1908905) (lf 1908905)) (node (lf 1777815) (lf 13154877508) (lf 1777815) (lf 1777815)) (lf 1139544861982818492)) (node (node (lf 7379454313395251101828) (lf 9298239956233342550032) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 133052920774802) (lf 16376291444) (lf 133052920774802) (lf 133052920774802)) (lf 1843297) (lf 3424553)) (node (node (lf 3422724115) (lf 1134993975837704220) (lf 3422724115) (lf 3422724115)) (node (lf 21475369022) (lf 738678309348737038) (lf 21475369022) (lf 21475369022)) (lf 13282128667113555558440) (lf 3244399)) (node (node (lf 10551960982613777399830) (lf 138549069316126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 131405532684431) (lf 1044949473497514064) (lf 131405532684431) (lf 131405532684431)) (lf 132507192074449) (lf 105564055535644))) (node (node (node (lf 1089541) (lf 900799095143366672) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 8855392024062220468288) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777877) (lf 134153170223166) (lf 1777877) (lf 1777877)) (lf 3227907)) (node (node (lf 15944059559941) (lf 86871619387416) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443154581) (lf 7231862342004387381256) (lf 16443154581) (lf 16443154581)) (lf 1892581) (lf 3473729)) (node (node (lf 117110136316053) (lf 1080962874132037660) (lf 117110136316053) (lf 117110136316053)) (node (lf 11953868501719538221060) (lf 846766899831537684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846266603) (lf 3416479)) (node (node (lf 123708011454623) (lf 7379562412976084877352) (lf 123708011454623) (lf 123708011454623)) (node (lf 62128917192721) (lf 936852087592583204) (lf 62128917192721) (lf 62128917192721)) (lf 13724936101522781798452) (lf 900827138461597726))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 1958055) (lf 131955220676686) (lf 1958055) (lf 1958055)) (lf 1007643) (lf 3244303)) (node (node (lf 9961593097067841052678) (lf 98966247473176) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 4228276267) (lf 8560226073697495678984) (lf 4228276267) (lf 4228276267)) (lf 7852630117) (lf 3539279)) (node (node (lf 711652314142883974) (lf 17046683676) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 44535120437257) (lf 103365100175396) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091565) (lf 864780748316999696)) (node (node (lf 1351717) (lf 8265042159511796252716) (lf 1351717) (lf 1351717)) (node (lf 8855446076609906933904) (lf 882808892198256678) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023543) (lf 1144021519816441908))) (node (node (node (lf 22541129293831) (lf 8855301925681393827856) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174653609) (lf 9298240000213807661152) (lf 16174653609) (lf 16174653609)) (lf 8389402717) (lf 3359007)) (node (node (lf 1225023080250851340) (lf 131951596797976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8523358271) (lf 91268860657676) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 3473761)) (node (node (lf 14563877001) (lf 7084360459103108497438) (lf 14563877001) (lf 14563877001)) (node (lf 8560226109437932765320) (lf 1098971778305130538) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194319) (lf 878307490654584856)) (node (node (lf 57727112241189) (lf 9298023803242437673012) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470204565) (lf 134151828045866) (lf 134704470204565) (lf 134704470204565)) (lf 1024123) (lf 1135017070347386952)))) (node (node (node (node (lf 1335429) (lf 7084234350616960499728) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 9298059838636526469184) (lf 11611234443) (lf 11611234443)) (node (lf 1630359) (lf 13960183888) (lf 1630359) (lf 1630359)) (lf 14093884496544365527102)) (node (node (lf 1006739467) (lf 810731499300290584) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 720654014831771656) (lf 64324987412501) (lf 64324987412501)) (lf 1585320401457348688) (lf 3326251)) (node (node (lf 12013707411) (lf 954855485616750620) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 846767998940528654) (lf 1581247) (lf 1581247)) (lf 16175145189) (lf 3441009)) (node (node (lf 105014166282391) (lf 9298113863140357341214) (lf 105014166282391) (lf 105014166282391)) (node (lf 8781650092566125265038) (lf 15570567272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175177937) (lf 1597468))) (node (node (node (lf 1409392645) (lf 1008885487810871312) (lf 1409392645) (lf 1409392645)) (node (lf 12684992653) (lf 9298167925027583557696) (lf 12684992653) (lf 12684992653)) (node (lf 15101272217) (lf 134156257230956) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 9887652990688889487364) (lf 9297870665461944008728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228276263) (lf 91268592222216) (lf 4228276263) (lf 4228276263)) (lf 1876131) (lf 3178821)) (node (node (lf 954862087250813074) (lf 954868679756480540) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 125908377215173) (lf 846774596413046804) (lf 125908377215173) (lf 125908377215173)) (lf 16040943819) (lf 3359103)) (node (node (lf 864779649745617040) (lf 8855301938875533361192) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 132505178595529) (lf 1098981674178215972) (lf 132505178595529) (lf 132505178595529)) (lf 16443662549) (lf 1080971123556745246))) (node (node (node (lf 1006706695) (lf 7084360451406527102992) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 138552693194836) (lf 16040419471) (lf 16040419471)) (lf 2056413) (lf 3391763)) (node (node (lf 10671497359) (lf 7379562404179991855128) (lf 10671497359) (lf 10671497359)) (node (lf 106115557138605) (lf 81373255860236) (lf 106115557138605) (lf 106115557138605)) (lf 7852564517) (lf 3391829)) (node (node (lf 1261056275853262868) (lf 1080980466318344220) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 99135754527527676485861384) (lf 1062939682751217700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1135039063399415980) (lf 1008913528579162128)) (node (node (lf 88255274414894044026257412) (lf 131952938975276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 942163) (lf 104464745218086) (lf 942163) (lf 942163)) (lf 2023667) (lf 13087801408))) (node (node (node (lf 40134926016521) (lf 7822320286348798918672) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953395345) (lf 116011094343692) (lf 12953395345) (lf 12953395345)) (lf 8389369885) (lf 3490079)) (node (node (lf 9731956873) (lf 8855446045267516456984) (lf 9731956873) (lf 9731956873)) (node (lf 516127) (lf 882808890453426188) (lf 516127) (lf 516127)) (lf 16577798375) (lf 3162467)) (node (node (lf 237595) (lf 9297969747952281223198) (lf 237595) (lf 237595)) (node (lf 5302214667) (lf 104466222415934) (lf 5302214667) (lf 5302214667)) (lf 17114718439) (lf 954870333587488792)) (node (node (lf 11342766245) (lf 116560312827956) (lf 11342766245) (lf 11342766245)) (node (lf 9002984002601856041108) (lf 12617924658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599027) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 8855121781696298680336) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 123158187999296) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510288981) (lf 15570796648) (lf 6510288981) (lf 6510288981)) (lf 140204578824383)) (node (node (lf 10403029131) (lf 927825091356753944) (lf 10403029131) (lf 10403029131)) (node (lf 12148170917) (lf 747685508200841224) (lf 12148170917) (lf 12148170917)) (lf 8302034753247350751392) (lf 3522871)) (node (node (lf 15944596496389) (lf 1144006672784883740) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559201) (lf 1062952875682791438) (lf 12953559201) (lf 12953559201)) (lf 16175145129) (lf 3178869)) (node (node (lf 8191210140627843104910) (lf 9298239963929923944478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 62127843434569) (lf 846768000416923684) (lf 62127843434569) (lf 62127843434569)) (lf 111830139851395719213236274) (lf 123158389325852))) (node (node (node (lf 4630683653) (lf 6641539514444890226704) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (lf 761939) (lf 3293449)) (node (node (lf 79174300680324) (lf 7822176175558769311768) (lf 79174300680324) (lf 79174300680324)) (node (lf 12953493657) (lf 97865662087176) (lf 12953493657) (lf 12953493657)) (lf 1925315) (lf 3293509)) (node (node (lf 1237015) (lf 1144019866924613660) (lf 1237015) (lf 1237015)) (node (lf 5302198343) (lf 12617678868) (lf 5302198343) (lf 5302198343)) (lf 68727060930667) (lf 3506559)) (node (node (lf 1008911880453030032) (lf 139649252048936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 132506252353737) (lf 8560226089090658467876) (lf 132506252353737) (lf 132506252353737)) (lf 16980549845) (lf 900827139132686376))) (node (node (node (lf 10134560903) (lf 8264952072126085890064) (lf 10134560903) (lf 10134560903)) (node (lf 1974445) (lf 139653010145376) (lf 1974445) (lf 1974445)) (lf 2056403) (lf 3408153)) (node (node (lf 10671480967) (lf 8265006119719660945432) (lf 10671480967) (lf 10671480967)) (node (lf 105565801316524) (lf 882793497290637324) (lf 105565801316524) (lf 105565801316524)) (lf 15638241477) (lf 3359063)) (node (node (lf 10268893333) (lf 1135039055815114780) (lf 10268893333) (lf 10268893333)) (node (lf 128107132035269) (lf 103365234393126) (lf 128107132035269) (lf 128107132035269)) (lf 69826572574827) (lf 89620398440472)) (node (node (lf 8412490009117514285188) (lf 8265096202707324796972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1990867) (lf 882808892466692138) (lf 1990867) (lf 1990867)) (lf 17114783975) (lf 1080971125838446656))) (node (node (node (lf 79791760605864921497911300) (lf 138548129792016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 116011094540324) (lf 1466419) (lf 1466419)) (lf 794719) (lf 3227941)) (node (node (lf 114908697043081) (lf 9372026936926361485336) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953575583) (lf 1071960074803331084) (lf 12953575583) (lf 12953575583)) (lf 16577781927) (lf 3228009)) (node (node (lf 86871821664394) (lf 7600923336363444011038) (lf 86871821664394) (lf 86871821664394)) (node (lf 1695823) (lf 129754989854828) (lf 1695823) (lf 1695823)) (lf 62129856946257) (lf 1080971123154092056)) (node (node (lf 15637749927) (lf 139650057355316) (lf 15637749927) (lf 15637749927)) (node (lf 729111) (lf 134152364916786) (lf 729111) (lf 729111)) (lf 2072701) (lf 17047249022)))) (node (node (node (node (lf 1597579) (lf 756683904920027152) (lf 1597579) (lf 1597579)) (node (lf 12684992683) (lf 8265069192104676802624) (lf 12684992683) (lf 12684992683)) (node (lf 6510288921) (lf 16376103028) (lf 6510288921) (lf 6510288921)) (lf 1148553160883421374)) (node (node (lf 13624500363) (lf 1134990677302804504) (lf 13624500363) (lf 13624500363)) (node (lf 12685058197) (lf 1044923083607834632) (lf 12685058197) (lf 12685058197)) (lf 876647) (lf 3350935)) (node (node (lf 46731190509573) (lf 1144008871808172060) (lf 46731190509573) (lf 46731190509573)) (node (lf 1614019) (lf 103364831641620) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 3187075)) (node (node (lf 106113677910169) (lf 7084360464600666636328) (lf 106113677910169) (lf 106113677910169)) (node (lf 62127843434513) (lf 846774597486788644) (lf 62127843434513) (lf 62127843434513)) (lf 68727329415253) (lf 139651063988252))) (node (node (node (lf 11074084997) (lf 9371657637358869921808) (lf 11074084997) (lf 11074084997)) (node (lf 1400975) (lf 131954818023496) (lf 1400975) (lf 1400975)) (lf 680011) (lf 3244301)) (node (node (lf 94567664820356) (lf 7822194189957278826520) (lf 94567664820356) (lf 94567664820356)) (node (lf 1581225) (lf 1044938476770623496) (lf 1581225) (lf 1581225)) (lf 1876069) (lf 3342667)) (node (node (lf 10268893331) (lf 14227767324) (lf 10268893331) (lf 10268893331)) (node (lf 15503843527) (lf 129752305074196) (lf 15503843527) (lf 15503843527)) (lf 13429788191944845590572) (lf 89619861569552)) (node (node (lf 1351843) (lf 9371756731943835041836) (lf 1351843) (lf 1351843)) (node (lf 1080987069898670280) (lf 134151425392676) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443416757) (lf 13087703092))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (node (lf 1581201) (lf 9298167932724164952142) (lf 1581201) (lf 1581201)) (lf 2056347) (lf 3391773)) (node (node (lf 9346855575561) (lf 7822320290746845429784) (lf 9346855575561) (lf 9346855575561)) (node (lf 1135012671898681516) (lf 10738565132) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15906676901) (lf 3318163)) (node (node (lf 10805780629) (lf 8264898036627138740254) (lf 10805780629) (lf 10805780629)) (node (lf 128107668971721) (lf 103365502828586) (lf 128107668971721) (lf 128107668971721)) (lf 140203907735787) (lf 878294296514854936)) (node (node (lf 10847144904496058220550) (lf 105565196386356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 102762089264516544363790356) (lf 1071960076816597034) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1908953) (lf 1144021520621748288))) (node (node (node (lf 110511187435657) (lf 9371900831738748370960) (lf 110511187435657) (lf 110511187435657)) (node (lf 98968060313746) (lf 14966669354) (lf 98968060313746) (lf 98968060313746)) (lf 1843423) (lf 3211559)) (node (node (lf 10805715081) (lf 10603446300) (lf 10805715081) (lf 10805715081)) (node (lf 139650863194270) (lf 127552744914956) (lf 139650863194270) (lf 139650863194270)) (lf 62129453998121) (lf 3195245)) (node (node (lf 1279072873654468620) (lf 9298023791147809767454) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100948774286038799349235726) (lf 12751994942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657386792662138960) (lf 1144021517937393688)) (node (node (lf 15637749925) (lf 9298167918430513791028) (lf 15637749925) (lf 15637749925)) (node (lf 974871) (lf 1062953978281427006) (lf 974871) (lf 974871)) (lf 1139548161054703836) (lf 1135023667417153620))))) (node (node (node (node (node (lf 1106053) (lf 1144046259834699888) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 7822320312737077985344) (lf 15637749897) (lf 15637749897)) (node (lf 1728663) (lf 1044949475376562256) (lf 1728663) (lf 1728663)) (lf 2089087)) (node (node (lf 7379454317793767399558) (lf 9372080975723843518480) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 720652915320127496) (lf 1482805) (lf 1482805)) (lf 12986944728738600517712) (lf 3162411)) (node (node (lf 82814444134824463330082835) (lf 810740295393411100) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 21475369022) (lf 747685508603494414) (lf 21475369022) (lf 21475369022)) (lf 16175145191) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8781650092566125297862) (lf 1062963872007028816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194345) (lf 107215269134364))) (node (node (node (lf 872488965) (lf 9663905808) (lf 872488965) (lf 872488965)) (node (lf 12684992677) (lf 9298113881832055013440) (lf 12684992677) (lf 12684992677)) (node (lf 14564368537) (lf 8707800059272789360708) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 24740957921293) (lf 7822131139562495524888) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (lf 1925349) (lf 3506497)) (node (node (lf 117110136283269) (lf 1144013269854748700) (lf 117110136283269) (lf 117110136283269)) (node (lf 11953940559313576148996) (lf 90169885884436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726091) (lf 3441021)) (node (node (lf 123705863905425) (lf 105564391079976) (lf 123705863905425) (lf 123705863905425)) (node (lf 12396644407632502259728) (lf 1044938478649671716) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13724904574675183108148) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 7600833256674315042832) (lf 11074183301) (lf 11074183301)) (node (lf 1564815) (lf 138552290541646) (lf 1564815) (lf 1564815)) (lf 104576584825608356753915930) (lf 3293455)) (node (node (lf 9961593097067773902854) (lf 8264952076524132401176) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1414197357364789274) (lf 114358336749576) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 7315693637) (lf 3244369)) (node (node (lf 1253401) (lf 1008919572671741980) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 855774099891798052) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590573) (lf 13087408144)) (node (node (lf 29140078370853) (lf 9371846803936382615596) (lf 29140078370853) (lf 29140078370853)) (node (lf 1080987069898621072) (lf 1044938478783889446) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8523800691) (lf 900827140743299136))) (node (node (node (lf 22541666164743) (lf 9298023783451228373008) (lf 22541666164743) (lf 22541666164743)) (node (lf 12953428113) (lf 9372026976508780085344) (lf 12953428113) (lf 12953428113)) (lf 6510321693) (lf 3408159)) (node (node (lf 79724190736521) (lf 138548666662936) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592287) (lf 846770197829599244) (lf 4362592287) (lf 4362592287)) (lf 7047274535) (lf 3490145)) (node (node (lf 7969714099905612644488) (lf 98966650126366) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262138234951729288) (lf 11409817642) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 900827138058944536)) (node (node (lf 57727112241161) (lf 9371810779537410097204) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406084) (lf 855787295239290930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833459) (lf 1144024269602144328)))) (node (node (node (node (lf 1597573) (lf 83572547584016) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 9371846814931498893376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2023575) (lf 1062977068025610344) (lf 2023575) (lf 2023575)) (lf 14093884494345342271550)) (node (node (lf 2885787659) (lf 864774695634042904) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 6124985639985762959368) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457315920) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 1008898681950502940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575585) (lf 846770197963816974) (lf 12953575585) (lf 12953575585)) (lf 15638241481) (lf 3457393)) (node (node (lf 105014166282383) (lf 8855446048566051340318) (lf 105014166282383) (lf 105014166282383)) (node (lf 8781650092016033906830) (lf 1099008062188847212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175145169) (lf 116559171977244))) (node (node (node (lf 2483134469) (lf 1080943082922541072) (lf 2483134469) (lf 2483134469)) (node (lf 15906349229) (lf 9371954901322555981888) (lf 15906349229) (lf 15906349229)) (lf 1777865) (lf 3178761)) (node (node (lf 9887652997285959254020) (lf 9371657641756916432920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1396180759832051734) (lf 846770197561163784) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 1925351) (lf 3195205)) (node (node (lf 7822230218758660702340) (lf 1008911876090232860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 117111478853765) (lf 97866467393556) (lf 117111478853765) (lf 117111478853765)) (lf 16846250155) (lf 3383707)) (node (node (lf 1008911880453079192) (lf 9298023796645367906344) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912858284177) (lf 12617809956) (lf 114912858284177) (lf 114912858284177)) (lf 16443662517) (lf 1134996726899245086))) (node (node (node (lf 2617319431) (lf 98965710602256) (lf 2617319431) (lf 2617319431)) (node (lf 1417385) (lf 139652204838996) (lf 1417385) (lf 1417385)) (lf 1810587) (lf 3227925)) (node (node (lf 113810124972175) (lf 105563317338136) (lf 113810124972175) (lf 113810124972175)) (node (lf 139101174472885) (lf 738678309214519308) (lf 139101174472885) (lf 139101174472885)) (lf 6778560549) (lf 3424597)) (node (node (lf 1261056275853262856) (lf 1144030862041055260) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 128106595147973) (lf 1071946882005975076) (lf 128106595147973) (lf 128106595147973)) (lf 1135037413930598572) (lf 1080971122617221136)) (node (node (lf 125906229436549) (lf 138550008840236) (lf 125906229436549) (lf 125906229436549)) (node (lf 679955) (lf 8560226090190170095654) (lf 679955) (lf 679955)) (lf 2089207) (lf 954870336271843392))) (node (node (node (lf 40134926082057) (lf 113259361976336) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174620817) (lf 14966423564) (lf 16174620817) (lf 16174620817)) (lf 15101305045) (lf 3522847)) (node (node (lf 10805715087) (lf 9298167903037351002136) (lf 10805715087) (lf 10805715087)) (node (lf 1040447) (lf 936852085981970444) (lf 1040447) (lf 1040447)) (lf 15638257863) (lf 3228003)) (node (node (lf 253979) (lf 9371756724247253647390) (lf 253979) (lf 253979)) (node (lf 12175328513094792527882) (lf 107764757299268) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17114718415) (lf 1008895936929988632)) (node (node (lf 1384615) (lf 123157382692916) (lf 1384615) (lf 1384615)) (node (lf 9003002017000365523092) (lf 104465550524466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 9297843639466133225488) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973385289) (lf 1071986466303623276) (lf 5973385289) (lf 5973385289)) (lf 1148555360443678942)) (node (node (lf 11476770955) (lf 954846689523630104) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 765699906710355976) (lf 99517816152213) (lf 99517816152213)) (lf 1013431976714764448) (lf 3359035)) (node (node (lf 29139004497941) (lf 810742494416699420) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581217) (lf 12617629710) (lf 1581217) (lf 1581217)) (lf 132506789159081) (lf 3277173)) (node (node (lf 8191210140627843072142) (lf 9372026940224896368670) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535523123217) (lf 7674593222366639472676) (lf 44535523123217) (lf 44535523123217)) (lf 16443662515) (lf 131952334995484))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 113263120072776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761931) (lf 3326217)) (node (node (lf 774698310208405636) (lf 9371702677753190219800) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1581237) (lf 855787292420718600) (lf 1581237) (lf 1581237)) (lf 1925283) (lf 3342661)) (node (node (lf 2080579607) (lf 13422362652) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 104463537258516) (lf 13893181639) (lf 13893181639)) (lf 68727060930661) (lf 3539327)) (node (node (lf 303139) (lf 7379508371979579588652) (lf 303139) (lf 303139)) (node (lf 123709085524113) (lf 8707800041680603316260) (lf 123709085524113) (lf 123709085524113)) (lf 16980549813) (lf 1008913530189774888))) (node (node (node (lf 11208302727) (lf 8855247882485865283600) (lf 11208302727) (lf 11208302727)) (node (lf 1581225) (lf 138554572243056) (lf 1581225) (lf 1581225)) (lf 1728667) (lf 3424537)) (node (node (lf 13892837519) (lf 8855301930079440338968) (lf 13892837519) (lf 13892837519)) (node (lf 138551351550132) (lf 1044923083876270092) (lf 138551351550132) (lf 138551351550132)) (lf 15638241445) (lf 3424599)) (node (node (lf 10805780631) (lf 1144046255204073500) (lf 10805780631) (lf 10805780631)) (node (lf 114912455598217) (lf 1062940782262845478) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 107212584484888)) (node (node (lf 8412526037914533249156) (lf 9371900847131911159852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728659) (lf 936852087995236394) (lf 1728659) (lf 1728659)) (lf 2023657) (lf 1135012670153392192))) (node (node (node (lf 84122371432583) (lf 139647641436176) (lf 84122371432583) (lf 84122371432583)) (node (lf 434227) (lf 14161313828) (lf 434227) (lf 434227)) (lf 778319) (lf 3309861)) (node (node (lf 10805715085) (lf 9372080980121890029592) (lf 10805715085) (lf 10805715085)) (node (lf 17114341567) (lf 12617613324) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 3309929)) (node (node (lf 1279038238836817932) (lf 7822284265248361283614) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 61028331806735) (lf 134153036365940) (lf 61028331806735) (lf 61028331806735)) (lf 62129856913489) (lf 1135014318682636312)) (node (node (lf 128104447402121) (lf 8855364995867386429492) (lf 128104447402121) (lf 128104447402121)) (node (lf 680007) (lf 882809993186279486) (lf 680007) (lf 680007)) (lf 1711436586065756252) (lf 1008922875703066708)))) (node (node (node (node (lf 1335443) (lf 774698303697944592) (lf 1335443) (lf 1335443)) (node (lf 11611234445) (lf 8855365002464456196160) (lf 11611234445) (lf 11611234445)) (node (lf 5973286937) (lf 107764890763326) (lf 5973286937) (lf 5973286937)) (lf 9408965512754617893054)) (node (node (lf 7453250302387237781643) (lf 1143997876691763224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220149) (lf 1062937482117349384) (lf 16443220149) (lf 16443220149)) (lf 942183) (lf 3375425)) (node (node (lf 46732801187861) (lf 864790088797028380) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630403) (lf 855771900063236116) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 3219847)) (node (node (lf 123705863954585) (lf 98967321215016) (lf 123705863954585) (lf 123705863954585)) (node (lf 62128917192777) (lf 97867541135396) (lf 62128917192777) (lf 62128917192777)) (lf 64329148440629) (lf 756694358199435294))) (node (node (node (lf 13221568645) (lf 7084306408210998558736) (lf 13221568645) (lf 13221568645)) (node (lf 1958059) (lf 139651399532616) (lf 1958059) (lf 1958059)) (lf 679963) (lf 3293453)) (node (node (lf 1171471) (lf 8264916047727113371672) (lf 1171471) (lf 1171471)) (node (lf 1581209) (lf 1098981672299167752) (lf 1581209) (lf 1581209)) (lf 7315726437) (lf 3359055)) (node (node (lf 10671562903) (lf 15033171996) (lf 10671562903) (lf 10671562903)) (node (lf 8486430125394151096454) (lf 134150351650836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091627) (lf 107212047613968)) (node (node (lf 1368227) (lf 105564659515436) (lf 1368227) (lf 1368227)) (node (lf 1008921229322158224) (lf 846770199574429734) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 139104664461525) (lf 954862087988478004))) (node (node (node (lf 13356032135) (lf 7600923328666862616592) (lf 13356032135) (lf 13356032135)) (node (lf 1974465) (lf 9371954912317672259668) (lf 1974465) (lf 1974465)) (lf 9224371956932425629850) (lf 3440925)) (node (node (lf 44531361898509) (lf 113259898847256) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 846766899294666764) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3375457)) (node (node (lf 10268876937) (lf 6641602572536254922782) (lf 10268876937) (lf 10268876937)) (node (lf 128107132035209) (lf 882798996190953514) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735783) (lf 810737553325326360)) (node (node (lf 1035920284480454790) (lf 7822284277342989189172) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974726248130400632852) (lf 12617859114) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135256306680024) (lf 13423370312))) (node (node (node (lf 110512261243017) (lf 8855446040869469945872) (lf 110512261243017) (lf 110512261243017)) (node (lf 133052988022946) (lf 14161428530) (lf 133052988022946) (lf 133052988022946)) (lf 1827023) (lf 3227943)) (node (node (lf 14026940553) (lf 954849988058529820) (lf 14026940553) (lf 14026940553)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (lf 13282160193960349040712) (lf 3309933)) (node (node (lf 1279072873654419468) (lf 9371810767442782191646) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 100949364644900102929465358) (lf 1044942876427747396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107241) (lf 89620801110044)) (node (node (lf 11342749833) (lf 9371954894725486215220) (lf 11342749833) (lf 11342749833)) (node (lf 103367511432038938879508502) (lf 12752224318) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1139548161054703804) (lf 1144030866671910996))))))
set_option maxRecDepth 524288 in
private def p21629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c461e88d528e1f158c30d45d18e221c3a283c5d10a0e177a6c3c1391a99361619683e69b071a8c1844d538b6a354a6b1c4191ac504961e8847302491b9e37386e90d4e0c226c0c11902f534f623d8d3c9aff0f440924d7d999a1a826bdc46d022e357468d814c9af30bc4625c4791895335e23c8cd69aef05b46ae43eb88ea11942f183ea9aeb196c0be4d738cc21ba43944c4b9896061203cc11102f501de03c8077004535c62f28cc69adf0abc16386938d261a6639286988d231cbc3484d6d8ad234aa36ac72f0daa0ffa695c5d30baa12ea652c2e7194a34aa6b5c44519b935a623e83b50852124a354c6ab0d511b0e38886c29acf01ac0a74d658b8211cc3004d63823205326a2c47b05e635121f5c60b19ca122a092c12507d53586278851a9abf178c66e4d5d822e05ea6adc06b0295356626b81d2993305ec64c872c9a8b178c6a28c329aaf106c1d084889aab0bbc17a8b7c9aa711cc1f54cdf8e5e1cb466f4cdb88ce336a6a8c0cd0369342e34f86a70e5e1ba433286e71a160612648c3d11921353e66d81370dd60614337c6ab0cdd3536233841d19b605346a5c6e31a931c6c32b4d478ba2173425d4d45989233726a1c5e31a7535062f48d3a9a7f1a7c353872f0dd2199437381850876122a69ecca5030934ee1748cd519bd34e624082f90326117430c4cf399e6199269bc5f30be212ea69ac3d50be21662699c4d10a3531de1e88c769a631cbc3328c3e9a5f0f441f54d2d85c20c12695c13b199534a61e883e69a4f1ba43734d258a4615fc64b4d23821a09f2690c4190232345432e87250caa347e09c814c9a2b11ac68a4d1d82f6346e6568654993b05ac09b8c9d03093466626814c9a2f04dc6654d158232344e0b6817a9a230b7c182433b89020bec2b1861c8113050c19d8410810f021c00380889a1f11c43004d0d826e0b8c6528cca996b143465a4c8189d613446404d0b87ea122a684c27717d9341e2d685b91a0b15a42b684ba9a0716dc1614d018b3633ea2d7c5af0b7612ea67fc5630c2d33f608c8cb9879232e267dc5e50bed33e613b8be699ef15742af84ba99eb11d461a86df0e5e19946194cbd88f232f2679c72f0dbd32f624586df0e5e19943968cbc8e4711e43914cf18d420c0a66cc47d19b133be0b980c9032133b613b8c46997f10641e48cbe8d2b1aac34a4ceb986a33a61818ce78dce1ba43534ce58dbe338e397872c82f303740bc4ce18bc6337e23c85c905d2182a66ec4790b920bcc3054cdb883a122a66cc42508de125a66bc60b19ab1cb43978cd38d3e0c0a391c4651942330c39183f30e4a1b842454cd182de179423d813b04ee0bb416386990e4a199c0c24cbb88fa32ea667c33706d133363928722999711ec171816f03091b3e39386cf07bd33263708c34998f1b4437487290bed1b3e38d86ce998b0f2420a83df18b230d2661c4790bc632843058cc18e461c943984cbf87be0534366c6cd0e4a195265ec18507fa182a65dc42b195532e61ef86cf0e36197c0bd4cb789d6185a629cc530e4532d62e784810a0e12ec2f9855d0c2d32ce1e885b90a5612ea658c5ab0b6612ea336c6e90cd932be62a817a995b1c9432e4cab88e2125a654c2e7194f30fc652c3030cca1cbc34f4ca38902173c30c4ca18bc617da64fc16b187e32760bd8c9b8cca3266397865a8aa311f42a841c9806e072233dc0750cf61c7431744f789ee13d4208405f837e13dc02f4c9789a2152a05ec4d90c0102e605c8009017932562908c938122082a648c46f07d50cae18c832a985f30bc05d4c8f98ea19c235ac6dd0d69323663f8670991707bc0ef453d8a3e14f2644c08f015d321e18c83db06512b860e18ae0990b108c2084c8380920f940984c818afe146a02fc05f03bd1bd638c86f48c771c7c31d47178d16189c63546218c42001232cc31909960f6c195462d837a011c15381d88c0b053c31686588bff17fc226860486670c7419947018d661bee38387168c531acc31487170b4d08ce0de804304660742311c51f0376188a343c6870e3a1ab2311c08f0a761bec3118687041518ae315870098ff1c7433d467f837a012c27181d68c4f189c33f405b863e016c1c284f3067d0a0e0de828298fb19f4344c71f0d1131ee63a863898f30c7402584e3066131de21283ec98eb1c743434c738dfe18fe36e863e98e318f4358c7190d6131be0de804b09c6075233ac7190ce914c6264803303990276298809d041d0a0e27085970506002c0ec46ef8c4e1bbc2514c6d8d0e1c7437d455188de108424a454d8a9a129c2a84c6b837601440ee4c698e5e1992633c4db0bf9319602784e703b9318e23e8429076e1252630c47d0856125a62fc47f189d317604b821f0165316e1ac834f082114b6620819906d705cc011436586d610041b2452b8a5a14ac22f4c598dc2315e39286cc98ab1974629c7250dc12d260fc8b4898a307e45674c4f866e0e32626c6650e5e194a625c60b189319b43748734988f05b41634c458136083a621c4e50a421562620c14102e2066261fc47b02d630e22a3c5410a8e12ea61ec2e1187709dc1574c3985ce30ca61bc5770aea303a61ac475082a118c2454c3382760612618c475074a10742474487883a121a617c0950132117a570c10d05012a960db81c895172a94017802915152a9657080271549) (ReplayFast.packedGroup 6 0xdfc6ffc6c30cd5010602080b29bfb11043044d6b98d2338c6b58c329bf7006409447198cd21b0438c4dc78b36371a6fcc337071137de28389d50c0137d619a837c893311c424c4df3812602ea6f8c4711bdf10ac2494ded826e05ac0c14ce599ca36e26f5cc570dc236e26f4c45b071d379e6c585f69bcb0bec6514de389be0cc26eec42b093531662448c5907bd043e0a0810e9abb13541984d578d9a052a6a6c04b09c6076269fc5eb0c2d342e2338dde99fb01241984cc58cb605ea659ccb3015932e63718d490272358a659c0050c79327619b83608e3f109438f4c93807e322e26d833098cb00ec01f83e88e5f04441f6472589b2136c2ef840b06c11c7e23784928e3b1724304471b8b5a32ca38cc4771bb90f9e1e883e68e2711ac65c470988ea3532383c4751a7d1c0e23d8c9c8dfb11ac67e46f988ea342a296c4830a591bb62318cc48dd311b46ae4623842e188a36ec4751aad072626781c88113120c04446db8372324a36cc4c7065506fe0df8c8a8a63079c632448f836e14c20c3c47b030d082e23a848e83bb06e40ee41bb8376082a193c319064d0ca618c8328864b0c6419241cd836e07321bec47706f90f7e1e483de87c30f241f0448d88ea1232305c4790c15062e23d818a830711ec0c1418988f60622306c4790c19182623c86088c2311e4308438188ee0e021bdc47706f50dfe23b837e839706dc0e546618dd21982002c7190009193e38c864e8c671c6431946af8e3e1aba339c71f0ce51a7638f86fc87ff1c6c1ff46858e361a12347c71b0d1d18963928624820f1c9408345958e5e1652223c72f088d1a5e397869686df1a741b746d78d3a1c22364c69d0df11af634e86c88d6f1a7435b46478dba191a31ac6dd0c691946383865089471c7425146218e3a1882326c71d0e051656389859489471bb425144478db2111a312c6db088d0ffe36b83fe86df1af41b741078c9a041a002c625000935e62f4816f1af1378609d818588f606126efc41d091311d42444dbf80320a0269ac13f0325183e23c860e987311ec61c4cb788e632da2eac4810ba9348e2188dbe8acb0eb42b24c958386348a32cc0350cb10a660dd8c9485070a6414141d9837a07620ebc1bd03ad16661ea8598988b0704622410f87ae043a0e9c1bd03a507560de81d483a306f40e841df837e077a24cc47d0931125e23e8496892b11f424a449388fa124a1f7c3d107dd0fa61e883e887db0f441f64331863a0cc21c4c47f0711126e23e849a867f0c7c19f420f8382083a1c5c47f07150e1e23f8386871b11fc1c6438f88fe0e3a30fc4810c3d185e24086168c37120430d428583860a12140c1c3050109f60e1827c84ff070c13f41978906065a0c8c4830321064e2418192832b120c0ca46198902186230ec4810c39328e2f58ca28ba7174c69a409d83820272620c4831881066624181989bbb060c221837c9a9704e4243c41d08ea053c6a584869bb7144c2ef4d858072020265bc3d10b7e36122eac5d5196d376623f8337082135d60f38b9499df120c67746cf8b461b3a332c6650e5e35d26ebc47d085e0ed424d4dd58232361e23a8d868cbb11b467d448b88da11d424586e10e4a19746e9c46d1a25370e2d18dc28e1b05ac6a246b98afa1c3435c46cf879211b43674dd182d605ea6e5c5e308da17da367c5f7023e1b3a66dc47519b5370e2368cb89b7311d42454d1d9a3a05226acc2610369339e14e82c293af11ec09b81848603119c23a830119ce122a32bc657118317ac45fc4810b9e328c12486168e2306f46ac4657937e266c6e58657084a10ac21789d7117d195e4df8dcb133636e46a088c113b234b4655869f0d461cbc38d86650cae30fc4b181a3109601a46e18711029136e623a8db911821b9c66d4dc7822234ba4eac5ef0bda12ea388c1110e21271638d86b8917f27144ea8dc5117d275e6dc8dc68a7f150c29f47118e22275a6e7c725022219746894dcd8cae1c6c35183029b730b946dc4dcb93a226fc0b6847905ca372c180869f0e5e199461c89609b9726fc6e582e51b420c0434f872f0d2e0aec6d289ba9b970b844e88db98bd236e41f98cd69b93365c18046ab8dd6344c331c6ab0cc5371e46089c713ae37160378dc388d604640a48d1b1a2537062388d688a7f14fc25d4dbf827e066c03e8166989f05ac61945658aca313a6dec5eb19fd36ee14e82d48e5b1cbc23c872d0c1532ae23e8caa9b4712042b18da299ff120467f4db988ce36de23a85e90916337c36f4db588ea36bc66d4db38bd612042e78cfe9b63148c2a54daf8dbe1cbc3968da98bd211e41778da89b5b119c2f4816d05e232f665e8dab87ea0fcc6254da98b92182a6d3c2d50bfd36962f482ef19d9049621381249b470bec30d4c4f8906035c62743dd87920f726d0c48308e210b40cf849687cf0f9c196854a9b3f045c6c483088da31b4432b4d9d88fa125c2498d9b877606b26ccc119197d365e65686a09b2b11ac6c0434b866a0d2a386c71b0e19364e0888d91884a1c426c7c11f02f532e608f8cb89b1b119c0b58d4f88f6353a092c5c1024934c669886de986711ec1798c329b071b84392865d02f91b4638d8d828d7f1ba4368464b8d56192a0a8c72f0d7d05260a883f502911c3e240870e85630ac4348869e9b17111421c817a9b1305346a9cd490d45)) (q (ReplayFast.packedGroup 6 0x10c618e831f00fa10c41b146d3863a0c7c3694f1383fa3baa788c42507d13c3e6858c551aed3c3608d81170f21332666481849e1708842a54373823e11ac64f40cb81960dcc1c44c9d875a3272784c46f07d1144605389608a17142c28846fd88321bf22bdc5390af53c1e21c84451a9d3c160038011016d14c602284db066506e60dc85309c9b03cc7264f039d3e1402780c1c1041e12d40114ec980863b2277fc4151d613bae26b8a7d80860752537ca7d042629ba539ca7305fe3baa327c64f0d15080626b82011dfb00f40ea4efb8a363be6257854a9def162c1394ef586be0212775c2bb1dd53bce17082ef05da25fa311c4c70c453bc628f81ba9ddf147429d4eed86ee310a775c47d090606ba0b9c5c902e532366468ede940f106c5034ee99c0a02a2773c04f086d3b9604881ba9dc714840dd4ee189ca140a76fc051086d3b7602881dc886f13a40ee437d891a082c21b83f106f9391620a8e449b07360c24643eb8b9210541f54edb83ba140c76cc6c90d05323e64781ba9daf10b424b4ed580620c9c63880aa9da700a45524ea189ca130c7508ed1805e2a92762c35718f118de35b86369d070bd474147eb8fda1fac0114e8383423a0a75ac03901ce3ad2701ca3d072629125edc395147528de1cc839f146d2f0621284731c052ace26884d90bbd0d6e20d839309110cc601f84d506b60cc2112c225008602ea26fc4db09be17fa554cab303d207945544ab39782078c5594ba99d8a2eba5cdcba504262bba579caf317362b9c10a8ade9737085c5cd4af395e62ea41098bda9d9f085c6044ecd800e004c0954ecb97fa2f4c10b8aea9d9313740ea4ec79c321ea262cc41518b10b161628bde8c97192c375419d833a064a664c41519913b1657b821317bd3b0e0d48caa9d8313840e94b9b84322e6a633c4730b7e319c694471382da1c4a59fc28b167d3afe5c8821716cd31161628b6688bf311422f4ebd83f6074275dc2ed17dd05fe26e81d282ef05dc21d817e9d730dfc21b84889d6f011475ac09301693ace05c8af69d63393c6dc4eaf8726342a756c9f30a7226e2220c465091110f633586c30cd211ec060833507fe10f41be437b88820dea753cd291d4e34ba755c313092d3aa668d8dd2821b34bc694810d1d4f01240944e4385e6390c6274ea58cda313a1c6c38d0716103422d819886d7108c1b441439d2e065c0ca814306d534ae695861c9adb18646b6861a9cdb0e847364ea3895209fa750c5031d3f1b2433c472d87321cb2703c1a11c0d3a761878b789d370c4c5f64e998b920faa74bc1710282064a74ac5a30dd937ae2318dea9d2715ac193410f82e2043a748c1370e113a3e28180751d1b18d437b4e8b8dc2336a744c1390e113a1e1c183c2997f046c65f4e8588b2186a741c0cd03293a060b589d69cff369434c87311b51381e17a8d39819a065a201ce07092e100c2028d389c0f113c22682f91c0e39f617c86189cf710a41db849a9cf304645914d9988d604e46cc4e778bca17e273acc6919c636a470c896e9ce712cc2a54e7184ee0bb45f34dff9bfe062a663c55305ee187265fc469197d1c6619a871887bf331c1ef4e058cea18f26b8c41908d2168c6b88e049cdf011c68cc4e103b104be1768b688033002400c812e93af04dc68c89d69cdb01ac243471980d61c621aec35d06a21042276c4ef09da104272fc4d31cbd39ae60e8bed05162eba396c72d09111a5634a87369cd310a424b4e67868e2e0a349c139055f09dc17785c91b4a1a4c1574e6582da11b40be4dd1874a12326abc4671ba11c1e173813b0e0e0c0a332c665189d1c2608b87088677173c19d4cf398ea06ea0a6c11702991cb639686de999333cc7224133995a3322096c133001604b2369c42f0a260d82365c7290cc21ba20c1c317137d05e609b816b083204642358d5707be1b2c3698c690cc605e40c14e63823211ac1798702989b31346274e3d9c7a196a730c0430165397e26885fe993332646d44e5d85f2328a72dc68d037539662f186ce9caf0bb46c64caf823211ac6574e559ba6394e62a8cda9ca3046423582ed0e0532be6578cda9bff37fc1c04e4f9ad61b7a726c0571b09392e190845e9c93172417783ea9c8f158c30e4e4588c61222721cc490c1d35e609b85c91af139062d18cfa9c7f0bdc2b7861c9c7b31a470c4e3b89d634da6f0cc3505da05bc36f8c691bc132f60b782f10bd232f271cc04303b138de61a86e31a92046c68f4e35861e328a719c2f70c31385e0608e1706fd38c606081829c1b05bc7064e2f89e2001c0ef4d4b80d2352a2b5c6b70cf1159e2b5856709750cfe19f84109c5b16f46974e2b823e2cd20b9c13b1af1034e0b980d3032138a609d8d5f1c4f17241ff8732869b0f6c1a64e259a4e36e22a1c54306610e1e19b83869bcf32b46668de69c47349c2464deb9bd60f7a710c19901ab034c06a80229c3f17ac70ec5cf0c2d1c762ab871c8a23144425d4e1b89c60cca372c6c30dc93866176816f1bc1385e22181829c2b0cdc1e14e1399c605442f185570c120fe41c045698ada15a46584e1189a236c2707c40b071d383617889d69c1701141984719826e03040a58d490e31382604980b69c0f103c0c94d579aae0f7a702c4690236168c1ef4e038b6a34a2700c4230b720cb469441898c32185c16f85530312) (q (ReplayFast.packedGroup 6 0xb842f287490e961a646668ced0cba0b2416385f910a6147c13d84c50b4e0aec15c87151026210c2518139060e076c2e582b09fab119420e8fd39f2234b27e8c2e10bca3f3e67686991a7f1a8469645698b9e15a469f4e4f98322ebc10a8bde9b57393c6d54f87883a3e1a4d9c24b033123760c98d5103311c5e38b86da916b173c30e45a9899616a2436c8b5136601bc034886c916b22d446e4ee58a3e3b927e6c345064d1c06108854a8b530f6c64387010b5118a61ed8629190d0ea62ba837707513236202805c97d703ec05c4bad895e146a5cec2270536074a02ec05f03be0174208448f851e123a0e5cc8d0395073610a81cc812b02540c84b33802200240424b2596662c945d6828d17392cce5f58b2d05162cca5f5c28f05122faa7e5c011001202020e6c4c9039a19c463a851f0db53f262ba8eee8243041409044cd899a0a3c01981ca9f8f130c0e5400383ba000c0dd4fc588ba06627e1c3b70852124a7e0c1a71dad359e20f8d669e9f036c0358f4e9f7f05bc2f482771add3ef60b881909f7706a476b40cf8766033a622cb7d188a2daa29ec2150a791946090865106553ee6591828916d53ece7d98fb79c2a0f1a7dacac1068e30127d9c42f08560f1a1b8c371071d3ec617687809e9711b4529464b995a1b8424640e58c96039231bc637064d31963948d271c89048e213812318c9165e2cb827e85570aac7a54faf809a009c06e80749f5b12fc27383490af2140a7c1c4c1037219f619386af0cf93cce101816101013c1e1cd8f9e9aff109c6bf452f8a5e083a53fcf0714fd37f62368cad199a374c6fe8cfa9e43196c3908dd30cba37f60888f828e070a8c7a04495822e1c0a1fcc2d31e410fde23985eb0bf90e0628c807f1e650de61fb83790c490dfe1c0837f07f237f2067c0cf092a068c225844f071210340c84fab887e062a7d4c027097e0d1c1934a0981b63ae450483a3145534f60b58d3c9f4f1aa46964fa5877637727d1c6e71ba1330e1f98cc29cb7143c2848d369b5705bc2f48dab04150dbe1b78e5a87f7054463483fa9f3f11942464f2b88ca385a24ac1a309291c9621787248e1f0bdc38740e781ce3caa21ec397087935ee09c8d7a9c5311e47144e478b9e391a707ce0f0c39314e28485de87e311946298f68831304ec7cf41878c320b7c060839b030e0fd41f88189088637fa4d9c84300d626ca7d0c5e30bf13c1e1eb83d505010dee30783f906f514562e785df0a2a0b0a383c41d0e0d3ac6034814e9a970e946a54c4b883a04dc17985c91d623c1c21d8c4a9f3f17246254e4b8a260d92711ce230e69032e1d780ca87a70f4c7254eb99d72216c1d28a0a9d730e841cf88648ca319443594e178bca2f3e29c85f8976b14e460c481187322042372c6af0de50fee0608e1707f60e020c3c6170c32154c16f8bb5030e10ec22184890dca0dfa5dac66b18d21b0c36f8eb8958b2b145da81e3179d3e766568d80803f003400f81289f370e7c5024f99801612a41404f9799ae3e267c483029f2b0e7c10546838dae1a0a7c9c1111a253e4671286a69f1f011c0e84f8d872633225accaa116a2078c5ac4f8b8ce6072a7c4c6a1195a362a37cc6f9060534c66988c349f0f33a41054f858b8232427c1c59b19213e06493811b129d0cce26f83329eff113430c4f7d8222374a7bdc4db09b234a27bcc253137d3dde2268cfe9eeb098c4df4d4f85da353a729ce531cc90f7e23483de9a9f11946a74f73860a365c0be4f7198e614ea7b7c4c303993db6053817c9ed711a467d4f358bca3cd42fb4f6988ca36e27b3c2ff05ae2de27b2ca5f024a27fa7b1c2fd1ec32fbc59b828917613d7e21483ab092530e66348c38992310846484f5d88520cdc1d583629eb7136c26883609eb3093c4df4f5799ee185a1efc11b07bd3d560dc804f0cf53d4e1d78c5e89ef13dc0ef4f518442153245ac8b500da204a70dc04b1c353d3e0438aa09e9b0a847a5c04703ad3d2626c8c589e8f011c0ec44b7895a12dc2a54de3884232446f18ec29ce712a47394d5d86aa3572029c05301013d16270822914f93d0e115854c8a9312a4259854883b313740ec4f4189c2075a79fc2f717fd3cf623f83371909357e3908ce31abd314e6298cfa9e77071c5d74e4785ee391a70ac3671c2a0d92065c33701953ce61c5838f066e0f1a1f3c42307cd319663281669e6f15f42e886a49e6b35f41824f3388520eac66749d392c6274c060884a9e630c7c1e9841098432b0c61081e917613cbe1b483631e5b13541994f2b80a600e40424f258e621a64163478f8f1e1e440114f0b8f5e1ec40114e0381a237e61d78df8892b0ecc24a8401080a0e2422d8190997f168c65f414d82720532392c4d10e4931662948f0a97b728dc701459587322f6a1e7c46318b1041e1e78106879b0f342ca436f86360dba784c4811e4939360f88e4c833b04fc0ce4225812e089275ec03d1d7907260db81c88db300c436c4ec388423c22216c42d1d85100e0d284029cdf0aac7374cb7884632da71ace3519750dee2ab837b0c193ca60d48cd8990b0f446424f279b8611143674f2587a60c7c21985cf08213c8e17b8ca29e4316dc2ff4f1f883a10643fc43df8b460f7a78ec42108de34a278dc1fb03a92e6e5cd8bd6890f01a42434f19857a075a78bc3910da63c563f483930fbd) (ReplayFast.packedGroup 6 0x164e20c85929527172409d82e71f7d2a1e66c8d9b0e3d275e1f98d6e933f16b467b46519aca0a747c244f78a46160c2a542a7808a30ba119c4d51c150096012899f042e275c1088233168a360c5b74233854e08cc56a8c5118dd08ce14d8e390466138c5a442a7854e2b3c32880b882cb015c726816509ed20ee273883a8ca312fc06d80f301d203ec5498b05169602440268579150e2d3c1bb8c430ca2030a543ca93160a0d2442182451681210e27381e71077140c76c8c6a8cfb15d4274837701861564328c6d70c9100964cf821713ae08445bc8025054f2d4414d81f90e2208cc56b410587b6131c082865082b319342ac402596f2267c10b89d7042200941a083470686056414d81f90466074401e8a8682b32b3c54982a7040600e40ac42a781e603ec54d4025804a2de433e82a7093f0a6c11942a7933e2de4012867d098e085c10882a71086074441d81d315b6001c0238a87094a2b2c5c086ad18fe06e40ef8ad0854f0a1c15382a91596127c56d467d933e085c4eb8211159e19f45a08a97048a2d3c2638a95064d2a5e015850515252a562728573151b1ad454b467d93ae19f43148a928cfb275c4cf8217159e0844282c0f301710096263899f042e275c10881e10a0a00940158a9509ce2a345678a9301e6382433e8b04951b2a5427381e1098e085c0fd8a8d0cfb3044635450583f2275c28284e709ca2d6a282c50516a6267c10b82110cfa07b45688b1b160d19f64eb850516a62c141218b408a0b078433e899f042e275c1088c6b0a0a1bdc31a8a95009a01d406d8b5d03da02e45674b5d81722b42282c1e1098e14125adcb41048a2d3a54acb5b152a07b45494b5b83e207ec5a0467d898e19f25a9c629133e085c4eb8211151a07ec5678b05168700e40798e08951b08445498a87151a2c6e0218df28c530d1c0158f82893f00d42638b810b5218a435a8539093e2a5e37b84fe933f2d744eb8b4304220a6c42181f916ca0a6c0e881d3000e002c023803d094a12a426b8b1b152e2d845ad899f03ce077c5a94b81806a321a5adc28d05022d6a0accb330165015602a815901012d7e2eb84109643079427380511db52a7e0f98d6093af08545b34843842207e476046c38d862b4a37dc58b192d077627381dc837f1acc0df82110df61b0c421829b1d79210e54f8217152d1bee0df821109ba2a84372c03d1e3506fe0df86b396ce084c5a8462d81c621aa25ecb5d04262d120dfc211037e1b0c63689d71c3606fc5b786c304222c746cb8b8a837f06fc4eb8e1b097a1bec31684e1108518b610b8b211c362e043598b8e897b084431682a7097a137437241bf96ba275c70d8b5f004e08440fc88430536074425284d7000e2d841a38f83037e2d4a6ffc3db1279365e15181f902fd304676c850497171374359884316ed2d5e40780a711251b961088711004e011c0e881e103da1b9410b8b8b170230445ab84e70a0a1bcc35783268dcb2d8c5b08b5f16a63ea41a384e70dc9275e4eb84e1042216f42da81d305b61b0c12d854c93af08444eb86c3084a31b41f68d8383f231ba636c2a11e8d30465c583471701275e75f86fb89ba210a361cb75042e2d72359c3db0562029c49e45a5842202e224bc945092e295417086b2892f10ac65d8a5b1952261c17080cd0b4a23a409f8191089e125a2d2c3031b2e1692359c46718220c0c474869f0d4e0aec3488d2713ea36e41fa83f3187914f62648c6d0a7919ae18186a31a92347a310c0d50a59169668a8a4f08de10840b686e91ba627d40888e2c8b270b8c0b789d68ad7119c0b680a71b050dfe33787370cd61b0c060855706fd12862b581c8831704ec2e482f30315041e18c84cb064e1ab435986fb0b4a12842c981070c410f7608c83dc9b1f06ac6304d7f8bbe142c1614d539aa6052264fce851c1d004601c8083002202d2638c1a51955122608c8467083a1aac2444c479ae6372a61bc5b508bd182e32d8cad19c61b8430583f31b71309e0d38cba982f16f46bf40e581ca12324ebc11b13ad14ae295850a972f10bc6ec4369885e0da2155c4e105551b6e2e78f7f18c1000e27485210005127663f8c7518d6127436d4ac5840a146a545ca8b172e079c5624a8b838a07a456241dd83ba3b64280461f80562a2a206c2fb01ae187c22c845d071e10340cc445f99b20574648409d813a14a422f4c1199d2336a605ccdb0dc62f3e6a4814c976f147c415808f191d062e21e818a976731c40574b9d868e3b520e5c1e5039521f609c814d022e194c32a86d5195a10fc21a817a90f721ec61b8c070ae6302243dcc0b182215e460b471183fa1c4243cc335072e03046ff486188d6363a1fdc39d07f5214e2338c9e8dcb1b94282416382c6055c208484383f22e7241dc2271d7920ae26482191da1204e4098bb7098e2eca409c4cf0992309a384c46d179d0ac61588861056e1c223a5c1171ca91d2623684948e131c2415882bf10c11b162f482ef0d891c2642982b110c2204c09c8749107620ac384869319a221e443e8e3510f51d264298813105604e415888610e121a4c43c840310f91b1613b8f251b511b062f28c468a8b15141fc447b87e63892158c2b1194a20ea1ffc47b0d821b141ff866f1f55172e2e482e91f2d0ac61588d4110f90ac66f282b110f5128e7d38736856334fc415846d02da)))) (q (q (ReplayFast.packedGroup 6 0x1da43f881371c6227243c686670fd611b47ce414b801e008400e80170ed2052c66c812b0f1a39e43f54063831a32ec031814b8f9a06ac3a340639be20e44238831d178217d40b7818108fa1fa423b800f0042007400b87690fd604dc1e484191c6205d43c686670cd217842358179023232b462b8d491aee18941ee871902960db40158062831b06343d3813b05c634f43c6402d8bca11b47328dd30bf200b4047835b815a31ec778418d86b606343b487ef123a067c65d84131a761fd2209c5e90bca20221adc7e9082617141ad831d08621ec45e087a9186a1b7c67186d30f5a1c8c3d98ca30e5f0b7c675472385ca26e2369cdb31b521eca218c7e9082617141ad831d0da610c42e78f09026a332c63486df186a1c8c442848d178236f4567472388ce1e3a369c2e30fd2104c2e2835b1b5632f41cc8f1708c61fea218c16f05c6121418e88091782273a1adcca505c233a4232835b091a3c1c3d2839108621d022e2c413031a1fa43ad816f0da611942e28c390dbd17161ad85c509191b4e0c684130eb605bc171831d0eee20145e0876d02763322209c18d082624743b445c58ece0e441cc86d30ee9104e0c687e9063a200423285c50efa0b943ab87230b3636a474c873108261054656876d0e5e344a2e2c4650bca10cc2e286df0dc2338c6568ccd0bee36a42cd8b1b0ffe390415d87c496370c741f68f930f391716219846506b6120c09f8f310b8a17942468f0707222c6c1728cd696371d4c21887e69233119c231878e910b1fa41ad87e5091a0e441cd83991e2e10c444248058fd20e6478b8774900324643738c348ff70c743fd8bc1100906360c6880087730ee43694b059cce2e3256bc1391c4e36a2567c3990ff5273e4018cf50ffd20064008d410f3920064008d211233350418e87ff178220223cdc31d0f35200640085e51232350c7ea88029233051c4e48d3b0ffd20062f28d211a761e720c6c14705fe173c0c68d0d0f021fe43d888010dc2336c3d58919139204d458d87a890030c746568ccd1a2a374c32e89cf0f511fe63c08481028e0c7400780210bd62f040ba87a9025611c408c81af16451e6e4008bc10ff11e3e18e800f0042007400b878f17821e6a4e7c1110b3631da4e6c16f19e9258603587fd878a2b1a0c6c7fd02722c6c0c689cf0ffa04e458d8de50f3506363fe85cf123204d4567818d16361e6a0c6c5cf12321ff418e82e1083234b435086a3199a35247b58d1f07b62e0c0c68c1e8ffb27342e7896112321e440b682e11a5a1a7c3508697195a333456787fd0bca11b43608e650dd2197416485f904f6023c10b87158a3e13142d3c5a719e61c52567cca3031a32ea4b0c9cd0ff23c7c56787fd194625843c84acf9faa1fe24e7cfd50f2927362e7842509023cc418e8bc1028e0bfc0078021139e04a416b89cd07d1273e21285cf0b7a0ae469483ed19ce27362268b79031a18624e4c31d001e00847618f1d0b7a04a21efc41907bd270e08c8d1e936f109456b496185be0c0248ec13f1e11246623e842b1e6122f620a8e369173046459a42a9844e0aa2445c4731a5103e607c80b890ef029c43b484988e2124a33ec51d0cf9211e21585de8ab7086c37241078a42156a031c063020d207e2328c651c8115ae1d2856a8d2b1a5418e8bc08d2b109456746579d46075a307c2ef0b921a546d44183939e060c18784a3834632ea187c9cf030632ec0d289bf061e37046f883ab0cae21244238de51096172417485570946183a32bc9bf0cae37944e8465793920dec4e6430f997606940cf830f1116195c4db88bd057222e4096811f05aa2cd2187ccbb034a26fc0cf813912c226dc32b881f12322c1418782e9123926de15c8bc11b2201242da8c8b1b4d258609c8cbb034a26fc4b0881f12322c1416f82e9194624724b0c13912c22c6c15849619976069432b8139137e25841708b0492c3270c20c8d9f057226da0c1cb81030625844df8ca912352e2e2388b8a86f70ba41bd8cd2971710ac6ce4b819976273a5bec2e116f927062f4860c8d2b1a544e04b658dce336a56bc5bd07d9270609c8c3a86f7338c0a88557073a0dea288c511057e27042888dd71cf60b0413948bb827e03340c845119382144445d49b98aae1724307460d99aa1832288ce690a22246c238846f16f20b744e5884582320a7459145119382246c2888403085232ac45d89cf13a2178c66c89cb08321b3c15b89b88a23246c45d8ad70a22211256bcb6502d610a465582ff19b22b5c2a68b91139a272c20c8dc3056e3ab25b2c4291956273a422ce7b1089144606d80b90a222b725b0cce30c212d760d18fa4831703040c5418385fe060a5adc41f1ab52d4e0d48b4f85ee1b6a5a5c00d003e378a5a4c71f19223c740248d5c879f047c1e7418582d6355c64d81848e27105438942a985523b025a0cd1b02951a463488c3c9637345468d8d62828b005c01081451e612c1e09c8b059b9a359a2bfc5cf116a38ec30c430f9c3e17ac2e7830f0bb215fa187ccbb19460c3c21585cf1a06177a2bfc471085617f42ef857f08e210ac2fe8e110bbd2b6e0d38fa495af060c6eb4ad5883a2b4609c8eb0959f2f042da847309be37da336c66d1c310f4e0cb8195081e117473e4175803a00840ba83d2953736940b6869b0cc2218254bc17f1d8217fa54ac2e119f1) (q (ReplayFast.packedGroup 6 0x21ac1d28a3a8c5b0d1431647538a423b9c63e81ba8cfb014433e474f8e9a0d1435886c7075119f6046867c8e33162474345a9806a16a214dc40f191900de01b87188447088c14d43e9882a0fa21cbc41f072d0f4e17c83d287bb10641ee474d898e3f323a3c0fd1e650cae267832a8e87173c423461f80c2187a3a0c4671e951cfe1148f12846b08d4764473b88d23902396c41b1f290cae01b832a8e573644088818582760612391c8cb0232249a38cc4cf1d260722369c047054207421b5c0450a620dac64546d189922a92056c0ad1c0a20aa056c02f01be02b2349c289051a2ef214dc29b0cc519a659f8b268cc7074c0e884a70012083a312c17d014e272a2e2c8931cfe23a225cc4c91da512c657d8c2904322ee224ac9a1120e22c46da89a2881b15bc206448985f615bc06b8c9e890f15bc09f82fb01ae10340cc840b1bd111de205836888631054367441384ee0bb40b7813b092a3a0421c89d6872f0e5c38c43e9823237aa0a5c13f02950ee60d58fa4872706ac73d4379989e199c656886086cf1b4468f434b85f61b6a159c4fd06950abe2338d80850333042fc4179833604fc0bc41a185c23dca0c6c2e11399061e2368dd30cc61cac67d417985f634e20a5c19b1a7104d618e800f00423b0c78e85c10251020e7618e6f1e39018e0c68431029605e40d08135030e1f6423287650fd20e6c6ef86df18d238643d1833b0fd206340a58135034210c43b281870fb20e6c03180db001e005c140842f010625843e3428188ca377c3708ccd195a11dc3c341358fd2052c0d0839b02f2036c2188063001e005c1bc808305021d9c1dc828102f2173c24081351e6210940a584310fd206841cd818705660d9a140c14b08620de40bc81a100c60af406d800f002e020c3f4839b055e01ac03487b4826b04d40a580db0862003c00b837901061fa40d0839b030e05e403182bd05020e4c3b383b98eba01b4157428181b6003c00b80830fd20e6c2328281055d0e4e2438e6d0f690de60bc814b0b9e120406d843100c60c74007831f002e10bc7988393057a02041e1836286cf1ddc3b0881f0ed906860bc814b01b610c4031818d0fd2003c25c8021002e1f443b881a105f20a141bc8367057a02021b3c42f063a0c7c258801706ce14643db81df00d22ab456182ad15690e4e217831d001e0c7c28982bd00aa0d9a1bcc0630296036c0bc818d0fa21fa42188771001e005c04187e3072e01ac157ce470ff906862e78481198e1dc43d5813702de051417681a0830f05e42e78481029610c4031818d0fd2328c70f82df0aa6061c3e887711cba1eac0a2813902de068621788790fc5061e0bc814b031a1fa470f85530bd6173c79181871bca1e8a0bcc4310ed21fa40318431029606840bc839b083a36bc10542818eee01ac3f2417982f2063403182b70fa105e63f480630862052c0d081790b8a1dc43e186930f2906863be880307361e740b684670501052e21880630fd20abc0bc814b0efa1d4c401879d02da0684140cd0b1e1e1b843e28cad02f60c740888119136e1ffa0d0c39307321f9c1dc880682970de421880630fd2104c1f482810eae1e54244879102720684334814a834306840a5c14b0f023ec4664428188620de414083e9801e00841f482b702510a060b682810fd2018c218837908261b4c312876d0e5a173c24081450eb610bc09d82ed1f1a1d9a334c2f90e451896031843106f21fa420982810da6189408c86690e5b0be40d08723819a0f4a334c5cf09020514763842f18d21f8436f8eae8c4b018c1bc82810da605b43f4806308620de420985cf090205e417b861908ba3a0c0a2842f02f632b43708f151a150a0621883790c4a0a1c01084b90502003c09483e90eda1d5c13b811f165d18961bc8287004210c4007812907d23c3401084b9050e0a04308c277165d0fa62e78481063a10941f4844d1cfa0512244c39307321e241dc879888271cec3a6873f02f2104c78783991c8e1d3a1bcc2af031a1f74218818d0eca018c3e887e90f0e05e41bc87c7085e336c3708cad199a11dc3ec8ca305be363417d87f888ef0c746e9865d022204642cd83ed0f9d0de618e839306f2342c7878bc1084a1b843dd87d9195a16f431242af8862018c0c687e9063a17a415787d10eca10742e482ef0f0e05e43968e990faa1f6478b8bc106f312243e742af855e1c8c33483790e7e1a4c209c2b70e850de617785c9027217a41bc87811d060adc0b48d6f04ee1e0a1bcc0630fd217a420e85c905de05e43968741027211dc0b68e991e2e377c36f86e119c618441bc86d50792104c0d082f514e11d066da87988e470abc03187950d261b4e15b87c28cd335e415746259efa0fb2157c43100c61dc439d82af0c4a1d6a157ce07026a1d5c15b82af0ec118966d687568b8b0e6c7118da88863063415f87cc88270c740078021003a005c3d48bc11e150db619a8e2882f305e43ca846d08d61e6a0bcc4651231052e0b7816d0f01018e0c687cd057e018a095c2f50339018e4e487ed0ed21fa4031818d0f9a27240a5800f004204ac20c842b001e00743d3878d0e8e02d40d28c7102da046456587f11af6029c3de87b9059a2c720a5c477001e008400e8017035639ec3d387eb0fbe100c1e48419066a2b5c3fa4063831a1fa4031814b02de003c010801d002e) (ReplayFast.packedGroup 6 0x17b42d886008f0726ec4de89171b5a257a098c013000e04c20a1c0d502851dde01c80ba8eeb04b473c43ef88e60fba3b9c11f022e23aa3b8c5ed1b7e14ba3b7c96304ee3aea3b6ce3d10c11dae6b5865a88a300f40e84449889211442fe4769862a2e423afc2a31d811986394866102ed1d660238ae10952075a0cec19d0eab113c3c347518b9e005430c474b85c23f3a39cc6990d811c6e2e780151c651bf66e48f6c8d57119c3558c34815b086405646cb885e173c6ed469b88da379a336c3b11bb9192e2b98eee8c2b131c01883268bef130c0f48aa48be7013c0f180748b87084c53a4599894a3be22bfc1e707a515b604781e304261d4a269c5ab0b310fc657f8afb0af22bf21e9c0271ea90f3e0128ad916c6084c5a6436389ae07f428d40d9885e0d8a02dc4670c9605da00ac4d30ace0bdc2f8845d002a09fc02d83cf0329016e2b382f7049622d200ac56705ee0f4c2e78e3f0c2a22d406c812d0ada134c1f880150be21784226827f00b611b40b6817b0cb631a413b8e19165a1a6c453857f1151016e08b811f00b6229a2b6c4d307a6159c17b861507e20054201856d0b9e22d43368e3f01b204b459a811719a2229a2b6c56709a618541f883d9025a047c2f8866d04fe09dc59644d387a6159c2e78e3f05ee22d430a80d907e215b409684d3023227b22b6c615118910c62f885f31a0a34aa1e9c61508621d7c2b383f102da0f4c3df856d195e1f022b6c4031ca21e821e9c5670c2a10c43af83f1002a05b422684250ada0f4c3e044318c2a159c37e83f1002a05b422e85e10b861d2c3b9805b08621d643b584251d0617dc39c45c3802a159c30a871b002a159c30a801f07e2170c22684251a5e166c36545c3837a12b40e185f10bd611342e18b25062631843b78d710fed1c6e3b7840319a21d62336c44d0cd90b165ff82c517d91bf672385668d373a246b8898b0cdb10ac7554413822e104a2fbc3a50bed185615f85668bef11b424685f70dc1184e795802c82cf059c555457f882a370a2b3c76d0acd15b62fb8e8a8acf1dc44ee44f3823e045c4694455801237ea1c2c425070a16e42ef43f188aa0afc2f8827f002a15b4279845507e21d5444c82770b9e159c44d8bed0afe38fc44a80d90732207c44b457f861622d22b6c45507e20afc44645679c8e1152279c45507e2005422684031f762224668888c88ab1a6c3b88769123d10460ae8b2487e30fc42f582d7082217c413f8d0887e3104417b83f1038607041e78c4487e3051c2e78e3f05ee22d406c812d08aa107420880150be20fc4269828d04fe3a6c5b544d3966a0c4c591445588aa100c2e78e3f05ee22d42088147002a17843c980d907be252a22ac5cf1c7e0bdc45a8411028e005427984d301b21152269c41109a60052279c015082217841ef44d399a21dfa06cc4250ada018c2e785f108ba11342408d050e360364697445599a223fa208c0150822248c22a88fb083a1dc448f845d1d0620847b486e31a920af456a890688ab1044491812f002910463b8891f089a0f4e18b8c60879f09dc74d4153823624b2097c16f1a9d005600a85eb1285005609787710bd6054c4be82f7002a22d21c2c4d509a634a20a9c7830bc2016a097c0150f01016e176866d19d900563c185eb002a054c02d86150be209fc13b812f115a0c5c12583d2825f0bb42b3812e82a70afc02d4109863a3c240a98f1080b715fc00a86150f061dc42f5845d145a2364084897d027e34d40cc819b10ce17ac3ec87d70c2617c42f98455089a1204219841109e6016c1c284bb1cb6380451085df144e0e6c2cd83ce82131e0c2f582d70c2a17c4084457f802a18543c187710be217ac226857f05ae23643c3810912f915fe00a86150f0617c42f5844d08063eec4568c610626042613f8e70802b1e2400a81088acf0c4c5f341098bd6294a06cc4a508aa11347538d2900260424196833e802b1bf438f84210f06051c30a85f10bd611343bb857f0b721dd42018567002a03622b3c3ab1696159a00ac3750029036608b84131311005637e8cd9028e1e0c3ba81ab0806113430a84210afe16e43bb81170be217ac68280150036007c3d7875101b2030418a8b028eeb113430a84210afe1ddc3b885eb0fae341a37ec7710bd61bf43ba81ab14311bf62f5878302da045c3b8878f0fae1f64513886708d61bf42cd8d1d0e8601ac72d8a0c8f1f05b408b85eb08061e3c209898c8f1f10644308bcf0cbd1e2674487828dbb119c36e46f985c61be23c1c5eb13e51dc63b885eb05fe0b5c3c14787833e3b5a3b8c7890ee217ac17f82d719521e1a3c4c77112cd1e1e1708ca517fe0bec47d478385f60b845ff478185f622d23bec23f17bd1d9e0d78b7882cf1d9c5e3407780ee059a365c16d0d9619723bbc021001e0c740948f108aff34bc6948743063a135422f801f0afd064e09f819f03250ab61568bec8eeb113463045f788da17842268cad199a05ec6e385f68ee30bfc3b6c5f104fe1da62f582d71a111a6e2f8827e8cdb19b434d476783d22e5223dc5e905ca0c0c66b847b0d4d1d860968e2a8db3058404346ad9ee202c2075c3db011e1b643568c751de1014e07580528ebb130c0f284e70a051d3e08084928d0703843a7467d81be19f2274c4e91dbe1a0c2ac4517868a210428b886a8eb70e841d28a3c8eaf))) (q (ReplayFast.packedGroup 6 0x1b343f18fa3110d1b366a08a688c9f193c3da85e50d99193e3dc8c350dc2333465686df0d2e11ac7d1864e8f730aec6a186ea8e4708f45ef46eb8f7227fa354c2ff092f06d45bc43eb823e1c8a1eac02d023a125c1ea83ea892f00b417f81b5023a3d9c6a187df05fe06d45bc846b108a23c47d1881887d723dc5348a6b110e32e461842e38576280a016c11d092e00b43f281a705fe0bf41708b6d05760b5a016c49705c600b43f281730fc62642016c2e3023a125c3f2802d0e1a0faa016c46b01b600b2171c11d092e1f9c5348c350fca1bac4cc86a905c60c123f3c11d092e1f943f38a67031a265a3f3c0db023a32a44c98c350dbe1b8434b8cad199a193a3f2c19b0fa30aec7b34497892e350c47384970f8334541728dc8892f1f0408e8ca9130e068c24b47c18f821f441eac3d50fc736bc61a47d1823a1f442f186cd0fc30ba4675402d85ca00b23efca671baa23d23e0c11d0faa1f441ea88f71d121f023eacd2111e91f4606d846b0f9f0b8401647c788d6168c6618e588f8b23a465f89f48f87047c2e547c1940629a420a8c350dc635244e182bb11ed1eb63d689fe87d7263c4cb899505d20faa366cd3b14cd1a6e2d1869a87bb1b341ee47bf963a2dbc1ed8b768c3b187430d840f1f89159e01c8b3301690cfe3cd899a827b05845bc4013802604f419f43d59a4223ba08ec5670239055e2e784330f7e11c46f88cbb0c2e12042b48d050e8617f41ea82c102ae0d7464045678b9e0bfc15d85670c2e09243a847bf956611c42d985fc8f7b3444651469182da0b8430c4291823e168c14843f587ea0fcc34847bb82da1862309c16d0c261794165402d8bca05b4182869f0d421a5c6568ccd0592385c01647b9823e168c184869b0d4117c608f8e94823b1ee42f8811d05fe06b40e6cc61089a387412486da823b0bec6f287510b9e187414382ff0f760b8408e8bff05b208fc1258245045e089c5f08b19179a308c0e68bb08f770b8459b829d17fd1ede08c841906cd17c669085f108d61edc65488a88be31ee42f846199b9221821fdc3fb198917c62e782ff036a0bec30c861d1d2e11742f88195050a093417f81b518891ee63d887b30697068c1a547b388d61ecc3dbc4151fa51ed620a846b1fa51ece69088e289430e5425047b19a4232a4452464f82da1794170864e8f5b0b9c67a464f8c260b222d3c2e9160d06860b681a082433bc432781208a6f11b40b685e505c21eb4696874b0d3e1a8434b8cad199a1b041648e650cba17e413d851f011e14dc2d347ad88da385c6be8308887f1284037843e8e731ce4398419d85ea06723d5c3ab09351ea679c83c28f4f352456847a5820203dc57d47a38896116430047819b52253a3a4cd5f19411b560b98a5e8d7711b43848d731ed91a961768f3e8cab3a5c06a81968ca7119c6e84625995a333430946059b6a2d9451445d182da3db22becce91ba1124600a8e1c886b06c45bc4397871e018a1bfc2e9083a0be618184351a75064e17c87508023064c1cb893d002229241bf8db5149d10d621c8f90880702e40538af6872f0afc470437f872e26042018a4d06fe33444f6437f872e0dfc4c04403872e26043d18f231425064e0c98a12872f064c50982f906f70adc3a84193802229243d2893c80230dec5268193142600446a18a4e802300440c98a1316fa0e5c17d898080230dec52683971302100c0c98a131a86293c0088a4b07220c2435285d1086a15f42a98780886b064c50983090d42333427d837b149a064c509893d1a86293c23684030922173c68085de880737bc0c98a13072e26041bd8a4d1a86293c226844f05f6186430d840f1365064e1cb89810806293c0d28d5480230e5c4c0801116ba0ac2008c39713020dec5268011034a284c6a18a4f072e0cec4c04011927a375c51c80db032623847a7806b1542004456e80a704ca272a0c9c39713021e1c2278193086a284c30282fb149d18161bd87a6886b0e5c0958980872f1e8c509839711c20dec5268b53086910fe30286ba886b293c386893c872f24f41bd8a4d02d60dfc4f687490dd20b7c32d875118d23834527437f8f460adc509437b8f5623841bd89810f46284c1bf8a4b1b8209c451c82b11be20adc1d8893d13da290408b839686ff0dec4c087a3142611c41bf8d8f05610dfe1bd89810f46284c3d588e1026e1ea4527837f14720adc49e89ed022e31345ad437f8f5623841bd8981026e1ea4527847108523d7c424893d14820e440b5837f1c610dee3d588e10f52293c238842b094631c41588a1305d210d4525837b14822c1c7af8a38886b1ea452785c90f56238409c84a3056224f46f884791b820ec451c8a41083e359c19a887d0ca619544f686d5195a151421f84350c491eae2168a130f4636844c047a99c6a284c3d18de513011e963d289ed06030b841808d2d07ea0fcc348869e8f4b12143d48a4f1b6a1e923d4c7a31302379452687a913da3f4449e47a994920aec7ea88e08f4f350c52647a5857623823d1cca912791e860d58cd88f3b178c1408cdc85e30bc44dc44a1883e01bc159432b89420caa279cd751545054e2798153111d1e6e5608baf03d230523cccaf71832085c5ef4795996217fa0ecc1d91a3217fa3c9c04f09ce3a3a04fc44b089e027a3c8c3470afd1e3e2ec85fe8f13025c10745b188e6) (q (ReplayFast.packedGroup 6 0x2d243a140619a82001417f80610022076c0518121024a0472090c2ff0022076c0518f651b220444052c2e11f121d2a051c0a305fe076c1ee40a385fe076c52a406180c2028c05282bb023b0c044fa40a580c20ec2051ca5500c3047403080a30576119c17f833b090e0bec09082e1060215f44fb839b0149048617f82e10602215c42883990149028e17f81b508ce173c19d82fb081a028c170857d07862dec1cd8a448147173c20682fb06760bfc0da82e107862dec5b288111029018619d8061023a001417582bb05fe121c17d80a314ca2974170839d014b0b5c1e18bf88147051c17085e502da11b40d086fd0e960c1405180a50d3e1a8434b8cad199a1b041648dd3024217e2175c11d05fe06d403085cf05f610341758a6514ba0b841ce83c316f5018608e888100c20cec43f432f865e0fb21facdfd0e610fae73f88c687ab3644088837385d2119c2f4860b1a2504766a0811c86970ba47c4816999ae0c0c1fe83f31b11047608e8169034633620b4c11d16ba00141a58a6109460184531411d800a0dcc08e8a5507aa364408883dd0336119c45d814b02d20b7c6e4817a87bb36440888d8711d10f561ea82bb07b90f5617f860511d504761b983d5023a066c7b343dd94be0c044fc43d586e60aec1d8ca5516ca23a21b9cde506e5076e2f585cf09060f4421284730b6a36445e08c670c02177c18e8cfd053a316c09f81da86e70cec2e7840d02f21d0406d83730762239c47288df02da0b842f2839919a6123434b86e10c4a0b221d8c74111de1f3c476437396ca0c3e52982eb80c22942171c0050021076e00f80150b9e325430b842507a2120c2ef8ea70ba60b0c0b8852a823b04745b28301119504765348fd113fd018629b8005800a0184171811d061e0bac1ea837307aa2b6c1ee8df1076237042e48c3f027627a442781db13d50f761ea8c3f0cde1cdc67089f287ab2a6c4b342eb861e047403083d505d6329a1eac2e119d62a6c4b4411d80c204741f5830f85760b8e03087b080cb350c4c84061823a018403282bb05c61f8c34889f485c70aec6d082e3153627ba171c69113fd052610c8ad280cb01840328061000a047418783d502920b8c20a8f690dbe338c67084151ed21b8465685f108d6174412a89bc82930f540a482e38fc6296a0a4c4151ed21b7c67185f119c20b8c0a582df02910f561ea83dd14d22a6c4fe43dd88d61bac0b682e50dfa1f1c12a89ba87ab294c37582e50f8e098442a436988ae0662187c2bb00c10b8e44385f110b1052667589fe80c3001408e87b316ba018469085f508d623a4407816d05ca2a6c46285450dfa0c3a030c7b3023a01841b482e3195a34fa030c11d000a1f046cc859b00c2296c0a482b907a90da66a188e6829304e43e24061823210ac23583b50a26177c205836906c2018419183dd02910f564da8dc5147d0dbe289842f193909e620c8f26830f17247214005800a0dbc0c3811d04f2368415d83d50f8605cc4b543d5932e0dcc500436f830e04741ea836f057611ac1fa84151b6d0fd63e189fa87ab061c08e836f1a421f8c476436f94ce1f5461a86e1195a11ac15d8a01023e344a171cd1511d1061e0c380050bea0474235827905c636841ea83eb05fe0bf417083f517fe08441168227045e087457c8bb118460dbc5f043eb85c21eec1f543f581b611ac22243eb995225ba1eacda105c20bfc17e80db0bea0c145ff86a105a632b42e8830e860f05b443042e3830e04746a0846b1f46295213cc187000a04743d9827905c60c1a1b7c0a30a7a3bc2183cd410d22232a171c3d9025a046417f86cd166a0b541168227045e084410e8acd164e2cf45db8b2a84f311ac3db88e90b6e11c406d85f5088a0ba416983050c021a7c2f08cde830f001408e818704f2309c6d082bb05c62a6c0b9883485c721641b9883c84f3061c08e82e3060e30d436f86e119c632b413c816d10c236a442c4279823a0c1c1b78c350dc232b413c816d10c21eb44b742799a6209e21b7c72f02950c1e18388551536220a183c30706de32a413c436f93fe0dcc4c94307827e052c0cd80cd05be06440b483030d3e1a846718cad10c236a44ff42e38576061a13cc7c312cd061e002811d0f6634846f88cbb05fe061c0f5c1010359061e2518d41103100b6174866a800b0014016811d0f6900b6002811d0bca00b469d818683b7105c21e418782da0b8430c82bb140100b608e80051a861f52002c005005a047423583c9030e076c0b681eb02da0b8430c82e283b735044434187823a11ac1e4818702da076c0f5c47905ca17a44e08f73060a1bf42aa855701461a7c34b844706de0b220edc7b711ed061e6908816800b350c1fa83d5023a001434d82e1060a1a843278ca9057625ba002c00500cb067c3e84005800a0fac03281870b46232c36689a280cb0fac0b685e50d76093c0c385a31379001615c846b0f6e1dec3bc88b702da17940d082e1060e1aec05280a31e6a1a7c35086a30b3a168434b8cad199a1a1416486c11a2617e413c85351de21a2c33a86ef000a123c0ed806503d50fd6016811d1a4220642f282bb10b21cec36783f50e411116174830f060a1bf434f844519bd1b360348d530611198605386610e111a6e08e8ca90f6e22ba327c11f0d350f561ea811d005a193c36687b59a8229aa366c11d08d6) (ReplayFast.packedGroup 6 0x8444d581c70da62eba148c455025a084438f82e3175e06240208af70432084c60c8bdf0b1a3d420c4c71f020233620c3c211000a218c0da80a7163a061c5694137862204da0c3c455008104de082821105a9033e06782bf026d033e06783ea826f033c0c480051cfe2782067c189020a033c0c3842d118a10b409b4187830e0afc29b821105b61e841dc8011025a1534148811f16790b6e10882da830f061c216842b197631c418983f71141061e15f821105ba15340c38b9105230a4447242dd84220ee416dc0b916ae0b6c57b42918a72239a0c3c1a51149033e0c48105019e05ac14882dd07ba061c61382d10cc90b7661b8186852300140c0816b04220b74209829108be2864236879c8523001456d8a871186236428a88d2819f062408280050862033c65d819f12e5033e17a8211000a0b74067896512fa25dc23685e31cb2168c148811f07e6105c390872912e2338c35f860907c20c8c23c897b0aae25d47ae838100fa09ca23ccadb0825033e2408adb019e001450c89dd0022285c50885e308f20a42240c21105ba104a22fca170a722862209c21101720b4457b42f5986e084416e82f519b2001410881a7080620da17ac46f0f0d0b4600280a710b909e65d58af504262f720c4c52b05e904de1fb831319750416082845f031204dc243816b137635140c14137800a26fc09b816b030227644de8183022e09e437480110cb6197c23787a118d235244258ded16b6274c7af89c6831304140b98189020a117c20989ff0902280c16882ed0a45120624085359ca20042240c1811cea3c82209c1050826117a0c4c10508be1204002870d0312044408b811913ca36444ef4487822e0622240c45f020a001420989e688bf120422f84868a473a745ff448188be0414002848113c2288c08f8522890312046c88111000a148e517818982d606246b5865b1b1512060028a2d0e1a28ba22fc105090217d40c1845f085a0b4446283f787ee134e2698d9083130bcc0c4445f88be148a0c3ccbb1be206040028b8b035a235c0c383b30aae2342291c00511b600144f3816b186e1db45144481820a148c29a82bf0e1a120229bc70d119114d608285230a570afc4744523800a0bd43868a188a2b168c62388608a0f051c28a44d3978216d464a804909be3c647354123824620fc037885a824701ac03489a4820b048c269850704a20412286c31716f1141e283850d12cd1456008812d11711436283860f130d141e0a381a519b21dd400844d3800a10f44ee448f800a277221ece7f05eb001450d4123824610f41f582bf02460bd421ec48f085a368421e448f885610c46388444820b27640b681048247048c17a8487857e0faa17ac00513c239fc517412382460afc22281a505ea3a5c66c827d090e39fc4624487825a232c3b98610890339fc4644123886210f4091845f800a39fc4ee42918b46372a091c00513ce28d413b812314521cec393868f0521048e00289e70bca1f743ed819f027e11bc091865505be117a21ec005087911e6660871c87d70fac478445f99da1a5c7904445915e39fc450443d92fe39fc4b24431800a230c73f88da87ef1d840084171828205c446e41058d8a26ea01ac03502090fd6053887087bb11ac00843d580d601b445b43b1897e192a015c02b0d0502b604680ac872f03c438c43858aee3bb214dc40705350dce0f38fac852f0a5c3ac434b805217da190c02b0e990c7e2af855d0ac2018c25d430189862c82178ce730bfd0bae1bb84e885c73534041429d85f604220f5c2e1160d076e1fa8da883430a740d041d795162b1a0d0c29f1921055662482f080ef043c09f819b19de01da09ac31f06420e5a084c4311ad901962e783fd0b7a16b403240a383ae08da032c5cf002a3d5a030c2bb061d001600282e300c2019465480a3186e2612051c13508be173c2378c17002a185c00f8c610212028c3d78d06814711bc60b875105be37f4678406585c6001403082ff19b207ac38f400580c2019400280a300220554175801f1b2204441b9830082ab007c6c881111952172c4c9401f97820c746c885b508e610941e884810b9e387c2f583f7070a177c29185d5192a134c25d801f0582055462d8c808147028c0d0801103b60bae6c8811110a5076e6c88111024a0f546c388ae834317ac09080108147028c0d08ca9024a36440888993069622a20d0c0a30daa262a051c5eb014604866c8829d1ac9028e4c58c3f18d21a7c3de406580c2028c03281a0814b173c24880a50d9501966548121061e01920a2c5cf09221454052c3fd133d028e03083b1000a029415d8ca90146181c1ee8064814732a417f81b10146261c2de842507a229cc2e786cb028a0ff415c8507010e017417581da8147028c4c543fd884a16e428685de86030c044b743dd9a860dfc45643b184c20682187c56309210bae0de8b590f3d076e69b8cfe83430184052830f1952048209acd43130d04861808966823b09f42e9406580ca264a052c2bb00c20c3c052816b08ce1be2052cb651149028e4c682bb1faa229a030c00500c204740088d910222028c09085cb014a27d2090cd910222172c6c88bc100920bfc6d080a30b6a04d46f8842b1aba177c32882b919ce17bc26f87f31a8d047603082e3023a028c6a08a5a823b01841718dfd1a7d028e17d87510b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1437a80b703c204f47e540b789ca13a42818bcb068207c459940938b0236c202ac1e101e600e45408a8306be30540f28bcb00aa0592042c03901e631745ef82150992147c1af8c15010a0d041ab8c050a8a072460d86790d920d3a042c35f182a00e40798c5d17be0efc2c48c1b09ca024c0738085162e015c38b8bca812700e40798c5d17be07c41328bcb016e1c5c049435f8b1e0d7c1df43f5807203d477a43738eb612021acc23917950a6e5d78ac115022a0c0f0879b03c6163c5e583c3078e13c42ee829b066e2d7a1a7c5731dc108ce7728b16806f2ebc5608a83072200dc602804506e607843cd81e304660d641a78bcb1e5e13c414d85d719090dce02284c9158200a425c86770cf218d431586c90b2a0fd426a8c15069215e41b985031796139427543f59582382c1a08075009a013c1fa459581b60e9462e85238a4614ea01bcbaf09922b041a28321006e1ad40f186ff17963f24275c245183513061808bca81532ebc57b8ac1004e136c1a082830152038c60682ad06aa130c60a4283975e2b04108821309ee2f7c60d8529047a316437d8b170ae230543cd84c309ca3ebc746850281532bdc1fb8baf004e02a431e86390cea18cc63a834b182a0a0c58b82430be62f2a141c58b18b22f7c5d78af71f5e0a640f182db183502c65d782191582009c1a08051090a02c46068355182a1e6c1a586770c7e0a0c58b8397183615cc75040b1975e08642648ac1004e2a0454180e3098202c460d863d0cea2a940f0879b03c613ac5e5829b0bae316a2b7c4dd04561b921d8c6150d6a1bfc2638051090a00c41d8808d18360e5c58b45658aca084410b820117be305411e8b17011a158a2b2c6150d6a1bfc26380311f92023c0468c1b052e2f7a2b1c0df067d15562aa81e5058915562908c8f039115161cb8245162e2f2c0f2849d0ce20722018c03117660c9a1c1c3b118350c8e11583f715820c8c1a08c0d06ca14f42c5871109963d0c2db8c1c855b0fdc0288485055a30541a586710cee31d431f8283162e0e5c11e8c1b1dc62f7a156c58d07ee01442428a811506134462c8bdf055a02a431e86751da607840f18bcb09e20a6c2eb835c855b036c06e83c3162e0e0c156453d81c63b5229bcbaf158200c430a8219006e1adc0f1864117960a0c295c243162d148e28f8bde867f0d0c19f44c1816231cc7e443bf81fe0f1a19fc4c11da905662b88ac100a2121428a8c0d0b1e162460a8c1b02b20dd41df80db04d609bc0788b17011a148c6028c79067d148e25f8b9c82b3147460a84e51582148c6028c79175e1e6c10c84b902b219c2291c4e5097e0d1c5468fa88a2b038c28a826110d514560718571004e0d241a28c15180a161c63c8c1b175e147410c84c90d590fde047808d07ed141e2018c0c890f12141e38c0d01c61206439839f10d511e626d8e0a88ab0d241a28c150466301221bc0fd16f1104e2c58c14880704045bc43f78e462c5a19fcbaf04320cfa1facb17058b090c5e542ad8486306c2b68bca80bb175c02e4297849a2c5a103cc1917be147c0f08211040e07ec0f88c15046e2f2c75a84e70e2e2c5a141c08d01ba02a20eec0e3104d024e0498b16831f08f458b405183ba014449f82ad16f2067c0d2825504b602e457b83f5162e063c125823d04860b1460d8bdf17960fdc0438ac10ada2ebc6378283052e30140418c1d166a0f6c43643f7831e2ffc05c8af7033e06946b483b5089a30346d183f71582038c41182e510650fde029803d175e084c48d43f587ee021c56080dd07e90fde6b483b50aca11346068da301be208c419882905ca17a41bb860c87eb202c412806f10390fce0b081b487d7078c4cd405183ba24fc02882ad83462de2084cd41106501465bc81a500a224c41708bff05f635044ab405196f20694028818f04962ffc45a80c680a32de40d28b17030204240288bff018f0b841f54051849208ec1208c1b17be2f2c0488051055a031c2ab8944855b148432286430c4e1a2421b81bb03c20a16108827282130bec5ff8c410c3a09142b78bcb00c60424254828505590fae177893487c310a43d5420d8b2a290a04fc20d013d080e0f08205040607e40f78c1515822ebc5e584c31da63a7c3ae43b983c62f2a1c0c44d0576367217ac80d119a01b445942e384262bda16dc2451795042608481c38386070416241dd85b6077449f81a916f10b6e47e8ca51251077647e82db0d4a077216dc8fd1252343444941dd928a05cc47e41899282250c08bc5391235041625f81dc819f36a417787388083001406781470082041408b812d031209744f04117852204dc0678d910a0d0416020813705ea0412020c291026e033c082804104ba045a0c3c0f716f1045e0828137019e051c08b8b35025a0a440208189000a096416d4041828e045c59a812d08aa084402082e307ee061a171caf708e6084438f842105c62ebc10c821318322f7c2c68f7b18b10b760128b7482932dd40a48b4485230a4416e8137020a097417ac2111d66029c42742dd852204dc0678147020a00144f082dd031204b445c89de85bb0844002840310990a4616e825d020a033c0a38137022e2cd41488455042201041fa8af685bb04140678147026e045c59a82910422001451682dd145614e42a68c1885bb001408b8b3505b6051c137818685b7) (q (ReplayFast.packedGroup 6 0x81e10f8187830e09ca019c1c9006603a407d80f318322f2c5ef8b17181a2b041038267044a2ebc39f8c6f182a12fc0f385791f6a20ea112c21507d5081e5ef802b000a30641038baf04523d144df85ff08bd081e10a8f7883ef26b400289108067072460c8bdf0066039612880b880672f2c01580a104e608441148baf0066078c560805b87e62de2019c005135a26ac41f8467074a039402d849d006619c436841f1836a06520e4c1c904c2077610f80b8839307241308229017107262868255005630645ef8baf000a08544df41b787461d5a0b3c16718060d2455c416786860d1455e4117822e303a05bc0b71811059621982c282b7139c26185011d3e3b42083c10702cd056658a8ac904322c2a09ecba117fa08645754117974e08545ec4107820e07940f38aa2820f2e9c55e81e3178d02de5eb8215174902c617b837a815f0adc0e8405d89e2177402e40018002030a054cbaf03c60b6a02bc6291809014e02680e1018500ee01d8e051da101460fd855b043613842718c1d180a19643698b34807700bc644403780ae07dc1fa40319dba0a5a015c02b006e15bc015803700a62bdc1fb8baf0076303402880a900623054057821317be08f458b80df0ac6301426d84f71836317c1bb8437105102be054891a806300ec606805106822ebc015803700a62bdc1fb858b09a20cc462c8c0517be084c01840a9807630340288341175e00ac01b805315ee00bc1fb8211044202bc5ef863d0c7219d43268031180a0cc460a84c31da207945e5824518360e142954031899e00c2028c02b006e01446498c05126e0e7c1a18413128100ee015858d175e02a42a6803700a212141df8357180a014c57b80b104262f7c62c84d9196e30740088b7907b62cd401d815b1d9a1d1a058c91b015300dc0288485005616341df8357180a0c641af8c15098603fc1e1837506820e440298af7005e06dc1fb821104422f7c2a28c1b09ca14842aa8b1705321a2c34686750d621bbc36b8f6f0652041c2cf8e450bce171c37686df05120f32029c2310a0900de0158ac1006e08ac04c8af701523034071805306820c8c6028c6f03fa07b460a857f179502a6015803709ba08ac2c68f430a9614940588403015102c670d8d651a9902a6015858d006e13741158051090a3d0c2cc8fb30bea07f41b1871103aa31bc1a082870b6e011c6028c1d0b522cd204cc4dd045613dc60d8225008608d439f806917be37cc0f081ed182a30342908b17179615dc1754037958200ac0288baf0162303401b8af707ee026460a80b7068202a460284cf0a79026656080b1181a00dc57b80e300560fdc5d78349067e026460284db050502de2c584d1153e31641b98bcb17be15b460d8d2504c6320201bc0b1181a2b045d78029005608c405c80db01d22c5c0268037068202dc60a879b06ca01d402284db0c5e02ec27b864d012e306c1c28bde816f2c5c606802b1a4a306c62f8377127500de01b80b195822ebc014802b0b1a01a457b80b1068202a460284cf055a084410982831ce62f7c26c84d1047a307460a879b162e3ebc31886731f8e13341438e6b15c22cd2058c02b0b1a01442428403078d02660148ee9069501a607d8055846202e2029cc79180a0d1449b4037981a2b0422a8936805700dc21b8c1900562bdc02a8c0d006e01a40fd803d00a2209c1d080df0aca2c5c5bc8c0500a60aec33f4069806e10dc0158c1915ee01546068baf0432246c11b882701be063a01bcc1900562bdc02a8c0d158207740348037013230541b28579128209bc1358c6e81332b04034803706820154606802b15ee30640ee805103fa02646028c6f0cfe099c49482bb07f2224c7ea89428133131c29e808d162e02160778b7880d330640158af700aa30340288515126e0e7c4a0405580562bdc60c8051090a015407f835f182a12fc0348baf03f63b146028085068218541d886b50422085c37b86e517be138411c85ff1796250c273811709fd01a6028848500aa0d7c60a802b15ee306410c806906820d5c1d88c0480d312141af8c1501fe0efc2b88589183601a40f08085827a021a034c4e5097e3c0c4154055880600ac57b8ac100aa2c5c06e882680ab2b040348c1500aa079c162405580a212141cb8c1b00d2305460c84bf010a0d0402a802b15ee0d3c37986af0c2a3014271804b013208440fc81d4813302141a08c1900d2305425f8051090a0e5c60d834f0de2193427285730a3a02641e183750ab1026612a825b133502160158af7183201442428159078d01a602a8ac100562bdc0288a81150607f42c7848706a2209c485806916f2224c2eb816280ab00ac57b8ac11832014401b81590806121a01bc02b15ee30641a080b10a6e3012015cc1900a2015407d80e901e6303458b8ac100560894114873f17be305425f85790692210c5e581ed18de0d9449b402b95822ebc01b8211042a2f7c04b823f0176306c022802b1809015660c8051090a02e410f822917be2ebc0018eb50072081c05a8567013201544858085182a079416d80b6810b30340288353071224ec1cd882680ab01540424003817208a45d7821f17be08442428ac1006e303414d84b90ce231d411980b9042208a45d784b90ce231d463f821f17be0e5c60d80030589039e262853a816f130c6068b17183615dc1bb85211886) (ReplayFast.packedGroup 6 0x2b0401580050002036c0278b17040a01c46068a0901c60d9475b8af680e3000c000850d005600140348af7014e3d62027c201000500060008243000214340158005179601c460680c51836013c5d781fd182a15dc0428864809f2b040f08001047a2f2c0628c1b1dce1a0431a8071181a013c5ef850d0056001401480c300ea08cc43240c584960002061c02b000a098c07482e3137d01c65608003000208f45ef81e10a1a00ac03480f115ee0fdc1258c1b05a21d4a000c50d158200ac0028b1700022f2c0f98c150186306c0388c0d0aee0d241bb80af9416317c50f4071818600045e581f3182a07b45d784c3162e000c0388bdf0442100c05740c380020b6a038c003005601a457b81e10a1a2b0400281b904263dd2000cac1162e01340f08071182a030c60d8edf04ce1a0460686350c8e0d241bb800100e9030e58b8ac1018630343be80998692139c026800318d60f4c3408af7013218d45d7802900e9030e0618b1680e32b0458b804d03c214340fe8baf005209ac606826918360ddc76f86810c6a191c03880c5028e2de40c081ae84d31df40fe8baf00061344286802b04d22bdc11884f684d707f45d7800303c21434560802b00d2099c57b8c1b0efa09a600282131eb1080607080dd181a01a457b40af815e000a0dcc00300d22bdc1098ed10cee18d4100405783ce0fdc2b68753175e084463780568187000c0348af707ee2b0406e81e7009e06e41e986810682191c06183750779015600180e900a9099e001806915ee03741fb804f1dce1a0431a86471f5e030c1a0837516f204041e242658a3609361088598846b08446924225842236c2057c0af0a9907260b381c8842b151c05c420f961e084c585418f831e2a22106c005107d080e5ed8a508393301c55d8347180106ee51b820c831f2abc1098aa2830f2f641098ba680b301641b0414182823ef20adc00b04f902f653d85c314d902be3d480af0896116405e40e78b560bc2057c54b0a4e1ea2056cba715e2084c5ec409197422f4c1098aea807312f4569402789a23d4c77d4003800608e4013403784322bda001c00300722f7c60c802709d615c428f85730aea305460684f104861cfc1b18b1715ee0d041aa8091042e30140dd86870c29000e0138003183207cc60a80390ae613aa001c50d17be30645d78215007200ac0028027137e08dc05689ab09d615cc2ba8c15181a00dc07d8002815b00ac0028bdf18322ebc10a89bf046e009c2758c190072009c2b98575182a303401b80fb0535012e02180ae80731434013804b03da00e2025c03918322f7c28f802704862c5c056815b15ee085c3118ee5180a1a34025862b0e06039c60e415b8452061a056cbdf0056001460c825504c226fc10b8af714fa3c1425281de807300ac0028bdf18322ebc10a89bf046e306410a802b000a26fc60c825304aa28ac5bc83f3000500c6108820e804f00c415e8026806330641128c151796139c0158005004e078401c8af7015a07ec5d78219105626fc338823718fe056c2b980311835056e10c815a815b009c56081f900722bdc1128c150056001460c802703c22ebc10c882b137e19e41328263046e18ac0568b17049a0e0a01cc2250056001460c8027031e03cc0fd803918ba2ebc5ef82151eb1063e60a84bf179607840c78229008637cc58b8203046a15e40e4423589ce20ec2818bdf0de208fc63f8edf1835080e560834903932fac606418f958230545e581e1175e063c2b985791836303411f839717be072458b418f846a080c5ef823f183614740c781e105d613a41808c0d06ea0d0412c83c484072b04015800503c208540e489bf04062c5c1318eb71f6908d61378265017108ce1cf8862815b20ac33b8635015a08046064225840a009a0e4c2150391087e5eb8ecf15dd08061008fae84372fe40718aea84030d041e341c9893a19c425c40eb905e00144324033807a3d02013c03317962bdc07580270402097460c821b175e00ac00289ad04a626fc0e48539135d086e0158005043200bc415899b0cee099c31a89ad1356086c56080ed01fe2c5c0568c0c8437036c0278075073e141a100c0eb00662bdc015821b04a200ac028c005134d009e075802b000a009c13889a6804f15c4075802b000a00cc57b8bcb1832087c5d780270402305427384bf0a021bcc34e86af00a208d441f4051897e00ac05380510a45087e2b8802b000a08640ad899b182a09a42c78513135620fc60683a11349086e4cd80a71081009e2b88af7179630640158ac1004e086c60a84bf043e09a44cd8c6f014e3ed43c9421f8056001441f80a704aa266a10dcaf70b1e086c606804b01c6145c602421b805600142c784d7181a07540718269107d03ae60c8bcb00662bdc11280eb158210dc10f40eb83c6079c0138baf182a135c2ec8f4d183a2cd45bc80eb01b604040778c0d162e023433e8c1b047e2f7c10b835a81d72de418b81b504e60aec108821b0cfe2f7c0758c04844b00cc57b8bcb183208cc5608437044a016c11ac269056e1142119c02b000a2bdc60c81e7182a163c2c38c0d1836038c33e8b1716f20c5c077885c84030954100422597962ebc0f181e5158230542c78587181a306c33e8b1701da087e5bc831707e5081e002889a83bb04fc0cc41c98bfe16dc54b4033839200cc103825d03b9))) (q (ReplayFast.packedGroup 6 0x32b434c8ccd1cca05dc6e58fa1011e1c5202ac155056e05b4013800500aa23520aac2bb02aa008c0ba80051faa227a0bac02302aa0adc50d415588ca11ec15b8155119d055e10882b705b1055620e8e48829f00144a9413b92f200144804119804e350c4974115946a00144ac40b986fe227204fc20711ad008e04f8023000a009c49f409f8576008c00280b9013e2414383889c822700147ea889a81730aec05c40c988c615f205cc023000a0bfc19d85cf081a027c118889d04660e6420e86e70415027e0028fd51125022e61a801080df1054503402385760adc01180271429008e467802300de24cc72b822a80df008c09789728047233c16c85cf0572022c20e82d90fb21f5c4d789331b0e04e4233816d19b6044408c86e10dc6289c6568d4907a216f42128d2f02fa2b540a780a110ce01bc1498a0d021e01ac04480230192027a045c2110b9e04ec2de842519ce0a4c087892900cf119423a8cdb1ca61b7c37086e3017232b46a48dd3022a044c1f6831d07a210743e589a70f922b5409c814f00ce01bc502808900d6008c0458cb2827724a409bccdb0dc232b4095c011018305b415740b986360f2c095407587422812035c423065d013e0b582ed19e900ae0128b90804f00ac013871b056e00ae0278027005601ac03a84a3184e007c00288cf0a6a25ca03ac04f00d6009c0158075002a00143e6814302ad01d665d8de5035901ae16b802b80560b4c01385eb08e201aa015c2bb009e00144678a190342004409c802a80e3084416c404f80e2013c38d802680e324a403a807108e23f04449807500e2128c0278027003e248447e8593002101d60138075009e1c6a03ac027009e00540388de508fa11c40ba80750f0a32ec0ab81ac80eb11f4238801502ea32ec0d68157194a1dfa038c04f05ad01ae1108e1f0b6e34942fe404f809e009c3c5878d18c208846ee86db089a13ec038839105be38744a0855300d6009c0278b4e80d724a479b8304809f013c0d38893034623f40d58d0d1251013e189806b009e209c49488fd033e07ac4494071996a0a7c14985d2809f009c02782cd059e24dc038854d03121da2038c70f089a35a2027c04f00d70604122404f804e088447e878b0f1a24dc287829c804f121403889450402013c05c8027033a336400883c91bba32ec49b88fd1286209c20b83b306da24ea013c19d18c2118466c8011197602e447e8943004e01d44904027804e03040ce8c6108c232ec166806a8183067466c80111bba0e4402780b90cda24dc47e893b082e030419a85c902760bcc0c583ff088637d2027c027090a04dc02780270726209a027c201009d04de15b8040809f04dc02781550172009c44988fd12823ca40d4801103e637741f08391127603042ab8e130e161c842bd8ca11236168c1668920826f013c0138893085a250a027c485009e04dc05c802707260554027819d19760f8466c83dd002204641338341059a0694288426790ea295c52389850aae05ac1fd41a5834a398c41c41a58232178c3308e631305013e0aa8941033a0f84027893a833b0c54013404f8172013c47e4155804e0c4c6eb412b8bca067205cc0b902aa009c0d28c61089e04ac47440b9804e0694630844f1d06055401381a5085631c452d894519b200446b889f5059a02e44e8887715b901ae2f4806a82ab0554100c48500e301c409b419d82da111a0aac42b004e31c44a185e300e224840d28cd9002206741ef889280e30adc013406b928606241408da8804f099c0028a1b04ce121409b802700e211c47e0806b04ce068400288cf04d20042038c267004e01ac65d81ad000a21744b98c3702d60f74008807106f22772038c00505a601c44df406b804e099c2428201026e128c6d0800505a606844df82d1000a21744678011140a01ac0aa420184ce009c10084711ebe3704251800505a606844df83dd000a217450b8a110aae17a417785d10b922d8432d402784ce121409b82bb004d09a60028e6312e5009e1338005119e099c00280271431099e4a28d411251098e17285e9023605a2125cddd048b0aec0d64233929200145104231946200144aa422b92fa00144824221853e1d0a100c485026d07ce2348010837336a450d41778bd20b220aac139083204645a0817682871f2c002878a818b20dc002881a8187216c0028824815f06fc56c40a989fa1ae425040998e1a25ea042c88f126a183c48f40758b461d22038c76b0ba1015e74b814280ab11ac08c8c98809f0554706402b82323aa46b14027943604e46d4873319c635247908d630021000e00289151a86244a000c50d15820004013823d17be013c60a802b1836000c139824301d22f2c02b8af6800700ac60d8003004e08f45ef8ac1046208ac57b8baf0ada0b12027c003004e08f45ef80010a1a2b041218bcb0056306c02a8af70ada2ebc11580851ded00ae12580278a1a2b040158005162e01c46068027182a0d240278c1b06ee15dc057404f809e091411f8bcb17be079c04c402780e230345608b17009e1434015800500ea306c1bb802710c6217c62f8eb8804f01c46068b1700ea306c1bb800300021434015800504a6009c508407595822c5c02780010a1a00ac00280031a4a08ac12980a9107d01c6560800300562c5c02780010a1a00142018273107e08ac14d40018a1a) (q (ReplayFast.packedGroup 6 0x4d418a83ce82f71f34002878c826b04d40bbc23715e6019a09bc2e104ee0c0c34f86a70d2e349c0bb8db881733ee45a8406780ce05ec0be891a80cf246c00289bf056e246c00289bf00ca02c40338d91002602e43c182bf192a04dc269830b1b5a1dba0bdc17b1236001438d89be82fb01040bdc91b000a0adc4df40b9923600144df82b7016202e448d412580da04940324177887610e416340b9830617d405c41518d3e1a9c0a88d2706f905d650a8005127d01ae1cc806b000a24ea0adc7d3000a1e5a0abc95b000a23e20aaca6f14f104d611f823d026900de60c8037175d05365a88b9104322b720a2c41d0836224209bc013050e3a24222412b82560dcc438413388e2126473483c082571d6c0958a50825f15042a38d4718a5029615f82b7197600440528893128635c4490411d82b6195a067c0130081028e0518da88173121414840a5890a0102051c7a70e65023e19c833d078101e61cc83a5105101b6058806780da019c6d682ed1b1a0afc47b406780da004c4cc80671b6a0ad4456406d80da0afc6d682b7025e3344465406d80260adc03682bf088901b60098467083a3a24036406f9cfe265a036c0cf12dd019615b871b00c9019e73f896c80cb0adc0088de100220194009814512dd019605c801080b701b41594013811e00143e5814d00ca004c02d808f00ce04fc247843d1e120292032c08f029a055c187805a8027023c00287cb0906019c09f808f00b604dc0a680790146109c03784910b9e3c241fe855f0ac20c7c0328013023901be03781770db901be002806f13b5028e002884d1cfe0c3c4344079829a016c047830f02e901be73f8a0e80d70e64508405b826e05b40478067027e119c002805b0b9e01bc6f2807900d60444099817b1e7a32b4370848d0ca60e6c50f406b80de05342e7816d011e019c09f8467090a001408a807902aa004479e83c313ba286450b85e504ee15ac32983a5137e1b7c3708be90d2e32b413f8597059605f42548549058201ac10480a101450556047814d000a05144ee4079811e001442e406f829a05b40478467000a3ae424686e1195a379403c8467000a023c75c848d0dc2333465686df0d2e019c219816d090a04540bd8155058201bc4f18a31028a33ec0c9801080df05b423380051d7212343708cad02f60454666848500de062c0c9c59b07da27741e38c79051e2e92037c467091a1b84656816d02f61b8c4e28ccd000a01bc008811f13ca276c4ce8cfb09fa01b41a6418b8cba28620aac005109a219443382770c25016e09b816d011e119c002814d00b6055c6c8811102aa05ea0abc16d08ce00140998011082a047c0ab417588ce00140378157028a00420abc0cf13cd016e0478485022a016c00041558cb6338c0dc405589063cc402a86210332115c044414d8576019a099c46702f604cc008413780ce023c09b8253023104de0cd8b78811f0afc033c067083a302c047406780ce0552047c15700cf019c0c9813719b61b8c6a4841d029a023c09b8cdb0dc635240338485057a2b5424a408f82ea04dc20e808f00ce119c067885882eb3a2409bc0670326171409b4145823e1aaa09bc0671189023e0ba8e89011e173c2068137000a1d943b1808f00ce062c0a2819d11ad05162128144833b04dc0028067011e062c00f88d902ea09dc46880db07323e7c36f86e10d2e32b46668612831705d409b808f000a234c20a800511a63c9c6f288d882eb04dc0abc067091d04de0338193011f023c20e825d00ce336c3718d491b6a00140a689e6811f09742188067856e019c0ab8de5011e36442338cdb1b9e1b82047cdd50c09019e0ab806719b61b7c67182b7000a0cec0dc406782ae023c15b8467000a019c518825310ce352c15c89ae80cf05b466d86e1199a1b7c34b808f04220adc01184670bca394c2fc80a10a6605d42e7806704ea0b2c1048295046d019e0028137083a122c088842519b61b84666865d0b36043c15c8066811f062c19d808e8317055c15b8cdb02ef1b7c0bacce3000a06e2047c175011e055a090c5eb024105d615b8175000a28620bac005056e26fc233815719b61b84666845f1ced055e15b8155800a233a02ec1f500b900d61468034829f06ec101412b81b606da08cc02305a9045601182d681ab008c5414063883e10fa009c3d70025015606b806301a9008e011802700aa24fa011c02700460b3c02a80051429015615d811500aa008c6518de502320b7c0958302822b01540028023059e031c181869f029e338c6c881111b5204520a7c69f0d4e338c6938c350f0104ae002869f0d4e31a46938c3511fe345c44b411980460b4c1678dbb1b210456002889f083a0d9a02ac05500460b3c494405585760152060c125144902e620a8467019d01560118055059e05b404788a31b5a236c65182df030a04446c88cf511a5023e66d8c55011d015615d8054811f05b4233817b1b2604aa02ac023059e37940478db500a9023e0b6846711b6336c3708cad018205ec6c98a2880ab008c16788ce8047008c02a802714a5008e047805500460adc08a408f8576023c00280550171023e02a82b7011e2362067cce51b51023e6da893280ab008c013815500aa053c02a8023004e055415b8a2e80ab0aec15b805502aa046202ac15700aa05b4236828705de36a4067873104f6) (ReplayFast.packedGroup 6 0x22fc22680b518c20c5c00681ac816b0aec00a400d8856124c00684890781006e3a1806d040222fa006c30f056e00342e783bb1eee37ba006c33b085600341c08e1c801b157c2ae8583001a1614125400d804e1d0c15181bb003600340e080b4826709341b1412f874a209a072c31700ce0b6c072825f0622019c097823d05b208fc12e822a825f08f4188806705b23c8c65580a50266100411f838e81cb097c033831103ee03945d4812f04da06fe0df8adc85b7097c0fb407985b601e41ce894685b701e441640e584ba0392107c20f15910b660fb85270f46136438042d7814e247a16ac1d11f32074a167c25f059d00fe1b78513075a10bc667803f0d2a0cca169c0a70082247a167c0a713b90b3617482f8859701b40f942c5929636444a842a1858a361201dc2130075016e1ca805a8097012c03340a9872a02a2031c39500c50a56002889305420a5400285a7126d0a566a18dc105290a8615082c9800a209a150c3bb1be2350c14ac00512850a4626e84d70b210a3e129858d006d048e09182f48517169401b4277980a303457b862d158104860098908822b18a4572401f8242007a060c8630026208a019c1350b3601b403381150b6a176413b8ca31de600cc0608227184100ce033811500da09dc6518ef3006509de0f982fc806705840af8023026a00cc2cb801d16d22d1c1448b1e8183007413b80c1000a1c4c4d4416582ca177a13bc8f9194a2422133c01d004629fc53b828b1509056e7798f62816702cc5cf815b17e9093e77982fd184a2ec41458bee82df30945d8828f166d05ae5dc8c2b051e2ce20adc28f165d049613b8bf08233288c54d8a2e821f00140098a1b1b5a0692060c02712ba32944d540b98172007204fc5290231007604f802700460c4400e409f81820c44011809f021e279c6d6891e821f0c4404f816f0182008c0d08ca305be007c67a89de813f027c18880c10046004c48f40c18046029e0028920813f008c1888965000a23ea04cc4dd03a901be1508295021d01965748acd051a2c02010c0650132029c15f889b00de0084307895680df0adc04c40658132029c032806f013e29641798c4b0e1a06146c988f2813f0afc04c406f80de27c404c80a70026027c09288aa813f026405380131b6a265a037c099014e004c0378099014e3a4404f80c1057e23d2060ce910e1a0afc479409f8132029c04f8d9100c9027e04c80a70222027c1768184813f0264053801300dd0266164809f1262030414882c912620304518824f00260262060c2c9013e278c498824f0182004c4bd816b18660bcc3338cad0e56218451240c18592099c04fc2c91262093c0ad82cb12f60b340608a51001e027a060c16b18960bcc67a80c111ad0b361648931059625ec12782cd1d4a1cd2166c24f059228c42f182cb19ba25ea165c2c91262093c0ad801314a2027c00781db14610b266a0824e842308443bb42c784221d7a128c2110f11019e1288066858b084478240e78422039a15ac2111df90ace1088a7c855f08447c7404b8422012a049c211012506261088188855b084461742a7842211420ecc21103b10a7e108877081070844041429d8422398204ec21101390a6e10886628533084436940f9842203e214bc2110df50a4e1088df28507084427b428184222d0a13dc21117d509d610882a684e708446a64271842214ba137c2111ce509ae10884b684d30844775417f842205fa12ac21118dd08be1178066844f089c03342298452019a116c22d00cd087610e806683a708440e941d5842207520e8c21103a1094e12a806683ef08442a641198422153a05dc211017503ae1088118813f029c52880eb04d208c450b824f03ee027c54989f0813f094c15d809e84a7093c0fb818101b6051c0d68cba83ef00141358253013e106413782b9014607da137c00504a6027c135802713e204b408d8b3484d3029c1278d4304d1003e2378421004e36442da8bc10b6209bc0c585ff009217bc645800f07cd09be01384df0b7e3c72135c94d000a2892075ca51014e09a4075800512ae09ac6a1823084d700142518173120509a60538a1684cf010449842539b42240a127ca33000a255a053c25100ce294405280a704a2009c759423797862adc5fb862917f508ae79c87a903262dc2097c2510da631bc3af83ef0622004418b87be801f003c0974077801e01da02bc00f00ad085600782148443003c14e420b801e1e52104c00f1a8d081e0078e208407003c29f4201801e396a0fac00f0a1507ce00785688387003c4ea41bb801e16ba0dcc00f196106de007852c8357003c25d40a58f4206ac0524129825204b4024888a835308fc0bb41a592e6001447e41a1862204520cec2e3175d029e43980a71281064e0c98a45033a0e6c528419d90e6064e0c98399073a21c20c9c86f074a290a0c5c0271a1d060e0128b8682fb003c0368d7e82f72d9c5a8821315b9050e5a88b6b05162e4a036c06d028504d61278066816b02d40bb40b38d2619a2036c311061a070a010c021016601b449240b3826a25ac0598f23140104d60098924816736b4492402193c60014492401d93c20014491401784a6019a007c17b04ba1e3400287cd04a2003c00e80b300ce12ac00b802104ae04d2010c25f04a212d4255854a802f005c0108251003a003c780413583aa)))) (q (q (ReplayFast.packedGroup 6 0x52c010815a813701b417e802100ed0256165803a806700ec07580328077068416080950446008c08e8227093e0074011817f055e00ea04ac31101d6099c00182c1062210cc00e8023004e08bc2248095013a04fc059809b04fe12a425985cd02ca2b146ec835d1a46064c0b5409d803a008c0ae8c950285025618888c10129026e16083110866008c25284af09da059204ac2fd1de60074011824f192a05ba045c01d004e00140098118810f031c002801305de28ba042c071026902060ff82b480df001400e802712a622642f482e504c605a408882c480cb008c042405f82a6001465288890236004202bc88f0026235201fc027121e0484675890c807701940dd4021854a06842da812d057e03ac019806d03e6033c24182c1055617ec2ec8003004205740af81310bb6009c116803f013e087400b810b190638547db812b17c62ee440983f103ae00ea01ac003050900c622f8005031100a6014801d001a10d2014c02910ce003466888368053006c00a8ca310c60b7c00f82b11046003408f8185106d006e006883702e621a2006c823005221a400d82bb005200340604029802a0302006c029001a32ea014c029101d003640781ad036a21a4411801b0052003469082b0805321a46d48731195a338c411816d10ce3c846ca82b0801b008c21085c11f0a222c0148127001a2192014c5710e8a003c060401b8c0e033a006cdc10a8617fa001c0350006137400d40038006017c11e823b016a0984129825f003600a425380310136077421a4003806a015c00d800309c2003202bc0b504c2097c001833b00ad017e12980b504c216943cc405984e2180a02bc1b316f100d60e0803480a32c2406f8adc808f117404e4039836200e201ac2450b1a162c05a826104a6097c12d8ba9047a08e460a8af7175e303458b8bcb01be0794106881c80530054001c05f000600a4017c19f0eaa027a014c003006a0ed412d82610052094c12a801b09ae00bc2d280b504be085c494825b04be094c13080b5000600d41da85a50052095400d84d7005e085c14a8ac112720f544194035803600a426b84e10006017c12f825b085637bc14885df089e0924207806e805f00f40438081076a10a402c40298036098412d824b0b1a00a439280868053006c12584db0b1a162c12982610b4a02d412f825b06ca00a45cd80ad005e02c410b8167031e0904063821b018500be12f825b00a2011a014c24b0b16022c05a825f04b608e408381cc8007000c01a805f0906015c05a801b094e094c014803704a2393a014c0b5175e0a1c130825304b6162c2c18c15183600bc091802880af000c12f825b0585000e01a805f011602d4129825f04b6000c15d8f3b059d00d612d8253016a006c26e84e1006a015a001c003024100d60a3825505760b54157803480af015c12f8d5880df12b4161806f039e081a02bc25b04be094c05a801b00be137425680950586073c02b823b05b902561298261016a006c02f84dd094e04fc04a80d300621e6204fc13f0322091c69a409580860a74149809480bf017c05a826104be10d202fc09f003602d4130825304be035426e82910b4a08fc02f40d5816a098412985a501aa162c01b40d58036027c12d825304c2169406a80b509b6377439286d904d9035605a81a90b21027e2c7858d0722035400d84a5016a0984129825f04b6027c09e82550532065c16782d5054e074400381df046e055c0cc8bcb182a079c548828d156106666098abf03ce2f220cbc2bb035a3bcc5b6413d8b4a04f204fc01b09c2027a06ac25f05f9022e00d80b5094a12a42568203094e082a01acc1917da307460280351669017e17e822a807f04fc121824100be077c27a8199032e115c0b1402f95ee2ea45d7823d047200bc2618b1703962f2a00dc03f01aa006c0458123057600fa045c277011500a62b8858b0b06306c60a84e509860a842808ac10de600a47c54123816a0714130825304b615c45408123010e0d042898c15038e07941ac8ba8838f0a0472684c1162d048e0e2879b158201741dc404784b6242a00dc03f016a0984129825f04b6097413b82bb0856011c09183b50036071c49441238246021c551404784aa0acc15a81d50106011c147812315222ae415182171bfe2afa147c3b51c9509de12e803f000a09dc15d829484ef00544a2426d9c9609da12ec03f016a098412f82bb092d00fe129825b03a600fc04f41c785a22b7a04fc0b504c2094c2d2828f1819022e12f825b134d01d6020892e807f096c1298261016a0b3c0e9806d007e16945d4809f006d00fe05a82530d2a2ebc0e3803f000a0e446f8825b121e0c243538d27011500fe1c88df1016a098412f825b135620fc1cd8a11007e01d2125c26104a61694122c0b5006e094a115cef31d95085e00282d102462a220abc15705ce0bcc4d8413d9de604f20a4c1b1029108060da8148839b000c4d341c184c216941294121824226aa057cbbb1732079c5534025804a02ba032c065042e30b45f9828d167906ee5e88b2b051a2f920b2c06d0412059205ac25304be03aa058c4f303d20794555401b893603dc2d240158162006c006806d117e113400a8c610b76088405a408f811e13e205ac2450029006e21580b50036124a05ac10103990036006801b889a22fa006c00d08561d3c630400d8036) (q (ReplayFast.packedGroup 6 0x34002883103220034013800b05f6001415d8142804f019c09c800d027e0014013842f0b9e20b439e805501122e5c03c882905f6003409f80050e7a06dc05f800d02a20c2202ac3d705f60152033c00d00c2019a0c5c2b902f905c60c38171074a062a09cc941000a062a05ec893000a04e205ac0bd0169025605e8094807302f401c4087817a021a02bc0bd00ad00c605e8030801b02f4006401b817a006a0b4c0bd02d1052605e8148805302f4014419d817a069209dc0bd027501ae05e806a821f02f40874175817a05d2062c0bd0189066605e81b0806b02f401a4197817a06b20c9c0bd1435063e05e8972831702f450b4187817a28520bcc0bd0f9505c605e885c829f02f450c4139817a233a092c0bd11b5044e05e89e0821b02f44b240cd817a228a054c0bd13cd0196032836500e9018e22584590245016e3d28b8901f62b72013c33b00b60bec01382bb0ea1009e05e84890152053c17d802700ae05c409c80cd00c60ae404a827d0249018e05e805700ea018c0be40cd89120ef2059c0bd03ba07c2054c0bd016624aa02dc33b0316016c054801502f2044a054c0bd002a12240a7818b00b6001403a82fb02f203340b8818f128e226408685530152061c0be410d8c3611740ca82e1020204320c7c41b0dce1102089c11314a1062e0c7801500b60014416807503220184417839f05c2062a0c8c015000a20b47ea880e831f0054002818f00ea07ac170889900c229441d1818b8b9e005417d818a831f00542e7807507420bec19d840d078a0b84086405b80b6001400a8de512a1016e05e80750836121400282fb0b9e0cec6f2840d046208cc39686e3138a016c0be82c102e2061e15c814280b7128402d889d02f220c203ac075030d062e20683c5021906262db8018830f02f45024185817a06d20bec0bd02f9009e05e802682ff02f4494417d934e0014485401d817a00720bdc0bd1252004c0ba417781ee00da0adc0bd1f360e7c03a4143817a0b5c13e815a826f050c2ec8509038604da0b7c4a71759007600e876682db007413c416b803a087a0b4c01d0401052600e8148815b00740564159803a05620b3c01d031d045e00e8116816f007405b4165803a0b620b1c01d0351057e00e819c81230074048415d803a061a0adc01d1529055e00e869482a7007443d414b803a137a0a2c01d1735050e00e8e5e82830074571413d803a2bc209bc01d0c0104d600e8aec82630074588412d803a2f52095c01d180504a600e8bc4824f00742ff4123803a180a090c01d15e9047600e8baa8237007456f4119803a2e8a088c01d02ed043600e8bf8821700746094107803a2cc207cc01d161903ae00e8b5481cf007454c40e5803a2c4a06fc01d1615035600e8ac881a700745df40cf803a2b9a063c01d15ed030e00e8bca8183007458b40bd803a143205cc01d180d02d60d7817a816700140098a1c816300741074039803a00e2057c01d020d029e00e8b70814b007405e409d803a2ea204dc01d1835025616b80a700262782047c01d0f1d022e00e8ac0810b38bc0ea405386ee014a03bc3450c6e3eba03ac005126d01c663c8e1b08ee3212037c01d1831019e00e86a880cb00740e4405f803a3032025c01d176900fe00e8b72806f00745bc4033856e0ae401a402d803a00da011c01d0f31000600e800080431b0c00ec02d0046019c01082fb003900b60118067006500ae080802a804f2944009893080470c44075402180461d4400ec033004600840168425034236442da8129004e050423980eb045e17f42f685ef178217d401f800507a2120c00e804b065a01bc0a28136804f068401685b51b22008c0108425025200cc01382471d2d009e01080271aa100fe019803f00260084032403f8046009c03a402d806600840118027019e017c03b8071005a00fc4a7402d8046033c0138419010a00b44a940858046033c0638cea80ef008c01980cf004200740138057002222f4497405f803a00840a980230066033c013805f00e3226444b87e1113d017e01180cf003a009c08d8f81007f0dfc4a54033804200740118027035e00cc096805f164500ce01f81f9006636440424033804e00840d78b5103c210941ec801d004600cc5c18bc100e20caa01fc027004206bc0d084250042007401185b508e62f04086867f02850096242801500810066001802500da009c2388cbb01ce37c401f80190c0617fc2f785b30372082411f8101006a08e40fa808e803300fc2948003003216cc3804019807e000c036800f002a0094013848503160a7c138800903b201dc00c8b2505a501de013803f031609c400481d9053e32ec00a8025090a1044169404b80da08240d585df02fa13bc0b1403f807e009465d8df1020200d401381f9175100fe6f8842b01f232aa012c02500ce012c01f4059804e11c402c404b84ae074a012c03f09ba019c00a80a5057a012c18b829b004900fe0728027002a029414580668077009c01b403387ca0f8c0868142804300ec01080230b2d008601d82c1055200cc01d85d9057e0b04010815d02c206842da85b3004e06c4036801d0442021c0458f61007e090400e80af155201dc14481e51675008605c8021007501de5548289165207a45474033834200ec15f82c1086601b404a82ab00ee00ca04ac43300760afc04a809b003a) (ReplayFast.packedGroup 6 0x114006c075004204e412c817d09fa00341268d3300c60264056406380d202e2006c02100a2028407d80b700c60032028c02102d6013408840498072008402480d1075e032c02c80bb02d5012601c85a5013a01242d283370072014426e83ab01261c041b880d7033206fa024c5a5006a00e401481108073012411e823f071e100420580391e92316426885de807300e413d823d047e01940368f390312049a032c04d007308fc11e838a8043000c0108391027237c401c406384d2008a02ec02d00b709c40914059866e317c112842f1eb5015611e823f18bd014619b847f006a01540fd81fd00e210146674021872237c4010800302e200140ba812f02710086010802d00a2318a010c02d0042014607e8006809305940314021800604e40358391009237e462f845b047e09240ca805101e601f405a856f004101466fc845908a60cdc23f810304ea0362024c00302720344035402d889611c40168049000604e40358e030071012623980491c3600b41c884710016014403a8055806a07ec0fe836480a30e840ba4049805a11c4227844b0092014407b809d047a000c09c806b1bf200e2028c5a50332027411e823b01650126016839108e2112c0248051000604e40358039070e37e4141823501da052c1b240518016169404e823d00a101260168471089e112c02485a50292027c0b440498722000c09c806b00720e1c6fc80e902c500e60ad8174805b01240508039005a017c026c00701fe07ec01a403980be012405084710896001c01c84dd010100e604e858d01fe00e2024c049009a1692029c0f70305013600380f500bd0126238805b0092066456e404988e2016c227844b00062bec1e180d71e720924059403f80fe001a01cc3c3047a08fc79c402983f6001a013c943000a053a00dc1a70015001e00385a502ee001e00d808b000e187c0138029018e00e4024811901be015401f8065028a1344112816d068a023402680dd06ee014c32286430c921ac4319863b0d7a0c9c192807301560e9c26583e8807f01240038055018e022c01c80df01ba00fc0054055818e022c01c80070092037c06e800b005214a412c823900aa05f2024c0490072031c045801b00b2002c01a806701ba08140f780f90c52039202cc1050052012429480070472015614b80ae8093031c003808b014a055402481e903c6057402e80d28093031c0458039000e02c406e800b0426006c09684cf0c3e01dc0a2803f82021aca01cc007047a0272014c08b0036001c30f806f022200a402484b1068a00fc11e8079007100fe0378111007e038c19086b10d8e0d141d480868093001c04580c700da044400580dd007f08f40ac403982b2013408d811100de08e411f81410092078c33d8ee6805304d410c8118804f001c016801b0051001e00d8027000e00a62c6858b00c9001e0638027000e022c014803f03fa00d401c808b000e009c014803f026610bc0628000807f006c032803f008b07e401a403f81b603c409880e50f2203e2014c08b000e006c06e800b00520194080804501d603742bf803e808b0164005403989ba07f405f82648053009c0fe84dd037a07dc1328089026d009e003808b003601bc011802900ca000c01380550106011401c40838116001c00d802900de008c0328003004e015409a804500cd015602a8135025204ac03380db0afd015601c80db0202015401f879101d5015608a813c807300d411f823d0072048406a813d028215cc0268054807308f4005803901ba020a013c01b0052019401180070116009c03a83b7001608f4063803901ba04c4041c62901f1009e01480230116006c013813500b2019e00580dd047a04c202cc01b00ca01160808066804f006c01480830046022c1a3813d0072004412c8299058e009a01cc00b01ba08f40724029804601bc00381fd006a08fc01c858f018e030c04d805f0cfa00a4060403989ae07f40ea8009004601bc00080590061001e0f68239006a001c01581ed0036019426b8084800f07b426e81d5000e000c12681de8037022c00d8045018d006e00d800b01ba00e411e80c0807300e4022802280ab14740f084e906ea0f1428c805480f3038407180d4808b169400dc003007204e403c804501f603dc000855100363cb40378153047e02dc2bc8116810f08fc0244079810e04e401c806f02c601242ba84b100db04040a640498242086408e403980da03bc01c80491b2100e6001803900da022403c8c8a810f096412a406d800607da01cc00303ee2304005810701ce00e40198273019e059a01cc003020e03bc0738033048e09cc048806d010e00e2036c06d001d033e05880dd02be033a083c4db00063162082c25902f9034e0698213028103be00180e709b6386c62c809c81cf11e407380ef0b1a162c1b540ef83ee0934137826b011201e410a40e78a620f4423c804509b6102419c800303ee09ac04481c3055901ae0358174818b21240fb40bf876e0002044c471000101e67e1800080cf2c140734055820a04f2014c0ef006d009e083812b07b6042a00dc5511c350036006803504aa04f407d80f301ee0d9403a801b004e0d145bf4027801a00d409e80fb01ee2e1200dc00d006a04f407980f715390036114813c8017002c16480150035002e005801b000a0422005c02900163294062400b9bca))) (q (ReplayFast.packedGroup 5 0x8c05e8029000605d2003c5f50012002c00280019a82001c01b803102c20002004c009004d00360138017001e007c170800d0021005e0ba8015001f350400c40038066000a006c0c90005000600080028013000c0258571004100062b88000800b05fc00280250019001e00a8018800b0014004800f000e0aec066401382e60062007c173001a0054003800505760492003c009000a00340038147002e063c00a8193197600f2003c00f000e002a007c02d006d0026007800b001a00a401580090069003e0068005002605e4008801d001e009a00ec01d0032004c00881db0019004e0068015002602f400c84190146062a00ec0150019004e017800d803a0aec00680130129003600680050026044c027810c8027004c013800d0be200fa009c00d000a00e400980410226379409d8e1919360c1a009c00d186a1b8465683070dbe31a40098005008200ea01cc03900830aec00e4039801a11ac0028041023e00e2020c0410d56003201cc0950226043477f80a8803b00e4002801c801b00e4002800d003b015c00e400d801a00fe0028186807b1c34013400d802200f4030800d1b5a006201ec03d004e007c087403d827200f4233866718d2333436f8e170ca6002a01ec013000a38640c7403b9c32043201cc00d028e060400e4035804201ba015c02b1bb9000e001813880670b84383819d083a12141668f8700321224035403181b6061200bc0db032d002e00b800a805b03f4005402b8776002a014c1a30015008e0cd800a80130024018400f82ae003a010c00903ed00660c9800512890036002817b03390026001800d0012008c13d8019001a002401085a502d50066006800900420064029816a80330034004802a801b00342b78006801b0024010809d00d2017a004c029001208f411d800d004200641e1802d0066120c0598047080e0da2014c007004200a407e80a6805303fc003400980520114014823f0272096401a8153005a135c0ea800900b500d602680298472008401484b1006a096407f817d011e02ba01ac021005212c4006803500760f1401f81688053025c1088006801b00e4014825902fa0034004802101e603ec021803d0472015402481d6807b0034021802901f609640be8139004202dc12680591a6601d427e8062807300a412c803900a2093402c8d33005204e412c817d0072014402c807509fa003401e80ac80b303441d78058807b00f4003404982de0a5c02e4029801a00d40108019005201ec00340298b4a00d41e3804900520512024c23f047608f41c680338332029a006c039009200342d2802100ca05141e3801980660062032c0490072) (q (ReplayFast.packedGroup 1 0x40ba800f001602f2007c007004e006c65d400b801205d468b866f0e6e00546d480188013001c0048027033a063400f80108013004c0ce4003806e) (ReplayFast.packedGroup 0 0x5000e0034001819d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21629 : (runProg 6 (evenMask 217) (s21629,get4 s21629 0) p21629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h38 h64 h78 h87 h88 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21629 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z5649,Z1031,Z1031⟩,⟨(R u107 Z2228 107),(R Z7776 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3207 u128 128)⟩,⟨⟨Z188,Z4896,Z188,Z188⟩,⟨(R Z1304 u91 91),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 (R u107 Z2420 107) 109),Z3505⟩,⟨⟨(R u88 Z399 88),(R Z5068 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R Z7036 u64 64) u128 128),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30),(R (R (R (R Z1646 u16 16) u24 24) u28 28) u30 30)⟩,(R Z2650 u60 60),Z3817⟩,⟨⟨Z724,(R (R Z5286 u38 38) u102 102),Z724,Z724⟩,⟨Z2021,(R Z7379 u16 16),Z2021,Z2021⟩,Z2869,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4755 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1125 88),Z5772,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2269 107),(R (R Z7811 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3317⟩,⟨⟨Z247,Z4924,Z247,Z247⟩,⟨(R u92 Z1347 92),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u49 Z2503 49),Z3615⟩,⟨⟨Z483,(R (R (R Z5119 u38 38) u78 78) u102 102),Z483,Z483⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7184 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2694 49),Z3873⟩,⟨⟨Z811,Z5347,Z811,Z811⟩,⟨Z2067,(R Z7453 u30 30),Z2067,Z2067⟩,Z2963,Z4202⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4791 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5817 u38 38) u102 102),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u45 Z2309 45),Z3380⟩,⟨⟨Z309,Z4965,Z309,Z309⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u49 Z2525 49),Z3683⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1837,(R Z7293 u16 16),Z1837,Z1837⟩,Z2769,Z3984⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5473 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2098 u102 102),Z7517,(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2991,Z4450⟩⟩,⟨⟨⟨Z141,Z4862,Z141,Z141⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5859,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,Z2329,Z3456⟩,⟨⟨Z360,(R (R Z5030 u38 38) u102 102),Z360,Z360⟩,⟨(R u29 (R u27 Z1573 27) 29),Z6939,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,(R u113 Z2557 113),Z3759⟩,⟨⟨(R u92 Z608 92),(R (R Z5214 u38 38) u102 102),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1884,(R Z7327 u16 16),Z1884,Z1884⟩,Z2821,Z4072⟩,⟨⟨Z989,Z5612,Z989,Z989⟩,⟨Z2180,(R (R Z7611 u64 64) u128 128),Z2180,Z2180⟩,Z3105,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z5756,Z1042,Z1042⟩,⟨(R u107 Z2235 107),(R Z7783 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z193,(R Z4904 u78 78),Z193,Z193⟩,⟨Z1315,(R Z6722 u30 30),Z1315,Z1315⟩,(R Z2457 u16 16),Z3519⟩,⟨⟨(R u65 Z434 65),(R Z5078 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1651 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R u124 Z2662 124),Z3825⟩,⟨⟨(R Z749 u16 16),Z5296,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2044,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2044,Z2044⟩,(R u88 Z2876 88),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4761 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),Z5778,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u107 Z2273 107),(R (R Z7839 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3324⟩,⟨⟨Z268,Z4932,Z268,Z268⟩,⟨Z1351,Z6795,Z1351,Z1351⟩,(R u113 Z2508 113),Z3619⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5149 u38 38) u78 78) u102 102),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1755,Z7210,Z1755,Z1755⟩,(R u113 Z2714 113),Z3878⟩,⟨⟨Z822,Z5376,Z822,Z822⟩,⟨(R Z2072 u38 38),(R Z7457 u30 30),(R Z2072 u38 38),(R Z2072 u38 38)⟩,(R Z2972 u60 60),Z4232⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5823 u38 38) u102 102),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u109 Z2313 109),Z3390⟩,⟨⟨Z328,Z4989,Z328,Z328⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6892 u30 30),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u49 Z2529 49),Z3696⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5176 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1856,(R Z7300 u16 16),Z1856,Z1856⟩,(R Z2781 u102 102),Z4025⟩,⟨⟨Z906,(R (R Z5481 u38 38) u102 102),Z906,Z906⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7537 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 (R u27 Z3018 27) 43),(R (R Z4557 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,Z4867,Z158,Z158⟩,⟨(R u88 Z1242 88),Z5868,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u45 Z2335 45),Z3463⟩,⟨⟨(R u88 Z382 88),(R (R Z5035 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u27 Z1579 27),(R (R Z6991 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u49 Z2588 49),Z3763⟩,⟨⟨Z618,Z5242,Z618,Z618⟩,⟨Z1888,(R Z7345 u16 16),Z1888,Z1888⟩,(R u87 Z2828 87),(R (R Z4092 u38 38) u102 102)⟩,⟨⟨Z1005,(R (R Z5617 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2203,(R Z7699 u30 30),Z2203,Z2203⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4624 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4744,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5761 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u107 Z2241 107),(R Z7788 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3237⟩,⟨⟨(R u1 Z206 1),(R Z4912 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6755 u30 30),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,Z2479,Z3572⟩,⟨⟨Z459,(R Z5084 u78 78),Z459,Z459⟩,⟨(R u92 (R u88 Z1662 88) 92),(R Z7138 u30 30),(R u92 (R u88 Z1662 88) 92),(R u92 (R u88 Z1662 88) 92)⟩,(R u124 Z2669 124),Z3830⟩,⟨⟨Z772,Z5305,Z772,Z772⟩,⟨Z2049,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2049,Z2049⟩,(R Z2887 u128 128),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4766 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1137 88),Z5784,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u107 Z2277 107),Z3352⟩,⟨⟨(R Z273 u38 38),Z4939,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R u27 Z1385 27) u28 28),(R Z6830 u30 30),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,(R u113 Z2513 113),Z3635⟩,⟨⟨(R Z510 u78 78),(R Z5153 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1780 u102 102),(R Z7260 u30 30),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2726 113),Z3882⟩,⟨⟨(R Z827 u78 78),Z5381,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z2083,(R (R Z7467 u64 64) u128 128),Z2083,Z2083⟩,Z2978,Z4248⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5828 u38 38) u102 102),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,(R u109 Z2320 109),Z3417⟩,⟨⟨(R u87 Z336 87),Z5014,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1560,(R Z6918 u16 16),Z1560,Z1560⟩,(R u113 Z2549 113),Z3713⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5185 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1869,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1869,Z1869⟩,(R Z2786 u102 102),Z4042⟩,⟨⟨Z930,(R (R Z5487 u38 38) u102 102),Z930,Z930⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u107 Z3033 107) 124),Z4572⟩⟩,⟨⟨⟨Z162,(R (R Z4878 u38 38) u102 102),Z162,Z162⟩,⟨(R u88 Z1247 88),(R Z6261 u16 16),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u109 Z2358 109),Z3488⟩,⟨⟨(R u88 Z389 88),Z5050,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1588 29),(R Z7004 u30 30),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨(R u109 Z657 109),Z5268,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1930 109),(R (R Z7364 u16 16) u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2840,Z4104⟩,⟨⟨(R u88 Z1021 88),(R (R Z5628 u38 38) u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u43 Z2212 43),(R (R Z7722 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3143 109),(R (R Z4644 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5766 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u43 Z2246 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z227 65),(R Z4916 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z6770 u16 16) u30 30),Z1342,Z1342⟩,(R Z2485 u128 128),Z3591⟩,⟨⟨Z472,(R Z5093 u78 78),Z472,Z472⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7151 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 Z2674 124),Z3854⟩,⟨⟨Z776,Z5312,Z776,Z776⟩,⟨Z2057,(R (R Z7410 u64 64) u128 128),Z2057,Z2057⟩,Z2942,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4776 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5790 u38 38) u102 102),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u45 Z2300 45),Z3372⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4953,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z6849 u30 30),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 Z2518 113),Z3654⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5164 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u107 Z1818 107),(R (R Z7282 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2749,Z3974⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5435 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2094,(R (R Z7478 u64 64) u128 128),Z2094,Z2094⟩,(R u124 Z2986 124),(R (R Z4340 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5834 u38 38) u102 102),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u109 Z2325 109),Z3439⟩,⟨⟨Z348,Z5019,Z348,Z348⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6928 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u113 Z2553 113),Z3733⟩,⟨⟨(R u92 Z599 92),(R Z5192 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1877,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1877,Z1877⟩,(R Z2810 u23 23),Z4054⟩,⟨⟨Z934,Z5502,Z934,Z934⟩,⟨Z2155,(R Z7600 u30 30),Z2155,Z2155⟩,(R u124 (R u92 Z3093 92) 124),Z4584⟩⟩,⟨⟨⟨Z178,Z4889,Z178,Z178⟩,⟨(R u29 (R u27 Z1266 27) 29),(R (R Z6348 u64 64) u128 128),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,(R u45 (R u43 Z2394 43) 45),Z3496⟩,⟨⟨Z394,(R Z5057 u78 78),Z394,Z394⟩,⟨Z1608,(R (R Z7015 u64 64) u128 128),Z1608,Z1608⟩,Z2626,Z3800⟩,⟨⟨(R Z693 u16 16),Z5272,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2008,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2008,Z2008⟩,Z2852,Z4117⟩,⟨⟨(R u92 (R u88 Z1026 88) 92),Z5642,(R u92 (R u88 Z1026 88) 92),(R u92 (R u88 Z1026 88) 92)⟩,⟨(R u43 Z2222 43),(R Z7770 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3182 u30 30) u64 64),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u88 Z1032 88) 92),Z5652,(R u92 (R u88 Z1032 88) 92),(R u92 (R u88 Z1032 88) 92)⟩,⟨(R u107 Z2229 107),(R Z7777 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3208 u128 128)⟩,⟨⟨Z189,Z4897,Z189,Z189⟩,⟨(R Z1305 u93 93),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3506⟩,⟨⟨Z401,(R Z5069 u78 78),Z401,Z401⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z7044 u30 30),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,Z2651,Z3818⟩,⟨⟨(R Z746 u16 16),(R (R Z5288 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2032,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2032,Z2032⟩,(R u88 Z2870 88),(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4758 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z5774,Z1126,Z1126⟩,⟨(R u107 Z2270 107),(R (R Z7814 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3318⟩,⟨⟨Z249,Z4927,Z249,Z249⟩,⟨(R u92 Z1348 92),(R Z6784 u30 30),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u49 Z2505 49),Z3616⟩,⟨⟨Z500,(R Z5122 u78 78),Z500,Z500⟩,⟨Z1731,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨Z812,Z5351,Z812,Z812⟩,⟨Z2068,(R Z7454 u30 30),Z2068,Z2068⟩,Z2965,Z4216⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5818 u38 38) u102 102),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u45 Z2310 45),Z3384⟩,⟨⟨(R Z323 u23 23),Z4981,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u92 (R Z1460 u91 91) 92),(R (R Z6862 u64 64) u128 128),(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,(R u49 Z2526 49),Z3684⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1849,(R Z7294 u16 16),Z1849,Z1849⟩,Z2771,Z4000⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5475,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2099 u102 102),(R Z7531 u30 30),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2997,Z4452⟩⟩,⟨⟨⟨Z146,Z4863,Z146,Z146⟩,⟨(R u88 Z1239 88),Z5862,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u45 Z2330 45),Z3458⟩,⟨⟨Z366,(R (R Z5031 u38 38) u102 102),Z366,Z366⟩,⟨(R u29 Z1575 29),(R Z6950 u30 30),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2558 113),Z3760⟩,⟨⟨(R u92 Z610 92),Z5221,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1885,(R Z7328 u16 16),Z1885,Z1885⟩,(R u87 Z2822 87),Z4082⟩,⟨⟨Z992,Z5613,Z992,Z992⟩,⟨Z2199,(R (R Z7622 u64 64) u128 128),Z2199,Z2199⟩,(R u45 Z3108 45),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4733 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1065 u23 23),Z5757,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2238 107),(R Z7784 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z194,(R Z4906 u78 78),Z194,Z194⟩,⟨Z1316,Z6724,Z1316,Z1316⟩,(R (R Z2458 u16 16) u64 64),Z3521⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5080 u38 38) u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1652 92),(R Z7073 u30 30),(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u124 Z2663 124),Z3826⟩,⟨⟨Z750,Z5298,Z750,Z750⟩,⟨Z2046,(R Z7388 u16 16),Z2046,Z2046⟩,(R u88 Z2879 88),(R (R (R Z4158 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4762 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),Z5779,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7842 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3328⟩,⟨⟨(R Z269 u38 38),Z4933,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1353,(R Z6797 u30 30),Z1353,Z1353⟩,(R u113 Z2509 113),Z3620⟩,⟨⟨(R Z507 u78 78),(R Z5150 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1756 u38 38),(R (R Z7226 u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2718 113),Z3879⟩,⟨⟨Z823,Z5377,Z823,Z823⟩,⟨Z2080,(R Z7458 u30 30),Z2080,Z2080⟩,(R u124 Z2973 124),Z4236⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4812,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5824 u38 38) u102 102),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u109 Z2315 109),Z3399⟩,⟨⟨Z330,Z4990,Z330,Z330⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z6901 u16 16),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,(R u49 Z2530 49),Z3707⟩,⟨⟨(R Z587 u16 16),(R Z5178 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1862,(R Z7301 u16 16),Z1862,Z1862⟩,(R Z2783 u102 102),Z4027⟩,⟨⟨Z907,(R (R Z5482 u38 38) u102 102),Z907,Z907⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u43 (R u27 Z3019 27) 43),(R (R Z4558 u38 38) u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z4868 u38 38) u102 102),Z159,Z159⟩,⟨(R u88 Z1243 88),Z5871,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u45 Z2336 45),Z3464⟩,⟨⟨Z384,Z5046,Z384,Z384⟩,⟨Z1582,(R Z7001 u30 30),Z1582,Z1582⟩,(R u113 Z2602 113),Z3764⟩,⟨⟨(R u45 Z622 45),Z5243,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1889,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1889,Z1889⟩,Z2830,Z4098⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z5625 u38 38) u102 102),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z2204,(R Z7703 u30 30),Z2204,Z2204⟩,(R u109 Z3134 109),(R (R Z4626 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5762 u38 38) u102 102),Z1101,Z1101⟩,⟨Z2242,(R Z7789 u30 30),Z2242,Z2242⟩,Z3248⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1334 92),(R Z6764 u16 16),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R Z2482 u128 128),Z3574⟩,⟨⟨Z460,(R Z5086 u78 78),Z460,Z460⟩,⟨(R u92 Z1663 92),(R Z7140 u30 30),(R u92 Z1663 92),(R u92 Z1663 92)⟩,(R u124 Z2671 124),Z3833⟩,⟨⟨Z773,Z5306,Z773,Z773⟩,⟨Z2054,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2054,Z2054⟩,(R u49 Z2902 49),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4767 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,Z5785,Z1138,Z1138⟩,(R u124 (R u107 Z2278 107) 124),Z3353⟩,⟨⟨(R Z294 u78 78),Z4942,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1450 92),Z6834,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u113 Z2515 113),Z3637⟩,⟨⟨(R Z511 u78 78),(R Z5155 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1782 u102 102),(R Z7263 u30 30),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2734,Z3883⟩,⟨⟨Z828,Z5384,Z828,Z828⟩,⟨Z2084,Z7468,Z2084,Z2084⟩,(R u124 Z2983 124),Z4252⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5830 u38 38) u102 102),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u109 Z2322 109),Z3432⟩,⟨⟨(R u87 Z340 87),Z5015,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1563,(R (R Z6923 u16 16) u30 30),Z1563,Z1563⟩,(R u113 Z2550 113),Z3715⟩,⟨⟨Z592,(R Z5186 u78 78),Z592,Z592⟩,⟨Z1873,(R Z7307 u16 16),Z1873,Z1873⟩,Z2787,Z4048⟩,⟨⟨Z931,Z5493,Z931,Z931⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7597 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3037 107),Z4574⟩⟩,⟨⟨⟨Z163,(R (R Z4879 u38 38) u102 102),Z163,Z163⟩,⟨(R u88 Z1253 88),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u109 Z2361 109),Z3489⟩,⟨⟨(R u88 Z391 88),Z5052,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1591 27),(R Z7005 u30 30),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2613 113),Z3794⟩,⟨⟨(R u109 Z659 109),(R (R Z5269 u38 38) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1931 109),(R (R Z7365 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2841,Z4106⟩,⟨⟨(R u88 Z1022 88),(R (R Z5630 u38 38) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u43 Z2213 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3145 109),(R (R Z4646 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4751 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1122 88),(R (R Z5767 u38 38) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u43 Z2247 43),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z237 65),(R Z4917 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1344 92),(R Z6773 u16 16),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R Z2486 u128 128),Z3595⟩,⟨⟨Z475,(R (R (R Z5094 u38 38) u78 78) u102 102),Z475,Z475⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7175 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2677,Z3861⟩,⟨⟨Z808,(R (R Z5319 u38 38) u102 102),Z808,Z808⟩,⟨Z2058,(R Z7414 u30 30),Z2058,Z2058⟩,Z2946,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5791 u38 38) u102 102),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u45 Z2301 45),Z3373⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4958 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6850 u30 30),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2521 113),Z3660⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u107 Z1819 107),(R (R Z7286 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2757 u38 38),Z3976⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5438,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2095,(R (R Z7482 u64 64) u128 128),Z2095,Z2095⟩,(R u124 Z2987 124),Z4432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5837 u38 38) u102 102),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,(R u109 Z2326 109),Z3451⟩,⟨⟨Z353,Z5020,Z353,Z353⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6930 u16 16),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u113 Z2554 113),Z3735⟩,⟨⟨Z602,Z5198,Z602,Z602⟩,⟨Z1879,(R Z7321 u16 16),Z1879,Z1879⟩,(R Z2813 u23 23),Z4056⟩,⟨⟨(R u27 Z945 27),Z5608,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2175,(R Z7601 u30 30),Z2175,Z2175⟩,(R u124 (R u92 Z3094 92) 124),Z4586⟩⟩,⟨⟨⟨Z183,Z4892,Z183,Z183⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z6446 u64 64) u128 128),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R u45 (R u43 Z2395 43) 45),Z3498⟩,⟨⟨(R u88 Z395 88),(R Z5060 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u87 Z1618 87),(R (R Z7026 u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2628,Z3810⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5273,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2017,(R Z7371 u16 16),Z2017,Z2017⟩,(R (R Z2864 u24 24) u64 64),Z4119⟩,⟨⟨(R u88 Z1027 88),Z5643,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u43 Z2223 43),(R Z7771 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3202,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u88 Z1033 88) 92),(R (R Z5753 u38 38) u102 102),(R u92 (R u88 Z1033 88) 92),(R u92 (R u88 Z1033 88) 92)⟩,⟨(R u107 Z2230 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3210 u128 128)⟩,⟨⟨Z190,Z4899,Z190,Z190⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z6710 u64 64) u128 128),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,Z2435,Z3510⟩,⟨⟨(R u1 Z414 1),(R Z5071 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z7053 u16 16),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R Z2652 u60 60),Z3821⟩,⟨⟨(R Z747 u16 16),(R (R Z5290 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2041,(R Z7383 u16 16),Z2041,Z2041⟩,Z2872,(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4759 u78 78),Z35,Z35⟩,⟨Z1127,Z5775,Z1127,Z1127⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7817 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3321⟩,⟨⟨Z258,(R (R Z4929 u38 38) u102 102),Z258,Z258⟩,⟨(R u92 Z1349 92),Z6786,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u113 Z2506 113),Z3617⟩,⟨⟨Z501,(R Z5123 u78 78),Z501,Z501⟩,⟨(R Z1753 u38 38),(R Z7193 u30 30),(R Z1753 u38 38),(R Z1753 u38 38)⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨Z813,Z5373,Z813,Z813⟩,⟨Z2069,(R Z7455 u30 30),Z2069,Z2069⟩,(R Z2968 u60 60),Z4220⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4805 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5819 u38 38) u102 102),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u45 Z2311 45),Z3385⟩,⟨⟨(R Z325 u23 23),(R (R Z4983 u38 38) u102 102),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u29 Z1477 29),Z6869,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2527 49),Z3688⟩,⟨⟨(R Z559 u91 91),(R (R (R Z5171 u38 38) u78 78) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1850,(R (R Z7298 u16 16) u30 30),Z1850,Z1850⟩,Z2775,Z4010⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨Z2100,(R Z7532 u30 30),Z2100,Z2100⟩,Z2999,Z4468⟩⟩,⟨⟨⟨Z147,Z4864,Z147,Z147⟩,⟨(R u88 Z1240 88),Z5864,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u45 Z2332 45),Z3460⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5032 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1576 29),(R (R Z6958 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u49 Z2576 49),Z3761⟩,⟨⟨(R u92 Z611 92),Z5237,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1886,(R Z7330 u16 16),Z1886,Z1886⟩,(R u87 Z2823 87),Z4084⟩,⟨⟨Z993,Z5615,Z993,Z993⟩,⟨Z2201,(R (R Z7632 u64 64) u128 128),Z2201,Z2201⟩,(R u45 (R u29 Z3115 29) 45),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1071 87),Z5759,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z2239 107),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z4908 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R Z6732 u16 16),Z1317,Z1317⟩,(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨⟨(R u65 Z440 65),(R Z5082 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R u88 Z1656 88) 92),(R Z7086 u30 30),(R u92 (R u88 Z1656 88) 92),(R u92 (R u88 Z1656 88) 92)⟩,(R u124 Z2665 124),Z3828⟩,⟨⟨Z756,Z5301,Z756,Z756⟩,⟨Z2047,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2047,Z2047⟩,(R u88 Z2882 88),(R (R (R Z4160 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4763 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1135 88),Z5781,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u107 Z2275 107),(R (R Z7851 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3339⟩,⟨⟨(R Z270 u38 38),Z4935,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u27 Z1371 27),(R (R Z6805 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u113 Z2510 113),Z3632⟩,⟨⟨(R Z508 u78 78),(R Z5151 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1771,(R Z7239 u30 30),Z1771,Z1771⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨(R Z824 u78 78),Z5378,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2081,(R Z7459 u30 30),Z2081,Z2081⟩,(R u124 Z2975 124),Z4240⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),(R (R Z5826 u38 38) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2316 109),Z3403⟩,⟨⟨(R u87 Z334 87),Z5012,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1556,(R (R Z6916 u64 64) u128 128),Z1556,Z1556⟩,(R u49 Z2531 49),Z3708⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5179 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1863,(R Z7303 u16 16),Z1863,Z1863⟩,(R Z2784 u102 102),Z4032⟩,⟨⟨Z908,(R (R Z5484 u38 38) u102 102),Z908,Z908⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7545 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R u107 Z3028 107) 124),(R (R Z4560 u38 38) u102 102)⟩⟩,⟨⟨⟨Z160,Z4870,Z160,Z160⟩,⟨(R u88 Z1244 88),(R Z6066 u30 30),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u45 Z2339 45),Z3465⟩,⟨⟨(R u88 Z385 88),Z5047,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z7002 u30 30),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,(R u113 Z2603 113),Z3765⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5245,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u45 Z1905 45),(R (R Z7362 u16 16) u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u87 Z2831 87),Z4100⟩,⟨⟨(R u88 Z1016 88),(R (R Z5626 u38 38) u102 102),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2205,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2205,Z2205⟩,(R u109 Z3137 109),(R (R Z4628 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,(R (R Z5763 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u43 Z2243 43),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3252⟩,⟨⟨(R u65 Z225 65),(R Z4914 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1335 92),(R Z6765 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2483,Z3579⟩,⟨⟨Z470,(R Z5087 u78 78),Z470,Z470⟩,⟨(R u88 Z1665 88),(R Z7141 u30 30),(R u88 Z1665 88),(R u88 Z1665 88)⟩,(R u124 Z2672 124),Z3842⟩,⟨⟨Z774,Z5308,Z774,Z774⟩,⟨Z2055,(R Z7402 u30 30),Z2055,Z2055⟩,Z2916,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5788,Z1140,Z1140⟩,(R u45 Z2298 45),Z3357⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4946,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u92 Z1451 92),(R (R Z6838 u64 64) u128 128),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u113 Z2516 113),Z3639⟩,⟨⟨Z512,(R Z5156 u78 78),Z512,Z512⟩,⟨(R u43 Z1789 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2736,Z3885⟩,⟨⟨(R Z829 u78 78),(R (R Z5396 u38 38) u102 102),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2092,Z7474,Z2092,Z2092⟩,(R u124 Z2984 124),Z4280⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5831 u38 38) u102 102),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u109 Z2323 109),Z3433⟩,⟨⟨(R u87 Z343 87),Z5016,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z6925 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R u92 Z594 92),(R Z5188 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1875,(R (R Z7311 u16 16) u30 30),Z1875,Z1875⟩,Z2789,(R Z4050 u78 78)⟩,⟨⟨Z932,Z5494,Z932,Z932⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7598 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107),Z4576⟩⟩,⟨⟨⟨Z164,(R (R Z4881 u38 38) u102 102),Z164,Z164⟩,⟨Z1254,(R Z6314 u30 30),Z1254,Z1254⟩,(R u45 (R u43 Z2383 43) 45),Z3491⟩,⟨⟨Z392,Z5053,Z392,Z392⟩,⟨(R u87 Z1606 87),(R Z7006 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2616 113),Z3795⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5270,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1996,(R (R Z7366 u16 16) u30 30),Z1996,Z1996⟩,Z2843,Z4108⟩,⟨⟨(R u92 Z1024 92),(R (R Z5631 u38 38) u102 102),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u43 Z2214 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3158,(R (R Z4648 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4752 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1123 88),Z5769,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u43 Z2249 43),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z4919 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1345 92),(R Z6774 u16 16),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u49 Z2495 49),Z3613⟩,⟨⟨Z477,(R Z5101 u78 78),Z477,Z477⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7179 u16 16) u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2682 49),Z3866⟩,⟨⟨Z809,Z5342,Z809,Z809⟩,⟨Z2059,(R Z7435 u30 30),Z2059,Z2059⟩,Z2952,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5792 u38 38) u102 102),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R u45 Z2306 45),Z3375⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4960,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z6851 u30 30),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,Z2522,Z3670⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1827 107),(R (R Z7289 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2759 u38 38),(R Z3978 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2096 u102 102),(R (R Z7488 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u124 Z2988 124),(R (R Z4440 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4860 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5845,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,(R u109 Z2327 109),Z3452⟩,⟨⟨Z354,Z5023,Z354,Z354⟩,⟨(R Z1571 u78 78),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2555 113),Z3756⟩,⟨⟨(R u92 Z603 92),Z5203,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1880,(R (R Z7323 u16 16) u30 30),Z1880,Z1880⟩,Z2815,Z4060⟩,⟨⟨(R Z959 u23 23),(R (R Z5609 u38 38) u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2177,(R Z7602 u30 30),Z2177,Z2177⟩,(R u124 (R u92 Z3098 92) 124),Z4588⟩⟩,⟨⟨⟨Z185,Z4893,Z185,Z185⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R Z6448 u64 64) u128 128),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,(R u109 (R u107 Z2409 107) 109),Z3500⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z7030 u64 64) u128 128),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,Z2647,Z3811⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5275,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2018,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2018,Z2018⟩,(R (R Z2865 u24 24) u64 64),Z4120⟩,⟨⟨(R u88 Z1028 88),Z5645,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u43 Z2224 43),(R Z7772 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3205 u128 128),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4720,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),Z5755,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z2234 107),(R Z7782 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩,⟨⟨Z192,Z4903,Z192,Z192⟩,⟨Z1307,(R Z6715 u16 16),Z1307,Z1307⟩,(R Z2456 u64 64),Z3517⟩,⟨⟨Z429,(R Z5075 u78 78),Z429,Z429⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z7054 u16 16),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,(R u124 Z2659 124),Z3823⟩,⟨⟨(R Z748 u16 16),(R (R Z5291 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2043,(R Z7384 u16 16),Z2043,Z2043⟩,(R u88 Z2873 88),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1132 88),Z5777,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u107 Z2272 107),Z7819,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩,⟨⟨Z261,Z4931,Z261,Z261⟩,⟨Z1350,(R (R Z6792 u64 64) u128 128),Z1350,Z1350⟩,(R u113 Z2507 113),Z3618⟩,⟨⟨Z505,(R Z5126 u78 78),Z505,Z505⟩,⟨(R Z1754 u38 38),(R (R Z7201 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨Z821,(R (R Z5374 u38 38) u102 102),Z821,Z821⟩,⟨(R Z2071 u38 38),(R Z7456 u30 30),(R Z2071 u38 38),(R Z2071 u38 38)⟩,(R Z2970 u60 60),(R (R Z4224 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5821 u38 38) u102 102),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u45 Z2312 45),Z3388⟩,⟨⟨(R Z326 u23 23),Z4986,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z6873 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u49 Z2528 49),Z3691⟩,⟨⟨Z565,(R Z5173 u78 78),Z565,Z565⟩,⟨Z1853,(R Z7299 u16 16),Z1853,Z1853⟩,Z2778,(R (R Z4020 u38 38) u102 102)⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨(R Z2101 u102 102),(R Z7534 u30 30),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u43 Z3011 43),Z4556⟩⟩,⟨⟨⟨Z149,Z4866,Z149,Z149⟩,⟨(R u88 Z1241 88),Z5865,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u45 Z2333 45),Z3462⟩,⟨⟨Z380,(R (R Z5034 u38 38) u102 102),Z380,Z380⟩,⟨(R u27 Z1578 27),(R Z6962 u30 30),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u49 Z2579 49),Z3762⟩,⟨⟨Z613,(R (R Z5239 u38 38) u102 102),Z613,Z613⟩,⟨Z1887,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1887,Z1887⟩,Z2827,Z4088⟩,⟨⟨Z999,Z5616,Z999,Z999⟩,⟨Z2202,(R Z7697 u30 30),Z2202,Z2202⟩,(R u45 Z3117 45),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4743 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1093 u93 93),Z5760,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z2240 107),(R Z7787 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z200 1),(R Z4911 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1327,Z6750,Z1327,Z1327⟩,(R (R Z2460 u16 16) u64 64),Z3566⟩,⟨⟨Z455,(R Z5083 u78 78),Z455,Z455⟩,⟨(R u92 Z1657 92),(R Z7098 u30 30),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u124 Z2668 124),Z3829⟩,⟨⟨Z758,Z5303,Z758,Z758⟩,⟨Z2048,(R Z7393 u16 16),Z2048,Z2048⟩,(R u88 Z2885 88),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4764 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1136 88),Z5782,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u124 (R u107 Z2276 107) 124),Z3351⟩,⟨⟨(R Z272 u38 38),Z4936,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u27 Z1383 27) u28 28),(R Z6809 u30 30),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,(R u113 Z2511 113),Z3633⟩,⟨⟨Z509,(R Z5152 u78 78),Z509,Z509⟩,⟨Z1772,(R (R Z7247 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2725 113),Z3881⟩,⟨⟨(R Z826 u78 78),Z5380,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2082,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2082,Z2082⟩,(R u124 Z2976 124),Z4246⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4830 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5827 u38 38) u102 102),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u109 Z2317 109),Z3415⟩,⟨⟨Z335,(R (R Z5013 u38 38) u102 102),Z335,Z335⟩,⟨Z1558,(R Z6917 u16 16),Z1558,Z1558⟩,(R u49 Z2532 49),Z3710⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5182 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1866,(R Z7304 u16 16),Z1866,Z1866⟩,(R Z2785 u102 102),Z4036⟩,⟨⟨Z929,(R (R Z5486 u38 38) u102 102),Z929,Z929⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7552,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u124 (R u107 Z3031 107) 124),Z4568⟩⟩,⟨⟨⟨Z161,(R (R Z4876 u38 38) u102 102),Z161,Z161⟩,⟨(R u88 Z1246 88),(R (R Z6100 u64 64) u128 128),(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u109 Z2356 109),Z3467⟩,⟨⟨(R u88 Z387 88),Z5049,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z7003 u30 30),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,(R u113 Z2604 113),Z3769⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5246,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1913 u38 38),(R (R Z7363 u16 16) u30 30),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u87 Z2833 87),Z4102⟩,⟨⟨(R u92 (R u88 Z1020 88) 92),(R (R Z5627 u38 38) u102 102),(R u92 (R u88 Z1020 88) 92),(R u92 (R u88 Z1020 88) 92)⟩,⟨Z2206,(R (R Z7711 u64 64) u128 128),Z2206,Z2206⟩,(R u109 Z3139 109),(R (R Z4632 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R Z5764 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u43 Z2244 43),(R Z7791 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z4915 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z6766 u16 16),Z1341,Z1341⟩,(R Z2484 u128 128),Z3589⟩,⟨⟨Z471,(R Z5089 u78 78),Z471,Z471⟩,⟨(R u92 (R u88 Z1668 88) 92),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u92 (R u88 Z1668 88) 92),(R u92 (R u88 Z1668 88) 92)⟩,Z2673,Z3847⟩,⟨⟨Z775,Z5309,Z775,Z775⟩,⟨Z2056,Z7405,Z2056,Z2056⟩,(R u113 Z2928 113),(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z5789 u38 38) u102 102),Z1146,Z1146⟩,(R u45 Z2299 45),Z3359⟩,⟨⟨(R Z296 u102 102),Z4951,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z6848 u30 30),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,(R u113 Z2517 113),Z3641⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),(R (R Z7271 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2745,Z3886⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5434,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2093,Z7475,Z2093,Z2093⟩,(R u124 Z2985 124),Z4296⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4834,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5833 u38 38) u102 102),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,(R u109 Z2324 109),Z3434⟩,⟨⟨(R u87 Z346 87),Z5017,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6927 u16 16),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u113 Z2552 113),Z3719⟩,⟨⟨(R u92 Z597 92),(R Z5189 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1876,(R Z7316 u16 16),Z1876,Z1876⟩,Z2795,(R Z4052 u78 78)⟩,⟨⟨Z933,Z5498,Z933,Z933⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7599 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 (R u92 Z3087 92) 124),Z4582⟩⟩,⟨⟨⟨Z172,(R (R Z4882 u38 38) u102 102),Z172,Z172⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z6346 u64 64) u128 128),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u45 (R u43 Z2393 43) 45),Z3495⟩,⟨⟨(R u88 Z393 88),Z5056,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u87 Z1607 87),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2617 113),Z3799⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5271,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2006,(R (R Z7368 u16 16) u30 30),Z2006,Z2006⟩,Z2846,Z4116⟩,⟨⟨Z1025,Z5634,Z1025,Z1025⟩,⟨(R u43 Z2216 43),(R Z7769 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3181 u30 30) u64 64),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4753 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1124 88),Z5770,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u43 Z2251 43),(R (R Z7802 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3263⟩,⟨⟨Z244,(R Z4920 u78 78),Z244,Z244⟩,⟨(R u92 Z1346 92),(R Z6775 u16 16),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u49 Z2496 49),Z3614⟩,⟨⟨Z478,(R Z5117 u78 78),Z478,Z478⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7180 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨Z810,(R (R Z5344 u38 38) u102 102),Z810,Z810⟩,⟨Z2066,(R (R Z7443 u64 64) u128 128),Z2066,Z2066⟩,Z2956,Z4190⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5795 u38 38) u102 102),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u45 Z2308 45),Z3378⟩,⟨⟨Z300,Z4961,Z300,Z300⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z6854 u30 30),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,(R u49 Z2523 49),Z3680⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1833,(R (R Z7292 u64 64) u128 128),Z1833,Z1833⟩,Z2762,(R Z3980 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5465 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2097 u102 102),(R Z7492 u30 30),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2989,Z4446⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5856,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,(R u109 Z2328 109),Z3454⟩,⟨⟨Z357,(R (R Z5029 u38 38) u102 102),Z357,Z357⟩,⟨Z1572,(R Z6937 u30 30),Z1572,Z1572⟩,(R u113 Z2556 113),Z3758⟩,⟨⟨(R u92 Z605 92),Z5209,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1882,(R Z7325 u16 16),Z1882,Z1882⟩,Z2818,Z4070⟩,⟨⟨(R Z986 u91 91),Z5611,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2178,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2178,Z2178⟩,(R (R u124 Z3099 124) u128 128),(R (R Z4592 u38 38) u102 102)⟩⟩,⟨⟨⟨Z187,Z4894,Z187,Z187⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R Z6530 u64 64) u128 128),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3501⟩,⟨⟨(R u88 Z398 88),(R Z5067 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1625,(R (R Z7033 u64 64) u128 128),Z1625,Z1625⟩,(R Z2649 u60 60),Z3816⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5276,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2020,(R Z7378 u16 16),Z2020,Z2020⟩,Z2867,(R Z4122 u78 78)⟩,⟨⟨(R u92 Z1029 92),Z5646,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u43 Z2225 43),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3206 u128 128),Z4692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21629 ok21629)
