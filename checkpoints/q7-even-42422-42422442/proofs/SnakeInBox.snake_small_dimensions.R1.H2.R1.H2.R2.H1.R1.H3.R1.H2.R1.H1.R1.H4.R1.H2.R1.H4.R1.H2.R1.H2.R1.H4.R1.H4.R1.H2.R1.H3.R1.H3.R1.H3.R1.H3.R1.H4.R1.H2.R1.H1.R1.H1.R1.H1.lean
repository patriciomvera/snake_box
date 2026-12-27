import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 116561118134336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 94905178124558541550600218) (lf 1152998479547695112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 140753058971686) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 1144016568389681180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200686117047) (lf 1044916486805815308) (lf 140200686117047) (lf 140200686117047)) (node (lf 69826438094895) (lf 1071984266475061296) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600770206283894702214) (lf 1135012670153392192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 7527082324569524437036) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710789) (lf 747675607495917582) (lf 59928551710789) (lf 59928551710789)) (node (lf 3080308) (lf 140753462165614) (lf 3080308) (lf 3080308))) (node (node (lf 3691241495) (lf 94568603549726) (lf 3691241495) (lf 3691241495)) (node (lf 133603213631667) (lf 950340894631034892) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070630109332) (lf 1153052356423565332) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 819741997224149020) (lf 127005875364007) (lf 127005875364007)) (node (lf 33539064504365) (lf 738665112927502344) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 882798990016872490) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 7084306415907579953182) (lf 33538393350181) (lf 33538393350181)) (node (lf 9371810785588751483038) (lf 6567806579146423091212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 202317522370640) (lf 140753059070002) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 7527136368864564609070) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713499443340) (lf 1044942875219492878) (lf 112713499443340) (lf 112713499443340)) (lf 9372081034555501134010)) (node (node (lf 12550627467) (lf 105564391079976) (lf 12550627467) (lf 12550627467)) (node (lf 64325524299797) (lf 950357388916310052) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023623) (lf 7674638258362913259556) (lf 2023623) (lf 2023623)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 918828887084204060) (lf 128104447402149) (lf 128104447402149)) (node (lf 95509714830349899919687724) (lf 1153018270757289992) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9076870068535266164902) (lf 140753059004458) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 9371783745845017919518) (lf 96768634470564) (lf 96768634470564)) (node (lf 1663171) (lf 9002803818478277361676) (lf 1663171) (lf 1663171)) (node (lf 7852433461) (lf 134155988795452) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559501) (lf 6862900443329807499280) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362477609) (lf 9371810779537410097204) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416623758) (lf 1153012774004375572) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2089087)) (node (node (lf 104464276209814) (lf 98967723868206) (lf 104464276209814) (lf 104464276209814)) (node (lf 11437260579116744491030) (lf 96762593771568) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056347) (lf 140748494700580) (lf 2056347) (lf 2056347)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 15637749897) (lf 927840484519739420) (lf 15637749897) (lf 15637749897)) (node (lf 69823216705591) (lf 1153035862943596552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126030764498567338) (lf 1098975073886765104) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 87420906365067) (lf 116561319460892) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810471) (lf 6862999535715749363752) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399685) (lf 1044949472155140108) (lf 5436399685) (lf 5436399685)) (node (lf 974963) (lf 936856481880997956) (lf 974963) (lf 974963))) (node (node (lf 46731190509587) (lf 9298023783451228373008) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 9371810782835944980538) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912791199888) (lf 936830091722719252) (lf 114912791199888) (lf 114912791199888)) (lf 1153061708850118846)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 12282405033) (lf 116011630952516) (lf 12282405033) (lf 12282405033)) (node (lf 17181638864) (lf 140748495093796) (lf 17181638864) (lf 17181638864)) (lf 3506487)))) (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 102816351084699) (lf 1044913188002447368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 7010555475006696325162) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1135012667535654940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105015911309487) (lf 6493992581253686394892) (lf 105015911309487) (lf 105015911309487)) (node (lf 140203773452463) (lf 1098975073887158320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574514024582) (lf 954875284275494988) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 9371756731943835041836) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 765690009226657806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389615675) (lf 1153055660998295662) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282224791) (lf 102265185058846) (lf 12282224791) (lf 12282224791)) (node (lf 8929043885775664726162) (lf 116007872462860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974931) (lf 1153012775078117412) (lf 974931) (lf 974931)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 927828389891653660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68723570860077) (lf 1044926382142177288) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369543845) (lf 1071950177185005610) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 1597468) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477755949) (lf 9371702681051725103134) (lf 59927477755949) (lf 59927477755949)) (node (lf 4362592317) (lf 7674611223571009454092) (lf 4362592317) (lf 4362592317)) (node (lf 202317387923504) (lf 1071961172301299772) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 3288473609) (lf 138548129792016) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365777) (lf 9298113871936450363438) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929465414) (lf 127552879165454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68726792364093)) (node (node (lf 1946329101) (lf 138549740404776) (lf 1946329101) (lf 1946329101)) (node (lf 16443154611) (lf 116009483468836) (lf 16443154611) (lf 16443154611)) (node (lf 1777877) (lf 1153018272636338212) (lf 1777877) (lf 1777877)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 810743593928343580) (lf 11342766217) (lf 11342766217)) (node (lf 35738356244535) (lf 882780298319200264) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108541542568) (lf 1153052357899960362) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 89620801110044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634421388) (lf 9298023791147809767454) (lf 96768634421388) (lf 96768634421388)) (node (lf 125908377247941) (lf 855760899175579660) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104664576181) (lf 17180753980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 936845489248256136) (lf 7600815242275805528080) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526761) (lf 9298113875234985246772) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436465229) (lf 8781415872393642328084) (lf 5436465229) (lf 5436465229)) (lf 14093884494345342271550)) (node (node (lf 2080612369) (lf 112161863598126) (lf 2080612369) (lf 2080612369)) (node (lf 11437512784544503480342) (lf 127557510234160) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820701) (lf 7674728330355460833316) (lf 6241820701) (lf 6241820701)) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 837769590141796380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216672815) (lf 140753058725896) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389501005) (lf 8781505959779352690736) (lf 8389501005) (lf 8389501005))) (node (node (lf 113809185431687) (lf 139651063988252) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770711055) (lf 7600878305864728363048) (lf 34637770711055) (lf 34637770711055)) (node (lf 1477224662940811272) (lf 1099005861823414284) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7986896951) (lf 1098986069003436100) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840616371454885892) (lf 11543085084) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439284441139) (lf 9372080998813587701818) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728707) (lf 140747420958740) (lf 1728707) (lf 1728707)) (lf 17249067201)) (node (node (lf 88255274378863047984037892) (lf 113261912113206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12886393012) (lf 17181769939) (lf 12886393012) (lf 12886393012)) (node (lf 876647) (lf 7010555472807673069606) (lf 876647) (lf 876647)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 138552290541646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126004372998078618) (lf 1044916486537379848) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 8781442906086034505770) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 1144026463994478620) (lf 26941055131661) (lf 26941055131661)) (node (lf 140200551866543) (lf 7231862344203410636812) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144045712696983726) (lf 936846584397135922) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 26939175854093) (lf 9663905808) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 9371873825534146887724) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 1153018271159943182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980599027)) (node (node (lf 2080612379) (lf 116558836432926) (lf 2080612379) (lf 2080612379)) (node (lf 33538661834789) (lf 950349691261059092) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422855913029654) (lf 7674611236765148987428) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 783718697226534940) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723839311925) (lf 1044928581165465608) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 855777394937020458) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098442) (lf 12080930868) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 12953575601) (lf 1153014972490792972) (lf 12953575601) (lf 12953575601)) (node (lf 16846332147) (lf 127556502716476) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 810727101253779472) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622097) (lf 7084387492795500675124) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405666967755) (lf 6567779561946705330196) (lf 131405666967755) (lf 131405666967755)) (lf 14020088513050138345532)) (node (node (lf 85837127663780156267462668) (lf 100067101294636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12148056213) (lf 116009885728810) (lf 12148056213) (lf 12148056213)) (node (lf 1007691) (lf 9002812838871671652388) (lf 1007691) (lf 1007691)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 918829986595848220) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356211759) (lf 140746615652360) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449976939) (lf 801737497943359536) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 107214597963804) (lf 1171471) (lf 1171471)) (node (lf 61026184060971) (lf 7822347315643144585246) (lf 61026184060971) (lf 61026184060971)) (node (lf 1026932878448541828) (lf 76973062193164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104664330421) (lf 1044949475510583358) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82814444134824463330082835) (lf 9297969740255699828752) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524493969) (lf 9371783759039157452854) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465169) (lf 1044931880505704468) (lf 5436465169) (lf 5436465169)) (lf 141304358985919)) (node (node (lf 303139) (lf 139649654702126) (lf 303139) (lf 303139)) (node (lf 16577388723) (lf 127557510250546) (lf 16577388723) (lf 16577388723)) (node (lf 778319) (lf 936838889694953508) (lf 778319) (lf 778319)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 954863182198259740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 96114251527134608856891438) (lf 6493893502061884063756) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 110016824868412175078228012) (lf 882802291236175920) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 96217938911371) (lf 878307492130979886) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 9297996775047603634216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 140746884481036) (lf 5302231115) (lf 5302231115)) (node (lf 17114783975) (lf 1071984268622544976) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966046916740) (lf 12482723868) (lf 98966046916740) (lf 98966046916740)) (node (lf 92487031319406406334308386) (lf 9371873836529263165504) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135043605) (lf 8781532965983954173972) (lf 64327135043605) (lf 64327135043605)) (lf 3227907)) (node (node (lf 95119098552453) (lf 105565599039546) (lf 95119098552453) (lf 95119098552453)) (node (lf 1531963) (lf 6493884492663606050824) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 140748628918310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 139654889193596) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738222026805) (lf 738665109706276872) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 1044932981493743658) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 89619861569552) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 1144030862041055260) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200551833759) (lf 8781388846397831544844) (lf 140200551833759) (lf 140200551833759)) (node (lf 7449976913) (lf 1098976173398392882) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898505) (lf 95667175669776) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458745999) (lf 7600869301964008489006) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 78072573820942) (lf 114912724033677) (lf 114912724033677)) (lf 17114816747)) (node (node (lf 10671579283) (lf 95668786282536) (lf 10671579283) (lf 10671579283)) (node (lf 64324987412517) (lf 116008409726996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 1153014974101405732) (lf 1777815) (lf 1777815)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508168) (lf 1134999473395925020) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 68723570810925) (lf 7674638242969750470664) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 1044949474168406058) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 9371765731446508404766) (lf 97318390292621) (lf 97318390292621)) (node (lf 140750441922736) (lf 7674638245168773726220) (lf 140750441922736) (lf 140750441922736)) (node (lf 2007157) (lf 114356457701436) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 927820693310242832) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288703017) (lf 7527136372163099492404) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 1044925283435839508) (lf 131405532684431) (lf 131405532684431)) (lf 140754468946164)) (node (node (lf 86441664369572064459407374) (lf 113261241024556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1098977826827436180) (lf 116009886122026) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056403) (lf 127554355167268) (lf 2056403) (lf 2056403)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1144009971319816220) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956079) (lf 1044949471886704648) (lf 69823350956079) (lf 69823350956079)) (node (lf 16040943819) (lf 936845484885508144) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 112161125400604) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 6715398561528040243240) (lf 34637904994319) (lf 34637904994319)) (node (lf 15503843527) (lf 1044939576550342668) (lf 15503843527) (lf 15503843527)) (node (lf 1135041812513849524) (lf 1099005865178857534) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013723795) (lf 7600896307069098344464) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 9371900852629469298742) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 7010564470111323176980) (lf 14027448525) (lf 14027448525)) (lf 140204578824383)) (node (node (lf 1351843) (lf 112162266251316) (lf 1351843) (lf 1351843)) (node (lf 16577388711) (lf 15570985020) (lf 16577388711) (lf 16577388711)) (node (lf 17181638864) (lf 1099005863434027044) (lf 17181638864) (lf 17181638864)) (lf 3277107))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 918836583665713180) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691405471) (lf 1152999579327774732) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927727) (lf 8781587024572645507120) (lf 7449927727) (lf 7449927727))) (node (node (lf 113810124955783) (lf 918839888039215168) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221931) (lf 9371864816135868874792) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772278987) (lf 738668408241160206) (lf 15772278987) (lf 15772278987)) (node (lf 25233899636) (lf 130857453863020) (lf 25233899636) (lf 25233899636))) (node (node (lf 954862087049461892) (lf 14227767324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133602945179827) (lf 9298113889528636407886) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704738771093) (lf 1071984264596013076) (lf 134704738771093) (lf 134704738771093)) (lf 3350935)) (node (node (lf 99517413499013) (lf 138550948364346) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638576115755) (lf 7674476113383164837896) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876163) (lf 1044949473899970598) (lf 1876163) (lf 1876163)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911276715) (lf 6493893499862860808200) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892515) (lf 140748629311526) (lf 1892515) (lf 1892515))) (node (node (lf 92368171745412) (lf 3506557) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 918839882200645660) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115691307167) (lf 666609717912698892) (lf 106115691307167) (lf 106115691307167)) (node (lf 140203773485263) (lf 1099005864239333424) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842263877932630150) (lf 1144019869408149568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 7600869300864496861228) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 6494019603950962294798) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056315) (lf 140753864818804) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 95668115193886) (lf 10671546515) (lf 10671546515)) (node (lf 133603213598867) (lf 950349690724188172) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 1153055654958497812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 837756396002066460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 33539064504349) (lf 1153011673687425032) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 936842186350624810) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 878307490117713936) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7600815249972386922526) (lf 26941055082509) (lf 26941055082509)) (node (lf 9371806279240076607646) (lf 765688906493804556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 202317522370608) (lf 1098976173398786098) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 7600923345159537033262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114362968211596) (lf 1044949472289357838) (lf 114362968211596) (lf 114362968211596)) (lf 2072701)) (node (node (lf 837756402512576650) (lf 112161460944936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 64324987297813) (lf 90165524004900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 1044931881579446308) (lf 1630359) (lf 1630359)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 927836086473162780) (lf 11879653543) (lf 11879653543)) (node (lf 95509714816837451367415836) (lf 7674647250169005228040) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638249700) (lf 1071950177185398826) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552835717) (lf 16912769148) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 7527136360068471586846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1613893) (lf 1153018271025725452) (lf 1613893) (lf 1613893)) (node (lf 68727329169461) (lf 17181769788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844559497) (lf 7084261372214724771856) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288670225) (lf 9298077846437966217268) (lf 3288670225) (lf 3288670225)) (node (lf 1071970524325265550) (lf 6494019607249497178132) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 14093884496544902529118)) (node (node (lf 104464276209806) (lf 100067235512366) (lf 104464276209806) (lf 104464276209806)) (node (lf 11437512784544503578662) (lf 116010288382000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 137453047988378) (lf 1044939578160955428) (lf 137453047988378) (lf 137453047988378)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 954862082686615580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705583) (lf 127552476512264) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389501035) (lf 140749300006960) (lf 8389501035) (lf 8389501035))) (node (node (lf 113809185431691) (lf 138549404860444) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637770743823) (lf 7822230227550390878248) (lf 34637770743823) (lf 34637770743823)) (node (lf 4765294601) (lf 936825695555420172) (lf 4765294601) (lf 4765294601)) (node (lf 1040503) (lf 127556503044164) (lf 1040503) (lf 1040503))) (node (node (lf 46732801187861) (lf 9298077826646756917264) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912512144) (lf 9298077849736501100602) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 696403) (lf 127553281425428) (lf 696403) (lf 696403)) (lf 1148555360443678910)) (node (node (lf 55528894308389) (lf 102266795671606) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953510057) (lf 1098994320709419076) (lf 12953510057) (lf 12953510057)) (node (lf 843877) (lf 1153052357497307172) (lf 843877) (lf 843877)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3375433) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 138552156323916) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001260109995) (lf 1152999579059339272) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 7231916403891613597738) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 1144019866924613660) (lf 1417261) (lf 1417261)) (node (lf 105015911309471) (lf 6567779557548658819084) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143362735) (lf 140749300400176) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 1135019269370642508) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 7527109346167288709164) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827885064449117683724) (lf 792711603769704462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523833403)) (node (node (lf 12282159239) (lf 105563719991326) (lf 12282159239) (lf 12282159239)) (node (lf 8929061900174174208146) (lf 950367282910494732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 6494019616045590200356) (lf 974919) (lf 974919)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 954849988058529820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723570860061) (lf 6494019600652427411464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099005867796758692) (lf 1098971775351881770) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 80999653353768227677749252) (lf 13087522846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 6641611579735509680158) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362592305) (lf 1044928581433901068) (lf 4362592305) (lf 4362592305)) (node (lf 1990771) (lf 1098982770468175932) (lf 1990771) (lf 1990771))) (node (node (lf 5435957257) (lf 139647641436176) (lf 5435957257) (lf 5435957257)) (node (lf 3288719405) (lf 9372080992216517935150) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 1071984264193359886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 14020088513050675347548)) (node (node (lf 4093878293) (lf 139649252048936) (lf 4093878293) (lf 4093878293)) (node (lf 99517816152213) (lf 950352991003951142) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 801730897652367396) (lf 761931) (lf 761931)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 15637749927) (lf 819750793317302300) (lf 15637749927) (lf 15637749927)) (node (lf 35738356244527) (lf 936823494652952584) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638249640) (lf 801737494722134064) (lf 15638249640) (lf 15638249640))) (node (node (lf 918828891648401546) (lf 94568939094044) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1433647) (lf 9371810767442782191646) (lf 1433647) (lf 1433647)) (node (lf 117111747289221) (lf 882782497342455820) (lf 117111747289221) (lf 117111747289221)) (node (lf 134706483601589) (lf 140753461166140) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936845489248239752) (lf 6715398548333900709904) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 9371900851529957670964) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523155985) (lf 1153014973027663892) (lf 44535523155985) (lf 44535523155985)) (lf 115457101795695841518534718)) (node (node (lf 4362330141) (lf 113261375242286) (lf 4362330141) (lf 4362330141)) (node (lf 12819292339) (lf 116010288775216) (lf 12819292339) (lf 12819292339)) (node (lf 8389369933) (lf 882795694166409252) (lf 8389369933) (lf 8389369933)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 864791188308672540) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216672799) (lf 140746616045576) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389500973) (lf 9002866888664269963312) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938927759) (lf 864780749256523806) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585063) (lf 9371765736944066543656) (lf 61027123585063) (lf 61027123585063)) (node (lf 180325276237832) (lf 140753058758668) (lf 180325276237832) (lf 180325276237832)) (node (lf 8523800631) (lf 140750642577476) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981059645553156100) (lf 11677319196) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 63225610018867) (lf 7600977398250670227520) (lf 63225610018867) (lf 63225610018867)) (node (lf 1990867) (lf 8781505944386189901844) (lf 1990867) (lf 1990867)) (lf 17249050817)) (node (node (lf 88255274414891845003001860) (lf 116560447045686) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12215287976) (lf 134154579509356) (lf 12215287976) (lf 12215287976)) (node (lf 942183) (lf 1044931881713664038) (lf 942183) (lf 942183)) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 139651802185806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126004372998013082) (lf 1153002877594271752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 9002803834970951778346) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 954876376337989660) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551866527) (lf 7674584201973245181964) (lf 140200551866527) (lf 140200551866527)) (node (lf 1076488969238724782) (lf 127555294691378) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 44531361898509) (lf 86871082516496) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015105872015) (lf 6715425586424339398702) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 801718803024461838) (lf 114912724082885) (lf 114912724082885)) (lf 16980599019)) (node (node (lf 1946378259) (lf 138549069316126) (lf 1946378259) (lf 1946378259)) (node (lf 33538661834773) (lf 950352989795991572) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 1044928583044513828) (lf 1777875) (lf 1777875)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 819747494782369820) (lf 26940786663433) (lf 26940786663433)) (node (lf 68723839311917) (lf 765686710691774472) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577798375) (lf 1153025969620500522) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 12483584058) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723149) (lf 9297969747952281223198) (lf 59927477723149) (lf 59927477723149)) (node (lf 17248559295) (lf 792710504258076684) (lf 17248559295) (lf 17248559295)) (node (lf 16443662515) (lf 107759387836476) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015053) (lf 819734300642738192) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477615) (lf 7822257255745224917044) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300559) (lf 738671706776043540) (lf 114912858300559) (lf 114912858300559)) (lf 14020088509751603462204)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 16443154597) (lf 950363986388828202) (lf 16443154597) (lf 16443154597)) (node (lf 1007643) (lf 855774093315112996) (lf 1007643) (lf 1007643)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 927837185984806940) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356211743) (lf 7674701293364533772296) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315742763) (lf 8781451916583824146480) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603766799) (lf 102265520603164) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994343) (lf 9298113863140357341214) (lf 34637904994343) (lf 34637904994343)) (node (lf 1026937276495052932) (lf 1071933684510588940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705544077493) (lf 9002947961154144174142) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659219) (lf 6863008529720864587792) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783057) (lf 7527136373262611120182) (lf 106114751783057) (lf 106114751783057)) (node (lf 663629) (lf 792714905525813268) (lf 663629) (lf 663629)) (lf 141304358953199)) (node (node (lf 319523) (lf 100067638165556) (lf 319523) (lf 319523)) (node (lf 12819292327) (lf 116010422992946) (lf 12819292327) (lf 12819292327)) (node (lf 1040479) (lf 8781587017975575740452) (lf 1040479) (lf 1040479)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1135007169977434140) (lf 102816082665643) (lf 102816082665643)) (node (lf 96114251527134608856825886) (lf 639588116927201292) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1957999) (lf 8781532981377116962864) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 1144021519413788718) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510375) (lf 9371783751342576058408) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893214411) (lf 1153055654421626892) (lf 13893214411) (lf 13893214411)) (node (lf 17114783927) (lf 1099005866386817104) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558232961156) (lf 12885426204) (lf 116558232961156) (lf 116558232961156)) (node (lf 92487031319405306755432466) (lf 9298113881832055013440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509879364) (lf 1153029266679037972) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3252619)) (node (node (lf 125905692598437) (lf 112162668904506) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638710399027) (lf 630578718649188360) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892581) (lf 1044939578295173158) (lf 1892581) (lf 1892581)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 756691601501437980) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026797) (lf 7231862342004387381256) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 801734199408476202) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 107212047613968) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 1144052852273938460) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200551768223) (lf 1153011673955860492) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449976881) (lf 855781792983531570) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473615) (lf 98965710602256) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 7822230230848925761582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114362968260804) (lf 1071934784022216718) (lf 114362968260804) (lf 114362968260804)) (lf 17114816699)) (node (node (lf 10671579275) (lf 98967321215016) (lf 10671579275) (lf 10671579275)) (node (lf 64324987412501) (lf 1098994317488193556) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728711) (lf 792723698397610020) (lf 1728711) (lf 1728711)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824421) (lf 1144006672784883740) (lf 97318121824421) (lf 97318121824421)) (node (lf 68723570810909) (lf 1044931879700398088) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 936842188229836842) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 13691543628) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 7084387480700872769566) (lf 95119232770189) (lf 95119232770189)) (node (lf 565315) (lf 1044931879968833548) (lf 565315) (lf 565315)) (node (lf 8389566579) (lf 1071971067906097212) (lf 8389566579) (lf 8389566579))) (node (node (lf 114910844559503) (lf 1134986279256293392) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 7600923348458071916596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416656582) (lf 8781388850795878055956) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17181942010)) (node (node (lf 87421577519247) (lf 116559775957036) (lf 87421577519247) (lf 87421577519247)) (node (lf 1499191) (lf 1071972721200316458) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 90167201726500) (lf 1728667) (lf 1728667)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 11879653513) (lf 837768490630152220) (lf 11879653513) (lf 11879653513)) (node (lf 69823350956063) (lf 936823496532164616) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040943787) (lf 127555160473648) (lf 16040943787) (lf 16040943787))) (node (node (lf 81604190059559036492267526) (lf 112163272884252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 7084333443002902364200) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165191) (lf 855760902262603788) (lf 13893165191) (lf 13893165191)) (node (lf 1103514964915290292) (lf 140750239924286) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013756563) (lf 9297996761853464100880) (lf 12013756563) (lf 12013756563)) (node (lf 106114751733905) (lf 7527136375461634375738) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858316945) (lf 7674647256766074994708) (lf 114912858316945) (lf 114912858316945)) (lf 1153061709118619886)) (node (node (lf 1368227) (lf 113261777895476) (lf 1368227) (lf 1368227)) (node (lf 105015642841255) (lf 14160855100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1769680) (lf 140753058955300) (lf 1769680) (lf 1769680)) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 927843783054671900) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200686117051) (lf 6272559594774731063308) (lf 140200686117051) (lf 140200686117051)) (node (lf 8523735119) (lf 9002947953457562779696) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198697607) (lf 918841539252813888) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015240155303) (lf 9371873823335123632168) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 1044925283033186318) (lf 13893197963) (lf 13893197963)) (node (lf 25233899636) (lf 134155988795500) (lf 25233899636) (lf 25233899636))) (node (node (lf 116560313360516) (lf 16912449564) (lf 116560313360516) (lf 116560313360516)) (node (lf 102816485367955) (lf 9372081009808703979598) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 1099005862360285204) (lf 134704470204565) (lf 134704470204565)) (lf 3514795)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (node (lf 94902964506261946789871642) (lf 1044912088490803208) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 127554489778214) (lf 1876131) (lf 1876131)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 139650862661696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911211163) (lf 639585917903945736) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990891) (lf 6567833617236861780010) (lf 1990891) (lf 1990891))) (node (node (lf 92368641532038) (lf 3539325) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 927847081589604380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200686117039) (lf 1153002877862707212) (lf 140200686117039) (lf 140200686117039)) (node (lf 140203773485231) (lf 140753059053616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842271574581174410) (lf 927853686511222860) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221903) (lf 7822230229749414133804) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 765690006005432334) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523849851) (lf 140753461166188) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282159251) (lf 98966650126366) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 950352989259120652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 747687702123823140) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 864777994168942620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68723570860085) (lf 747672308961034248) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 127554757820458) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 918841536031588368) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 7822176178857304195102) (lf 59926672416805) (lf 59926672416805)) (node (lf 1581121) (lf 7010528436916257636364) (lf 1581121) (lf 1581121)) (node (lf 1657385143260282928) (lf 127556100014140) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3288473613) (lf 113259361976336) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371810776238875213870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695823) (lf 936826795067047950) (lf 1695823) (lf 1695823)) (lf 68727732019261)) (node (node (lf 15944730714125) (lf 113260972589096) (lf 15944730714125) (lf 15944730714125)) (node (lf 12148170917) (lf 116009483075620) (lf 12148170917) (lf 12148170917)) (node (lf 2023575) (lf 792723701618835492) (lf 2023575) (lf 2023575)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 954857684640038940) (lf 97318121824393) (lf 97318121824393)) (node (lf 95509714830349899516968988) (lf 1044932979212042248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108541542568) (lf 1098971775352274986) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 774698310208405636) (lf 16913031292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768634470540) (lf 7600923336363444011038) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704884293) (lf 801717703512834060) (lf 5704884293) (lf 5704884293)) (node (lf 112434676543674628493180980) (lf 130849266565180) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 792713258540826760) (lf 6420223621556246741008) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477585) (lf 7822347327737772490804) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 765693304540315668) (lf 1712209) (lf 1712209)) (lf 14093884496544902398014)) (node (node (lf 104464276177038) (lf 102266258800686) (lf 104464276177038) (lf 104464276177038)) (node (lf 11437512784544503578646) (lf 96763399077936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 855774096402137124) (lf 6241820749) (lf 6241820749)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1135006070465789980) (lf 1400875) (lf 1400875)) (node (lf 69823216705567) (lf 1071984263790706696) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389501029) (lf 1044939578966261808) (lf 8389501029) (lf 8389501029))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585067) (lf 9297969753449839362088) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436383241) (lf 127552744947724) (lf 5436383241) (lf 5436383241)) (node (lf 974951) (lf 1071984267817238596) (lf 974951) (lf 974951))) (node (node (lf 10182836931262867980292) (lf 10603446300) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864788446778294416) (lf 9371864826031473524794) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 679955) (lf 81371108704276) (lf 679955) (lf 679955)) (lf 17249067261)) (node (node (lf 88253503491431971867082756) (lf 105565330604086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953493673) (lf 15570985068) (lf 12953493673) (lf 12953493673)) (node (lf 876645) (lf 765703200144965670) (lf 876645) (lf 876645)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 139651667968076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 855786745484361882) (lf 666607515668217864) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990819) (lf 1044931881982099498) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 927853678659469340) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551866551) (lf 738667308729532428) (lf 140200551866551) (lf 140200551866551)) (node (lf 140203773255855) (lf 1153055656837546032) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9346855575561) (lf 1144026468625399884) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105904783) (lf 7600896322462261133356) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 7010555459613533536270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255266875)) (node (node (lf 819742003734659206) (lf 112160789856286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8929061901273685835922) (lf 116007872856076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 6567806592340562624548) (lf 581655) (lf 581655)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1134993975837704220) (lf 1384489) (lf 1384489)) (node (lf 35738221977645) (lf 765686707470549000) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 140748897353770) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 13087604776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 7084333437505344225310) (lf 33538124849165) (lf 33538124849165)) (node (lf 4362575921) (lf 765688909715030028) (lf 4362575921) (lf 4362575921)) (node (lf 7852679219) (lf 140750239547452) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 756683904920027152) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 6863008549512073887796) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465358) (lf 1099005861957632014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 14020088513050675347516)) (node (node (lf 4093878285) (lf 95669054717996) (lf 4093878285) (lf 4093878285)) (node (lf 134702322573477) (lf 950356289807319082) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 7010564478907416199204) (lf 1007709) (lf 1007709)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 837765192095219740) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356244511) (lf 127552476119048) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638233256) (lf 7674647272159237783600) (lf 15638233256) (lf 15638233256))) (node (node (lf 918828891447050372) (lf 98966985670684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189349415) (lf 9298077834343338311710) (lf 26941189349415) (lf 26941189349415)) (node (lf 1026937276964839618) (lf 936825693676208140) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104664461525) (lf 140753863868476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 7084333429808762830864) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 9372080995515052818484) (lf 97318524526737) (lf 97318524526737)) (node (lf 663631) (lf 792714902304587796) (lf 663631) (lf 663631)) (lf 141304358985975)) (node (node (lf 4362330129) (lf 116559910174766) (lf 4362330129) (lf 4362330129)) (node (lf 12282388647) (lf 116010422599730) (lf 12282388647) (lf 12282388647)) (node (lf 6241755165) (lf 1153029267752779812) (lf 6241755165) (lf 6241755165)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 918834384642424860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823216607263) (lf 1153055654153191432) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315497005) (lf 7674728336952530599984) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 918841537910636588) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 7600896320263237877800) (lf 61026049777679) (lf 61026049777679)) (node (lf 180325276221448) (lf 1071933684510982156) (lf 180325276221448) (lf 180325276221448)) (node (lf 17114783987) (lf 1153052359644790852) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283283) (lf 12080021532) (lf 117110136283283) (lf 117110136283283)) (node (lf 63225610002451) (lf 9298077853035035983936) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728659) (lf 1153025968144105492) (lf 1728659) (lf 1728659)) (lf 141304291885248)) (node (node (lf 88255274414894044026257412) (lf 138550679928886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12886393000) (lf 5239505895649074839560) (lf 12886393000) (lf 12886393000)) (node (lf 942187) (lf 127554489384998) (lf 942187) (lf 942187)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 138552693194836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1126002723126591642) (lf 6272631650169745866760) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 1153018273038991402) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 1144027563506122780) (lf 33538124898341) (lf 33538124898341)) (node (lf 105015642808479) (lf 1044925282898968588) (lf 105015642808479) (lf 105015642808479)) (node (lf 1144045712696787118) (lf 97863783120946) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1140973577) (lf 92368640737296) (lf 1140973577) (lf 1140973577)) (node (lf 131404458746023) (lf 6862999539014284247086) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 936826793187835918) (lf 114912724082829) (lf 114912724082829)) (lf 16980598971)) (node (node (lf 3959660571) (lf 139648580960286) (lf 3959660571) (lf 3959660571)) (node (lf 64325524299827) (lf 950357387842568212) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777863) (lf 765702103854563364) (lf 1777863) (lf 1777863)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 837761893560287260) (lf 26940786647049) (lf 26940786647049)) (node (lf 68723839311901) (lf 792708305234821128) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 1044942877098541098) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 13087752250) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 6863008537417445982238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 141300197744817) (lf 7010555458514021908492) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846315699) (lf 140750642249788) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 837748699420655632) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719377) (lf 9297996781644673400884) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 7010501419716539875348) (lf 131405666967695) (lf 131405666967695)) (lf 141304224768245)) (node (node (lf 2080563215) (lf 105564659515436) (lf 2080563215) (lf 2080563215)) (node (lf 16443154581) (lf 950367284923760682) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608356753915930) (lf 882795691481989156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 954858784151683100) (lf 11342749833) (lf 11342749833)) (node (lf 69823350956087) (lf 1044939576281907208) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449960491) (lf 855780690384879664) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 105564055535644) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 9371900839435329765406) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 1098955282677465100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135041812513980628) (lf 127556100390974) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10403094675) (lf 9371765723749927010320) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 9371810780636921724982) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448785) (lf 9002803822876323872788) (lf 5436448785) (lf 5436448785)) (lf 141304358953151)) (node (node (lf 352291) (lf 102266661453876) (lf 352291) (lf 352291)) (node (lf 16577454263) (lf 1098994319501459506) (lf 16577454263) (lf 16577454263)) (node (lf 778271) (lf 127554355560484) (lf 778271) (lf 778271)) (lf 3195187))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (node (lf 96218878664843) (lf 1144014369366392860) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691405495) (lf 1044913188270882828) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449960495) (lf 1044949474571059248) (lf 7449960495) (lf 7449960495))) (node (node (lf 113811198697611) (lf 864790095440904244) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 7600923341861002149928) (lf 105015240155307) (lf 105015240155307)) (node (lf 15772262603) (lf 8781316789903305113614) (lf 15772262603) (lf 15772262603)) (node (lf 16577781943) (lf 140753059315792) (lf 16577781943) (lf 16577781943))) (node (node (lf 116560313360530) (lf 13690830876) (lf 116560313360530) (lf 116560313360530)) (node (lf 102816619602099) (lf 9371900858127027437632) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544200348022960848916) (lf 1044949472692011028) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3293443)) (node (node (lf 99517145063557) (lf 113262180548666) (lf 99517145063557) (lf 99517145063557)) (node (lf 34638710399019) (lf 7010393326728413020168) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925349) (lf 8781505954281794551846) (lf 1925349) (lf 1925349)) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 774706000279355420) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738222026781) (lf 7674584199774221926408) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 1153019372550635562) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 878297594512916496) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 6420223629252828135454) (lf 59927477723179) (lf 59927477723179)) (node (lf 9371810785588751548590) (lf 1044926382410612748) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449747505) (lf 1153025970157371442) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957263) (lf 100065222246416) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 7084369475098456277038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 140747018305550) (lf 936861435992506508) (lf 936861435992506508)) (lf 16846315707)) (node (node (lf 12550660251) (lf 100066832859176) (lf 12550660251) (lf 12550660251)) (node (lf 33538661720085) (lf 950352990869733412) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023635) (lf 7010555471708161441828) (lf 2023635) (lf 2023635)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 810742494416699420) (lf 11342766245) (lf 11342766245)) (node (lf 68723570745373) (lf 792708308456046600) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 127554758213674) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 13691805772) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 7822257243650597011486) (lf 97318390243469) (lf 97318390243469)) (node (lf 1614019) (lf 792710507479302156) (lf 1614019) (lf 1614019)) (node (lf 8389566549) (lf 15570141244) (lf 8389566549) (lf 8389566549))) (node (node (lf 97316510998665) (lf 1143993478645252112) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477613) (lf 7822284277342989189172) (lf 4362477613) (lf 4362477613)) (node (lf 936862535504150670) (lf 9002749779680795328532) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980590836)) (node (node (lf 105014032031887) (lf 138550008840236) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307680295) (lf 1098994318964588586) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 1071946878650122276) (lf 2056395) (lf 2056395)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 15637815465) (lf 864790088797028380) (lf 15637815465) (lf 15637815465)) (node (lf 34638576148527) (lf 8781587002582412951560) (lf 34638576148527) (lf 34638576148527)) (node (lf 16846250155) (lf 96764271493168) (lf 16846250155) (lf 16846250155))) (node (node (lf 81605370723237347941498886) (lf 113260637044764) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 7600842277067709333544) (lf 34637770743847) (lf 34637770743847)) (node (lf 15503777927) (lf 1044942875085275148) (lf 15503777927) (lf 15503777927)) (node (lf 1135041811574325428) (lf 1153052359242137662) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7748434236364146507923) (lf 9371783738148436525072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 7600923351756606799930) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027448465) (lf 9002812830075578630164) (lf 14027448465) (lf 14027448465)) (lf 1153061709118619838)) (node (node (lf 1400995) (lf 116560312827956) (lf 1400995) (lf 1400995)) (node (lf 9076653868811560468630) (lf 134154579509308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2097368) (lf 1071946878650515492) (lf 2097368) (lf 2097368)) (lf 3408183))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649227) (lf 954865381221548060) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115691372719) (lf 6493920523659648335884) (lf 106115691372719) (lf 106115691372719)) (node (lf 8523735087) (lf 1153035865627951152) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198828687) (lf 927847087293972544) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 9372080988917983051816) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634004080183119200394) (lf 738668411462385678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 25233899636) (lf 17181769836) (lf 25233899636) (lf 25233899636))) (node (node (lf 1237015) (lf 17046683676) (lf 1237015) (lf 1237015)) (node (lf 133603213615283) (lf 950352988990685192) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098997070630109380) (lf 140753058824212) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178761)) (node (node (lf 125905692565637) (lf 112163071557696) (lf 125905692565637) (lf 125905692565637)) (node (lf 94905178124558541550665770) (lf 630578721870413832) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 1071984265803972646) (lf 1925351) (lf 1925351)) (lf 3473729))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 113263388508236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 138001528610987) (lf 7674485120582419595272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925315) (lf 792726996932493354) (lf 1925315) (lf 1925315))) (node (node (lf 92368641532036) (lf 3359103) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 954868679756480540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200686117023) (lf 6272631652368769122316) (lf 140200686117023) (lf 140200686117023)) (node (lf 140203773452495) (lf 1071953475720282160) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174406) (lf 954875282128011340) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904807) (lf 9297969755648862617644) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 1044928581568118798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389615731) (lf 140753863868524) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (node (lf 8929061901273753084066) (lf 950356287794053132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 680007) (lf 1044926384021225508) (lf 680007) (lf 680007)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 918821190502694940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 33539064438813) (lf 7674593206973476683784) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 93465736609834) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 1335324) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350157) (lf 9297915704756752678942) (lf 33538393350157) (lf 33538393350157)) (node (lf 35738356260913) (lf 7231889365801174908940) (lf 35738356260913) (lf 35738356260913)) (node (lf 202317522141232) (lf 104460852903996) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5435957261) (lf 116557896908816) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9298086850338686091310) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 8781587005880947834894) (lf 61028331806735) (lf 61028331806735)) (lf 68727329366077)) (node (node (lf 33537051025421) (lf 116559507521576) (lf 33537051025421) (lf 33537051025421)) (node (lf 12148170901) (lf 90166329311268) (lf 12148170901) (lf 12148170901)) (node (lf 1108004269683425430) (lf 9002803831672416895012) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3228003) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289447) (lf 1144008871808172060) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564735) (lf 855758700152324104) (lf 1564735) (lf 1564735)) (node (lf 128108541542568) (lf 140748897746986) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 17047249022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119165653132) (lf 7822284265248361283614) (lf 95119165653132) (lf 95119165653132)) (node (lf 97926681115943859833552900) (lf 1044932979480477708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104664576213) (lf 134148204101692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936845489248256140) (lf 7084306408210998558736) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 91880723694654925561987088) (lf 9298086853637220974644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465229) (lf 765693307761541140) (lf 5436465229) (lf 5436465229)) (lf 14093884496544365527102)) (node (node (lf 855771350710796430) (lf 105564793733166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11437512780695877238806) (lf 950373882396278832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389369941) (lf 1153025969217847332) (lf 8389369941) (lf 8389369941)) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3375481) (lf 10134610055) (lf 10134610055)) (node (lf 32438747504683) (lf 1144013269854748700) (lf 32438747504683) (lf 32438747504683)) (node (lf 34638307647519) (lf 1099005861554978824) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693645) (lf 855780693471903792) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387271) (lf 139648916504604) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 6863008542915004121128) (lf 61026049810447) (lf 61026049810447)) (node (lf 180325276237892) (lf 1071984264059142156) (lf 180325276237892) (lf 180325276237892)) (node (lf 974903) (lf 140753059217476) (lf 974903) (lf 974903))) (node (node (lf 10182981059645083369476) (lf 11274616860) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 9298086856935755857978) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1098959680723976212) (lf 1745107) (lf 1745107)) (lf 141304359002305)) (node (node (lf 88255274414894044227608610) (lf 112162400469046) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105565331554472) (lf 130857454690414) (lf 105565331554472) (lf 105565331554472)) (node (lf 942181) (lf 792724797909237798) (lf 942181) (lf 942181)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 116562057658446) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126004372998078634) (lf 7674512142180183867400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8929278100447367282850) (lf 792727000153718826) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350187) (lf 1135019264605519900) (lf 33538393350187) (lf 33538393350187)) (node (lf 105015911243935) (lf 7010501415318493364236) (lf 105015911243935) (lf 105015911243935)) (node (lf 1144045712696983758) (lf 855781789896507442) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1140973581) (lf 1135023667417153620) (lf 1140973581) (lf 1140973581)) (node (lf 131404458746027) (lf 9371783753541599313964) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939107644646129676) (lf 792711606990929934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114833147)) (node (node (lf 1269787) (lf 113260301500446) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 1098994316951322636) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 765702100633337892) (lf 974871) (lf 974871)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1144001175226662940) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738221977629) (lf 7674611221371986198536) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927719) (lf 1044939578563608618) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 13087653934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 7084360459103108497438) (lf 59927477723173) (lf 59927477723173)) (node (lf 1441187619047702576) (lf 9002776796880513089548) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577896691) (lf 936856480001851452) (lf 16577896691) (lf 16577896691))) (node (node (lf 5436219409) (lf 783705503086903312) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 7822239241346715402292) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 140747018698766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 14020088513050675216444)) (node (node (lf 33537050976269) (lf 98967589650476) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702322573461) (lf 950357389318963242) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 7674647265562168016932) (lf 680011) (lf 680011)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 864786790262095900) (lf 11879653541) (lf 11879653541)) (node (lf 69823350956091) (lf 74774038937608) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925227) (lf 1044932981896396848) (lf 1925227) (lf 1925227))) (node (node (lf 918828891648401540) (lf 100066497314844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349391) (lf 9371864810638310735902) (lf 26941189349391) (lf 26941189349391)) (node (lf 954875284410613892) (lf 127552744554508) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104664461493) (lf 1044942878440718398) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 7084360451406527102992) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783081) (lf 7084387493895012302902) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465169) (lf 7674638249566820237332) (lf 5436465169) (lf 5436465169)) (lf 141304358985967)) (node (node (lf 4362313745) (lf 138550143057966) (lf 4362313745) (lf 4362313745)) (node (lf 12282388631) (lf 950367285460631602) (lf 12282388631) (lf 12282388631)) (node (lf 8389369885) (lf 1044949473765752868) (lf 8389369885) (lf 8389369885)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 927841584031383580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 96111964126363120197550110) (lf 6051171644292049518604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 68726792233005) (lf 1044942877501194288) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198713999) (lf 837765192699297838) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585039) (lf 7822257249148155150376) (lf 61027123585039) (lf 61027123585039)) (node (lf 1663051) (lf 1098955282677858316) (lf 1663051) (lf 1663051)) (node (lf 16577880247) (lf 127557308350544) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283269) (lf 12214255644) (lf 117110136283269) (lf 117110136283269)) (node (lf 92484965266054652776169490) (lf 9371864829330008408128) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 1044942875622146068) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 99517413531813) (lf 139650191573046) (lf 99517413531813) (lf 99517413531813)) (node (lf 12886376616) (lf 6051162634893771505672) (lf 12886376616) (lf 12886376616)) (node (lf 942147) (lf 91266713354278) (lf 942147) (lf 942147)) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 139652204838996) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227823600260169882) (lf 6493992579054663139336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 801734196187250730) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 1135023662652096540) (lf 24741897609229) (lf 24741897609229)) (node (lf 140200551833775) (lf 738667311950757900) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144045712428351662) (lf 1071954575231516722) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 26939175854089) (lf 94567664025616) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384938639) (lf 7084360467899201519662) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 127552878772238) (lf 112713566560397) (lf 112713566560397)) (lf 17114816755)) (node (node (lf 3959676955) (lf 94569274638376) (lf 3959676955) (lf 3959676955)) (node (lf 29140480991253) (lf 116008409333780) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 8781415881189735350308) (lf 2023641) (lf 2023641)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 927833887449874460) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 33538661785629) (lf 7010555456314998652936) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 1153029268155433002) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 7084369466302363254814) (lf 97318390292645) (lf 97318390292645)) (node (lf 17248559281) (lf 7231916387398939181068) (lf 17248559281) (lf 17248559281)) (node (lf 9224480056519836713138) (lf 127557308121148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316511015049) (lf 864770297587531792) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 9371783757939645825076) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532717199) (lf 7674584206371291693076) (lf 131405532717199) (lf 131405532717199)) (lf 140754468946164)) (node (node (lf 4228112399) (lf 112161729380396) (lf 4228112399) (lf 4228112399)) (node (lf 134702322458773) (lf 127557510185002) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 936838887815741476) (lf 1728715) (lf 1728715)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 1135002771930857500) (lf 15637749925) (lf 15637749925)) (node (lf 35738356146207) (lf 7674728314962298044424) (lf 35738356146207) (lf 35738356146207)) (node (lf 16846282987) (lf 882802288551755824) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863553039) (lf 107215269134364) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060967) (lf 9372080983420424912926) (lf 61026184060967) (lf 61026184060967)) (node (lf 647239) (lf 140746884087820) (lf 647239) (lf 647239)) (node (lf 1135041812513980596) (lf 1071984267414585406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 7084387473004291375120) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 9298077847537477845046) (lf 97318390276241) (lf 97318390276241)) (node (lf 663569) (lf 801722101559345172) (lf 663569) (lf 663569)) (lf 141304358887615)) (node (node (lf 417827) (lf 105565196386356) (lf 417827) (lf 417827)) (node (lf 12282290327) (lf 116011630624828) (lf 12282290327) (lf 12282290327)) (node (lf 17248755921) (lf 1071984265669754916) (lf 17248755921) (lf 17248755921)) (lf 3227955))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 864793387331960860) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691405487) (lf 639588120148426764) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449927759) (lf 936845486764720176) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911367) (lf 864793393975787578) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 9371810772940340330536) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 6272631653468280750094) (lf 13758980235) (lf 13758980235)) (node (lf 1144050111280365750) (lf 1071971067906326608) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 954862087049461892) (lf 13825064988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617462112403) (lf 9372081002112122585152) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262509879316) (lf 8781587009179482718228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3318163)) (node (node (lf 125906229469349) (lf 116560715481146) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064487979) (lf 7231754255613330292744) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1153025969352065062) (lf 1990885) (lf 1990885)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 783713199668314140) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723839311931) (lf 1044925282630533128) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 855777391849996330) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 6715371534432717832222) (lf 59926403964941) (lf 59926403964941)) (node (lf 9371810785588751548574) (lf 6494019602851450667020) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315529777) (lf 127555295084594) (lf 7315529777) (lf 7315529777))) (node (node (lf 1140957193) (lf 102264245534736) (lf 1140957193) (lf 1140957193)) (node (lf 8781442908838841073806) (lf 7084387489496965791790) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114362968260748) (lf 8781505941087655018510) (lf 114362968260748) (lf 114362968260748)) (lf 16846250171)) (node (node (lf 12550627475) (lf 102265856147496) (lf 12550627475) (lf 12550627475)) (node (lf 64325524299813) (lf 950356289404665892) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728663) (lf 7231916400593078714404) (lf 1728663) (lf 1728663)) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 837764092583575580) (lf 92919941079177) (lf 92919941079177)) (node (lf 95507501207548606221221916) (lf 8781442887394336833544) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15503777959) (lf 1099005863836680234) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 13826023502) (lf 112709673787525) (lf 112709673787525)) (node (lf 792728653582860428) (lf 9297996769550045495326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1630403) (lf 8781442889593360089100) (lf 1630403) (lf 1630403)) (node (lf 8389566517) (lf 130857453862972) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697043081) (lf 6715326490739862650896) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 9298023803242437673012) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656526) (lf 8781397857995132813332) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17181942004)) (node (node (lf 87421510402190) (lf 139649520484396) (lf 87421510402190) (lf 87421510402190)) (node (lf 30239992635415) (lf 140751649718314) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 1098968476816998436) (lf 1663131) (lf 1663131)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 918833285130780700) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576148511) (lf 9002947931467330224136) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772246187) (lf 1071953475719888944) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723245044590043142) (lf 116559171977244) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 25841409253391) (lf 9371729708147047514152) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035941177349128326) (lf 882782500026875916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 1044949475913236548) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 7527136352371890192400) (lf 1220629) (lf 1220629)) (node (lf 797232803100295312) (lf 9298023806540972556346) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 855765297222090772) (lf 14027432081) (lf 14027432081)) (lf 1153061709118554302)) (node (node (lf 1466531) (lf 138550545711156) (lf 1466531) (lf 1466531)) (node (lf 12953510069) (lf 127557510348862) (lf 12953510069) (lf 12953510069)) (node (lf 2097360) (lf 1098968476817391652) (lf 2097360) (lf 2097360)) (lf 3424567))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 79174032212100) (lf 79174032212100)) (node (lf 129205167055019) (lf 1135009369000722460) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691372703) (lf 666609714691473420) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449731119) (lf 127555160866864) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 954870336271843392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 6862999537914772619308) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1153011674090078222) (lf 1679437) (lf 1679437)) (node (lf 3080310) (lf 1099009166532313198) (lf 3080310) (lf 3080310))) (node (node (lf 3691175955) (lf 92369580261406) (lf 3691175955) (lf 3691175955)) (node (lf 102816619585683) (lf 127557509906440) (lf 102816619585683) (lf 102816619585683)) (node (lf 972894631594852500) (lf 140747421351956) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 113262583201856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 94905178124558541550665754) (lf 8781280757807751200776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1099005863568244774) (lf 1990887) (lf 1990887)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p30296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x317c1508f970bd630bc7e283f518a61dbc60e8c390542074462d8653012e09b40478c61180e12cc7c945eb8bd6196c04b45eb8ede30740e88c3918960a8401e81e50f5221943c185eb17f206bc7de8c0701320b2414345eb8ede30740e88c39054200f40f287ab10a221843d48865109a1e9c43b87cf0c3602541448c5b0e4e025c187831118a6301c253805d068e084408585e90bd619c436284ff0ae2031c0278c569f7b022c08880aa9f2f1dbc60e81d118720a84607803d03ca1ea443287ed18be1ef47e044718fe61ef43d881df0ede30740e883bb1f7a0f2c106862d0bd218bc629800900ba31746038f9704da30bc32d831101320a241f88c4b094e11c43a086908c9f30e40ef876f183a193c1c283890d66317c7e1876f183a186c3de81d118960e7c0f387a910ca3f1e3f68fc19f82316a7e2c7bd0f6209ac13485e9001208427e0c3f10ede30740e88f7d185e100c6298c4b094e1c9c220464f8f7a30e40ef81570c9e3f041c385f70bfe190c62c4f9386323e4a7e0c76f183a3f047e1c2a118953f061f8876f183a303c01e81d104d630bc2018c5318963d2425381e50f5221943f681ab087d193e3b78c1d02ae303c01e87bd0f62309c61c81d10bca17a4108800900ba301c32783f11f7e30bc2018c5318963d2415084a703d61ea443287ed0882198c62d4fbf83a20a34134464f8042077c62d864f0ca63efc1448c2e9f7f194c3288c2f062231727dec76f183a07441dd83cd184e08bc1074fbb8c9631627dcc22d0c893ede1258fb58c3e19127d9c06f04513ec61c781db0ede30746258f4907220e7c6218c5f079a1acc6484faf8342067c0154fad83aa1ec43de8211001209b23c0c8770f013eae39386709f5322244334fa78f821dcc7a74fa58caa31727c4c19f08213de63188f888edf3de43b747cd8f6221d43e683469f4721943f64fa1894a0fa27cfc1d30596083c10883bd00ba314c1868c069f3b19742e14f9b8236301a7ccc4bb0c3215c42634f9798b60aa46254f9590ea1f4a7c9c75709393e462de851e90c71b140b487778eee218a3b7cc590ede188c3228631012d3e3e31b86449f1b01ac2d344d5897a13527c5c06f0b4d3e263ab86909f0f01a41134f858446089400c85fd0511213e31381d9076608023bcc779109d3e0e43a87b09f03076402a862904093dfe31886448ee71dcc3da48498be21de44244539897e01ac29c863909bd3df6329826a9ef71ec443a87cc9ef3095c62c485f8d661b5a3b7c76f10bd3dde3d98f7590ee1efa3c8c23b03b20bcc7ba82030be617d43c84f75801e004411385fd05093dce0a7836e9ee33dac3f54f6f9ed61dfa7b6c4bd00aa18a42684795897a015431484d28eef1ddc3ca4f6b90ea1ef27acc7b310ee1f523c8c22700320a123b7c1d9057a0adc62d8c4b17f230bc7b58f5918ae18a43b7824f04091dbe7ac8c570c52316c62582bd17f20adc6178f6b0ca60a2c1c783b1181e1dbc1d28c428f0b21043c2476f806e06bc25e808d03aa0fdc0a7826f0f7a1dbc3bf8791016605a427f856f09a93d6615e8bf9056e30bc0468c5b0ca60754625828b0c2a141401d8f591eda310c1fb826f0f7a1dbc3bf884b016619c40d78727181e0edc62f4f6d807612ec1d583ad181e317c0d785710166131c3c1880590ca20127acc2bd17f200ec62d85050c2a12ec62582b7185e3dac046865303aa0a2c0ec824f040a17dc3138c5f0e4e19c4425884d0ede1dcc3de880504de131c1f883f70ae2310c7ac8c0e9ed7023432981d505160764009802d00aa07e40288c57181e12ec30a8505035e02cc3bf87830ede1dcc3de880504de131c1f883f70ae2310c62f8f678d660e2a42fc24f03b23d9462b885f002200b4026805117f2303c7b38201071e0e941d98c4318be312c0eb814f0d5a15c40d781690f221dbc3e9837307e20fdc1f98c2f18a63da617a82809ecf188c62c485f849e3d9462b81d903fe080c1c783b1074a0ecc2fa8611181e310c62f8c4b18b6053c2b881d70d5a1c9c362885f0ede1f4c1b983f107ee0fcc6178c5305ea0a0a7b2c1d900aa18a41014f63809a03127b0c84d1ebf21943d44f5d8c2e00f40f64f5b8cbe027c1434f5982ae0e2a7abc773108e17c27aac0991ea7196c1424f518b52176a7a7c1d500ba0b7c108479f91121e7a7a6c6310c85041e3108642820b041400c81069e971acc1d686da9e933074625839d181d3d1e2a98eee9a733d1c69c83a11b713d1e1cf83a31ac53d16435886d0ff53d0e38084ed1e8321bc408c85b102119366138c39059a30ba325c64d0be6192a79fc5670b52169a79ec22f183d3cee2ac84f30a793ce604a82b901893cde1858f358cb61a4a799c403071a18141444f318cba0a12797c6570d1d3cb620a8f2b8e3e1c743074f299e2a071c32cc19b0055195e32c86570b853c9e43e882a8f3320b443687989e4b13c42844f2389f6150a3bdc77b104d3c863ab85d89e3f1c5478ec27308253c6e38d875e9e331c5439e46978de61c6c3b1831108251a5634b85fd0d293c5e0ca842307fd103e32f85c2881b103c2e0840c9e2b060c0cc81c69e27187c3214f11833a0702787c36907893c3634c8ebc812f317462d869b1871024e04980970b853c2e0ea82e507ea09aa648c1570711306e0e881e897ef306c01c803317ed306e648802f1835) (ReplayFast.packedGroup 6 0x3e7a002c0011872001c62982cb05a6310c3b78c1d03a2001461383bd045e01741a38f7b0419001618988651f620012189c0cf000230e4165876f183a1f047a48aab185d001606782d318861dbc60e81d10f521f5c62c8637000a3f7c1168fb4800b317c30d86ad03da00141b942698c42191a067c00718a60b4c3de8c428003001c62982d318861ef41698c430002317c356876f183a186c1cc82cb03a209a461780cf184e0bf418a8c07011e09c43e088650f521f5c1b98005062607b2067c269185e0b4c621800118be1ab43b78c1d0732001c62982cb03a20ef41b887d910a21edc3e185e5180e0c1462e86550c5e033a2f2c08f00ba3f04138426985a6310c0008c5f0d5a1dbc60e8399000e314c16581d105ee0bcc17c8c07184e31741de805d0c5e0dc47ac821480031dbc60e82691fba00020f1c5e70bc607443da87d7041e078c1b84269800e314c16582d318861dbc60e81d10bd20c5461383bd0bca317417c8305185e301c1fc805d042a1ecc43b87bf04d2312a2f2c2d31886001c62987bd05961dbc60e81d1062a309c2f482d31886001c62983bd0caa30bc17b8c0700ba08543d988770faa17b47f08370862b0bcc17f8fa5185d00060038c5305a6310c000862d0bca0ef418a45e58c5a001c62982cb05a6310c3b78c1d03a2179462e82f905fe0c146178c27180e0fe402e808f18b209c430f87c110ca1ed47dc820c8bcb18b43178315984e31641238fb48003316c0038c5305960b4c621876f183a000443b87a70f7e1f5418a8c2f0bca1ef61f98c4a8bcb1dbc60e85e5055e312a2f2c2d31886001c62982f3184e0ef43b78c1d1fc207441b7800503d90c560e883f905323df2000c7b318b2187c62d800718a60b2c1698c430ede30740e8825d0c8a18dc61383bd042a000402e8c0705ee30bc14c831518950f9e09980c4862b0b4c621876f183a0e440038c5307e60b2c0e881ed0f4a21d43d887bd04d63f646178c2705ee0ef43e78c06819f08540048270800f1dbc60e80cf185e001c189c2951895033e2f2876f183a0bd41838c39045e309a003c5e50ede30740e8800710ca1f040678c39045e309c18a83131fa5001e2f2822d05960b4c621876f183a07443d487b5108e3eb460782fb06020c0c6138c0718ba017432a862f042a12c41dd800718be0f9c62d400783a20e64356800703d90f9e3b78c1d03a20f9a607c5e50ede307461c822f184e0c5404b43e787ce0e3c1da8f5d181d3eb63b78fdd183917961698c430ede30740e885e5184e0bec1838315062630e46178c5d180e0a347e887c110ca1ea47f14f9f83a21ea43da81e900020832327c4bd0c4a193a2f2cc4b1f3e30bc1698c430ede30741c882951f3e30bc3b78c1d1fbe17943d28c0710ea0c647d68c5c800f001c2f84f9f85a6310c3b78c1d05ea0c3c61c8c5d0c5e3e7c3d888750f4a3f0c1698c430ede30747f1cfdf1fc30e446254fdf8ede30740e881e71fbb185c62d4fdb813a170a7b4c0951ed1033e1818fa50ede30740e882cb060209b40478c068197032c00880ce9fb30b2c1798269185d3e8e7d187a89faf18dc12386449f93077c7e44fd58c4a1b5a7d6c6551f593f4e62e8c071fa31954173808f04d93eee17e8637048e3e1a2f2c05d05be07442f282110bc617a40f38fbb1f8d17960e887b10f6621d443b87a50f7e079c2f28fc69f9f03fc7e6c0670b4d1fbe42887ee9f9707244b94fc982ae0ebc7b34fc7811e0b7c1364fad85c218bc7d64f9783be0bec1ed822488e302647cb42698ede307414a81d108e209a462e808f060a301a7e2c22d06c53f062f482149f7f12ec28284c69f7b024c0664fbb9ed61e92404c84110113e5e17b82849f273e0c3d24f0b8bfa1912630c4b104860bec1ae4bf982ae218602581708f9f017410a464d8ca619c2169c2d31f751926258830106c50b4e169825d18b10e0e15c828685a7077c3b78c1d18720b4c116822f184e31641e686370452006c32483830719192661c876f183a0b4c1178c27045a0f340ef8c590c6e08a400d8225059607441c18389071e0e9c1d48c0f1896317c01e861b054207b43d287a910ea21943de8fc6870717dc32442d39872077c16983cd0c9a0e0c61787cf18c221823e7c3f1001e006c03487cf180e1acc1be8bf918bd0e0e61c82d30c9a0e0c555c30b012d0e0e1e681df07063c2c3e7c3f1079a077c3b78c1d003601a41c48c07071e0ea46258c5f0f9e1e943d4887510ca1ef43f68aab185e0b3c7a4c08f1f7d2aae3b78c1d0542100c62982d91f810e0e1f883cd03be17fc1c186b306fa08ac62f800f00da01a46038bf9185e100c2048fb118a6071c16c81b715552fe63b78c1d0c360744167828d011e09a43e088650f52079c1d18171181d193616983cd03be2fe47a485ff0c9a08927a4c1df079a0e3400d8f0b8c9a088a5fcc2d3079a077c7858bf9003608641c685f70c8a3162785c2d318c318dc62c4bf985a60f340ef8861845219361258c5888e3195478542d39872077c613847105960b5432682d705a6301c62e8c530132196c201828888e330e423888750f4a312c3e7c76f183a074415085eb18be0ea43598c5b0c2e079c0f48f490082315c312857b0db5193e2bd84d28bd7074430d839f03cd11c66138c3903be1dbc60e81d10f621ef4238864f071e0e9c1d48c0f1896)) (q (ReplayFast.packedGroup 6 0x16423b8c8370b2105463c78150801b1dc4006421383a6084a3a4c5d30e913e6601f8f989fa307547e8447183ba11c27c3c1db1f0d0dc60ee83709e97189c7a54f6783be3d9a79bc63b1e6d3cc60ee8f30840f0764103420583b20812266c4bd0999134e25e84d28d6f15ac35b415d8ada0572100c1d90401080e0ec820283ff07640ff422983b608a2115c1db04550a060ee8280844f076c113422583b60892111c1db044516162b385848aff159c2bf45838ace160a27ec4c109f9133e25e84ce89a312f426844df897e137a144c1dd05110a0e0ee8282850f0774143428583ba0a121c5c1df07150e360ef838c8713077c1c4438583be0e121c3c1df070d32460ef8c90a00b122c8024ff789023fda62bc6ed18ad3eee0ed8fba9eb707747ad4791856e1e4282ec0ef1e75416e279851ea0b303ac82bc19d091e070a82acfe10df520c630f86d50bfe191231fc6f10c7d20b638790268f6b1b0c3da45758ac6173c33484c520aa15d4418882d108621b444188190e6206b428850558b9e06ac0d487310a22220c40ec84310391ed62b185cf08761ed2829d015110513a626b8f2509d21ea63d488168c8f188c32347b58e5e058c3da50518f62139a827cfeb0e01413607080e50055412e1a190498c96396a823c64b1d7941164348700a0871b9c37d504189e640862ac851a9f831b8c38288878b9e10ec35f887b9ffa1cba415c6e30e0a1af437d886910fa20ac43d8fc08d0326d44cb8681110e0d042cb870f0eca1d743ad864b20423a1281fcf45095d221e7d28681936a1a044cb89b3083a221c4df45e78bce12ba81ec4950389221e385844f2072221c44487f720770d0425750398ba61b8c3a250378e261c44307455b8ab6146a81ac5c10e79203e436880e8f3b20043ce5033839e245a818c6e30e16113c817c6ff10ce22242e988870e891f5e43287d6a05b1c2c2e984610dd61d12815c70b08c23c5a814c6e70dfd409e24c80cea04b02fc01550238ac615d2340c681039626d2810c30306b9407e2628ee6a03b135c275501b8d524066435886d10ad405e26284e68eeb003442087748d031a044c048598dfe19ec42c886ea02b210c418481f9112207a340c9b50d02265a607c6310d1d1f6e38a8c0e8e97010c0624681833a073c3cb891713621b9c3ed8f11038616640be80d101d603b47d285db135a26e44df854508b2404c340874a8fb71e5c4d886e7033a111c249848f137e26b42e986ff10ce22243ed888720261d240be8681037e03b44dc50118ba61b8c808501388d24022808c67d0d4e1d24807c7d510a540362b181630d8217242bb500b80ea135c2a784ea90b31a9c413c85b10b11a5e379869718851f7e234820b065a37a23a5c5d30fc21f7c421886d104e223429685b10e95402610583c89ffb1bec7aacffd10f51fe63db87f88d2f1c6c246819d200a104c34b8f54a00f05bc0b6802aa00b0624801c19d038d400627985c29fff16fc2904475879a0ee2134c4750ed209a27fec87d10d11e6e3cd884311053fbe2b186bd1fdd3fee38486bf1ff310943974ff78de63fd63b38fd29fe7158c35e85768b03159c36885809fe31234134457d81a215f27f7c5771fdb20ac43e88690df13fae79388689fd31b8c3b747dd87fe1f743f2c87d0fc93f9e38287bc9fcb22243ed4fe38d0a3f727d4c6fb1f521f6a7f0c7d510cd3f7e26b8835911220d42c84fdd8dda1bc430747ff90021ffa7ecc88f104b216c4124fd38e1e1d727e1c6bf0df53c3e3738f0e9f83173c2b186bd0e5e06ac2bb4fb98dce3ede2e9870b08c23e7c3a24fb58ed6177278bc3691e2d3ece75c8fb18d3a39727d6c4931e213e963b285dc9f3f221c44488670dfd301e2e9846d180d3e6e23c8f109ef7157c2ed43c5878a3d6643687de9ea71c5439c45e78bce221a7a4c48718bf1d742e081c098bb012c0b88c5b8042033262bc56b0e2e1ada629c2e71cbd310e38d84930ec530e62b385808afb02840a240878ace15f2042c085001e021a617c6850d12183a613c37508193076384841f0e5d303e1ba8410980f19f43a34aab88fe211e0c481c08fb3066c07081be8fab222444347d3886a17923e7c5d30dd611543a247bf833a3c44208818303120e223dec5d30dd611ac3a247b790fa21ea3dac87f0f4615da3d8c82b0f5321f440647a390da20b23cbc48b03123c423b7c5d30e0a17943a2887b10fa222a31fc6310eb518b642187a28bdb21f43cb45e791121fda2f2c7050e5d07a602081e886e302541858f5286df1ec443a877c862718fc31e85a685a7196c34842698e36033e379875c812f076c31f8fb2800b1814304815b071500060008c390ede30747e180048017012c0664005800a3162003c2770c1d00161698c430626317c356876f183a186c003800b184e092c31b81db000a033c0008c3906de092c31b82d318861dbc60e81d107760dc413487d918ae214402080968627001c0058313184d0dbe11480691f350c5604a80c4862718dc7db41e38096024c062400785a6310c3b78fe1183900160008c39000e314c25580048017000461c876f183a08bc1698c43000e314c1de80cf059607447ef87a510ea1ec43e9820d00160dba04bc7ab03d9001606780011872001c62982cb05a6310c3b78c1d000a301c0f18c27062e025a0f1c3bd045e0d1c3e8886503c6) (ReplayFast.packedGroup 6 0x25c28b8c70f0e71360e36c8d82a2df1b9c3718a74a2db120c07581c49e9317742cb85991e9116462c886fea09f2b547e08ad29fbf413c8064fb7a01a3c9c43486c10e012d162e88fde96372d1458d83e507c63edc36c896d0b92277c4e986bd0dce42c40d58ecc9f6f2c6c1f283e322d6274c4ea911f0dce3edc4f0516b8e2a1cea8b4c1ab1d85459623d871b0eba2d2e2cb85dc96931b9c8394b4587ca2772599c55f0bbd2cbe38486690e612c6e1f283e30ed21dac36c9165165e2d2c5ac8b1b1f6e2cca58dc3e50ed21dac36c916516962d241f18b2f16b212cc7cf87051fce1d148508ab108d22d140ce8b1b22cf03f40e1516587ca0f8c4e9876b0ed212dc1f286e713c2458c2e386bd0e0a1bec43388690faa1edc3a1872b105619a485086990d36297c53085591cf5458e1f289dea2c306048ae515f89fa170a88ac0d9222a06e28aec45f1e1d456e2da8882821304242ae80fea2571b9c89547839ebe1e0a8acc5990bb90f1635f83c4a2a7454c8ad91591c0e0ab464f515b851a0a8c1508ca2a2b30a5414b8cb2a2a7454c6cd8c890536362a8a9d153190e0a9c6c75157851a0a941508e26a2ab0a5414c8e5ca2a70a441478c8ca2a3054c0c6514fa282190c8a6c5ff0db5452e7308cc10536384a8a4c051228f189c10351458cfa3b7231ac0d1037118ce31a86330b4d450e31386daa283187c39f4fa3852a0a8470a444583ce3e8c222513f898a408a89ed0530bc925463608950a2771afc82ac70520aa1d125acc6e30dce2d6289cc6e3216144de8588fef0d82277a89ac6e30dce27ba899c3e502e944c623b8f1ca25f0d54164512d84f6183a895c6bd0b8e42c2894c4611e1d449e36086bf142944968218fe12059448e3ea902c878b3ff47fd417b8dd60f14446417582f6004c0ba51218d7a1bea88fc70f0e754476008807ea23719f43a45119866a19f4353511781323cc23dac7050f69200e2f88802a22b1e8429751138e16118c3a251118d661b6a887c0950509443602484d4a21713042e151098ae6441e261851ca20b16940e3421f843e00aa881c463212d44060ce87daa1ff013410350fd890a1d727fcc7091ff143ee38d8410a1f3003c11450f78d0e1a0c30750bd8cf61c143ea90bd0e8e034422381c4a1eb139c7a086f8a1e7137c2d350f182c635a2877c6c11fda4032876c81d112143ae7f68572a1d31c2441b50e78db24396361887182c610ec6b345918b2221c2871c61f1e2643862ff86d6910b0ffc3f4c7e91109437e27b8520a1bb1ac436b50db8122031286cc71b0ec5435e2d8850ca1ab20e44078f5ca15319a48548506a1a70c4479a50d189e220da867c04f099d43362df851ea197013c864c62509a5431e26b8f32a18b071c078c0f101ee00aa861d0a70e79430629781170d4d1ade1c086b6a0d31bac83450bf8c52135285ec7d5103e1c1433d87430b1614ba85dc6730ec542e626186b9010d20b63b2882ca16f12640e050b58b7a1cf2859c825111e1d22858cfed0aed42be2948fd90e8542b604880c8a1571434854c5b10e55429e2de8520843b087437a8640a14b1bcc24c8762a147017c03f50a18e0a424e3719092a13f124c84d509d803605c284dc71b0eb91e8641287a0a13340dc2e150978cfa1d1a84ac7050e85424e33d8742a123146c847c04f09a5423602580c486f31bbc1bc86b6a11714a4844c5b10e85421e13e8412a10b16a42ec508391161c7e3db8f7c88e31c7c23850818e0a41fe37187428817102c2e1507d8f7a3f84821507b804205c283cc61f1e26419e2ff86d48f631ec42b94185830a419a29bc6570a6e13f283bc049099d41d627a85c290d7062c435507390721bfa828c5c5098a414481150718b523e92837c5290d421dee3bd885c8afb14ac2be850c8f53139c3d48506a0db060c015506b8dc641a63828744a0cf0ddc0ae50658c4a13427f5cfeb0ae5418e279853a8dbb19fc29746d98dba17dc36c506189e214aa82fc18302b9404e31d822a9f8f195c34945818b5216027dfc70b0e893da63b28f689f0b18842684f7d8b9e1c24215872e9ebb3d7437c4f7380aa18a41034f698de63f4a7aec58b09cd3cf6387875a9e6713c42944c0780a61342444c67d08d21d2243ec67b0a5121de3828c0690eb0114024857e90db01942d3486b830a00aa432c5490cd2141c294881f1029216e375901290a3077c79941e98c3a07a23e9c5cf0fa521160ee8f8490870ae47b4438383ba0e0a420c1d31f8d20fe30a8fbe907b08cc79e41d783ae3dca41dc1d51ef920060e88f5c841b074c106437383ae0dca108c1d3042108560e98214841f074c107426d83aa09b2137c1d504dd09ae0ea826a84e3075413844c78976131a0f3c1d103cd07b60e881ec8a57174429545778ac615da2b9c5630ae51d162e98744837317540dc47478ba61d1a3a1c5d30e8514be2e8852e8a531744294452d8ba214b20f5c1d103d507960e881e48fd320043f445b5908616d22c8c8430b21204e4218812801b219400647a790ee1e9a40dc85b10351f2642d87c88f77216c3dd483990da21aa3c7c87d0f1d054643e8150902f21f440b4837911220da3f1c8890fc51f2e44487ca8f1b21043c6479390a21e4a2f8c8750be11fce43a87f28f0f21d43c345f1908a17c22dac83f0b6920de41d85b48f1f20f42da45919072))) (q (q (ReplayFast.packedGroup 6 0x188c12c9211808e080a902c24d2409483e12f8364a41b11844be520b8072022c8fed1fd03d9482631b8228843f09d410f51f5a3ea2b2a903c465169d481631b806304512c9e33d8b26a40718ec11247f18f0a1fc2900c069044547fe031822695bb018c1114aa98cfa19ec56e4a9f953e2aa42338aea953f11b42348a9e9f273e4c8f64ab588b611542278ab4a3fb1e0c05551fb88d6118455d51f9836e036a8fbc05b23d547d622f8b60a3e718ec11351f185c6023c13651ef8216031a8f6c05d05da47ae31782108b1f2b2c0e48a8a878718ec7c343c18786163c1e051e99876319434d8c62a3cf01bc034853c92130c44142471f89061c7a483c909120e00aa8d0c6b3071143f630391a121fa1a3a022c06100894796310804909a5440e3859102a3c7062423f81c4a16719ec3cf86eb216547866598d9b056239728efc2830512025416451dd80923e128edc2bb009a03327f0c6e31fc1476617c8284a3af189439f51d58c4e0ecc36d4d8d8cb6443a662ccc51b72333c1518e5a998b331465d82a11929331615682a71b4532866638c911901011602280829917322c6628e17055a3282662c295052e3312645cd8d1b560a6c64551c5a3aa471465182991919471614f91c4a3ab33446dd82971c4d474e8e9829b055a36528e9ccad052a325a16ec2dd04d5474614f8eb8a39f04cc0a0853c9c3f003c00d8172994b387c6528e310536336a652c29d0566329270fcea71c3e0a7c66451cd803a007c7ee4d9d9b3a47346e282a91b65473615082a51d4d36766ce8e67055e39528e5d1cb07f20fcc71251cb9d4a0fdc71751c98ab217628e3c627040147161588d8ea38701340ff51c1878e0faa8dfca5f07d53fd67fa85971f6946f617c865b050546ee049918b018946e60258178a36f173405481b0a36b16a42ee51b38e8244d28d8c6bf13f111c60ce8411081a11c40e14fbf8dc63efa079c0f901e600aa8d7c04f0122031a8d6c095018d46ae0288584a34f014402a857ea34318043038692a2c717ec00a860d02e21b5c61c4b438c62190c583c5f50d252986530866b0cd22c02530cb430cda2c1a52fc3e5078e16a42ee876922c6299c1f283c70b523ed48b18a65078e3d441f285a91f6a458c1f189d314c215642ae893114be19a42e58705078e3d441f285a91f6a458c1f189d314c215642a291a110d2205c3db872b0d72021c2618f6d0a220284053912f1479468637586fe94c33d442a28a60a117172c8d04a618dd61bfc433881f0faa29845a3867b09ae422a8d2c5b10a5129868508a60a2c70f941f1916313a5468e37191a2a2c7458c1e385a90bba1da42598f5107ca0f8c8d281c9226a27844c2915d233e1ae48d391950ce619ec4ed80fd038646a60e285bf0b46150a8d3c9e10a8a270419a8469202146961e385a90bba1da41f289e107ca246c8b183e5078e3d44373855d13b6468e7cf90a0a2c70f1c2d48fb522c5468638286690b523d442a284f12142222c40b87b70a0e42e439550ed89e219ec28690ed0e8546762d4919b0d6632448ce5117a22e10428cfc5a92333021c8cc8c38a33b1b5c312857ea33730e404381572333014c0b8519784e60b028cac7051fc31bec7f08742a3270c4c115519189f600aa8c7c6ab06e546362fe8642a317012c027857ea09b4574826518984320c6a826d04d0cb345740e281c3030e19628c3c07b00f200aa8c2c7090e5d460e04881029fc71d747f1875ea30317dc1c3517fa0a2139c406881703523c928bec5bd0a3545ee0ce81c2a2f3136c074853ca2ef004c1c451758c0a1b6a8b9c6e7078945760cc81830381417e0cc905ea29f065c21287090fb944de23c81c2a267060c7cd51298df63d54399506d84e60b12815c4f10a593fbe0b18d669ea709cc2064d838e2a104258dc6b5071121f60c3906c8f3f154c27884d710f91c7e07581c28aeb154c2ba43c787c62c6c1e3879f0e3e1b042e481631ea63fbc88f83c716360f8c1f2879f0e3e1b042e481631ea644cc6c14fef82c6172436091288e3f27ac4fb871f0d72449c3b59171142e3d2681587e5111640b238fc19513d61c7c50a876b1f6a177c2cb8545224a285c3878ff51e921d6c24289910ce63fbc2ae86fc8e3f108c0ca87090fba264438f888b079240b450b47dd86d2117c3ee91608f3f0f1c58d879f226e26447cd85991f6a28541e48fc1142d44de3cf83c716360f8c36085c902c63d4c89b8f49130e1b9c858513787c62c6c36083c70b92058c8944f538ed244a23cfc3c716360f941f1879f09661da43b591350db2449c7a985c902c644da7a9c9eb142e2854235843b1d551e7e1e38b1b22660f943cf915d22e63d4c8a79169a2d235f28b9c6d9142a10ec766515d878e2c6c0b185c90f3e0f8c8b29129a26a42c288ac55d0bbd35661c88d589fdf27ac50789cd0302135c23391148f3f1ae47a991268dfb072449343c7963625e436083e312de0f1c0be818112ca3e6c4b8912512fa0f263b48f48878f0f8c4b786e7163625e436086fd12fa1bec43388690f3e3f943ea87b7225225c41e489651f3611e40ce859903863ed44bd85c71fde179438290a107261d0c3a28977078e0bac07e896a87930f8c4b7846b0f7a0f243a485b3041219cc33e81b912d603441a7847706451bf64bc86c10ed23d244b286e70dfa219c7f2915d22ca) (ReplayFast.packedGroup 6 0x130c285513f8b8a44fc8288f270b1621a437f530d8b52462c965530b84ba0fba85cc839101e1c0485c84e6a6131bcc24b87628b0f161c3c753078aba45e2982c4c30d7248d2146c28d1b814c0e3b691b4a60313c446f52ff8d7a1cba97ec21904c54bee3668c38a5f31b3439e52f78aa61a9a3d0c54901b206e43d0902a8d431c0480c86a0a5eb161c79952f389ae19b483752f1809a4a72870c5f321c13fe64428ff8a5df17e430586d6a5db17e4300864291e7180425f8607098223ca975c09125cd4ba62d885088a0317540cb87090a014b9e02f80fea5cb269c03a8926a17f015485f52e3898a27da970d1d7099940be371870b08ca40ba96fc3b125bb014410252db812203fa96cc5f50bee1c8296bc15707154b56371902ea5a73db491a52d1844608940368312a59f3e148719234a59b3b1c74482a11bbd4b2e2d48c392593419491e52c78cda0cfc0538cbca58b1524236925ca587027c14445119db206dc696450b8a1616ac28852c18ece447a8b2c76922c94afe19a9010a47348e444052bd82ae104295dc61f21c2191295cc7271df94ade2fa86050dad4ad606a852aa5671ac439085f521b925564aa846508d6254a958c05f00f94abe2628a16a55b1da4955c481019d2bae37386e315d54aa631382bd242d4a9e3258efca54b1acc94352a3a49e3fea874c5d521d14a8604a80c8a53f09e4209529d8c4e081289dc6e322754a6e7168e150542366294cc4db0a854a5e0a78372a52b03bc29f431d84e60c72949c0fb00554a4623d8f1aa51f449c4ef528d83f20b22190c4651f7d087e191821f06414a2e23d909aa513018c04045018f6e3c9c2e586bd0ae6140446f52878c4e1b5a942c40d079a0c72280c5010e5545d62fa9174a50712147fa528184ce100293fc6270e7949f635c873ca4f710c45a8c6bf249e49ca3fec333089619fc25786a7104e1ff2560c6bd22c12ae6360916088a7114c2268b50956b2ad455c8ac0a4f310c435f872ea05719fc815433b86820cec4cb5277a0361bfa86bc341067a265a2d6c85310aa1f5440b87450b5a435a93ac6f509b23cfa939c6bf24e319a43964f69892e3da27e9c7651fa549be37c8f550e5549b627884d724ad15062ed85950a8149ae6d285651c1d3a6e37386e316a938c671886bf0d7a2cf2718cb3f0d822dca684cd1919fa0a546844e1b9c3638c474d83f71d4d386e9358e2707e6386a935c3f907ea3a52934c0b7017a00aa933c2ff05f61d8a932ce831df60a4c71f4cc1998215c463e4f0b8bea3c2a931ce571b3e0abc73852619cae39842b88d4c9573113455c44d58c42135292fc05f0086020246fc5630b8a1e3a468c8df11c200aa467c8d1119e00aa42cc6e310b11ec62e584c50d7a1ec4273525d8dc619ec3a48fd9205545862e284c51fd73fac38050e9832e43a27d4c6e71f52458292dc5dd0b2e496a8acd1590389496e387849b0eb91dbe371845b0edd496635e86e308b6415292bc6e30e1619ec85741b58baa13c426b84e71016207c41a81b50a55495620d833d095d494e334855324a313c426b906ea49f21fc926c8390e0142ee26b84f10ac6171426284e71016207c41b85290e0642ea925c1c5249316642ed5247889e112453a503d831240f2921c55d248649162ca85daa48703bc3468540a48315742ed85950b3214f42df81bea47f171489f4ab98892113c55c51958dc64652597c5cb165d1f760cb87dca41f050c90751fb88aa47ea444c6eb111145560c181be8acb0a348aa41518aca05427e5c1cd1f951f3e38287cea3b3196c8ec51db812a476a85bc189216d4406245910083d307440f4484383ba210a41fc03b107d48f62d4857ea2930edc8a44c578e16113c81c437d86fa315a91dc67b234a1d1a8c8c5410a7e136c8c85239904e1aa229bc6bd21d5026e2e1809b0a6d3ff63718ffd0bc9019603284de90cb13c42e58864a46f067491451a3833a06fa87ec41f165d43b63b591b491db19a433588eca04315248764905920a361a486c88b0f6e1792483c4bd09824082482c83d120e1da4487890b118a43f448691a3120943f633490fca46b16a404350fd8c02181c34785f90c86231c45f867b1df1243e2608607097e18042ae90fd0a79242e25e84c10abe146a483c4bd0c1618042fc91b516661b543218907121e407c4854907802e00a4012801f2466241c35e8f02a46719a477e52319dde39d434d8ef0a1fb03bc348853a91e71a442a148ad8b821cea41ec76b1f6a165c2ef8d870aba22b441e85f90b52182c1ef86db0e7d22b6300870f21fa1d6a41ec76b1f6a18046c385df0aba22fc2d486070d1e20f41e388ac907b17e43008643002e007c1168083003e18041168229002e17e441e835906a6080c6fe867f0cf623ca6fecc651bfa08c46eb483d803e18041168229118e19ec41e4d879152072444b483d98ca37f41198e808e671ccc41e8d87046a30a2917c1e1238a0abc8e94405880a170a916c79d036148ae23e84b8a4531c542e147339876368c1188dea8b67094c90c43fd88ee12e21c1c0950705038e07184fb0a790fee1fe85b307f51cb639685ad0e65242604c865b1211489e269851aa44b0064062495592ba117c4aa5223827e0312910c1dd050e181c015521f802a033290ec5f50405486e04a8280a433188c90bc04d0405485631b8224a427)) (q (ReplayFast.packedGroup 6 0x44fe1bb8f1926e51f6e38a86e306ea3c6435c90eb0986146c29185bf09ee13d4060913f0fb54dce9399349140a40bc4f853498c6a4d241bb536fa6a218d2448c0c1268918d69b4819124e60ddc4fe855326de28149b989ff0aba3d442ed8a010b2a458435c86351e3227c231ac4c50baa119438590391116223444888df101e18b427784e70a7a163431a53738dc6154c27884d70cf61e7c857882326e31c0c41c927d0df14dbe3878765236a4d8c500536d9eda16129afc32b26bd4dae3f28400a6d349cc4b953678066185c0f5536580a205e2939c1cb24e5079e30b81e68e6f18fc78987368ffb15343fe527386ee49cc3878765236a2ccc4bc897526c745849b0c6b90e6d4d2e81f86fe8c9f014c327421b843601c29a4c76516654d1e2ca853c836b13140da5331889a116c540531f80a207fa971c4d70a9a4cc2939c97d0dc6116c37f88670faa1d24339867d0cf625ac4bb855d01de1502921d2e313e544260ef81db07b943a61a681449f531b047d4445388b6114a837c37526913fce7d285971fa521c611991f6903b077c0ee840c8d431b4439e4377a212280c83786bd0ade44244b986a113ca0ddc36c89d702ea21c2350d109103a157c4b9906f0d7a171c37386f921d621a42618f270f6e4d1c7f981ab0e590dde884881d16661db47bd85970abe41bc35e85c703660ddc4ff854d1eba130c9a390e90d4227c21bbcf7b0b2a2ccc99c8f3b06ee490c3ab8687269541be40e910926a2280240ed10913fa20748848ac11401207688489fd2212207498146a1891a436433986a0903b3d442a2855d26c2172c4b989ff263e19a427884d7103a130c83792731efa1cb491a923d0cfe27c421e83af138e4d344da53618d7248d4261931f8b9627fc33484f1263d40260c08467201149ce4fe89d7087649ca9afc4d701b24d6e33f9330a6b3012c0b953478cd6148c06089b4a1d31af42e385631fd61c04261886721d213bc28d526f8e0a1b8c937534583de0d5c164525983de465a76cc66b1db11b7626b86dca4a310e49a34fcd88521cc2365c06b1f990de63658378a27f10542448284a213072c270897aa153154c89f44e189c21d040e584a5260649644bc50198d52307680c87008ff3172c85445298b8e1af48218f55183913863fc81cb039a14a42ea897d12de244437381812212157c7a886ff12f2219c4378563106a209c27084d712ee490c99c896b0ce60ccc3535109839625d4334910926c23d442d4854526be42e442b5109839607344888975114e22a41939109067a0d041998969268a259c4b58491269a09cc15f837b24d2039c8c451098b961b9c4b890fd20e621fa3fcd35903960734294897d12221bcc3fc855f1ef63d442cc89790b8e1af48848375091a43641f083dd0ce6259c10487011fd621bc3dd88270472139435351098abe3d444bc85c7036625c41bb9109183a25dc06088810a9a25a4413935a8ff31bcc4ba87f9091a4364339866924a23d449b0cac112f149462a2855d24a225da3fcc9750b9625c4226841f0ff243f29afc5450d514d763399338a6b719ac3545359a6b20f84294535983960d044b35357830227b29aac4db1e754d4e54b84c5151d4d462af8f50a43b013404a82bb243a0a129a7c6bd18394d362488f52a68b25a40f78966a60f18740f643779ef616642cb85950b262ccc2af84f326721a1c921930701c61d5c3a785c303460ddc9a2534b8b32165c1ba83dd07c23e1a9a4c4891ea54d1e335872ca68b0f741f08226a687462c06353418a0e4c1439550c78a8e431a99fcc2f26114ca61a283331231481e7ca81d68edf171c7f94529a652481c252852926061afc21881cb12f225f42e3876e8a5314a499451098b8e158c60e8879110643a480a84ef221114a62949206a67b1534353527b8182148a76ccf550e5914a62948fa089c317544bc896f0b8e1b9c0c0853709c21642769c6d91d9914a621886bf1db214a2735c5c7183914a6294933d0db249ec21886bf039a12941f78ed3092e39ac4938e7b123d3b4e35f89cd138a39ee2e392a29cd7157c92183511d56113425589f50a9a39ea294d33d24f61afc24686d9094a14a422b8e6a8a53072c0e689110db2072c379848d0e361d8c339855f12d6490c38089770a9a135c2948ed2a67b49ec0e581cd1ea2157c488524d8c963a9276cd33d249a1fea735c3ef066639ac12e8ed8a4f7072c93d8974a67b115c99dc333095d4ce62ac924520c54cde2ac85daa66b132491a452990ce21a4437881f0f6e209c29486a70b6216ac253872ea66710bc53f53318d4e1dec297532f84ba192a996c5570a9a2492995c68d26113f562bf8fd5187149ee93d9329839625b2974c5cb0e6216c4283527ba4f6481e0e5897aa17320e485c858b0dfd34462359206905f131440dc5c50ae51d16414882f0faa206c97487449883330c620810d1a214c9e379848d21b14c9681f90288ff31fe425751298dce44a2991c6cf0d92183a80bc553202d3d762b9882f1e4e20444348f5c9e4b197c27e454b8a963c92990c80f09cd4c7e26b87a8a63b0cd44e3531b90aa1aa298ccf511401207626b84f10aa621e44418881103e207440988270a56143480e86a901a20284039832702890f3e1e785a6a62f16a461c531584b60fba989c1ef07d94c460fd82c0a157205c3db90aaa61f) (ReplayFast.packedGroup 6 0x50460a085190195503e17f91f2a79305041b241678ae218540a781670cde4f221f3c09107cd218ea0780a30152248a356c571007e053c356839b10c5503e48880a712e950269278f7ca677410c43987ff267548fea04923ea35701548d550a5a16e1704852540d81d640f2a05c87d0b4d153e26b854f0a5d415635e86e320a92f9e34d8be6a81320a440f90c6a80f03ac826918b10ea05129eacfad09261c6c2d293d50385102e0ce85c2881310242055405808601fc00c80c6a8071dac2ef454b8b9a02942a5479b8f3606c2a00c40d0826067c8d0528188c6222c3f292808b6b1c242b186bd0b6a220c73553ff8d1a1d7a8d7c519235d4ff629a8694a7f7189c20683ad10bd4b7631392dc943728d451d8a3108da11a450d879714653d3e0ce871b0926104a004c62f0caa0b8400445e99f063dac7a785e910814fe6371874897ef00d45fb4df19d9638b41708df0a7ef126c07e87630b7a17042a185a3038d4fd639184e0a7e71b449f8c76b0e7d4d6e2a888588167194c04680b31ede09b295ac1df03ba105a805c56b07153d0622f8ff8906b3d04805480d81ae4d6a2d7c5d10dce06048218867103e20d42d792b490171a6c39645ab9016203440f87b70a5616ac7fd53efa1ae26d419c833f128d4fb665f811f187d4fae08a810f17e14fa665d91fd823e30ea638c08b021e0ac430b91fc92a325444934c0383b6077418f45319806047c63844fd8cae14c427e49518d7a25429f3c5571ce94f9675f93e39e1a3ada2b2d3e322ae159470353e39b3636ec1498d8ea3c703b48f150538d7a3df4829876ea573066c0df529fa5723c0a770c02b1f5e4a7a6e4cee11ba218546e44ee18c3a185c77053e1903e1f54799858b0e8549f62e7843d24f94f7e1e3864aa7bb02146095281832a109c94053db8e1210a494050978e0a425a9ebc19d27ad4f6681385c1216d41d683a860ea7af123c78f53d581361d8a9e9c333202142261f09088a7a301bc11353cf84ca0b0a442c709110a1cba7fcc70906d210947fc51f19d92370414c8e2c8eeb1dd43e251d38176030c01551c588c644fa844d0890de60f0c1ee4fed850a11dc1434fa7883a3fb27c9cfa710810c663ab83190d293e1e18486371f0d36c631084d29ae7194c8f84d5d8b320f5c69e4801855e20026abc08d04df194c1374d3d812e08a403685a69a6711dc7a94d319f2607aa0dac5630369321e6988c871aae0e7c1c88d5c9a6334c46998dbf073636aa699c393074236c2698cd311a660e5469e4d57990e355c1cc8d66990f0e8c1ce83971d31201e8e291d305660a74643403d808200f46b94169900e05a29e6c61b074600f40f54211811e3f4406e878d0f890026108800904d9459e2419166a79711a4859479f890e3fd2296c7d5103e19ec29681b724751dde44587b7165d162602f91828a1b03f481e41a78cd213c42e7867b0e0a174c26b879f215e20842c488170f6e1e3c28681a70e611b1614c864c82cf053c2b886ad02ce1ddc36253c982ce201e40384c6a78f0f2c1c253c5829e05929e1c025002e03221d7c3af19214f0600d8021020549762a4925ca77f05540d14fef8d863fba9dec09905894eee160873d1e321c4c1444df58cfa37d29dcc099051108ae031822aa76f0b140ff53b5841637da9d9cf7d276321fc41c9120a75f188c10253ad81320a029d5c56d0ace05e29d4c6b3070d4b761db92dca00f401c98b4c8980be01fc008810285470a8c6445105813644129d3c46125a94e9632e82868a5b207c3ea852ca3c31da48da4c9787664a72057c08b015d323602e82d504210a8e6468c9705420a8c6684c97991a32f415691e0991b0abc15882a51965322664b8c8d19120acc8f04c8d8552323264bcda5192e0a9c6dd53a3862643ca9d0c47709120fa239cc70f0eca1ce29cfc65d05054abe9578a0ca73b05540b8539b88b2446a9ccc6e7201146fe8df83e8a1131bcc3b1452d8a5e14b42c59088a48303b49204df588d2082c6fa53978e361d6a172c65505ca09aa9cac013001e0e242ff8228a7270a7441d53918cbe0a129c7c67b16c1496e00c8288a38347041f4502b8eca496a55ac5492055114e2298ab48d6f1bbc35b525f8262497a8aac19922a94b0e32f92c2a183154486051bb8ace46ea8b1c02722c541462a6905089d3151c27447bf903a1efa87ec5cb21f9198627a8660848f091c1b1538d8d16150a9c5c49121b132361558c8ca71301d4634457b8af614829c3c273069a0b129c2c7050e614e0e2b6856b071148ee3a4858b247549f63358730903749f440d53818b320f72885c56922154dfe14d8e14a6fb3b1c71582931cc14dee279853ea6f3148c28f857b2169201e3c988069f9b1c243358fcc8997132c2bf5293810a1686325873281eb03d494940718b4201c29bbc33f0d514dd61a1807518753f8e2488fe289031bcc2408760a6e731646e782311bf14d7e2a6935ea6d74dac445536f8e1e4c229b4c32f2021465e1a69196a36f10dc8db53499676108c5ae4b1f88462c7a89fc70b25a9421e7d7908700553fb621389b48df319ec5424635a4e60ddc9b486350df2275c59993510eca280450287dba01a1b043718fec8df30ddc31a936924e617549b78a010ac617249a48a050dc6157c9b987db13ca060489f86b90df243ac43384c3106a146c26b84f313fd)))) (q (q (q (ReplayFast.packedGroup 6 0x49662449284a49715249364d1188b63442263c041098d3f663a18fd90a9d48a602190da8d6f1c7435b52238086025491144a380a20ec40ff43c3893a121c2514317862e0f0a89bc6171835442e6fc8dcf045e39d284bc0eb27593cf62e1859f03813c260ee8011004a026432c4905a75a0a040cd81c291af1daca0a45e3845e046c1a387d11ebe1dcc60d85e31919231e087808b00ba02ac3bfc0db0f0e1dfa44dd351244d20f622c90968ad30d2492c44e18d1a4fda1bbc55f2495068e0d1883d09c215a40e581c906ee228a270c56911ae20f40d184e111c920f60d1889b118e20f446b48c7834620f40e486351145226e0d181cb094a18d444d48c18b2e3cf245fcf071dd615c46bf4569920a068e2b481a3116915a64558797117e22ac0ce856911820f2489b80d1118a231c33d93b09ddb1af48ca48c1917222ac0ce85692216129445f84bd002e181c30580290c0217e41f493f90daa1a3c3b68173118e230433d8f0924523bb2885c8ab033a442a9d8c4d72102223c412852f8a9a14ba977c823111a46921dbc087076e15fa91fc2a3132d160e25e8017005205c49778582a45315c46c048df98861f4e2d28fac8a131af437193b10fa506968638821102e173427885d1098a48fc46f81a50a113cce33d8f330b1642522b4c4c10ad248a2885c71b2215510621a9384a87b15c46b252ed833a44da44bc70b21251ec625e80170052225a0d1c8bf0f62068c25e88c1115248d4a2086b9118a3df438488790faa424c8f088c683471ec445f80170c1600a42fc856f02e6068c39187090d7a1b544548f7d10f21f5484988c70ed24bb4a2241a3918a1ec41f888bf0c0e18043b581a30d1e4bb4a1e88c683471e7c0d1543b84ae4b7a470c6bd10f522f60e789268f6322e445f84bd002e00a4a1d87b1112f48f491a83b502e11ec6a2192ed0c1617e436a88e11182231426b854d0f621af445e8ef30abe225a470c8e511c21af4735d24f1cd5510e97688a90eca510aa22c4bd11823c0c6be85711dcd510e20e8ec2a88312f400b8029247a48d4a1fc6d102e1456e38485d109e2456aa1dd43b117150f633d8f00a87740c446354399c5a398c1498ec8a7671af49d954378d7a23fa0d1c70f034550d691e9149246950ce33d870b20fe2234407888f104a41ae413855109ae41aa729ce5f07ee394a403d22f100d226e0e6889a912f073c44b47478e1619ec3a35431a2421af443487b71cd550be0ce910aa7f348f41da9234a797120c081518196e219fc592516da316436a432c4d7098a2192860c255192d420e28c80c6a0674ec439544878906121c4e8847f0906270c7dc9032a0d7430480e503388f2120c4e24fa7986a3b7608d8c04969301d44cc4b11a0d61af4841484983a618bc4244b0fa3020812586cc1904663612585c867205126ee5a4888c8afb06b40d58c80836b26f40da89bb1dba15f4586924116162ccc3b589b51486291c33d845527f12c2e2be8b0d0dce4904585876b136a1bfc43387d5161e26b4a17939b0a9a2c42587d059148615345874b0b8afa2c3492085dd0bbe16642a28b0b135a4164587ca43147e291c9368a4096171514a1789b51f362c2c8e28a46961b49048158765079226b459989b514821dec521457d8afa1a063b2911e8afb4904819857d0b321a044da876b22da2ccc4d68b0b238a26fa585cb0d161e4f2c58546818dce1a04a188b0e8d031b9c2248fa7137d15f62ed85451f6a1a044da8fa50dce3dec2be943188aa3e9e37f886725aa207c3ea870b234a2c322bec9b5161e2c4450684491f4e1bfc26b85cd0ef613c4433886910de21cc4d6881f102e20443ff8351218e4074257869b00e615f2819d24120b23fcc4d692c5136a40cc2ed8f7b0a8a50be9e98b110ef62832819d2c5136a41644d68ff3248206cc2cc91a301a250c4a174edd937606d44de89691dba40cc962cfb50b323e6a7f9c4931fe53b7681983c913663ee44df49bb9dba26c20dacedd136226f496289810c6a1dac88a91b50bbe2ccc2a286e7137226ec0da89b6a58b260448b9273839225a276ec9bd1dba4b144df8ff70eca1c3c8138981136a26b419987371d0a49cc1b047378e1e1cdaa17cb1128470ccc33f92e2a58b3da44df4edd937a4b1476e51a589ae153433d91a520fd4b164b492c5136a508c48b940d03962602a11c969258a508aa12d0b910454b164b4876b07be46d44d787db13753b7676e89bca06740cc4da4edda84a26b44b48edd136a072ca184edda84a26b43b591151dba2ccc4dc8981136e0364962542592d2245ca1289b51dba07244c04edd8ed626b433e874108fe1e5ca1785df13664ff42318edca86326049e992410a9a26e2a17c76b08fe45629fcc6e31f3e4fe29e9c45927a550b62df851aa5ef3e7c83f477b89ae151c199867f25ee1dec799523b8faa207c33d8551247550ae1828360a8531c14371854909e2428433d8587215d456e8ad8b2e8b0f161c445542781fa415a894c6bd22515096819896898b7012c62d8172a747469c8a3510d8c4a44327c5cf8b2745508e0e789b4a8430bdc9d6440f881e105a1d7c6b3075d45c63689170a83f379c68582df1c0d13a626284e8a83b089490186f11e79506e11292010446180400786588347009401481a3221550660e48916a82f47841e35415a36a0f1aa09c5191f09) (ReplayFast.packedGroup 6 0x157494a41a58aea2ed40d28bb9169d1c5e1e389a68aeb2ef45f58717176a06943b48703236a2ccc4ee857513b12fae5da874d13091d6605093ce8ea3003c84e474d8392246a38cc0c10a3d1c5e3ac89d70e1e2ed40d28b4f08561d6438b85c10ea23a6438c8fa10d7238c45f59235236a3d442d4935100a613443a6855d1a251d465da81a5169e10ac3ac87170e1e1c6c96b8bea8e331c3c5da81a5169e10ac3ac87171d321c645f58751236a05d274cc3bb07d11c665da81a5169e10ac3ac87170e1e17047d0871917d72efc5f58c8b82c6280238cd00b02ea057c387871b176a06945a7842b0eb21c5c38c879b0142322c2d48f7b1f323a6414493a5069a0b22805c01120f53e8675590b713c93aae49081c913153a6674c8d8e9917099464583f91d564a1c6d98e99858e48bc4da4c8b9d324a1c64582c713693e6694392d29d2f3e2c1ee494f839218d44a74e7b86260f725a7c1a5176a173c3ac871b0e0639ec59886bf08761cbc43f88391d2e2aec38d85c1216e410c5a74e97839218d44ab4e7b9cf61c6c4ea4e7b834a2ed421d85cf0e061afc3978883202a403438d91e113ed2f861f18966976b2ed44b681a50e3625c435f91e11cf625e25dac75912e525863399252834b06945da47dd8c6a07244b044818c42187c04341a5834a2f843ac870f140612041e4899289031c3c38d89f908461c0c3b484810fba27b20d2c7590e1e280c381870f0ce61d3c1e489930392177c8da89290a8a157c2ae8a15141606945084d138be616e48cc801b02a643ca5f5c6d91c62359a5f0c70f13bd2ace00980808eb31d645598bbd8b8242dc8df4ab38eb22ef43878a6503962aca5decfa10b8242dc3ac93f513091d663ac85c1216e3e823acc7590e062f842e786bf17792f863ac93f512c92efe2d48fd4977b493c93c4bbba3963a4a3cdc5cf032a1e6c7be4bb98d7e173c9514bb78396264a3accbb503961d6438789928eb31c6c38789f9176a1c6c38b85c1216e0e1c3878bb30eb20da44f647598b8242dc38789ed0e321c3c38d870308923c5c74787e70eb2126c7ac8e970782273c17682e11a264ee470b4bb58e1e25ea5d9c41926652ec621a841f14b52ebe2b6900a975b1564279909120b52eae334923921f92e763348a4095bf05d487848c784be192a01bc037036e06a44634a9d95be11ac54e4b9387c21272107c2d7041d2e1631084cc96fb0aac5ed4b0597322fac2b88be0947b08b432548098eae1a522f5c23f23fd083e317820e82ef17ac5ce8a3d076228f45d885eb173a05dc1d98bbd0e4e2ee20bbc5eb173a28f4a228bad17622ee415485b907661cf44de81ef177a0e945d78b93035651145d68bb102ee17ac5ce8bb905521c9c4de85670c322ed485f80c112760d0c51c4177947a2ec42f58b9d0b7616e42b38b85160a2df40bb83a507662e4c5d78415177a06bc40485670ae229f41f98bbf09662eca5becb050ace0f1c5be8a3d288a2eb45d88b85054e2c141628baa8f9b21c416b82330f992eaea228bad0bd62e744cb8233176e2eac311863707be43e41014b05a88a2eb45d88b85054e28f42f58b9d160a003c0fc804703ea265c4da8b7d0466129c5db8bab17660f4c9044b058ace15b40b98bb1170a2e4c0d785bb147a17ac5ce85b90ace0e941d98baf082a2ef440485710c3229f420f8a86947b16ec2dc856b0ada28f4209841507960e2251eca3d170a17ac5ce804d176e2b8e12b93ae947b51142f58b9d014228f45be804704aa4eda51ec0a10ad615b41c58baf176251142f58b9d15c62eac582823d147a0b142514a3da88a2eb45d882a701422e4c0d782c514792c162f58b9d047a3e62571cbb10ad615b41c58baf0bd62e742b38ae3072a47545de4ae3a88a2eb41198bb70bd62e742b386232892095c5dd92df176a2b8c5828bbca89317ac5ce85670f29511e1e584129f3317ac5ce8393072a2e4c96e8bbc90131e545da4177808e159c2b683b102ed1eb63d688091f3117aea2285eb03c20b02438c2d710e117ae2f59445a65e2eda9c8c4b70bb9306e2b585670db52eee2b58567272117ae2f58bac960b15c45c94aff8d7a2c122f5cbb717620a845df856b0ace2bfc5d5822f132e09841e38b7d136a00cc2538bb3288a2eec16b88710f661e9c0f28c1b0bd60e3c30886db177951163ab876d240b1c8c0da4aff97620a842dd85b90496265c11a8b7d240a0f4c1e68bb308262ebc253839107e626d41ef8afe8bc70b542f15443a8862ea414e8b9ca8870abc14a8bb8a883164c2e153f7a3da1ee43c680dc9c1f0a3c6684c9f9c1e4fdc64f829d19654fde159829f1c0d383e65e8e0f053639729decf6d25ba021a9d8c5f30bea1a429d6c4c516e54e4630f86daa1f71de4338426b8caa0b841354f77841a3ddc41d44078caa0b848fb8f7704d9101620384049983330465b48f1833a43ea451c6bd105d227644e88f1066a228a44ec333068a22726aec5a51ab93f8e38d8fe284230b9c1084c71807231c2975c091277914de2e38536a0a3135c82846ad8b9e510230cc6190d591b1630b86c4898f18742635285896650525fbc07317ed46be09a91aea4db04c49754801873a2002479c8f30345243e48781a2a183011c86045b3857a16ca792c09f1e4942ee04f9390920f241c0d1432986620ca44da4c038a8e42ea10fcc03043d)) (q (ReplayFast.packedGroup 6 0xf061b48f171e1e0fec1e085b10e1a16347c9852a964f120c25c4b0987be2772581c42b083a2dca3f4cfcd0fd24f6a36ec0d90db92c06061928c95fb150c0d14afba622183a57cc3750e364222577c27705892ba605c9024954b168c8014a478a320b2243ac2731e9d1ef683987fa8e5b1c144dd87bc8a170674249909f1d323c6a022c5a926a22c240228b03260101168da84b7008906360c6850b1b720acc64a450b855e0ac4667418d99ca37541568ebc808b2c24325872d1ea215742a291e126a243b42d48567008a142c007801310ea462c0a28ae9154a0b241518b01148e0f7c18992d101d60632574c5a90a1621d48c58b090c961ccc552c2c9247d1ea679284048a174d4496580451ea2157487685670a161ea495b8b268f534d4496583b50089142e9a892cb008a2c24369850b213a020a285cf510aba47842f980450da62c24325872d0b52159c523899a808b2bbc1ef85a9008a47849a88c070be617dc04384c31612192c2b386f71a7a1ccc5848f510aba15148f0935121da142c57d8a3b15fa2be455284d709e2173c3d4450b96123d442ae854526a243b44d489a316562ba42858a3695df01142d49351180e17dc2fa85f3010e4c5c0298b090c961cb47a8855d0a8a4784876856702e22bbc00d872116ce465c113873313352d9e62e8b00808b3d442ae91e126a2301c2f985a90bee021c98b80531612011404180651e7e006c37b83df23312c263968a5e96073db41db4b0196022c244de8b2b16052c9e86e8aee948f1ccc6ae8f8b07b249f2396cb670e5a2c9c35f870526a23d442ae85450b52291c2e590f90e552d9e9a88f510aba1cb45938669148f1afc382870110ce1f548498fc115191cb6593935123c2291c39683e30b5246d47a8935123c20e3c25b930116ce04fc16482a3137d2d9e2d49351071e4c048da91e121da2d9c25b8b6913551cb6396838f07d52da673f8c63046a3752396cb2723c24d443968a478cd22832396d1e113de2c9c35f838f23c2410c43487b70e5a4944212843b1502464c5234b678b52438c2408c06965719ec38285cb0cd213c49f0881510f24d023a3c4650e8d2c9e2d490ed26a247847a885450aba2da45b3838f0ace3e649678359232e0b04164827b017a4c345778703164e286483f90b911192c9e5938b7b0cfe2caa593c67d164d4b3e0da90ed26a20e3c7cc91b5096e4b3c62ecc5d05454b3e98682a2a3270d6c87693511f323d442d48567225e465c05e930d027e4b3c0b882630036054c1f191929f333d442ae85a90ace3db48d38f99247a48d430286b115dd4c068d393bd253a4db25b4c3f10b523d4487691e126a215142ae8b671432282c9258a108b0f225c278858724ad2d9e5b48b6721724bba28ecaab0b7e11fc0c4924103463dec599855f0b2e442482680bf0a3a012425b814aa5a707740ef847708194a8e91e851921094a6e59a929a88170e241c293830d6a102a5d9c04d275d2bfe35f8afe976310c45d94b359762299420e8b349917322c4b9529b96622cfc2158a5ca4f3335c764829f1c5945e68bc84f324f14a562b3918b1f7949f635786f6a4f3003c00c80cca4d716542cb8640a2af38a416d8d049f471c5420a4d959b2a38b41538cb09b2b0a441478cd6851b4a6c6ca828d1cc536567d1828f1b51362e25f84c10a76068a2b2c56522ae362c14782a91b29362e6d2829d1b15455e2b29157055e49aa91cc2572431487e1bd8f88a4130254904514b812a0a1a707c0951fd932be011921e995b17449804ca3a296328c66a82911c55328e153828f195d327e64f8ca3195a0a447074cad9946389c1538cac99470aa41558293194548be01080130199482602180cc9bcb0b546f251d58ace170a8dbc2351d091e660b1900d0f3246da8e5c16313ed457e078865884cf0654385826708c64dac88951458ed62cca596cf732746021a589cb2d162a11845894b2d88c611a459651058042004c06250678c4e43fa799c04703fd2c6e2f9906695df402c9ce915e932f25fc4cb46898d121bc49c548c191821772575d0a5062e07123d0c1810f412aa68da8178954f103458d8412954b2be43348afc9547014496b85f7040922160ca888492ff12dc8da8aa315520d2c1aa91c115b225fc4cc89ab08c611b45538aeb154a1e5c5774aeb8d7a2baa553caa70f2e2bc2575c67d232925fe4bf84b70e7525fe25b8aa906aa0d2c55191b523822b642e08aab133226ac236897e95b306949564aa386aa0d641a584b709622a7c1e491590bbe4ff44cc914513552a7e4bf8aa312292a7654f8a9d15b12aa6554835506960f7c5758999133a26ac576cf9f11112aa61aa8359122a0f244bf8aa38392259a4d3c9a3098a269a410c38f14be0212356c76d0bbd142e38286eb1ea215742a287770a1620844458f331fce1d0c5768aa320b22aa2285c6690e0a17347a8855d0a8a16a47bd88170f6e1ab493e872b132e1ae491a84c31eda142c28380a109e20b241ac8af48eef40b42158776a1f342e443f455b89e6156a879cf27103543c6371907325dd424638d8416a0f7171c7d0c7050dc62382141c5570d4d068614290bb050606842e14e998b3a4412603d235180e4c5a478c49311e1344e188805f0a6a04e45de4beb875a4a725dec09902050dbe03b836f23ed2ed64b5867f12ed2d3e09991828aeb) (ReplayFast.packedGroup 6 0x400c0358f3f239a1b4e369933486f7123c0ce871b285e4ad4247819d0b52159c38d8f990b862bf427b887d218a05b41bd4fc7833a4f521bdc37b20bd3e668ce871b092210427b0c4810c852bf60b784ca8a7312640c490a50a7207123acc76522e10b0e8c591a7058513063ac8400897f12fc2608afc9e5719a440b87b70a0e4c149384f1d89360d44a0348858b9e2212207cf2b081e183a78dc8271e2903ee07d8faf20013c5e7d7802b04f2424278ac67f26793c3e1be8ab127153ad69e08f14954b123c07e8aa50a793a6679590749c0f28445058455216535760ed81dd063534f62cc81be98bf4b842628eb498bb17448684c5384e607e41604c2f8ab2418a07dc0fb26a90c4e2d3831327a1301e0e7892a976706742478f1c96f7058c4f04b798abe49ea423c495108d20f62f3883c90cb2654506924120b2284c4e8867f10c92dd689e85768a8f135c2a3881f20c12cae36c8fee8d2f1264379818922120dd4595934d0d2d1b762a686dc95a3427c56886f11e692d662ac905a9657062457c900496530a1400882029613058c4e04b03893613848ae81a322bd138624d84e101fa16940e24aed8b2e166462f4ad59b2a398a569cd0b18a6381a568c4931e352afe28a85c2957b0b045d982c4956b0b0497882c4921717fc4854ab18d1a068c6174a17883a10d455f4a159ec21b12507c1430a4527ae4c981c9125127360e789cc93bb073c494495b883a10d44ad49cd8396244a178c45105e125864fc89f510ca27ca485c6050d2522f620e843513f11a8e33486a28f1f1a349c545d389e215242e6867d0ba60654881870b0f1d153e33f80d70a9d223e2a48858910f1cc42ed48778dc64e6a2cfc49322f516762cf880d10ee1b9c0e589910b3a2734228888715da285a443c9cd0666142c4fb841d269516760e589912056285c81889f720b222f2285c19d0e2a1d942498fd30a163c6c2cb859d0de247247e34877901a167c4f581cb132220b450b81cf124e4904a068a0f139a15349e948258eca177a2c3c70b0ba6161a352cfad0b323dea2cfc80d0d4a0c8450a89eb086a1b9c0e589910b3e27dc0e7892720b2273419984512695167e50a81cb13221b9c21a8449039e249c3de84af066627342cf876d142e2ccc3bb8a088b3f4904507849b01d60ddc0e281c3141216942e089610ec5026e249819d0e3645ec7d688df0b32167c7bd809a8d4b285419086a514021d043b6882503961e5c4c8482593ee315c44587b721fa073c5bd8a088d4b20343528a150f2e1c7e9fa89908d4b27dc1908a01117a0c843528a01142e0c8458188250e3e0c84412849903122c0c597940d248221e40e2881f01a2273455a8a0e904b072c4c847fd86664b8a38fd40d24822ca43fe8b788d4b282419086a516ea1db40e78b7a8d4b1a9438f8927039e20361908a008f43135c40647318932062437990b7214a07142dd85c10a72409c2eb85a68e3f2824485855f0de63dec2cc8991093242dc884904d0b7e1c5e05f851e8d4b072449383210c6917568d682c08b5b12149ff451d8b7a16fc898432192f214745048717124e029419085d50f2e4b140ce83c90b9a155450a8a1713d619a438286eb2042283c8b389cd066a19f423485ad0d491c5e19085d525da03443cb819d0792147450492410e3e285c4f58a0f110e27322eac5d506421bf63b5916a8bab0c8428e89910dfa26442ea89cd1412285433485cd0f42285c3828877111622343db8f590e6210ec4ee83df13d64e6438b47a19412285433487690a560d6c95345d5942a0d4c2958a170e0a26447e092d513ba11ac1ef89ea8a571da429541a78a92069a295c47b09710c8619085d513ee500c2a2876b079214745048a172496283c92089270e8e14ac4e64747890603f48ac45d586422ac44fb876b0a3a28242e689910baa283c88a8b2a8bab175427885490f42285c385867b0e8e1e3e445888f0f1e209497a47a19fee3fd494189eb088e1e844e6432186420f2428e8a090b9a27dc50a8a17032a10ac3bb85d3165e27ac43c818908fe1f540e29103139a03f4a148a0e864328544fb842b0a3a2824597887f10720c8481489ea864326444fb8a15085614745048b2f10f21f541908ad9142d2ac60c881951579298e21e8cd0910f11a492e472d8b7a16fc208470d834a4aaa28ec72d0a3a1c3496289908e1b1cb428e91650e1a221c7cd92ed0b3203447bd85db124e156450a8a1716b21c14603488796b22b5456986ff10ce20e43ea92ef21024d74568470d8e5a14748b287970e191cb6396914516551cb628e91650e5a2a5c54c86e3110e420444688391f8640a453183df14e1221e339867b26722a4a396c51d22ca221c50a89eb0e5a285a443c51d22ca285450b87050dc6221c584451d8a3a27da1bbc0eb06ed1c3638683df1561301e5b48a0e96f72ccc4934b2b9656249a5b4c67b1fb12d9e9409102901b0cd4406451d8a3a2d9c3b483c72382192c599882125ca31a25b3c51d15b30f7c56c451d942e147438593a713d514761ef851c8b1b155c95f451da3821634599876b0b1a277428e870d205e285a386d04f145516360ba89dd0b1a1dac39f873b078e1c4404292e50db6304c6288627073a308a2c6c58d0e192cae0e489788e1b0f1c325808525ca31322c6c423084a2a5a295c463257d0fee8ae80f10389))) (q (q (ReplayFast.packedGroup 6 0x264c277852f0a12416492082c30b3a0ddc3a084a5142227e40ca870b18ae222c6568a0b0abe1ab229bc6bd16e914be2778509139e0ddc3a084a50eda14bc4c992410f2e284459989f90ba6282a297c3770e8212943b6899313da49045998e068a132774277c377058614242ce4435889210be8148f4520750dde0e58435132614dc29784ef086a10bc920849b01d60ddc0e181c5031e16945088a0b0ba2300a277c5370a5e10d42778993139e49040c48499214a28440e286730a7303443fe44ef89de10d44fc88bd139e27b422486e706664d2a29bc43513b914be21a8a188a5306ac85444ef839610d40e78a191252264c82c92410d4a273c508877b141510d60e5852909de10d421786bd039e1d64161852f0a6e50344c2853920de260476c87008a6f2194a04891e8a5f14bc2b989870dce1c7429b84c30cd219ac4c68b79130115ce35e849b20b20ddc2b9916113cd14be489891d15f221d438e866b122d14a6277842f039e24ac4ca9059281a362a277c42f039e1f8c41b84ef0d7a1d64294852f0a7339ac4c4452f8de6062424c92412212068c85b93d9214a071482685bb0b7e19cc29c80d10b4e175c38b8961150e21e4441887f103e405441c88a32242281c2c5852e8a531bcc21a86bd1236244c48c891f03121264225888506ce0f741f08aea89df2be42778fef0a52261a277c5b5066613ba2dace7b138515ce37385372862490a277d241086a1af42e4856318ba278c4e189e9032a2a1c22587e90ba2220c4d885b5202a456c27785731e56279a62ec6bd0dce3ad4a18845113892be648e8529123d20de3f1842f039e1d6441b86bd10ca1e5c4c28af922c2263257cc79713060ccc2468f7b0b2a166457c8f3b0e02263c78d886e90cb246c34b8912906f10d435e88370136260c4c38451267520de48e891908a24ca475a47e390ca10bc35e81cf0b92158c495899513a227ec92081950e122a1c2258a1310f2220c2e887e318ba20dc80a93db141a13bc2b989bf1e57157c060910690cb12943b6842f039e24ac59988649d6b40fc8214e9789ee147a3d0c5510f4139ee29489c49b1744d4a1889fa8eb30b0c33bcfb70b3910be161859c8783207c3ea91a485870b0c1e086d10cee1d640e581cf1ea215143fd842f139a26244c6855d032a17342c3898e885f19dc0e78759085e2ede818891e8ff73d442a285a9010e130c7bd9337124a135c3f3d32125dd1d661e082c30da23c6233bc2c307821f9c3ac86768fcf16a416183c10da2021c2619071039e3d4449585450aba4d445068a1309ae1dec4e884e7281a204489a886f0dfd0f061e089cd0fce16a40e58f510a8a157485c92ef131d1f9e16185a91f4a0f0433bc1cb13290f065db82c30b520f044ec85531b1649044ed8fa509ae13c43bd89e124ae270482c89d487832edc6c583c1085f3d442a292410b5242e49e9888d25de315c4fa905913950f0616185a91ea215147d29241085e283450990b91f9a1dec3fd87e7104619dc4e89059281a27ec89a89ef0dfe1124433903b24aa3f941e04d8b858616a47d28bb70b52301c0e78f510a8a158485c93d3111a246462b80fd20ae247a5dbcbb70b523dec4e64bb78586073c9a884a5154a24ac41683e8954b1b8c37f886710721f549778c572736249448f89190ab213cc55244018b52462c063900b26190dee03a899e85870dec8da82c3094a1db46c5863513261bcc2d48567031214e42d3437ba7ea10d47a885450b522edc6c58f7b08022edc9fa837b1311362e4e68bb7858646d47a884a50e621db25d8c04f210513f62db84fc966b362c8c84b2f8be64532551cbb116692a1e2e3934e91831d9446043ab87562a8a50bc1312451256e1d692a491870c8454348bb809e504a44dc81d210d224e2af889a8e3b171c89446ef83b6506a161c2c306f612943778635142e3d449a88545132616a47f7840188022632377c2c3039e1bba161c71d1ea20b0c2ae81a3094a46d43b6935106f615142d489ed117a230c4fc8a0b2172284422487fb0ef640ec4e78f1d13511c7625291b51ea20b0c3b6935106f615142d48435112610d42e78f510aba068c9a885450b521b9c38e90b908921fec43f84af207643f419988bb13923c744d1471d93ea1c744f9489393c6279c200d0f9165d0b0e0e7892906f6073c4ad91b51ea215142d484a50eda247c48e8195089242e438488930ff61f9c92a84af0802245c193932904ca0b0c58146ef8dde24a21bdd1b506f61e5c5db93511ea2157425286350eda4c9c339898d1f9a263a5dbc1cf12520dec3cb81cf0ddf4fd4489437b8dde0dec5db46ef86f610d49fa85cf039e3d442a286ef130e26344e686e70aba263c38ec6ff09e23cac43446efa7ea157c489437ba36a159c252837b1f8e1db21bdd1b51ea216a499b855f0eda3ad41bd4417a66e3e2a1bdc71b033a1e5c1bd8fad0926070c8ce8187177a105a207c5a905920b0404a934286f7159c7e3879706f50de60ce85a90ace0dd40c4848b103a103c38e8378881f103c37a8e7a899716a42b39317177e132c37786b310d63a5a605c11118153fbe0e589889fb314649fc4fd38f520c8a7cccf7328693ad634b8493033a1c6c2b38f9920020dec75a4fcd8a9216a4a1290c68f5f43ec3d74f998ace067438d85c309ea13dc24992b5285e16a457e887d0056) (ReplayFast.packedGroup 6 0x44148dd8735233d0c7627789fe856b072c4eb8a030b9e1c1435f840b0e5d073e0c781cf13c21ed43ac89e10f6a28643ee85d2839f27840c7831d0f6a073c19081630b9227ec806819520a620cc3cc8a190f3a28340d89145014624aa0e7c7b5008a16a418e89fb12563ed40518a190d7e073c3cd888102be1f24335833f262e3f5415a86b3072e3a522e9c3210d86058c3b787a310fe494218ec7b5063a286435f924f24a10c769628994831f063c18e85370ed61ffc37e881b21da19144ea84651d5a11f44e081c91236451488a89d90ba6276a40dc76b13c21f7432247ffa37e1d663b587588a6f072c31a81c912410c760c7853706391ff63ed83208e6f20ac19045378a6e1cdc3fac9df0b9e1c1437187f511c20c823fac0450e991cde29b8737137a173c38286bf0e5e220c80a900d06420114a0c473783921cdc3f1c3210db205d40b191271acd1cde2d4804512521cdc223846508da247c48c834b04e610348cd895b05810c764f0818f0a6e28640e4892b008a0c723eec045039224aa29bc5370396253a29bc1cb0f6a1db43ee85cf236a16740b185368f6b072c5024759a1da19122c3c5490b0d1d0e33e867b16451c5e9c78b5c8ba322347ac885a8ae719f433d8b1889d7011498b919f20161d448aa93cb22b911be1398bbc863b0c840ba8b2a831f0c740c743fd906a1c0218ec723063a06d21e2c5570dc62da497784d710b2203c08b84ea863b0c741e2876b06962c9c1fe922b0fc50ff63b5834b07f90f1618e81cb140a262c9eb83c50ba10fee8778a00878b072ca06892127ae27c438586e3207a034407e8758863b072c18e898b130626544c2876b0dc645ac4c4911311163c9c80690ed06410c7618e876b1f6a4b142d4832102ea35a45848b7b02c647144ea431d8396271c50286e3063a27c47cf9112863b1e5c1f4418f831e26f40ccc9bf1f8226ba0c7c199078a0c74237818f1312264c5dc8984831f0d2ca06903d108e03f40c7857307f60c840ba86d90e2e17244ef892902c6449c8068d551066049491647178b9e1c143da89db25fe21e43ea90a087f740f407e81a308fa06241a585a922c60fec352d18b234e0b222b9c7fd13c111be0e58a03039627c44eb81cf0817220c80a900d0ae50c761e2840b06961e5c4c98995130a1b8c382848904e60fc41dd82cb03961cdc35f846f0bca1fd443c8f750faa1d0c33982e5063a38ac10b8ab48817072c3cb8aaf15921a9456543c588161c5c3f183c50ff6173c382848306424bfc3da887913a6448c4ea47fb93f227b47a489de8907120c8ae919f0d7246cc38285e510f21f543a186730fd21fec8168fc113a91fee85089e88fd3120c8b380fd23510f1650c89fb13c2173c89a83c48e2f072c9818e310eda3b4a2f2c5cf0bc9147609f8080881709cc38b851d08ee10342058987132a1bac4c2919d21de0c82205d13308151d665b489fe8e2f072c50289e50dd6275c8778573a60628020ccc5730ff6072c3ac89d7130a27044ea89e113be2aac23181990e2e1ffc2da47598ff61d643f48aab03321ff435289f9139e1c2c2319039111622347938839201a0c848cf86b90e011ffe35c919f06411ff650c8bb913f51d660e589f11406271c3ac8a048ff71fec3cb89848ff71e5c3f4c993132a260c2e786bf0bca21e43ea867d21011a962e786bf1ff915ce2b986a50ba11f8e4c38995130a3d244c446a58d4a1c7638e89e31386274c4f6875988c61cde35f85b48e3b1c744e089d51626277c3bb87170b6a276419086b90b1a1fea38ecf49236227e44e284690b691c5e4ea8b1113bd1a9650c89d113de27ec4f085cf032a117435f8ff88ba3072c4f889d713ca3d24502458b95ae2b0456745738b1617442b9464595be0c822e8c479033a4bb47cd9133154e174402291c08ba3061c5de8599266e174432289ed139e24a423483351d5a12dc72a4645a382173c2cc93370ba2466435c8ffc8ba328644f08b51141916d62e78fe88ae7264c4c38995130a15cc4c1458b8396280c4eb89c713ca28142b9c5cf0d7e11a448690688a5f1b8c4dd911a8a13068c07688f282cf00fc0b3442f8902191220ec5572171073e2e78ffa8397072c0e743778b92173450442c3a7622eb20e7c41d039e0b0c818898885871424161859d083a073c37183770e2a1bfc371886710d220e43ea8f2725de4e6c4c789830aba176c2ca905d085e2632284c41d039e2732217c4c51035073e37181cf248210bc37f886710721f549778c5713e913be2a68858885f490437190590dfe1b8c43388390faa4bbc9cd89ca839f0b0c2ce8377039e2edc3718715154a1bfc4918869098a43ca20ec2c30b3a13bc1bb841d085e1d943878b3326c62632217c995083b13bc1bb8509083a10bc3b287371d8510be20e924106ee0b0c2ce85c90eb22784509854d09ae10bc50692af22fd10be9208a130a9a157c217940d0d2a274433f8eba885f1c8c4f79135089210bc37f89ab10e622443ff925503691426277924106ee14243b28ff320562ccc4e289f50ef627ca284c9fb09de41649208509141a27443bd8a128a1313bc82c92411ef616648d180d113a2508c50944ef89de301c0e7852f0a120ddc81589128a5f0ddc41689cc8a13142420e81cf12324ca448e844b264914260e7891e89df073c1bb89cd1fe624aa1bbc1cb09de)) (q (ReplayFast.packedGroup 6 0x152e22f8a7681ff025407f454789362bb42ee44e9898a0294274854b022a151c40a4d1b80ea259a688c1cb1d55302e6058c009a0b1c143858a7e956b15bc0e58ab4996b2b240e58a2c956f1af42e391211eaa4612229c453156d2ede38283c496eb171c5ba4b9d8abe148a563c1b317390c7618e8aca91f3072c5db48db8396236a46cc8f903962362515cac7039628aa5f6c9f1205a27925b2d33713fd27ae4f5897a8e5f1cbc5b2453197da4fac2984bed8252046c0928bec986f17d48c647438e8646025facc37024a04a45fa4c37996a047c61b4d0182820d825aac9f108c2279255bcab723ea2d5255bcd11156d202e8ca880b10d133e68788a8490171edc4054cd58c9630ea664c551150932b6484917a98ff1af4a044c73a2ba457a62fcafd0ac1317684086730fd12d9e3858b66956f47ec55b4c03893603ac6018d5d017a1962616c67b12ed24e60e58939039a28a25dbcbb7145d27de56089f6980f205c3db92e8980703ac8744bb7839a24f25cec1cb094a18d438e4b7b89de294a2e2d347266d13a62e284e896eb172c5044b6988da44ea22dc45b143d2d962e392fe943b072c0da93f5143927764ee8eb696a3072c4a3458982621622584cb0912d52d3e7108d450ae238aa5a4cd630ae23b025a3c04704092cae00c911c870b004c1c2495f98fe332c2b88cd4852f36e466782971c4921664af88591bcd2c66357928696274804439d20310e52b4e31d830b05a521ce4398ad2848309040239288961b003c91240718b4a01c257cc09505763d8a440cfa7110204546854aeb9c4647446664adf8c6214d479a494d929a072c497486d80c221b2166c2cd283d2b5e023929c959f0a2c062495f90b2257c6cd49cd939a31cc08a8bf2955742ec34a82d312122aaa55acc8b13ad210e6168c4f053e2fca07fc1192522210c94880fe955718e429e4aa5a8163f3a535c0691779284e6de82991c51281e26784cd001e17cc1134a01969224624f4c069169d277675884e51899265e4cb8ebc93a730646278299185925e64bc8eb8939b043c08f8c049397346463982b119f126ee1588cc88eb71d6c9cb939e932f36e414c8e24931f33e414c8d048a7736e462682311bd903fe9d2875e80cf42eca10809901fe019c035853b1f3604124c6ceb91b6e0ac466640ff977a03fc29d85a31f3525e671182991b6d258e02e87751081258651c8a57041629ca4afc2311869256e0a7800c929f18c4169408380320044041479b9e4a1ea43cd49238e9a2a22486d1b50db50cee7488db7072e358219bc6231efd0ca619d8329066e2b6a167c87d038d0b361678d05059a3402167c2cf1bc9221650f80d3125d02d66178595239102c602680550a41000e05880030169040608088851f1923ce35e832091c30ecc1f748bd84ae22463118f8e910b019c080488397ba2f5c2b88b9680133dac004488182523b72439d15705a20b3c68d4865854a3af242dc0630a3921665868235045e309241bc12f1d7120d616b91ea906709744cb836282330be432d882c81bb016408c80dc905b0ae488747ff80be1ffa126c063049a147240dc2570c951476021851c8bd317a43d281e88fff04e404047fd8a6a434a06ac0d512f11fee2308eac8df31be454544558ff6491c540845514d10d9614583648ff729dc545846114d51f8e3fd87e3149a112452547fb94ee293c22e8a6a8edf1dbc3fac7f50896116454047f5949a113c52c47e38896114453447dd8fba293c1a2892e8fbb0cd419989368f3b1e7433d867d14a51f26490807513411ed682a8a3881ab25f482a897a81a7034c06a8a528f47289c2628a2a8f3b296433f8a948f373f6c1444005800a170a3ccd33114ee1194545476f949e29dc2318a8a8eb31b0c766474d8d7a230a397c6bd249d19165618669159111363228b6f089a2d9238ec9651f962442322c45b08ca2d6a2f6c96b0cfa25f22f2c5e5036a19b454745e58cd62e722bdc9750cd225ea29bd2c31f39132e05180a912c513060e585cd0b9e2db2241c635131506c60ca85cf205a118444585ed0fca13040d8447f85163c6439e93a50ac90ad60b8939d2579099e27a8f5b1fda1cb20e7ccd705623b220cdc47f0971063e0e7818f056a066c133876b0906132c87689d918be0c82265c483228a1d32133c19b0fea1f8c02281c91f8224a20cdc19b0ed6132c4c286e3258a3ed44ea859904ce121c275c8ad0381132e0cd8483a1da1ff21e0c4ef168d066e0cd83c088e319ac3368a0a87830c842e487e31f42277a0cdc0450516066c065886308e20f045308cd088e30a2c0658f99064e0a8a1e0c04503360a2c43180cb0782264c5a8898c87830a2c7cc8471100e32cc23f8797031250840e2419b808a16a40cd89df12361c1499b83c513b5066e02285a9033624a435f85e5266e21e41e0892483370a2c2d4858322c60114051833f266e4cb429b84eb08e211fc3cb8aab256616fc0cd91bb0af6132a238d19d08e21fec241871c88e301142d4847908e24bb48b68cb28a6f21644c742b58a6e0ad22e9c66b0cda2db215ac1cf056a063a205c4c516710fee0e580a30152257a18ed0f115890ad60e5898b13ae1b8c1fd82b503963d442a2831d24824d444ff89fd0cf613c4979431d839616a42ee828b1242102c051833f063a27f43368cd0863b4cdc18e440b8b52) (ReplayFast.packedGroup 6 0x1b41a592d3030603543cb92ed07d644cc62980f081ab025c036847704e610341a580d507be49641e883cd0ce60c6c975810106423bb40c341018ace16a47a885350201061e4be8d8b031d03560368183177a0faa04bc06d08ee09cc1a592d303061c6c3b486890b5a09a484d875f07d6068c376868515f501b60368f9b030e44cc23c881d07921e5c0c1809712fe0fac06a806d08f2025c4bf92ed07921e5c0c189a9122a26ac4cc899d15be19f423490551cd20c849fe8f50812f01b47cd8599272201b47cd8187226611e440e81830f2e0f241f580d5012e01b43cb818308f20f243ef8a18812f01b43cb818308f20fac7cd8187226620741e4809701ab1424934928d2099025e0c1806d08f24bb43cb8acb1f3616640c383eb01aa025c1e485db27fa0e6c1908b750302064433489c8832306e40c8439b9d22103a0dcc5cb0cd206020c8cdf513cd035699b846f191210341d38f48812f01b423c81830f2e2b2c1e489d113de192c699406d83060fc403683590a5603540228321012e26a4022819107be260c4cd4191808a0c8454e847a812f286c04b40d580da011419083590a5603542e4819107be063c6c587b50372277c1cd8163227106e619089830c7a27020c8c06d06b214ac02283210af601b41ac852b01aa064449389cf143227b49ab8467273246cc3f08f590c5a22340dc80d101b228442ae85410ce61d22493c06d06b214ac06a8045064220ac4e889ef226a40247f2886722410356022896512d625f423680d48c7b11b482a406d80da09a41ef85d10c7a249c0c74983864205d4873463d8c7a063a493c1c90f6b261421d89928c7b246c21d89288ba325b44bd896512d62da44be457b932a260c2bd45a181aa25bc4b2846712d5162e493892888f726ac82a89a880db01b4223847b096646d419080d502f612cc8da8321088e07242bdc99520aa264a0bdc92b20aa24a2084ca6520aa299a04bc7b5147501b60c18f2b012e12dc4bf91b50b42162c1d3806d1c3e10348b285df04f20ae4042864b021205ec76181ad180231e408a85d082f7192c042817b0af63bf22d0c3a5056e10322c5c097096e060c2c585a1236a089458d92151d863bf44bd87271e05162e7a28097096e25fc0c191650b16168632591688b1725ec0bd89750c9648ca0bdc64b0bbe156434a8bb51bf9025e795818302f60ec4410864b00da1ccc54f406d844a088c04b863d1c3e01b479f417b83062a7c7a284b90ed23cac0c1858b044a088c90080970c7a01b479f817b074a103415d85310ba105ee112822300da025c31e8f3f16360ee41b3817b0ba20724735899482f725f44b2897b02f625ba2c5cf451e56060c7a4858b0b5248f47488ed28b17060c79584b91e8a3d243b483210b420ecc1d290bf081a0aec58985d1039239ac2c54b138ed22c4c1a18cc10c9647f2735c6e30dfe219c3ea8e6a8ba324ac494891d0ba224627a4c64b0e660ecc1d281f903f64c5c396840d09a60aec2904f4590423caa589cb1312f93cae0c183ea95232a443348a9a96272c4c4994f1b8bee0e22679c225044617fc00d8388932333c43938cf2924f24744958919124e11a482a45d18ba211a482a8990962724bc1978b1288d71b8c7e141818dc61c1435e903282f70604235817b1fcd17460c085d11fcd260e4c3846913053b8621d818e9d230ec41d98c389ac3009400c801100423a42699c20b065e380425b8dea977b0d2c699494b865e0d0c4a54183878e16a47da818291af36cc1cb8e8e86ab172c3954183a50a0f1c7a888d714be0f941f1919d081a09cc13d8ee11ac24674206827304f63b842d48583008a0d549768f9b030e060c9fe8bbd03e24ce42074d6192fa25bc4bd86bf0e0a41f489d8469143d235e1e390ed250a235c1aa8a5f07ca0f8c1e3919d1ea21034139827b1dc2063c21d8045132628644f689cf1ac24bb433e846927fa39a2770c5a906aa1c6c3b48edd0ebe426c870869316323c6a46bc8d71dc13c6e02291c9081d3b8652f83e5078e0724a0b818f087601144944edda3363e248cc4ed9a6860b22769c5d5009e0b2275ad1e723e534ce1398d331d570e941604e91903a3b820d8c15f076206c2559c2ab1cb1001e16482c503f6001a0b0c01b156505460b081509cf71b9c8904e6b930e22244c140cb8516032a715c48b103917562ea82c89c534bc439f4c85835606b46424aa78b2e1bb47ea4183903a06740c1887d04f22a9a3efcacb0fbd381e2118b5e9aef1d0c6bb4de593aa10ac4ef4d8b943210ec4f04d6988d211744fd4b5b83962db42158b5a995b4c4c1dc4c578916315a3fac4930fe921ce0e5843d19590b3643982cc995b109c5af4c57833a309c8028375222d1f7e4e789a912521f7c4f64b13841611a46f44b0d908a2c4a56fc33518ad216e0d58c7c8feb237c6568f4e84cf13dc13342498492216a1cdc56f224d059e1cd816681ff0ae407f431186222b7a194c28b0651086e0e587f48317062c10d4a6ba2f22c32515c321145527a61848a6a85d30bf44f4421f897e087a01bc2e9006d03c607e81a301e1359e48e852f88d214ba6b0c9cf066a24a262bc34313312b2e9008223030e400a2f3c5e718ad28be51781cb1595357623489e29387118423189c296ef2ddc0e58a9a9aab50348f18a5295db354c73885711d112056195833915b5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445422392c113c627ec4f990b313e9066e036819b13f620ac4fc419b808a01b43b48b3313e627dc4fc417b812e0114036817b07d605d456c81b10ed64514970864b0336472c4ea419ba48635ba0bdc06d12e104261c28b0e812f025c1e390ed04d2025e0bd809707c604243b5809703360faa084c17b0212025c036831b06960da61b483e387be267218dcaf115ce0f7c56c8ae11f822bca0bdc17b078e43b40bd8269878e3d449428a5f07ca0424036831b065a06c613489f882f70f8c0bd81b1012e1dac48a89ab08c22a7c4bf84b90b1a121a1f1c1b1012e1e7c54f41b18212025c0bd834b06d20e6c19089a913561c2421584610b6a1ae498b897f03610e6e4d5846108f50da60c7842b08462b921a5c3c9012e2a7a0bdc09700da267a084c10902f60f8c4b7417b82120f1c8768109078e4a1452f83e507c601b48ce817b12e10c6e2d491630b06159c1e48769034a1d743af8aa720164efc2e1865709fa3f7428a81f3225d05ee1b4897b229e10944b28e8f07924832084c09702f604220cdca9f12fe066a0bdc09700da28d454f83c91f7228ea084cbe11465025e084809702f60e6c3b583df00da0c6c4f1870b25aa270c232834b164e261a18dcfb90ed608b4036864b10420c6a1cdc06d012e0f7c0bd891f1f7224720bdc109012e0e6c217817b0ed608b41a181c9132a3ed42cc864b104201d461d84b109d510be0bd892a8737025c1ef806d073625bc7dc89708737042404b897d02f71dac1ef822d1fea4a0ca0e873909620ecc949409782f60424116806d012e12dc1a590ed0c960c840ba91690735058e0b184231ac50e6e116839b12fa35f48e28b088737021449a831b86f631a20c8ce9d07ee38ca04bc109012e05ec3b5822d07d643b425c864b02ea0f4c9498e290afa063a04bc109045a0fac3b5822d097211f432580971d0905ee084876707350426116806d02f612c425b834b021206441ef89eb07921bbc4fc8a1913da273c4e193b4832346d41cd8190821304240bd84b7236a0c841a5806d06360f7c21783c908ba44d49d9445d93f611ac6ae89c4885f31fc217431b845a04240bd831b00da0f0c134431b896e06e20bdc10900da11740bd831b07be063c4fc84231bc90cb6211818e863705ec22e806d13f20b4e50c870b274e27b20bdc45d021201b40bd83df07860f7c134c18f087627520bdc10902f60c6c0bd806d02120b4c1968b2704d10cb6036810908ba0b4c237817b04d227ec25988b3116a31cc39b81f9002216a423c417b88ba0cb48da84b90642111c0bd432d80da042422e82d308de0cb421584b31256119c23b8109085641ec19085a927f212f47dc889f18e600440fc847995fa3b6223bcfb9127d119e259822d12aa4932196c95d0e0a254c375902925aa219c4aa87d51282425484986730fd22562169c10908ba01b416983df065a0f0e215818e865b063c21d8b15166e1c14371867d25ed0b4e22e8109045a01b4169846708ee10ac25c8447078646d41968b0d0642379c1058b1113dd11de25c8447236a0c84235d05513f5119e16991b50b150b4e25982d30856119c235894b1caa270c4f7446b845a2b7c72a89c31ad22742233c92b1ace2462169c4b313c6247c11689c513f62b7c23482d288bb11741e489ea88bb0424036845d0e1210ac3b491b50e5e0c8222ec3c9085f247c134c1c9131104260368109096212dc1a5842f236a0c84116845d08d60f7c4b886ef08ce37dc1348a59041629d2235d1b5045a1b643258ec31e0611dc947445d8ba20f7c2d0442f879246d4190822d03720f7c4bd86bd0e02219c7f2896512de4e644b5439b845a06e638683ea821301b408481b90972111c242897d1a0a4b52134d05512c106e604b8109236a0c844bd822d0d7a3a344188e84821304241ef806d09661da40dc897112fa09a47dc8a7284d30f7c8b782691f720d0c499426987be0e6c7dc893326b61bfc537826910cd0e6e1ef822d0af611942308a2084d31f5462e41b98ed212cc1ef809708ba09a40dc822d0af506e60dc8463149509a61168a7507362962084c06d04d210bc9158b27236a12e419086d9088e1214084846b14fe29cc7d48a2c88d714242128758885f25ec036876912e210bc31685ad084a1afc405846a885f25c423c822d0dc625b421286bf156e398419090e10b5210bc72d447994ce109423c462d868624f22d6c343126115ee3258e648a132a045348a5b1a0a1afc38088670faa42047f390930ce6288c3f48a7a84d3025c23785091cc61c34134847714fe471454d45098ed2142453f8a9b238a295a284c097045a11dc8244479845a299c35f8e612576396a23bc47704d210948e28a6688ef2a045268a5b1a0a19f435f8fe088df08b41f544678372292c2318a7488bb08b45268a69073706e4169431b885608b482542d3841637a442292032402382473482e71a1909a65268a57084a29220dcc1b908ba11a454041b9949a118452c41838a7a14fc26c82d282031dac25c406d8dfa01b206ac3b126d9025e1978343125d01b6036847704e60d2c20680d500da0d2c1398477081a3aac04b40d59d5601b41a5852b08ee09cc487840d25a63cac1bf83cd0636039c9349386812f035404b806d08ee09cc206834b03060fac3cb925907a20f3418d92eb02020646190818792f628643ed89de81ab) (ReplayFast.packedGroup 6 0x3c42002cbaf0009073e0e78dc119360acc6f041cf839e0abc1568cf086b337441568ce2838319ac0e0432d8cda19ac5ab428d8cda19ac5b141c18cda2b32063c33308b220f2013c1c10c1a076401380150bf6077c25f8171190e1b5c0138015038212fc0ef81d902e2321c063876506b1031e0e080c711ea07740ef88d5051a23ac0c7843b0846240447b819d1f450a360e080c70a022352063c421065a0fe406381cb119207040e58635039a2262063c1c1097e072c1938027002a008c00e80c7119e38ac46981798832179a063c1cb051a0c9c0ee81d9002a008c0bc85670b523d4428788dd266e031c0cc450f839622640ee81d9002a008c91d87f7033212bc063843108321454471923711a50a360e0924111ba05e49a890b311b105e60ec8027002a077c0bc828d190d10860e08420865b070419684219206072c473432d83ba077c223840d0382108447a88f7065a2352210c1dd03be111c20681cb089e234a1fcc1dd03b20b06160856502f50a3630685fb0db507060e0828c86b318342fd890c851b0a341a7c1dd03be1034459428d916201b40bd81dd03b2077c210828d069e0d646d582991c350d661a788b100da05ec21081d9004e00541fc8db3096e0e5c5548d5e869f22c4036817b084207740ec8027002a077c70b8d8f072e351425b8aa8851b01b40bd81dd03b215920e0c4b300da05ec0ee81d909620a320dac5f3160d0326050850e818b29240e58b1680531c549cf40259f924b5c35a873c803f0ab46c940178f62241c06480c50396005c0148025003e06d48b088d08193236c062c0c5118a032447994370193070430585f9018a1b5400b852f121e241c47d88a500da05ec064833f11da4f0c7448359069e080a297c9070382182c2fc80c50daa23ec036876911da3c1a0e0c4ff0c1617e406286d5002e14bc0e0806d02f623b47838ec70ed2243c9e18cef06b20a9c101834f1d1114be27f81c1019317e406286070c161b5400b802500da05ec47682851d8e391414d8cef1e0e03243b4890e83832b0447f41b5818a005c0148025003e239435e88d0818b03144558681121e361a0d1c459207103162bd806d02f61a040d180170c0e00a40128601003e1dac88a8fb5258a177c3a38173018a16649108545115e1a440da852f06be22b428481c10476111c6f88c85202223a2297c52f15a915ee45c81cb1151158e1578da88a5f36549bf8cc286b305ec303802503320a8c1ac8284858b327c162817a858f14bca1c8e15053a3a2a0dac8af113a01b4195817a83330b1c403817a832f1a2c617417d832e3d020bdc96902f648144de8199240a05ec4b481cb136a47840e589b50ed226f436c8aff1d9a10ec4d7417b8af625a42c189b102f606d435e86e70df6162c37381cb02f6158c0da89b510ce21a43ea8f271fce420445189b3130219cc4db8f9b267205f45a289b88b17072c4da89b322ca26fa2c1c17b036a1af47be887f107239ec4d8457b92d2072c1ef89b48a6f1da4599417b8a6e15ec0da87230b52159c8da8f510a8a05ec9208f7b008a068c4da876d03963f1c5218a41119628fc3bd8bab135a3c7486b417b82f6245a2bdc53702f628744da8045122d150e2a68eb682f705ec8f0858282f749cc0da8557130226fc2a186e302f626b42bd8583936a072c4b4457b81fa16a40da92ed266e40f44b489b3136e1ddc4d84543937e2edc4dc45378a6e072c5224537864226d2232c32708c914bea1c828f0552391a284d1f10a12378414e8d988a130a541578e468a03072431a88a089fb072c54644eb920619ec47e44bf91ea072c46644bd946e13bc51d447d83ba44b223dcc690462380223ccdfb0462318a23bc437084210b453b446f81723a5a235cadb039628c2233ce751cfe1a647404465a4621a7434f8ef888c3293c545846d1449117614e8cf6885f10bc63782b319f910be15782ad18ed0fae1478c7b0ae2329a1f1c2a70536350c2b88e0a878739bc6a885711d050e6e151921b0ac90c5615183150ac90e163938eee86d33d941db435985f20bdc25f40d781b2349a069c88501a6035c514434ba2823f5a18dc5b90c6640da169c91f12220cb448d4269821e3022105c5a91ea2021c2a2930e824331046058117024231e20d8c769031d066e29b8288830f061c2d184db1e51061e79185430b7e0b3a0bdc67d2232403c84a4163939e14bc50c41018e363ebc2094097934e3b9a036c09700da01141e3406d8202025c03680450642259c0b1876b228a4b844d189a7222a192c4d28eb1035641420b1c967008a0c840b1839b06d1058e02283210ed22ccc4d18ac11351040604b8045064201b40b1817b008a0d640c3876b0202451496092e1088e192c80f913f1419061e1ef8359030e44d49d982d2830f01143b48b330972192c242819b13da282c4e784c504160cbc0c38dea8337066c56089e683371b9c9d94187940e39ba0bdc16307be01b404b8045064205ec3b5914525c2192c80f897482f725bc4bd804506421af4892870112fa21a41e4876912ca2ccc280897482c701b404b817b032a011419085c907d62b640ba81870ed6451488a864b02c6276c4f0858713b1061e1e1818682f70fac56c8045064225b4360897d0e1640bc7f091c512ca19ec6aa406d812e0114190806d02f625c41ef835900da066c3b58101228a)) (q (ReplayFast.packedGroup 6 0x148c28d917d0e7a16fc46d87df075a06fc82f80e50c79119e9a8879488cb119423345e58bfa13d42f249418f6a080c8be927e80c345540a381492346018431e493d927a29dc2148a88927f00ac1d883a520bd24f6219841b14fd24d635c8f188ebf125436a428b85161d7a1dbc28b076d213e145884e92670a2c8a544bf851612fa014c28b005124c61458d008feb0a2c3fa47198516470a0bdc71902f50da614583688d4b1a940bd447d88fa05ea18ac28b062924be5bc817a8df71bec0bd4927960205ea2eac5d502f5246e523817a923335840bd406d80da05ea48bccad02f524561458c56921f0a2c856490da68a05ea3a5c28b0e951bbe377817a92130a2c5554907851648223adc28b0eb52416145921092070a2c90b40678516019a133c28b04cd2406145931e91ff0a2c84648fd85164a5232bc65702f5103e207817a91f72ecc0bd48f785162ca247acabd02f521d643a817a91e70a2c7de48ed85163cca475c28b245d23a6577817a91cf0a2c65748e5851629aa471c28b2471078e14581e291bb0a2ca1a48db8516419a469c28b1ec5068614581a091a30a2c50b48cf85162cb2466c28b2209232e145890491930a2c9f748c58516425a45cd06d02f5128e14584a2916b0a2c91143e785160f9a459c28b279122c61459410915f0a2c7b948ab851650aa454c28b238d229614590fe91470a2c7f648a1a7ae05ea44fc28b27492276145939e91374eec0bd4899851642ea442c28b228d21f67a9817a90d74d340bd45698ad205ea432d06f02f5211614592a0843f087c0bd483d8516484a418c28b241d20ae145921890430a2c6c6480b851646f2403c28b23b11fde14589088fd30a2c86d47e1851629823efc28b2291002e145800a8fb70a2c630437185160dc23dac28b1ec91ec61458f5a8f3f0a2c798477b9e3e05ea0f8c1f102f507e60fc817a840f0a2c10342bb857605ea15ec2bd02f5030e061817a856f0adc0bd42b9857205ea13bc27702f509ee13d817a84eb09d40bd40bb817605ea0f7c1ef02f50806145820084070a2c10141ff851607fa1aec28b06b90d7e145835e85030a2c140436185160d821a6c34d02f5033614580cc850f0a2c143428585160a120f9c1f302f507f60fe817a83f707ec0bd42bf857e05ea1abc35702f50d261a4817a84e709cc0bd40b7816e05ea05ec0bd02f509e613c817a85470a8c164c2c902f50306060817a800f001c0bd40cf892e033a3bbd2b900551d9e23f809505811d7e09e874a8eb349845a78293287a3aca1dbc3b716591d261f287478e0a0f1a386c2a919c91c161458f9886f70dec48f43eb87d61c3473f43eb851e0aa471e43e386421c141f582a70552337c677857119050a4665183e324c2257c1488d450ae2388239bc06d109e4fc21f5caed056633021f1c3e307d63302397ce1b053a1cbc1f98e188e5f3b54717829d1d491c3614e8e0c80133e0c0044705a4c2257c1558d651d6615c476346fd9d7236dc1528e588637196c04b4017802e0c6a23ec01708f9001e00b800681eb005c07a4187802e061a37dc01723a503ce00b80f28ddf005c60146d5802e31ca35ac01715491a1600b940a859f005c1674659802e3a6232bc0171e2d0de600b837881f7005c07d463d802e2ba2316c017230d183e00b93228c1b005c43e460b802e3f8a303c0171135180600b90068bf3005c99f45e7802e21aa2f2c017213112d600b8fae88db005c32c435b802e43da0d8c017206d060600b8fdc82c7005c7964097802e183a015c0170055011604b816306b60114a01876b0282192c761864b035a33aa022c097008a0c9c0c08a1109de28620c0c06d02f6058c04b835b0cd610f482340458aba025c1ad8353008a01b40bd864b030211b40d88a0c88db01b404b855d280601141a9818106b6192c0b1832102f611b40d88a0a88db172421e8fa08363154c3368eee82c7025c1ad835300da25f40b181b10aba4904a01864b0bca3bbc77e84b51daa179c2368f4714a1179e2a98a26836325f404b835b06a60c9c34a81b10ed6192c5bd867d1e0106c604b835302c625f41ad832700da179434a864b1df219f45bd418185864ce20b1c097096e2cca04bc09712fa025c02283c702c61b8c190806d02f61bfc41c92ef146e1574a0181811471058e04b8045064201b40bd816312f606062e3866b0301058e02283c70c9606c42fc409782c601143b583c70c96179c04b45f98ed63a122f3c1b11d09025e0b180450ed6451497083c70c96025a0b1c045078e179c4d485e7008a01b40bd8163141611c419c85f9035639722fcc0a90cda354c62d8cbc836301b419c817a82c717e42f3806d02f62ccc0d88f7b0b2a01b40bd89df07be0ce44f684ef02c6417450845f99432179e036817b087a179c2fc8045078e01b40bd864b0672396a2fcc045078e26aa2f3c0450e6d17462e88dd5052a38f22e8c2af053a364a2dac64b1d850d661ac898c8b5b3adc1598ce08203005c080435986b20abc1598c928b4314840a0851a8b1704f450745838c4245f22bdc57b1b72219472d457b8af60a841578e7e8af737541548da28acb01b4707452f9cfe396c1598cba8a1f0a7470545019b7e377c1548da6873701b41cd817a887310e42168a8883630e3c21b81b0897f05ec0cc91d90545108656181cb144d06ee8bd8f3d0376) (ReplayFast.packedGroup 6 0x17d44de806d0a5624cc19083eb0eb2499207fc2cd01fe0a8c1cd89bc81ff01b42588297236a0f1c07f81990eb60be42cb86f10bc23cd42ae835e859b0dec16684850ff61c6439747fb86f60b3424280ff80da03fc8da83c70ebb192c2e8472f8a6e0dec1668485062a01b238cc06d00964a8c2b2c3c70c9615ea242c04d040d0dee036837b05460b140c98795078e14848538267255a0e944d7437b80da12c414b91b50bba459440583c70b2e06643ae87b5214d0b362ef855f00da146416684b101fe46d48b283c70c9617448da83c7010a01b43a387190946272c1d2837b25ca1cbc1efcb491d610b362ef85590abe17d41e4806d0aca064c02688e3078e07fc04283df22ca12e449984851396041450083eb059915962fa82c10aca12e23b0cd291a2e0a74683475ba51601b44058761090a1d6a3b5c1410195109e213876b172a0e745d0476b87260e445c844878cb60b02213cbcd174a0e5c5cb4425884a10ec53b42d393aa109c495876905a624a40368911087a19ac76444279106248403682d31252109c441892100da0b4c494866b090e1dac49288790faa0b4c49490810ce6220c490806d05a64ce4431476b890e21e43ea82d3214224a2243c2d312524e142e78910884f10f448842d393aa0b4c960892a85a724440e589210ed60b4c8b5891e85a70b4c817891285a70b4c48f891103964b1449042d38e8227641f8888312421dac169891107be2d9c213891d090e1fea4ecc06d13ab2484441c1cb122119be02f802a8ad708ec17f8362835f236c15e41779ee21102054c0a9049e0af438c83a5009a080c2fa81af0b724aa439e84a30ace1e540bb8bdb160a0c84439417781520af4127804d040617d438c83a5035e24cc0bb85b3053a2f620d7c5bb0b72105420882f5105902a633785670ada06bc9b280a8835f15ac2b39142815316dc2b387950cde14842dd85b90ad615b40d780a9175e0e2415b94468cdf0ec41d283b3035f16ec2b387950b7216dc290873d015201b415b8177082a220c0d7866f13b22f744ea8bd507ee29e20d7c56717b606bc5e98b0507ee29f2441c5670f2a27840e58b6d16e62d7c9d6888293c3159c3ca8a9726a629fc441c88307ee2f3a4efc1cb151d276e4ed8b89171a0aa45c349db93b62df45e149db854e0acc5e549d98ace19bc3938883141106be5c68bdb035e2e62337c66f0a0a2f8c3938bd68cdf2e243938b8e815316e439e80a90cde220c58289d905662e3a337c56714122a5c461866f08662f6a054c5b90e7a159c4ea89d9064202a450449d991062c141598b810ae22e2a054c567039602a45b9843d171127565cd8b8f035e2f72062c1cb163e0312197c341065e293a49dc93d13ad15ce2b989e0899724ec2658a8e852310342588290840f01b410383e504050a4615f806d23560154028829106412746616897c91970e9c96b42c38ab24ce47a882c281e74574079846c855b371466d82ad1d4d06ee44c88cb1e121e7c0dd49cf89ca33724e5cc63189a0a7461849c98ed201124c7c9971d791176684898f055e11724bcc979138b271414e82af1b21271671d82951ba1270e60a829d1841117622e8d08937f338c14d8e3a937b032c0364997932e32ac1598e3c932f0a7414d8ce4852f2d2c3b0401f852e007c14d89968737011429584b9090a0e6a49dc4cb014e24ea4dcce431d8a0a546ee49b799da3b141568ddc936b2f6c5c682ad1751265e14a8c94913b226420282808ba317444cb419380da16a438283e503251d1e03683b30e8e213a431c0cb10c611c46684281913222747ed8280936724f452e45378a6e01124d8c3211679007e00f8caa885f10bc4e549af83fe08040098f1a91c300a439d46ed8dda324455348cf8216032a2f2c5f50bc91bbe1a686ee81a7042c069446185921182227c73711c110e68ef82c086d310dc21c4179889e05e20c9c369119d05460c9815084cf099c036497f80824c1a0edc1db12fd0c6e0ee831a8a5714ac02248a3914601b215fd153057d26b60ef86b3012d019e033806c913711fc44d47a3839a1e8a4d5d0bf219e0a8a4d4c1cb12ed269e0e5897a933b2ddc4ce8a8a934b05dc4d2828f053a2f2a4d2cbc305262f6a0f8c0c303e11f2608587c90396346a4d1c1cb087a10dc59f499f871e3b824cec1cb1dc22d024cdc9330f6217d4913499987da0fbc2448c26932b26545cf8ba905522e924cac99505420abc5e5499597b60a945e14993a88605dc5ed8299174926366288c6d0e4e31aa22dca8308762db222cc629246905860b08b348593072c22c845b14b107c60f882c8894b18d44b24459894a115c22c8a2e930f261c73b498987de0dd41f64985931226344c28c16931b0a941548c18931330f461082a1189d261e1578da0930b0abc61a498380da1c76688871c9303338c1548cb892ff0244034802a92db12d420a496983962942476c59727010c6e318831a88ef0954476441b88ee110c213841b14b925861ed8cf292bf15e436c495da63a24824acc6f307b925560c0938a88d701b4235493d839625b2221ca5b03962cc2220c44303961102439c8731279254e32d828481cb0394599464d8c2a1932482c2551209122e7d1841309164682247c19d091e360a072c04501c91d263a4806c81cb1db423380e4929718340df40e5925e157c2ed859903b2))) (q (q (ReplayFast.packedGroup 6 0x39740988d1900ee313c41e82c10546121c4aa882120b20c3c7648ea7032612ac0db8261154101de75e81311a32017408580730292051445d8eb3006a01dc75e813100e605143188d191cba0b5402e810b0efa1e1c3f988e30582121c4aa882107e20c3c75384ab036e11cc06f87410a4a1a3a09cc61f135904c64c38131026a0b1415f81310272313c09a8cd1005e261c1518e5d02163b1475e88bd1bde08cc02d82d706dd0afe1888ebc8263261c764819302623d443ca82a3009e0afc16089ab09a6432c28b8f7b02f617d42cb87f708fe266c142938b0d5904c675c8eb3130e13946278ebd0262192c12c82a2930f4cbc75e446788ce3db2415c2351d7a20ac6dd4913907a244a4a8c13f1eda0a8a489c9070581228e1198def1f0e3af2430c1931d9102d605a93b11e99182e248881d0c1520563fa871c872336841c88e4c8eb70cf440a433b8eb60cea422c7f70291109694d8aa3084916d62da806d0c963bf4157829d1bb62be472047e183964d223c1c9b5055e0acc5c1475d8eba391c1598cb08ebb0a6c14e8cf08b4313d42d0470598ce244c6ec466f8c1a468a048c043012219ba35bc255168d19767808efd0d363a1216cc2d9036e12ac5564425884a381c54445018bfe17dc265c1b10e7912e675d82af1ba512c609e836483db1e0c0f643e398c6000434c8c6487831464027884486bf093c1b2427f8326505204bc193236a0f0403684cb032601b40e78193236a0f0403688a5012e0f1c3ae806c812f01b41e083e3032646d401380950232121436c827f126620b41e382f30bba192c8e0926b0d6e025a13fc65d032646d403683e301fe01141e384b106be09fc17985dd0a0223b48e043e3832646d41e0806d09720f1c10087050582025445183e300d91c161e0806d032646d41e3820105451b060ad85c28503008444c82810f3e067c2e140a38146298a265c3c704010f060c980ff10c2189c311806d0e0a01141e08f0306421cfc360806d01960c843f086bd099633921e0c0ff10c2189c39f862300da22bc382804520823c0c4a8806d067e0c8436086bd07822d32430c19310c203fc022806d130e18ac4c780cb0a32177a4c7c18d00d9261e036818d236a17d403686d922d624cc2e84861832646d49ef43818abe13421bfc5a904e621f48ce838106fe466c5df88610eb1256657589bf05660a7465449559266202c15149419da23b3c2728c54926f155c16947b1904214fa2b2cbe517ce2f220c9c9c9032507fe36386cd012d064e0ff84b703260a8c04a806d11fe12dc0c982a30aca01b23a4c72d0f610f8e785857a832707fc25b806d0e921ed442784a3126e064c1f1493793922be21f1c3e300d924b632d8f7892570a9c5fe492985520acc5f849038bea240a469c2a9053a350a259c8d309650a3e1478c32924b351c1478d5292430fac48fceb70d3e396a0ffc9c903fe01b425b82c50582032c7a8851911b907fe1e381fe89674df42598e8891a74df4154828f1c8912ce14e8e1283ff12dc16282c1009a01b40ff87371206269425983a5081a03fc4e492d90126234a034c06925b50a9615292cc8a031ec40028932854b140415782a51cc1159618a804f096e01b491e8564923b399476a869b1dad244e1188dfe9223096c1b247698d32375a07fc76901fd236e2af9084918709741b24879893221e20aac15523711d8e0c08762913f230c55c8a829107000c7b78d5690f306244ac48638b3a29c23fdc4b726151f26241871c8f73108431a871c8eb71d6c6ad839d1b5d1d6e1c983911a6d0da64d1836913651a961e6823d135d118e4e389f108c6281215fc09901220afa15ac8db0589033e1da83ef019e0ed436c81a50ace0ad43ac80930096009c3ad82c10c4e08f4352475b86a22b3c1a4475983320b143ef834925b90ad61da81a5004e0ad43ef862725ba08f402882750d4b1d641f442b5876a069415a875b04e63f2413a80cf076a1b644af802705f20c3c18586a507d21eb62f38958856b0ed40d2875b076a069406792b705f20c3c151804b056a24ca3add30907d11d6624b85f90bce1acc4ac40cf8eca0ed438780cf07d11d1e11e92dc87bb179c1ee472f8f721e348fc4721a14e1cea38cd0410ab2421486546fd867e0b4a2f0cf1900490ab61568dc28b8f171c7f543fb8dfa261c15482a11ba103d607a929900550a1e143834d0511029e1fd80a68a571f24169449f93720a5c14e82af1b2d121639d84798e2a227a229c7350e410f264e989c3055e0a54619439b97fa0abc5f7437b855e3262053c937014e2a0a1a9cb5112590cb60ee827f12a90a4624f8290859b360c17a8fa2855b37cc1188c5483c30abc0f082f308f107860f085d0852f284c4dc429188a63292146c2ad051a0acc1578c8e851b26ec6d94207809a25020e0c7b50a4506e66dc8eb11d82358c3d693cc81ff01b416680ff03260f1c1bd84b1052e177c19b876b01fe064c03683c715b20dec25882970bbe1d1c16692c107920a342ae8353073606d40dc865b040e0e9465282910382263a146c0ff032601b41e3837b09620a5c2ef82cd06be1a342b041c1851a0cb422f81c0873703fc0c9806d078e177c1bd84b1052e0b3496083530aba06d447b8471131d0dee03680ff03260f1c25182cd217e1d1c1f1806d01fe064c1e384a3059a42fc3a388e3090a) (ReplayFast.packedGroup 6 0x37bc0488c4f00b2084471382b71f6102460ec8047047e0582040c0691d72019c15e8fb080d3020462780691cba04a4430802f00820d4c16d80668103218403382550122017c03480810a3a0b12048c06901020b141228d191cba389c1688655005e019c3398041041218bc18f8f9304aa02aa040c0691cba00bc0338091057633440578def0c5e095406e8d19191a044404587b30f02020206ec04704aa1ffa057c0670082090475e409180ce095404840ab86522512048c0691cba0244092811b19a2234468c4091805e01041a9406990c2019c03482b700820d7a034c0691c4d020601780670082251c0e58080811b00bc03382bd080e0234668406980d2313c033824f10c200bc033804106ca0af4668811f06a501a601780670082011c128886100d20d9466887ff1a32043c5a8808d00ce3f4408787c50f0a02060558003007613fc7b68eb2805f08b40208091005e020468c806700d2334408782d2805f02440338117005e0adc713402f80ce024411680811a32037408b8c4f19a200bc086805900823f4410887c50a4a149c3c28eb9015e13fc2b04117845a010406fc86106c9037602080de8123020468c822d00ce010472e809101ba313c02c81171056225475e82bb11ea188ca1d8e27074a35940ea808f1fa23a5401881e481bb08b402080848123020468c8e5d19a204441234081845a019c0408c4f0122037472e88a3058903760338081189e02441168ebd0c8e0104033886106ca313c7dd8def00b6037466885ff041e0b2c17b83011c4e3a9c32a808d04da1f043b9821507760ef474a83a522ee2b8a107c5fd00ce188c6278fbb1bde016c668802f046a389c32a808d05c208cc107423591ee0ada119c0410c91083e2ff8623287635947dd8def03a6083c1d28ae3012e004c4c4838a841f389c74a840d1c36053c13888ef0ee907964ad87c0812308b402080911cba037e15e831106c9024611682331d7a22446f74081845a019c020807780be011c040406990c212c415e40679b7601dc0338069045a0244627805f01be0a8c124819881bf08b428e4091846a08c40f24069849a0a8c1608e5d07f2019c03b804117b6083c06f8def00d20244627812905a501a64f4853300d206f48ae40df841e0b9c12682a300ee037c62782fd24d9037e12682a31cba019c6dd80df10e10bf612682e7041e01dc1fc8e5d05460bf475382c100ce2f6c2c4853303790bf622384ab05fa313c048915d24d9083e173824d05460b0472e83f900ce01dc6dd82cb06120c341398def1d4e12ac17e8c4f0122457410780df8f661e9c06f420f80823974255834705fa313c036820f06de2a841308ebc86df07242a5434780da0d1c4a189570fa2117c3b9820e85fb04a43e642e7849a397402086fc849b0934173886100820d8206ec62f01b90b9e126804110663af20dec099037a10140cd424d9b760b2c16c8c4f00ee0bf46f791f70f661e9c019804100ce0bdc0cc80df049a3acc30e81eb071e025c75e825d1165093628c804f121d019e03b8067189e3ecc12d824924be0662124c86100820bdc1b141e59cba037675e8fbb1bdd019e9f180670646397403b8dbb1f7637bc11881e501ba389a0f2c23100da00cc00487a503ca0e3c98540dd84ba01b475c804105723344091835280cf0c8c72e80770ce601049f180dd05ee0974033836481bb01040cc825d06ca12dc2da40779a3201dc72e80dd189e045c123c04105a5037e0f48ebd11763aca06ec0771cba0c8c123804300ee0b0404a8e5d1a3236ec02080dd1bde017411788350f661e9c06f81e917623aca06fc07700820c5206ec247049a3af203bc2471a3201dc62780dd0572389c7e887c10ee6037c8234245849237ba06fc22d048a037a06ec077189e0104430891080ef091c68c8dbb00820c4406e807706c9037615c8e27011e0b9c7e887c10f8a3d7c3c68ebd06de07a475988bb1d72149c06e436f947a3af2188c041096e0b5e04b838f14be16d2123cd191b76334415181991d7a0c446278861021a010416b82471bde0bb44a642d780b2043404582cb05ea0bcc75382d71bdd0c4615182d9918e3af20b0c16112910b5e118872f23ed08ae02e82ed27ed04c61d286a481bf47b46f74041930e010203bc25d1d7901060988d191cba010476280df045608b416b8def23da1ecc3d38077062236ec16082d904c6025434e8eb911763acc61b828503d10c8e34e8eb8862308ac16dc2571d790b5e115824b1d7908ae75e822b1bde0b5c62782d99cba0104762869d1d7204fc03bc07705450b5e0988d1901be39740208ec505b608cc76481930eb611aa115c0df0262346472e80411d8a0b6c31b82271f1e47fc45e80190bea313c6dd82c1050a08d423540dfa08e01dc6dd80411d7a0a8c7628e5d0d3a3ae445d8eb30c3a04fc6278033046a04c468c82c1049637bc19191ed1a621ecc1c78c3727421e9c49981e880ef206c75e4041808237bc03b88bd1d7901de0208def0c7639741fc81311a320b041518487061602545698371017a0a24036866f00ee0b64115848d1d4d01de0208def05823cdc098855d0291010672e81311a323af403b80df1b760b0415180c105ae178c0198041189e477475942d789563b2475382bf861e24b206fcebd04ae0cda03bcebd1cba01dc119822f189e20f46dd40779d7a)) (q (ReplayFast.packedGroup 6 0x26e04d8ff304e1026e16181cb013625ea138c2710587026c02286811405026e022809b058627c2167c6e724ed0b0e138809b81360b4c3cb8f4f05861fd413942c381360b0c0e5896b11be026c1618331039619cc1418857107240a44b742c3808a1f4c16182cb188619cc1698f4f092625742ab87a10d4e27fc42b868710721e5c8bd89e50ffa39ec98c42c3808a3d3c40a8273138d0aae0228972854f155c77a429580ea08d204dc09b04fd0a3e0fc82a284ff01144f88271839625c2133c04504cd09b63258eb684cf0cbc11a424d8cd200ba124c66b048f10cc017419789b2065a122c429005d090e022876d0b0205bc3af4241808a16a47a8876d09c2317c5814235808a259c0e589a0846701141f7422b8fde110210dc505199d0846624850517e5010e02180470545073e0228cc883270a8c49982c082c3011438e412786160b0207fc161024e00ba06fc04506d1020602283ec80db01140ec81dd0101011603680ff008901b60c9806c812f192c0c6406d812e0f942da80df039e01b2078c0f11d15037e10d82110326037c036421b84fe01b442787b511ba128c190821b03261cdc23888be843709fc108806d0f6a086c1d280968437099c290421183260b5a107c5a30b4a19020f2c2a7055600ba0c5c18b005e35141498d4c838f071c1478c3c838f0a741548c2a8317234c4924173925230f20b0c161156633320b0c2b31301049e73b82a719c5046e335802e822f240c49940f18552158a06fc75d24f10376687829d1a0500f601e8081032602bc29b93f3078e16d201ec03d010202bc1f2864b003d024675b8e39052a373a040c2c1024e03c404082c10332045c01e868101ba264c1608199015e0d8416988cd01be1cd4049828b079227fc08a845d1156127c33d8a04810303c4340809105a602040e4831c81230b049978090822f02fc099814126a23dec2cc81bf012236c4a1640f18d02072c16083270155037e39e90351e321c44423838d07724d647ec81e481bb142401e40af81ba0b0405787fb0121037659980af812e00f416088c30ba102060578cf9151500f600487650079002616080810692002408b811b033201b406e80df0d2a1d0c23189731d5206ac6b5406b80d6235c6af408183320304036871d00da0fb40cc80c105820d8c00483270186020406f86d5207a0ba43258173041e0c142758dfc810301b41f681890332030400480c325620712035c06b1a6a0e4c6d6406b873a356201ec73f03321c6439184ff0236002401e873b0b721cfc456911f022e066406180bb01820b0403692a3219645f44c1806b038e428c0408161042203c410d83490a56304c6358c510456308a078c06d0e2e1d0c1fa83490a563142035c06d0312183422a860303963cbc275821102c100f66b68dc71c663ab41158eda801301ac88f81990e7e1c6408d92a32196045c06084ff0582062c036872302c2084411a803d001203c401786c5109621347b58f5f1fa244dc1198d1c80131c8c6bf8d7d0d8a0d2c4258d41001208c411693dc846b01b43918dcd1bc219344258ddb1ed60d2c7e88d8919fe0024119c3011f8903c6036839d04563bac4bf87a51ed63f44697830101e215ca108cecb1bc63c141158d8082c338b40b08e4883170c0c34a41619b32352c71b8e4710021854088c6510f5d01ae3b2806a81e32e4c1b1406b81e201ac08b819901820b040368111092a0582088c06d058212741a483ec81e303c40cc406b833201ac078c06d01821c72035c06d12760664160811b022e1d9406f8211031601b43b280270186030406f811101e2127437d806b042202ec30693c707aa109c79f86b501ba322c2eb89371aed062e0cc80270582030406f81110df602ec061860d022e046c03681bf0b8240d43308f6707de0fa406e822d0692096c121818b126e1d0c26e833b03fe14646458d7119ea34fc69d85e91a9105ce25e81cb15ee13bc57a4117822e3c641d48fa3033a1b440cc80c305824324a1685450d02037c060806d01ba05ca115ca15100108461818808822f1c54108819f033215b4800811684233c640cc80c100da1c7438a819d0915083e34080dc82e705cc0368681064e030406e82d3063a1a9c2c781c910a614b4542417385a60c740e486f88237046c0cc80c303ca1464079923502e507967a8935882c30f841b141278d02037a08dc2c10d02037c0cc8117858203044c1811180360442089c6f124cd04468aa918322aa0c048ae40f3a87e05ca06fc55909e64ce499b82c3060a4d1a06ec06d01821c740e580c3064e02ac453933905860c0c07940af927243c447c40ab92ee13bc4be409183321744060408d89260b3a020c2890302310a017c041005e0b4a033c1930ed900be0338e5d012200bc0218041011a428c68c408d80ce046c72e402f811a019c72e802f1d8a334416281111a263462048c129189d023603388371cb9020618293fc80d3093c1b282bc80cf019c16c8c4e80cf00bc762812b022a3ae468c83050a6a2d0c75e402f80d23ae47d8802f0082037c1278066805f01a475c808119a2049c033808d189e01b40178041012209441a9409180d23eca046c0691d7202446f78fb100ce0adc0468e26812302440558e5d1f7601a47868eb8815701a41914091810233440348eb9005e019c33980411a32022c29381130456) (ReplayFast.packedGroup 6 0x1d0c02d8013042a0eec1c44057827604dc67089cf17f500c615e8ce504d63274188803118ea04ec18b8ce10d32339a018c2bd04d63274188834d071e0adc65581d519ca333c0478177198e0fdc13787c10f861f5c3f784410e4e33a496e8c81029e075c1b983bb0bde2b741118bfb00ae00c40064177857a09ac64e8311069a07e41c78ce5199e0adc6558beb19d21c9c1158cd907ea05dc172422b999e3e5c1ed85ff0c76088c673801b1fa20e343e183f1045509ae15b82bd1956333c3ae838f01120d340fc82b7057a32ac672865303b21d04420826b05ba31d46738cd902760e9467583190eae03a407683ef096a3e8c1704089821207e415b82bd1956339432981d90eb62fec18183ab0e8221041378c750112017c49f92e687570af415b83ab19550c0e15e8109056e32ac6728ccf0eda1cda084c2bd19ca333c15b8cab1f0215ac1b187370f821f0c3eb81090fde1104391872719d24b742218c81198e053c8c7928682130adc15e8cab19ca1cdc3e087730596333c1f883f507ee3364663810907760c041818c7519ce017431782148ad733741a689c105be31d409d813719c213945fd4443856e0af46558ce50ca62fac359801307160e241e583f1199e32ac66c93fb05ba1c8c0bb431186ca0af46678311195633943b78cd907ea0b943e187ef0e5e331c3a3856b088207e4391872708864fec6744747998e333c1c7874719d20e8464083cd25be17dc6504747871e2fac1e693948e5f33946558ccf19b20fd41b3872f081a110c1ca839319d21d1c640472f999e0fdc1c782e50f861fbc39742e585ca35cc673831718e915ae1b282bd199e0c446558ce517d633a4393876f19b20fd422087eb1ed60b942b58ce68edf0bec1b1475b8e860d9415e8ccf062232ac672875b0edb1d043aec3f7074a331a3adc365057a0c446558ce50e6e0d8a3a1c36306ca0af47c08cdd006a12ec10285f7062232ac0ea8ce50ca6333c16982cb0e860fc41fa83f719b2331c18082fb071631d464e814d011e258a3a1cccf253a33a439382050bee32ac9c987c30fde11041d08395198e32841e683bb193a016c03a8f768e831f0c3f78ccf071e1cbe39784408757333c1f883f7198e0eac5f58c810afa33a41d283a10c8d1cde3298ccf059620ec42083f518ea0c0466c46718ca6333c02387c70ef219c456b820519d218447d54671999e19c4397c727076633a2338c38f0f861fbc3e387790ca6333c33884410c260fdc67483ad198d1c762108a2b0b4a154c262888f1dbe1574235471984e61d6238bc0672369036606c8d248df71c6c3fa88fa8df32194378c3e106c511ae23581cb1451174e1b385d28ddf25d40e5845e8dbb0c542ea46d5952a072c24546c5858204f40cc443987e210e235ac80d086a11245ba86bd0dc61ab687584c508bd01a64cb89dc808b011403446a5808a2052343c0450fc11986022889e8cab0114461464d808a1ee2324c0450f9115ae022856a818b01140624291808a0a42067c045019d118e0228462814f01140534647808a26ca22dc04508b5191602289988c8301144c444a5808a129231ac0451339106e022841a88430114210461d808a248a221c0450885183602288728bd3011446445e3808a24c2230c04508c1174e02289168b6b01145ad45a5808a28ba2d1c0450df1165e0228cb48b1f011455a4483808a120a2c4c04516a915ce0228bec863b011418e4563808a1d0a2a5c04511b114e60228644898301142604537808a1f8a22ac04508a91136022844c8a6701143cc452d808a1dba205c045081514ae02285d2884b01142124527808a22ca28ec0452629142602288aa89d7011431a44dd808a38c225ec0451d3512de02288308963011446a4365808a0d921aec04506b90d8e022836286c301141b044af808a2dba255c04516d512860228b38893f01145a9449d808a2a1224cc0451675122e0228b7088ff01145914473808a27fa235c0451589117e02289fc889301145014447808a279221ac045140910b60228a82885301145454407808a275a1f7c04509410fb60228b2087d3011458e43e5808a271a1eac045149d0f1e0228a24877b011455d436f808a2ab21b4c04515910d7e0228aae86a701144c5434b808a2d021a3c04516490cc60228b60850315b414082ba865f1ccc13182348653011485886e314090c8e12787b4864309d4162431f808a24ea188c04506ca0ada185c04514f6072c5ae43098b7a1cea17ecad11e9d06ce02281b30f910ba604d82e085cf01141f442e1808a1ab216dc42d12790b66022864b06c639d2136c54d09ae1b749af8823101e139c261892e813701141368973008a1a04136809b1405090663f859c813709042ce8c7f013509061368241013610ac022824d13f90b5e215824c84830114136935105a616a412089c70f422d92120c04504da4d4445b91b50b52026c2e78681110e09044f29173127509b616b81cb12de126404d82d9083e0b6c1698557068a1cc472c8eb704ba09b216dc18903964904a0681c512ee25ac5da853885af0b5c16cc1cb0d0225ea16bc6e70f7a026c16b8235083e112425782d9008a1b9ca1881cb0dfe0ccc3ee886914aa4d443db90fd14a10b6624d833d068a3a9416982610ddd0b5e20f843485a3207c408906a8587315462683f5186109c672083f71d41)))) (q (q (q (ReplayFast.packedGroup 6 0x7ac017805b022606640198117173a04ac2388029186e068208bc1130332045c01941eb822606320eccccb056236d2098c24f06b9044e0ec811300b63ac2089c11300b607646f688dd026200bc04e80330436333c0f58b9d141207e41a884a3109e0f7a0fcc09d00b627740198ccf03d604ec68b855d173a00bc10d847102ee23843b282ed0d2a3afa0f5c2d306c2043417b8d1683b3075c0194131806604c40ebc2530c9504c6098802e822700cc11d8791005e044c00782030c4604c6712829f199d044e019823b0f220d940eb835d0276044c2f98229207a189ca0782fb194a00bc02d8131081a07ac336936f218611342104113806608ec3c8836503ae0d7409d81d9040204c41d987db081a07ac81a81c303f20a44114870f022507e611084ca83d700bc335822a83af016c45e89dc813b0274421416b849e0d92095c3510c95027602d8bf3005e08446268033056230643c88c2500b6312401d82530c460d741b2820305960bd417b810b00a2311c6028c0d00ba022c0d481b70efe02b202dc05b006602741b281d700b600cc04e811785a60d8417b89cc80b700cc04e816b06c21464169805b05ee045c09581151a29016e02d816b0a32027416983c9025625e20b5c09d0195027e08a845c813b00cc04e804f02823d4401a809f0c4213540b2c5171125027e9f281190ba1027604e809f00661cf438a816500aa18a41c08f9109a105960cc880b02ca18840c6409f805e19ac33681eb0066157c28f84f7013e00d40cc409f805e226440383510f6a05aa04ec02f0cda19ac31281f903d602740cc8213021212fc008809f0702147a109c6990abe0d6204ec02f0cd619b40fc81eb006622bc3da8253075a084c125809d0abe4f92125c8db0f290276403809d10161ed41a8855f1f2224243ab841084271ed40eb803283f300cc191868103321894019816505f21a542ae890882cb0664017818d02ca05ae1ac8699021105961c0864b186e00440a6c3510509042666982b11b79016e191803280971e740e58562806707e41698881009600cc02681f90fd100ce0fc82d3130a04a42bd81f9130a0b4c03a8033049608d2019c04b021207e416083c11cae366c04a8985005e21646f38e5b09c623fc11a8d4d00b648f4135803326ce181435586b30f4a24cc7258f9507e24a5a019cde70582187c18d8e5f0c5e00bc3288d4d1cae12ec6cd861703a22f045e2826b0db64d9c01983a907c21e940e58e4b0be2111c37483bf0b21016e6a68d9b054a161493083a30b3a00ce6a6805b1b3600cc160802f26ce1e943d58f830f2605ac9e2816524c2392c0a6861f0d660c6c72f862f23ee084c16582eb077621446ce426b8c3e366c1c783972222392a084c1f902120b4a115c9a7089107e601781f9123e059c422826b009507e60fc855f045509ae47182c0845700bc025857b23b608ac72d41f9809607e4160855f026a00bc3368095186e24cc1429057023907e6471804a83d7277c295404b83d607e44ed82c5005e012c5ce855d1e4a11c43368145013213ac23c84210b86067446241f98546119c02541eb8296012a0dcc4790e79012e169804b025207e4169404b867e30d2016c32f005a0b2c2f1402d865e0504466876b0a2a13fc01788b10ba2046479c802d009614ec6268bd91bda3afc6dc8d63037247dc30b87b30f4e07ac1c783971d2610247b3422b85263892047c08f1d7d083609481f9823e32ca06ac3b301a9075e127819883ab102c4d84145828a14c4169416782ce1a7c34c8e5e82cf059c72c417792d20fb20b3c69b1d7504762758420822f312c08e8c048213042408b412f989a045468b41179cb204ac61a4109825e04a4625408f8d36396a044ce570a1e39c203bd1550eed015e2a6849c806b3d443ca403180620d943da8035028204f44ee805700ee1394771829d1c6a046434c8ee480ef00c43da8365006a04f40a089dd02664aa47778ef31a460a743938e39243a045c17a9059128206dc2548f1906d1015e0188365006a04f40a089cb243a04641f140358062333c01a89011152320467483a10afa191a01ac3a519ca00c43da8cdd198e0ec41d98c8102ce33a2018c2bd056e32ac672865300623e0466e805718ea01dc1a6803517f6011c0a1820519c217cc28185eb193a19c44204035856e0af4655805718ea023c0188f8119ba12ec0ea8ce5199e016401a8089198e0fdc13787c10f8600343f7814f19024b746748727072a1102044c2bd00ae31d402c807702160adc655808f006233943298ccf06ce04243a38089193a4a7410282df108233a42fb87c507421e3465080db079606dc66c410980ee0d3415e805718ea00c415b8cab0212270464e82e312c23362044c0511902004c66783a119d246847b383cb089e4fea03bc2b7057a32ac02b8c7519ca00c43298ccf05a60c4464e808905be017442087c10ee601dc5fd87430026014464083a1072633a4663807523420eec10640778062147202bc0311f020af402b817700ee2fea0bbc177057a00c47c0805706c60c1467382b7195633943298311193a337425d86150e6e1f1c42486ab0c5e1f043b982cb01121d0c02d8013042a0e2c1b58cc682ef0af40188f8100ae0d8c1828ce7056e32ac67286530622327466e84bb0c2a1cdc3e388490d5618bc3e0877306020b2c206807717f6) (ReplayFast.packedGroup 6 0x2a62b6804500c2081c0fb83f908f206e414086a103821b243ef817f133650b490f865902ba0c3c10740a780d202e406581b9015204fc05340a9808a01a405f80b9019606e4442899507f202a431e84790abe05240ed80e7065e22640d0851b0bfa041a065c069008a0b0415a88af0e7a3c648be841b027e0032054c56d003601a405f80b9008a0fe423c80a9116a2afc00684b5083502a603480b90372029e0228069017e22147a88097965e3c4c2bd4091894a072c241406980d2011440d817280d30a8c022c069008a025c048803d0ed625e2048c069008a02440538e391dde0a7475b40a7812e01341f38091008a050409582d3139604543b04097812201140348959033204ac0c34091808a01a402d80910332094c0c940918b6600f43b5405b92b216cc4bc4051839a1082022c04500b6014457c91db06a20504103405180b605ac02d805100d2075c2d68eee80a3016c02283510f6a0bdc17a81dd064e04ac006855f0c961a0446e84eb00621c74159940d20b211b476a845500a215f202dc04500b602441a88096812301a402d8359008a0bdc169842f021e045404884b7031902461cd800c80b7025423c873d00b601a4022828b05a61ae400682f7265e1c04437882726ee0abc67d8115183d016e04a828b008a0bcc0348351028208d43259372808b029c048806906c201140a080a900b6230402540a9808a20b42fa83611132476c0268892808b0d741b08069008a050c1288358808b0d741b080a700d2003412780a906b204ec44e842f03760a3402281b709520bbc1e389b7035a0dea054c0a90f05029e03481191016196c17c871503420d8405483590f06050c0064091814e0d842ae80a706c20244065835d00d20476127835881c722640c1853d0a7e1a0c2cd81a08197226409981410f61024605383610196050404884f3248a473a048c0a706c2032c0a088e5026623ac4738091015201340158b3511e6038c389870f09b21a42048c0cb014e0d741b08141027a003408e80690121047603482531389032e053835d04ba007c09880a780d2029c1a880cb0aba047432581d51d6d04762ae80ef05f21502065c0a706a208d40b2801100d204f40a0804d01960bcc0a693728197059402680a7028201a44bc40a7823a05940e982f7265e032c1b282d3031a09440fa800d05b6029c5fd811518e9074e065836503a6094c0cc41d381960d94127801e82cb0474034816503a60d940658959033204ac129818683ab338414d8e3883a70d440348193014205044bc864b0061064e0348959033204ac3258187932e00320b2c11d03ba0be417a82f7030e05942db85bd09f61d24479873d032605820e0c3ad1109064e1a8814d17d606320b2c1dd05ee0be417a81870aea058208ec55909e6047401e816506a21ed42ad416589e604740b5803c80d301a449b411d85f20bdc29f406980d2154c2a6808f24820472047c4fd095501a62a2846f032601a40dc88070382063409e80bf001a023c3128164838315142378069037205fc31385230b4250b44528383105a0eb416640698326151401e824f007a1ed4103858b00d1064e2a2846f029a00f412985b3038105363258c37029905fe3ca86d1115d05ce29781e50e1a333a0a8c173125224aa089c11303ca0acc738412b828609441b2411783aa10dc3304113996e337c1548cca8213037c00640f184ee0b0206dcc69236e376a056c2c100c209da04fc1cb12c901862bd82a3013e261416080950e96241c05682a30582027c4c288b5120e02543a583fb11a2010c1fc90411ea2266c2a6806109d611aa056d35123c9027e16082a3012a027c02780cd00e6146418a80ad0c420592056c2c105460cbc1b88464813f01cc00680db0c1a02b437e86a5013d02b606d8073001a02b419e802c815b036c078923500e6003404e860d05820a8c04a809f0fea02b4272828507f612442af813508e236740058d0f15da06dc51540f185820a8c04a80f10212002c91e410981e20424039800d013a13942af83fa82130b04151809511fe48f2078c57b20f2036e039800d132a0b04151809508f21a8406d8109013a13942bd83fb01e21b3c3648f13063630dc31b82850752123c0b081350abe15747e94109a1961cf2078c2c1054602540dc40db832602b661b857a813f019c078409da4c60aa493182a11b95023e04582af0ed1022e63184e51dc5016e25c8ef6808b12a40db836e8067165c21e83c6805b0aac21e84488053023c017400d8066003402d80290b6627740a08044805300cc0068029023200b44bc8141011500b6019800d005204641e4805b005e1394016408b80660034014811907920b4c284809e805b36d414c8e208053003402d808b13ba00b4019800d00b6022c4ee814100520bcc1b0408ba65e00ca02cca53039611fa014c029001a00cc14b8059028219542e84059805e0a6434c8e22805336f42e88033001a00a44bc825d0a4d00a634c802e801b027402d8113005e076400684e506b1003602d8113005e07640cc809d17ee00cc0f58029022e042c09d842f00b2138c006825d06b9003604582b1174e2e8c282861509760b2c17982f505f236146d9810903a606dc328862f01b61e2c3c48773100a00347ab8781042a20fc0bf836d0dd202b40a88770822f06641698361021a0bdc21740299712)) (q (ReplayFast.packedGroup 6 0x18c03e41bb89ae15343f341b9830e3e120d9c0eb0289052e060814a835b045c00640e18016030428f407781c201da0d4c49b01d60712085c6f3092e17e410b86b307b901fe085807e8343042c2b0407d821601f2081c10b020502160858084833b042c1b14105821604120c9c10b06c9052e0a582d2828f051c169414982920b4a060c0c105a5062e1a682d2817f02fc16941878abe0b4a0c1c55d05a504d609a82d2827704ec169414182820b4a099c13305a5050e0a182d2827b04f4169413f827e0b4a03dc07b05a503be07782d281d703ac169417f86ae0b4a03cc07905a505ee1a882d281cf039c16940e981d20b4a076c0ed05a5038607082d2816f02dc16940bd817a0b4a05cc0b905a504de09b82d282e7172c855416b861a06f2020c1dd008105a60f0800c82cb0e4472c408d833a02320b0c29f110502ce14f80b282a31bcc376414d9322335a019c00b006500b6005802c8263002c238412d8d62114a095c6090bc9040640e8100824b002c45c4123876a257a090c00b0ef50426005810881bf002c06f41198016228208bc00b0c19045624f81cb14d9044e22381cb12dd027e04f8352820f26a423940ff886a072c4be40e5903a195a003c3f9000d02d6219800c815713649c640a984e61052053c47b1bb5026e0e58648801302ac05380a9001202d404d87970615026e05481cb016a471404d848a816b03940048189059602d493a80ff0da2041c369806d0995041e36892351eda16040b792410de21b7207fc009016a026c92080e50596041c07f891506f21be40fd840e820f16a403391c881ff08ac2d4809b031249d40338f611d863bf433485b4816b002408390b701fe490416980e500120b2c19a855924820b4c2ab82d90226019c05a82a68227002c88081ef175a2d6401e85f501760a2207fc00901ca490416982cb0396026c089910101fd044e0e586b4820f026c92082d3033a0b2c0e580ff822e10d2072c0090312009c072924105a603fc04d8335020e044c2b385a924ea045498b923d25f61ae40ff84c3036213e42e1819d01ba19f42ab90d510ae0a0a08ac0090312039408992750ace4904169809b020e03fc01382cb0396045491a81ff09f21c4c2e1819d01ba045e231858c81bb072c06e4115a016193c029939d0e7a159c01387150362066c99a862908020662089c59d1f6e0c7a083c09b0456267c18f40ff8136063a072c0a90012026c3cb8687031d03761a58423066102a605485490cfe135c8638823101e405c2ce85a92171032e37184d725de4dc485740a98a4a072c06e80e50152072418e40a985a6032c37780dd01520b4a065c6ef0abe149416580dd0d2a072c2b1800b125e00d4065864b0a9a3bc2072c0dd0dde002416587a105a62ccc3cb855f01ca019c01e800b258605ea06ec68101fa026c06e40fd845619ac21e802e81bb1bbc340822b0cfe149416581cb01ba03f41de842b0a9a1e84169855f0a862d0c75d40fd8012149416593270dde2d0c2a687a105a6157c0608543035a338206ec6ef0f4209b416940919ea228aa004c0090121029e0e58352812302440b04009814e002416980dd08d2163206ec09b039610d206ac7170b39002692082cb0012026c0e580a716160b2c2b1881f0faa222450690c7091500260e5855f26a23dec04d82e90b3a164c2cc84bd01ca002c49785c90fb2002406084c3219a43ac49a819a8197002c1ab80c1054502ae0e581b28153157c17040a78396111a04bc09727d9027648f802e813304a40928bfa812f04a40928bfe81070e7c779404580920114267404d83520e749054045808a020c1194045808a0124005804d00160d5c04b4083808a012400584d120ca41dc2fd92f9206a159c38a808301321b144868079012a180204cc5d5280a2cac1a4819b0331020e02484d10bea41dc04180850d8a0a1c04bc9511ea102261e883ce809b096c2ea40458c5242fc06a86b6801701340228089054624140228089058a0a8c026800b0c4e1cf459584788113022404a804d00161d2a01fc03f02d1022602282c1009a002c3918255218211dc1d287b50bd2128c25993170112062c2b8859d0c323944702829d1c9501360268099008a1d9c04e806100160b0404a8acf009e1cd44ca81e3247a025a04ec099009a011439d82c1012a11e204cc045054601360268045058a029c04e804d0016011404c873d0fbe00340a882d316b20cfc08f885b01550266026804508f202640a240a78eca029a04ec04d001a002c1698045058a054404e87f7015203fc091812d197a1a6465f40a98d02013402282c5013a026423c873d0fbe1fdc0068151014e002c16985d70dfa047c9638cbf18fa283433d867d03563db40478177085a044c1db80fd0f450276026800b05a60114298404d813a011400681c700160b4c094809d008a00340e3804d00160b4c08a87e901b9029e00580a715f2029c00582d3008a048404c8484814f0114163409d80162be2034ce7518761394737400b80d2011400580a7013a04fc48980ca813b0464160400b80d202540538045120e476c066800b001a0184027809d05b6029c91e8116814f01a402280b9014e01840838069008a029c03080a90233003447183ea820f0ecc0dc40a9808a029c0308069017e02e41fc813f107a081c316823f0152032e1f58921005d) (ReplayFast.packedGroup 6 0x2a60c7843b080d029605280fd003200240e580a901aa02ac98b8bbf0d6621ac1f240ab8042037426485a9208217cc06a80ab015202942b380fd00321d4426f810106fe06d499382e68203124c3aa848d22a2169a06ec0d5003202a40d285a901ba3b7424682e681bb035405480a50b52008400c8027256e438436b885f030223c499b80190ea2035405480a50b52159c07e84df0b4e4544246932706fe242a06ac0a5045609fc3848019084a173c01085a90ade13fc06a8611266a12042648627005e1ae47588db90cc621ec25d81d1098e1b94370880281ab006405285a90ace035432186330bfe43845df81532331035600c82e7014a02a401080d5030e3d4206ac019084a09fc11581cb0aae3adc39881c917720d7a055c0190152069405285a9015610947618481018b18fc32140ab804216a42ec81870a8a472405480a50456006400481cb1fe202ac0ed81e305fa0fa435f84d70b5e0dba055cff10032069401080fd0c1612441399401266902a6052856f01a902962d48681014a17648b580aa814b0294366802100321a042d480fd1ea202ac1078273015202bc0c4923d040a146408040a98042029439a868100323d4405580fd0e3202a4061939c815700842ac81870032063c13f80dd28661a1a054c121015212241d740a580320084340818f004e00240e58f19246a4cd4265827f018a037426181bb032e108c24c40218dde00640e584070156029401081310b5203f400c8f511f4a15140c1818f032a108c0c5812504fd02ae0528021026216a407e8019004e462c7d2818f084609fc38a92f91ea215140c181a709a2065400d923d04e62fe44b640a58262006401085a91f4a063c211827f004200240e583e502320292010c0ab045619a4010813101fa006400481cb005e10ec21289c109320dfc84584910c6902ae00c81cb0942116c0c7822b015609fc0e5801917721282055c1cb03c2006409880fd09220dfa010c4c1045604c407e8019039605bc01084a1133e059c0d284e1265614e424f86bf02fa09fc248878f02a221f2010c16f098208ac09885a901fa006401381cb0cd2059c017842504e606240d3801b0042067c023834b035606a4268923d246a1d640ab91ef0152058c07785bd015506a60d48458835704c42d4818901fa066410182c083531ae493741a7826216a400c919902e24b220c4d1a7231606620b3c167045505be11580190012072c1f681db0cd2059e21d802e826300640b381310e46072c25089b109ba45820b3c1310e4600640e584dd1fbe16720a3c681045504c6115801902621a040c741318cee072c00c84a10a5226c2080c349024903f600580fc81d70ae415e803c814b07241a940a382ce00ba04dc27f04e60b0203bc0bd051d001e2f985f7000d011e24881008033006404d402381de3cea00cc0a302de006405280470012072c01180bd07ca062c07583f922aa04c40a44023814605bc052820f031603ac0a3401980320044011924900ed05be05180a50a8a061c0c181a7031605bc05b832082df028c0528545030e060c0d3818b07f206a458180eb0396252c0b785c1014615140c38183034e03ac82b827f008e173416b822b0d4206220d4c18b017a010c0d941a78012072c1f681e3032a1a0411592530cd219cc01788df040d06560f184f10012072c1a3804b034e032c11541898b3a415c13f8187039606242cc85d7035206fc25e85c103ba4d843564189a0ae09fc0c18187039607747d28189086a06540e5858708e506260e581151f7212ba0b7c4ab21e212ba098c02b00f20202052c00b014a07ac098802e814b061c17440a3837a02940058131119e028c11540a5837a011c0e58557038a1ae40b78377041e062422f844701fe203405284c50dd613a4083942704fe16242b981950e161d1444590230fca057c0d585d307fd06260e286b902de1ce443a859d03ba09fa0b7c1c50d7248d40de85a9187205bc26880470012072c1f28189069202020e2c1bd008e00240e583e508be111c0e2880d1ea20684270942701fe449413f41c5839600241f284e9105e11cc41484e1284e1f540e241dd98fe08aa0e2c57301fd06f60238009039606f434083e501fe046413f8589227d06f60e582e90ab211cc0de80470aae08ac0e5806701aa12f42ee91210b32219c85e80fe837b0ba4107822b0a8e126c37d85d704fe10ac1208afd0da62c0c0ef860303ba190c5dd41898c52018416082a304ea47ba07bc27304fd011e10781bd008e08ac0c480f707c208d40e2806700ea31420e2c1bd09c2192c08385510e623ada0c4c1eb085607fa07bc3e1041e02140de4047841e011c4568846808f083c08c827f001612540de818904260d240e280f705ee086c92f804700f9086e11a82178c9601d41614047808e0662109c20f00160fe410989270ebd084e1078f6907f2090c2ce85c9023209fc0ca8f690396143407f81070b0e117a108c79704fd083e0e5800907c9081e215827e840747bc0c542018ad209fa0ffc86504fd07e608c827e83d7002c21e822a83cb097c0ce41e3801201620b5c30d0e7a1b1c0ff847d0cbe05ac1f741e1885a00240bb41db8c8e00244e041d9a64e09fa0ebc09523dd075620f827e83a7103413f41c788220fcc13f41c1849e0b120a5c187029506f6075903c81e303c40f78f0a80c7))) (q (q (ReplayFast.packedGroup 6 0x820b8ceb71cb61a7475f416f800a3db20b3c8f104fd05960f7815980aa18a40128158825b08ac406812d0b8d058e62283f71861058673f8e5b0e4e3a0a0adc34300ea33520acc4d3192e4b7c61c41578302019a0aad29f0455054e246827e818b1c3c3b280c4807f06dc25483528013002401f41518012482a02bc00900ad052e00481608167002405941398012099a098c00913a104b6004861c8257002454841298012168a092c0090e9904860048536823700242f64119801214ca085c0090a5904060048bb481fb002463840fb80121112079c009096103ae004843e8007002400140dd8012292a06ac0091525034e004896a8163002454c40af80122952055c009143d029613e827e813302640e9401f85ee007c1a4409983220fd41f98e1c811307cc0ce40258b52134a00dc22b01be046a002c005002e0094041801b27ce009400b819d049e002400280270a3e42d400d80170c8e022459793790aae373c75b839d1ae902260048005004e148c28f90b50c4a13d400b8647135a155c327833a8037192c12e864b04ae0024325800b03e2005c01280830c8e001415180bb0aae226c5e381651cb2368430f86b300360e7432186db0c6615e46a7408380120d1419a83d4804b002c01283490c9600240028025004e147c323800b069242d435c870110ce1f542918f81007a09cc13f82f920b64f9420c849d112e1a042144027801603aa012c009002e191c0028027004a1cf48be8089032e132c31486210aae373c041809c81130024002873d0e721c4c3818f1904fe005c32380990112027204ccc0f0146022620c80a8804b08cc004800b03e21ae400b8647000a009c012917d0a3613cc27a84f70112187c38088670faa026412b803d04e609fc0518419093a073c44b84290216033c9d4833a81331a0460740898a3613cc35c84650ce6019600493e70e020d14433886f05a21272012c009001607c435c8017000a009c261862518360094232867300ca134c3638ab1054e10a439a81bb1fc2127438580fb04fd01960028017068a4f9a012c0090c4a002c323800504ae00f4139827f1e9a008420c80a2804300241554017800a038485a800b018208cc0bf814b21820a8a002c1870012009435c8647000a08d400b80090ab21a041a1800b07fa1b5424e806502f203da002c0050ab21cec38885b9004a005c8da8020800b0094005800502fe1ae4193834900cb1a042ac804b183a0a0a002c009004a02241518647000a0264213800b03e202ec35c8545004e15642eb870110de2044032861f05ce00242f380a504c601cc80e89a9093902961ec841680cb0024012800501120a8c00581f10176156404c891b247a2cbc2eb8647084e009c36d86430d5e0b9c2f385a7082e01941314099804a0224151800b03e2145439a93ab273a170a044c187004a430400b800b05760adc12b808781324fa2012c009004a1cf43818f1904fe1ce400281870ab2192c3238235015201d41a18419189a1474052402580121cf43818f1904fe1ce4002800b030e156432380a9068a10640bc86d50f4229641a480ab1cc2392c1cc8d9a802f0024002800b007a005c04390b5016200940f9808909a6430c15e864701571cf438187390ab202a41a28257014902a60048429078a1272012c03d010e42d439e87131e3209fc39c800500163e0429080c10ab20092052ce5b1d060e5472740878466002401e8627002e00140138089183645d459781b10d021564321868f0c8e02940d78abf0052055412a91e9010e04a41c98e4e810f30440948d50802f16a401e8017010e14640e08f80814b070401e4017807a062494e80170afe14640e04089801603040bf82c4802f06249ce817102a600f494e8567038200140138fa304fe00f4313868102562afc096801704e23b0a012c0090c8e00f4058800b046a08149d78f81068617cc290868f057a00a420c85a31ca63842010d11f061222b400586db165e187c8eb85211e5e0ae432e401b804e05642f391a0800b00240138559000a140478c873d0bc21cfc1c593170bae004c323801b2186134c3ca86210031006e1c5815900360e1c5d7827f0bc200942f98020804b0024323800b004e132c00b86f50b4e18e400c82bd011200a200ccd391d8235ec1ce8dd8800b00243408027000a159c2d486cd003209fc0128f67247a056c0ac851302564754323812d002e3b0c044c4190555006600480050b52159c35c8559030e1a040058019247a055c1d78797011202bc13984030d2a012c0698461020a347a044d1a701e5006600585590d02151426185190a2643542048857015e0b147c083270692012c35340058d66001431286da800b3d2c00580af003213d4389827b0009006600480af0d661564340800b165e04e434780190e42148485385d70b6e0224139840300961efc2308ed681134ea47b3801b0043137c04440198016145415c85650cba102439a86c11ecd002601080a50b3a0064004827f0d0208ac2c790528043002413f80190396063c211840680130294004822b0b3a172400c8f190d721a040e5858f0651002600c81cb0152006405281750e46002407e886b0db2167487281da8013029400c81cb02ea002434086d90b3a08ac8728406801300240e583e50042029407e801904e602ac1158f191e9602ba055c1cb0032) (ReplayFast.packedGroup 6 0x3cc337803300b6015c27985c480b70f9402d937b08e6006406b405b92a6016a06cd04100ad01c606080b9017e008c0388133027a0034005822b016a06b4079866f00660f941ae866b049e17443cf80e308e6015c06c40718046030403d80711cb501ee19e832b07c901c6060800b045619ac011843307ca0cac73f4023825e04ec084800b00e205c403d80230d1a019a03dce5b0a860cf42394071821204ec0b18235001608ac21980f301be045c01180670e36124490f80710c0e02fc0fa8cc480e3124438d921f00f64bf4073821903ee0ecc0388f0e80f701e403d860682c7002c115866b067239fa09dc18b001608ac335802f0316002c11584330059008e005822b021217647618ef50b2a10cc2a6802308e50426097864b02f6206c0308261021104be060818b0217042c291412780c2006a03ec8990a3d018e00580e1006a4b0c0cc405d90da01fa000c0d503160d24093800100ba004401a855701ea134c310823526e6017e02f807c80bb018c00080d50692062c008805d064a0ae43258d23021e338202ec0d50692192c06a82f50002004403180d506920b2c7788df91a4638e4317805d1fa21f043b9821507760202031c0d50aae062a000c0d50316155c06a81270692062c0318011000203541a482950315049e06a8035009e049c1798198824f049c06a83490c95049e06a83490316004401a82350092155c9b9411984e6109206ac01101aa03d4847810b806a0a8a07ac0111ea10356310846481270bfc093404d883e093201ec41f006f237c13f401987ca19fc2394011806a0064008891b008a1a0402883f905460b040c180bd037246bc05b817500d60cbc78c889b206a3cdc183894b123a12a408c8352802300642a2803509861a04008804d03160d2411a807509da2044437806b0e7e1cf42eb85b90126133c01e8559006e01f443686df0dfd024e026834900320044035873f0c961cf438885d71e3209fc85a82350a8a130c0c5807509da203c42b83270d021a9c33980351872024c02281a109a2313460f8c670bf60e7c18f816d01ea09d4465816281270d240c5803d0ab2021401b406b8c4a432426886d10009013600880190d020c9c2a284c3009a024c2ac806a8127006434084cf0b52046c141841d10ad013600880190d0200d40c3818302fe05040a181b909a21a540258235033237f42f985f50c4a089c78c925a802300643408035009e014c0088187030605fc0c5813b0d2a012c32586ef1d7e3be46958ce71bae35e4333804c802300d402781990092006434083270a8a130c0088559006e01ae025828310ba204c27384d7020d00de17982f506920be411a864b1bfa0ab429d8013895204a2008c035009e0664029801900220bcc17a82f7069208d403a8013099a1604119401380a6012402780350c420ab46088c0917f600dc6144011806a013c0cc80110032004c2fa86251e320a22009c19d034200d4027819900a6012400980150022006434083270a8a130c26685670b024c5c35c86c721aa223442b82830ce6024c39a806b08fa136412e821d05cd01ae18f856704fe0a24085838b0bfa3efc0358643086a05ac20c812e812745ac456819a80a30a8c160804f03ad00661158545098605bc0bc8019030e1564049872700a208d403a8f4280a305bc11584c302f2006428c81870ab200d40cc80930e521c9c19385450692130c86a8f5d1046215c35386730096014420f827f04f209ec993817d01aa073423584c9008105f626b87a121ea1b9c06e40f980be040a049c3270a8a1aa442e881309da01d4046c23506920152028c3e50a9e11ca00cc179064e05bc1158545006a130c046804f00a600640c1813b0dde19a42e586a910aa205c3db85070ff213c435c8473262e10c42668b850c22054200cc08d009e05e4193816f0456151401a84c3003208d40ce807509da203c42b86a90cd2066422f827303a90066046804f02f205bc2a280350032066431286b906920044193822b09864354446881910ae21fc35482830ff21c94339845f02ee068c20f8a0d04fe09ec0208050803305e40468053064e151401a9317170a024c00c831e812708ac1f086ef0cd22b0493b86e710c502360bc816f045600d426884cf0be617dc2fd86250ace16a461c809303320084218841f063e09fc0b6827904e600ac0c081a1033a0f8426d808d01f205f2046c17d04f21a1404686f6830300d42688093033205bc1158021083e09fc13c8431099e159c31286110bf63e140bc818302761ea433781510e4e19a4288842082a333946ea81511a51024e267856702f205bc0a091ef012600842d4822b083e09fc38d80670bb905f60e6809e82f305bc1158545006a246c0bc86210c4a0a8c16080a1009e025426791ef0ace060c09f8f25065e3cdc0be841f095209fc202891c82fb16a422f8669041642e440c417989a2013c151416f8456151401a84c302de061c0c1817909a2013c15183270dde19a4603931a82f300d4310802f0cd2023c0ba818b036a05dc33f8ebe82eb0a8c1608029027e3cdc197416f845605bc01786690ddd05be01a8519123606640b7819d05ee02144e6416f806a246c1a4855900ab041c3d080d2806b18a402a81651f0205bc01a84d10a32061c0ba8021068a093c659820d021e30d4685805f00fd05d6115831f0862)) (q (ReplayFast.packedGroup 6 0x406640498002282201ec0010ddd00ee000808e8073000422f40278002443200fc04300fd0056000804f099e13443129316802739b42568eae800f3a7c1f98ed48003001c00082e90002000c11540059d1a398c3938e8a800700849fa809e8003001c001800b000a004c01380570a3e148c0cc90b50c4a1b2400a831b000209740ce4015800e004c013851f216a13dc82d85230016015c001855700d6003c0248ce118b2043403a8d23046a007c0814013802a000c00580070e7a001401c917d02ca004c2328093013a0e3c391855727ce3bcc8858eef1b9e0d1430980fa802b0054003803908ca19cc009806d000a000c35c860f0d16019200ac013000a002c00384f5002a02b201cc01300da001400580390c6200ec078860e807701b4003873d0b06132a01cc64b000e002c002892701aa146c85a803d01460e3c3918003045a155c6e48039068a03ec6e9869b1ba100e60038dc9000a0e3c005872309fe035c73b8e791b4219443d781e88027002c0038005124e0e3c39180030106004c01c85fd0c62028c01d803d087211043f68f5f010a08b42ab8e7703ce3682042c64b002500f60f78c968077002c003810b0176001444d873d02ca45f201cc0130016001c08580bb00da00e444d8623099500e6009803b0c8500560b2851a8027001c001808327cd001e01e8003000e067401e8003010a005411a4007800e00e401e82350026009c15c800300ea02143258c69010202cc0338497058500f600380390186000c054822b0ab200f4010834907f20d1406093f51606027a054c559018a001401c80030d02020c1008003068a10d438580a881af39c46cf8e7303ce185c08840c58ab21a04060c0ff09de041a006c00d04fd02fe2cf827e81731bec13f40b5865a09fa059c64504fd025e320827e811b039413f4089a43e09fa043c91904fd01fe396827e80fb142c13f40718d2e09fa031c3f10849017e7a7827e80bb0df413f405ba1b209fa02cc4b504fd01567f8827e80971c6c13f4047880609fa021c37504fd00fe218841f04020c7a009c013002b08b40ad8002802708b40428002800f00e40098011214e3ffc00a8047000e000c021803f00aa1cf40254055800600e400980150022429c7ff8047000e010c01f803b0097019c2ac88df0209001e001804b05ee09cc00382a3000a188c212802880970b140cc83490602188c0fe8235082601d413f805f0585011e2f98535036a1ff418282c4808717d49dc82c50112066201fc0130086187c01c803f03e6000c151825b19d6047c6344043802600e401f81f305460d2400887210456000c315814d03ca047c4c6403f80720044390822b002a004c001803f0c46189c00e403f8546066417b819c80771b3c00240158072156400a82a30006023401c801503320a8c0088fff000608b40ce82f50386192c00a81990546000c116819d05ea00ec0878ccf007e336201dc003045a01d40428c08802b00e40088013000613fc0f9862300760adc0ce82cb0062043c6908d29002a341a01dc039002607ec002822b03e608d4313862300060d0c0b0401da53e3b0a00ac03b0165004e00980150ab200e4001801d007a0d24106808700861a0411586430d1209fc20f80208087000c0a288e9181e025c09484a917ea0c34162403d8ab20154001401d802600542ac80390a8a000c00e8043018a08ac3218631008e09740418145012e30d4082803d0031011e1a48689028a09fc068804708e6135c80e88110b5621bc18f83e12052111a023c345083e30d2021c5590072010c6078695069223a2021c0030072156402183490262025a021c0830096097461f401d802600542ac8039000600745fd808718d2043c1a485d718120414398804302023192021c10516fe20243a98c550d96048408182791e9d007600a80130ab200e400180870692012c34a8c64802700542ac8003046a01d400e86810c962fec0098268803b000c00a801c802708d403a8c4d26ea0674180830518aa004c632401d846a01d4325938926ea2fec0878067033a30240408301060a0bdc993821704fd005601c801121be15640018085008e0054002868103de0a8c1a480f900961a54695810f19cd00560018085008e005401c80110a4213d42db801d0bae055c02e825b0085011e12c825f05450076042801d0692005c761401d810a020c12d8e84802b007400a807e8073002c016c22b0cd60924016802e804719ac122400d84e6003200bc2a3058a07bc08c400d808e12448c44003830e01c402d800d004613fc291807d016a0d7401080390e46038400b90b500c60e3c35c83f10e02219c3ea805919c23adc00187f1088101662a680590d0221dc36a40398046016c038807d001a02d4010835d00ae13fc11580390a9a041a01cceef19c23adc6e78665000610c401c81ec816b05fc005822b0cd600bc21984730a9a047203ec07100b60034325817f04a6097c00583590456153405a847280f7309c13f4071801a2d6202dc00d00460b1403e810a80af00d4291403384f609fa006c00d0182002c1158023006619ac03d8e7680670304005822b017e00cc46881ad016a03cc02b82e10bb6177c279933901d21d3c25a944080670304005822b0cd600340388149048e03647a891e4801b01c4060800b045602e405f8023026604f400681ad016a) (q (ReplayFast.packedGroup 6 0x4e2004d235098600d406482a2800f001c1c7822b007219a401785cb005a000c4068125025a1c044348f270f6e15dc04c872b01d61c1c3f68f5f0fae25fc94b8ddf074a3a8a003c02d004d000611580030012130c00e80010036002c011812d00ce4c5c2d4804b076202140c640018002002411580030022005c00a8003045600240088017003a027423281610d3e019c3ab8f471daa129c01c4001801208ac0ac8001003601841ae80230ba20634052804e800300240ac82350456000c008800108ca05841a081390072024c3348dfb045e3752000c009002208ac000818b003200bc0ac8235000600746ea8efb17ca186c1cf831f0056318c1188dfb001e0f341e98007003d003e11192d1044a003c2f98024805704dc09e8150803f0044001804300ce0ee402581d902a6014c043834f0112007c03d808d0f5a479c79b4019803208ac00186690d3200e4054801d00563b049f280c700ea1d5c75286bf08a2112c22b831f015a01c4047402b800608ac0048159005600743348039000208d439384311dfe0c7c02b80310e0a480ca0783d708ea01bc79f8e1e806304dc09e8d2d01fa33a2015cdb90e4e376200cc22b0006005a000c159013e02ec00086690326004477740179d6e0e1477940098006005c004822b002e00e433480030ade04942628ee8802f000c00c801704561af40158037049205fc7608e83007e0ccc054402b958208aa00bc0190006005c315822b049200dc11a83410d7a1c0400e8ec11d063bec43780670862107c0c58669104e0c7c03580a900ba3c5401d818306b63bcc34c8efe8053062c04d40198006005c1158019005248d40248669005e10c418f83b90456012402680968053000c91a8017006e08ac124817f0582000c024804d01ee02bc19981608033000c11580190862107c18f83a7246a055403381670e3d00661158003005e19a491a8048802f08ac001801700320ec418f86c308623b0200cc0370456000c00c82350682092435e83df1df60f0c20f8669056e00c40a58e3e803309240f7831f08620f7a00bc22b0492000c00b81ef063e10c435f8ec0802f08ac12482350682058400e82b700ce48d4024804d00be1c7a00ac0bb02fd00365638a2a801348d440640038d72000c115870110d2002400682570546028400a809f0aaa19a40b940158012000c0068257024e0a8c30f80bd0c8602cc58d93f921c10036325800280134cbc001c055001208ac00b8003063e006c0bf80bd002a04d4008818300561974014806700c610c400680390032494c239402ba56e438402d86d8802b027421880c10071000e00b805504560ecc004806502fe0ea435c82c1002a04fc1978183004e3cdc03687010cba21a403387b70132059c00140158766002402a822b002e0f84032817f08ca121c1fc80bd016e0ea41da86b9002a4fe43808b1b00da21a43db809904021a44349804b00d201e4015805902ba02242cc8f2080d31194197806920261d5c03f91e680cb002c030866b007205047a3401780aa002400b83b3054606340bf40178456015400486d921c24adc18f801b02fe0a8c01a801708620274014818300b748f434980cf0d1d005e0048055003605fc151862721ba00d411e8b1921824adc16290e10db208ac01c8669005e018c00b83e500b619747458e0300d21ff4058405b8ace015403380730d26019402d407383063d1a02ac0090d720154115809f0cd201cc00d802f0102005c0418e7e8103027c3348555064e4062039c0370456027c334855507660f841518447064e0b3a02ac0a10d7208ac04f85550cd205cc822402781ea4fe2004c6b9045608d438088690f6e0024119808107660ea401385a900da01cc1e9809900f6015456980671d863c0432e808b0235026605c918480ab01540ec807b003e175c79b80931d6901ce11580a70a7623b403380b902a5009e00482350456020411983b300e60ea435c870110de209c43487b70132019c013853b0e6621e419380b903b219cc35180a281731c2420f80390cd20d52013c009046a020411983b3075201cc04c8067076a1ae4380886f0f76009c10483d707a602e418980bf01264c24151846500c201dc2e08135030a087a05fc327046e05a40c540b98b7216ec5ec8bd1038e2f7a04ccec317d2036c05383d701160c4a039c3d90de6019c05340098d72002405c8027846a0d0c04c4009a182048c1198081071e0ea41dd80730d7208ac11a870110d221bc3db87bb0b52009c00480670bae02fc060c6691e8d00266be8ddb1d863a8477e8ee71002053c332866900121e9401c8a87240d02fe01c83410472082443c8ac7011d02e686080b90546050c2ed40b9827e176a04cc22b013e1c0433485552035022e17982fb013101a60348ef50d3e022a058c2d51a51027e01b803880af1d4c033404f809e015a03ec0af0cfa02c2028c0ab26d2169201bc0bb00a20d140e6803d013e0844089807d045619a435488530f961f543e780ff0172017c01b80bf01a6099433980d105e101f6108811303f201f406980ff08a2404205dc555007901461a29031007a03fc5d581468017002c124822a8003000402840b380021342022c001008902b60008114815300040bb40a380021932047c0010841021600088fc80eb0004095406d80022dd2035c0010a950196000879a80af) (ReplayFast.packedGroup 4 0x480030002001c00580ff0262041c00280ca80171a0400040038306000a002c4f10079000e01080370006008401e8553001e002c115800d0292011400984c5000a0242007c00d001603b407780ab0006008401e8553066608ac9e98e7d0eca1692005c003007a0084005817f046a062c115800d104a00142a982c900a100365638020801300dc01040078aa600f2002c0ed000a16fc0c193470bb500160c180ed1a7a176a001c7230003000c9978000800700b4001800501ea48d2002c22b000a19a401e4005800e00dc01680010456000c017841f00120b04014800500ce253c7838f050d7a01f2002c02d045600bc20f80370052000c006800f00090036115802f083e0b0401680370052000400682bf001e12a4733400d805a08ac017841f006e00a40008431063e01dc6d88003001a18440078e891ce23a1c6d286bb0d7a12ec0e8897f015e1e9433c86750be1003e19980a9158202ba006c22b005e107c0ec804b08620c7c001802d058200cc1518095006e00a41fc80410ec6011c1dc815f001a0ccc06e912b015d003674486bd0019002640d8000800f00b4000822b000600e433485cb005e001c18f80630d7e3c1c744870100ce21a440b8f270f6e1cac2d88009101a15dc1ce8ddf0c46095c19b88f5016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30296 : (runProg 6 (evenMask 217) (s30296,get4 s30296 0) p30296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h36 h56 h60 h64 h76 h78 h92 h94 h110 h112 h118 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have good : Claims4 f s30296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R Z5015 u12 12) u76 76),Z931,Z931⟩,⟨Z1490,(R Z6730 u64 64),Z1490,Z1490⟩,⟨(R u113 Z2513 113),(R (R Z7560 u52 52) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3877,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1089,(R Z5147 u78 78),Z1089,Z1089⟩,⟨Z1605,(R Z6912 u52 52),Z1605,Z1605⟩,⟨Z2807,(R Z7679 u52 52),Z2807,Z2807⟩⟩,⟨⟨Z348,Z4582,Z348,Z348⟩,⟨Z1182,Z5435,Z1182,Z1182⟩,⟨Z1949,(R Z7086 u94 94),Z1949,Z1949⟩,⟨(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R Z7847 u52 52) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4922 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1293,Z6034,Z1293,Z1293⟩,⟨(R Z2204 u110 110),(R Z7291 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z5061 u78 78),Z980,Z980⟩,⟨Z1524,(R Z6789 u118 118),Z1524,Z1524⟩,⟨(R u113 Z2551 113),(R Z7598 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4010,Z247,Z247⟩,⟨Z1106,Z5198,Z1106,Z1106⟩,⟨Z1622,Z6960,Z1622,Z1622⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z7726 u52 52) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z365,(R (R Z4741 u12 12) u76 76),Z365,Z365⟩,⟨Z1198,Z5543,Z1198,Z1198⟩,⟨(R (R Z1994 u110 110) u118 118),(R Z7153 u52 52),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,Z3153⟩,⟨⟨(R u109 Z664 109),(R (R Z4942 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1326,Z6306,Z1326,Z1326⟩,⟨(R u107 Z2238 107),Z7428,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5094 u78 78),Z1019,Z1019⟩,⟨Z1541,(R Z6828 u64 64),Z1541,Z1541⟩,⟨Z2626,(R (R Z7626 u52 52) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z289,(R (R Z4100 u12 12) u76 76),Z289,Z289⟩,⟨(R (R Z1143 u94 94) u118 118),Z5267,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6980,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u60 Z2962 60),(R (R Z7789 u52 52) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z395,Z4773,Z395,Z395⟩,⟨(R u56 Z1219 56),Z5616,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2047 u111 111),(R Z7214 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3211⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4966 u12 12) u76 76),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1381 u28 28),(R Z6457 u94 94),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z7460 u64 64) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1035 92),(R Z5120 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1585,(R Z6873 u64 64),Z1585,Z1585⟩,⟨(R Z2731 u118 118),(R Z7658 u94 94),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z328,(R Z4168 u78 78),Z328,Z328⟩,⟨Z1161,Z5341,Z1161,Z1161⟩,⟨(R u36 Z1838 36),(R Z7022 u52 52),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7819 u118 118),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z466,Z4866,Z466,Z466⟩,⟨(R Z1251 u120 120),Z5716,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z7259 u94 94),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,(R Z3262 u111 111)⟩,⟨⟨Z883,(R (R Z4990 u12 12) u76 76),Z883,Z883⟩,⟨(R u92 Z1441 92),(R Z6638 u118 118),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (R Z7485 u64 64) u118 118),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R (R Z5030 u12 12) u76 76),Z936,Z936⟩,⟨Z1509,(R Z6743 u52 52),Z1509,Z1509⟩,⟨(R u113 Z2517 113),Z7570,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1094,(R Z5155 u78 78),Z1094,Z1094⟩,⟨Z1609,Z6934,Z1609,Z1609⟩,⟨Z2831,(R Z7683 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z352,Z4628,Z352,Z352⟩,⟨Z1186,Z5442,Z1186,Z1186⟩,⟨Z1965,(R Z7103 u118 118),Z1965,Z1965⟩,⟨(R u45 Z3115 45),(R Z7852 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4926 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1304,(R Z6066 u94 94),Z1304,Z1304⟩,⟨(R u43 Z2217 43),(R Z7410 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z5066 u78 78),Z986,Z986⟩,⟨Z1528,(R Z6801 u52 52),Z1528,Z1528⟩,⟨(R u113 Z2558 113),(R Z7602 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,(R (R (R Z4052 u12 12) u76 76) u78 78),Z267,Z267⟩,⟨Z1110,Z5207,Z1110,Z1110⟩,⟨(R u16 Z1628 16),Z6965,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7773 u94 94),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4749 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1204,Z5575,Z1204,Z1204⟩,⟨Z2017,(R (R Z7163 u52 52) u118 118),Z2017,Z2017⟩,Z3178⟩,⟨⟨(R u16 Z682 16),(R (R Z4950 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1337 92),(R Z6334 u118 118),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z7433 u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1023 92),(R Z5102 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1573,(R Z6849 u94 94),Z1573,Z1573⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7631 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z296,(R Z4122 u78 78),Z296,Z296⟩,⟨(R (R Z1147 u94 94) u118 118),Z5275,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1774,(R Z7001 u94 94),Z1774,Z1774⟩,⟨Z2979,(R (R (R Z7793 u64 64) u94 94) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R Z404 u80 80),Z4792,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1228,Z5641,Z1228,Z1228⟩,⟨(R u56 Z2052 56),Z7224,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u16 Z779 16),(R (R Z4971 u12 12) u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1385 u28 28),(R Z6474 u52 52),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2336 45),Z7468,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5127 u78 78),Z1063,Z1063⟩,⟨Z1590,(R (R Z6877 u52 52) u64 64),Z1590,Z1590⟩,⟨(R u56 Z2748 56),Z7664,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z333,(R Z4188 u78 78),Z333,Z333⟩,⟨Z1165,Z5356,Z1165,Z1165⟩,⟨(R (R u36 Z1859 36) u44 44),(R Z7029 u52 52),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨(R u43 Z3015 43),(R Z7828 u118 118),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z484,(R (R (R Z4906 u12 12) u76 76) u78 78),Z484,Z484⟩,⟨Z1255,Z5752,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7264 u64 64) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u112 Z3300 112)⟩,⟨⟨Z906,(R (R Z4995 u12 12) u76 76),Z906,Z906⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R Z6686 u52 52) u64 64),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u49 Z2495 49),Z7504,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R (R Z5040 u12 12) u76 76),Z959,Z959⟩,⟨(R Z1515 u94 94),(R Z6759 u52 52),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2522,Z7575,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R Z5171 u78 78),Z1098,Z1098⟩,⟨Z1613,Z6939,Z1613,Z1613⟩,⟨(R Z2835 u120 120),(R Z7699 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z356,(R (R (R Z4733 u12 12) u76 76) u78 78),Z356,Z356⟩,⟨Z1190,Z5493,Z1190,Z1190⟩,⟨Z1969,(R Z7117 u64 64),Z1969,Z1969⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4931 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1312,Z6174,Z1312,Z1312⟩,⟨(R (R u43 Z2225 43) u44 44),Z7417,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R Z5074 u78 78),Z992,Z992⟩,⟨Z1532,(R Z6813 u52 52),Z1532,Z1532⟩,⟨(R u113 Z2602 113),(R Z7608 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z271,(R (R Z4070 u12 12) u76 76),Z271,Z271⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u92 Z1656 92),(R Z6970 u64 64),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2924 113),(R (R Z7777 u52 52) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z380,(R Z4755 u78 78),Z380,Z380⟩,⟨Z1209,Z5598,Z1209,Z1209⟩,⟨Z2025,Z7191,Z2025,Z2025⟩,(R Z3182 u64 64)⟩,⟨⟨Z696,(R (R Z4954 u12 12) u76 76),Z696,Z696⟩,⟨(R u92 Z1347 92),(R Z6414 u94 94),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2309 45),Z7442,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R Z5107 u78 78),Z1027,Z1027⟩,⟨Z1577,(R (R Z6855 u64 64) u94 94),Z1577,Z1577⟩,⟨(R u49 Z2682 49),(R Z7639 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R Z4144 u78 78),Z300,Z300⟩,⟨Z1152,Z5292,Z1152,Z1152⟩,⟨(R Z1780 u100 100),(R (R Z7005 u94 94) u118 118),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2991,(R Z7803 u52 52),Z2991,Z2991⟩⟩,⟨⟨Z429,Z4836,Z429,Z429⟩,⟨Z1233,Z5662,Z1233,Z1233⟩,⟨(R u56 Z2059 56),(R Z7233 u52 52),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3241⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4978 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1390 92),(R Z6514 u52 52),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7475 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1068,(R Z5132 u78 78),Z1068,Z1068⟩,⟨Z1594,Z6889,Z1594,Z1594⟩,⟨Z2759,(R Z7669 u118 118),Z2759,Z2759⟩⟩,⟨⟨Z340,Z4384,Z340,Z340⟩,⟨Z1172,Z5371,Z1172,Z1172⟩,⟨(R u45 Z1892 45),(R (R Z7033 u64 64) u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z3042 107),(R Z7834 u52 52),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z4910 u12 12) u76 76) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1276,Z5773,Z1276,Z1276⟩,⟨Z2175,Z7275,Z2175,Z2175⟩,Z3321⟩,⟨⟨Z921,(R (R Z5002 u12 12) u76 76),Z921,Z921⟩,⟨Z1466,Z6719,Z1466,Z1466⟩,⟨(R u49 Z2505 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R (R Z5056 u12 12) u76 76),Z968,Z968⟩,⟨Z1520,(R Z6784 u94 94),Z1520,Z1520⟩,⟨(R u49 Z2530 49),(R Z7583 u52 52),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3978 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R Z5182 u78 78),Z1102,Z1102⟩,⟨Z1617,Z6943,Z1617,Z1617⟩,⟨(R u56 Z2843 56),(R Z7703 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,(R (R Z4737 u12 12) u76 76),Z360,Z360⟩,⟨Z1194,Z5514,Z1194,Z1194⟩,⟨Z1982,(R (R Z7141 u94 94) u118 118),Z1982,Z1982⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4938 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1316,(R Z6218 u118 118),Z1316,Z1316⟩,⟨(R u107 Z2230 107),(R Z7422 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z5086 u78 78),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1537,Z6823,Z1537,Z1537⟩,⟨(R u113 Z2613 113),(R Z7618 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,(R (R Z4084 u12 12) u76 76),Z277,Z277⟩,⟨Z1124,Z5257,Z1124,Z1124⟩,⟨(R (R Z1675 u80 80) u94 94),Z6976,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2946,(R (R Z7783 u94 94) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z386,(R Z4761 u78 78),Z386,Z386⟩,⟨(R u56 Z1214 56),Z5609,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2041,(R Z7197 u52 52),Z2041,Z2041⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z750,(R (R Z4959 u12 12) u76 76),Z750,Z750⟩,⟨(R Z1358 u94 94),(R Z6434 u118 118),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7456 u52 52) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5114 u78 78),Z1031,Z1031⟩,⟨Z1581,(R Z6869 u52 52),Z1581,Z1581⟩,⟨(R u113 Z2719 113),(R Z7654 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,(R Z4158 u78 78),Z320,Z320⟩,⟨Z1156,Z5328,Z1156,Z1156⟩,⟨(R u107 Z1827 107),(R Z7011 u52 52),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2995 u124 124),(R Z7810 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4852,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1241,Z5697,Z1241,Z1241⟩,⟨(R u112 Z2077 112),Z7240,(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4983 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1395 92),(R (R Z6582 u52 52) u94 94),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z7481 u52 52),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3559⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,⟨Z1076,(R Z5140 u78 78),Z1076,Z1076⟩,⟨Z1601,(R Z6900 u64 64),Z1601,Z1601⟩,⟨(R u56 Z2794 56),Z7675,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z344,Z4558,Z344,Z344⟩,⟨Z1178,Z5396,Z1178,Z1178⟩,⟨(R u109 Z1930 109),(R Z7073 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R Z7843 u52 52) u118 118),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1284,Z5841,Z1284,Z1284⟩,⟨Z2197,(R Z7284 u52 52),Z2197,Z2197⟩,Z3328⟩,⟨⟨Z926,(R (R Z5010 u12 12) u76 76),Z926,Z926⟩,⟨Z1477,Z6725,Z1477,Z1477⟩,⟨(R u113 Z2509 113),(R Z7552 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R (R Z5019 u12 12) u76 76),Z932,Z932⟩,⟨Z1503,Z6736,Z1503,Z1503⟩,⟨(R u113 Z2514 113),(R (R Z7563 u64 64) u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3878,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1090,(R Z5149 u78 78),Z1090,Z1090⟩,⟨Z1606,(R Z6913 u118 118),Z1606,Z1606⟩,⟨Z2827,(R Z7680 u52 52),Z2827,Z2827⟩⟩,⟨⟨Z349,Z4586,Z349,Z349⟩,⟨Z1183,Z5436,Z1183,Z1183⟩,⟨Z1955,Z7095,Z1955,Z1955⟩,⟨Z3105,(R (R Z7848 u52 52) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4923 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1299,Z6042,Z1299,Z1299⟩,⟨Z2205,(R Z7292 u64 64),Z2205,Z2205⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z5062 u78 78),Z983,Z983⟩,⟨Z1525,(R Z6792 u64 64),Z1525,Z1525⟩,⟨(R u113 Z2552 113),(R Z7599 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z4012,Z261,Z261⟩,⟨Z1107,Z5201,Z1107,Z1107⟩,⟨Z1624,(R Z6962 u94 94),Z1624,Z1624⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7728 u118 118),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z366,(R (R Z4743 u12 12) u76 76),Z366,Z366⟩,⟨Z1199,Z5544,Z1199,Z1199⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z7158 u52 52),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,Z3158⟩,⟨⟨(R Z665 u78 78),(R (R Z4944 u12 12) u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1327,(R Z6313 u94 94),Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R Z7429 u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1020 92),(R Z5095 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1544,Z6833,Z1544,Z1544⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7627 u118 118),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z292,(R (R Z4114 u12 12) u76 76),Z292,Z292⟩,⟨(R Z1144 u118 118),Z5269,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1731,(R Z6981 u64 64),Z1731,Z1731⟩,⟨Z2965,(R (R (R Z7790 u52 52) u64 64) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z398,Z4774,Z398,Z398⟩,⟨(R u56 Z1220 56),Z5630,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2048 u111 111),Z7215,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4967 u12 12) u76 76),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1382 u28 28),(R Z6458 u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7463 u52 52),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,(R Z5121 u78 78),Z1038,Z1038⟩,⟨Z1587,(R (R Z6874 u52 52) u118 118),Z1587,Z1587⟩,⟨(R u56 Z2736 56),(R (R Z7659 u64 64) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z330,(R Z4182 u78 78),Z330,Z330⟩,⟨Z1162,Z5346,Z1162,Z1162⟩,⟨(R u36 Z1841 36),(R Z7023 u118 118),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7823 u52 52) u118 118),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z478,Z4881,Z478,Z478⟩,⟨(R Z1252 u120 120),Z5730,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7260 u52 52) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3263 u111 111)⟩,⟨⟨Z898,(R (R Z4991 u12 12) u76 76),Z898,Z898⟩,⟨(R u92 Z1444 92),Z6646,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2490 49),(R Z7487 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R (R Z5034 u12 12) u76 76),Z941,Z941⟩,⟨Z1510,(R Z6747 u64 64),Z1510,Z1510⟩,⟨(R u113 Z2518 113),Z7571,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R Z5156 u78 78),Z1095,Z1095⟩,⟨Z1610,Z6935,Z1610,Z1610⟩,⟨Z2832,(R (R Z7684 u64 64) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z353,Z4644,Z353,Z353⟩,⟨Z1187,Z5456,Z1187,Z1187⟩,⟨Z1966,(R Z7109 u94 94),Z1966,Z1966⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z558 107),(R (R Z4927 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1305,Z6074,Z1305,Z1305⟩,⟨(R u43 Z2222 43),Z7411,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R Z5067 u78 78),Z988,Z988⟩,⟨Z1529,Z6806,Z1529,Z1529⟩,⟨(R Z2574 u118 118),(R Z7603 u94 94),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z268,(R (R Z4056 u12 12) u76 76),Z268,Z268⟩,⟨Z1111,Z5222,Z1111,Z1111⟩,⟨(R u16 Z1633 16),(R Z6966 u52 52),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2893,(R Z7774 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4750 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1205 56),Z5586,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2018,(R Z7164 u52 52),Z2018,Z2018⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z683 16),(R (R Z4951 u12 12) u76 76),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R Z7435 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1024 92),(R Z5103 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1574,(R Z6850 u94 94),Z1574,Z1574⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7634 u94 94),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4130 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1148,Z5276,Z1148,Z1148⟩,⟨Z1775,(R Z7002 u94 94),Z1775,Z1775⟩,⟨Z2982,(R (R Z7795 u64 64) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z405 u80 80),Z4814,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,Z5642,Z1229,Z1229⟩,⟨Z2053,(R Z7226 u64 64),Z2053,Z2053⟩,Z3237⟩,⟨⟨(R u16 Z780 16),(R (R Z4972 u12 12) u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1387 92),(R Z6478 u118 118),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2337 45),(R Z7470 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z5128 u78 78),Z1064,Z1064⟩,⟨Z1591,(R (R Z6880 u64 64) u118 118),Z1591,Z1591⟩,⟨(R u56 Z2749 56),Z7665,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z334,Z4214,Z334,Z334⟩,⟨Z1166,Z5362,Z1166,Z1166⟩,⟨(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R Z7030 u52 52) u64 64),(R (R (R u36 Z1862 36) u44 44) u52 52),(R (R (R u36 Z1862 36) u44 44) u52 52)⟩,⟨(R u43 Z3018 43),(R (R Z7829 u64 64) u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4907 u12 12) u76 76) u78 78),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1258,Z5761,Z1258,Z1258⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7269,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u112 Z3306 112)⟩,⟨⟨Z907,(R (R Z4996 u12 12) u76 76),Z907,Z907⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R Z6694 u118 118),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u49 Z2496 49),(R Z7507 u52 52),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R (R Z5041 u12 12) u76 76),Z960,Z960⟩,⟨(R Z1516 u94 94),(R Z6763 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2527 49),Z7576,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3974 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1099,(R Z5172 u78 78),Z1099,Z1099⟩,⟨Z1614,Z6940,Z1614,Z1614⟩,⟨(R Z2836 u120 120),(R (R Z7700 u52 52) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4734 u12 12) u76 76),Z357,Z357⟩,⟨Z1191,Z5509,Z1191,Z1191⟩,⟨Z1970,(R Z7119 u94 94),Z1970,Z1970⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z625 45),(R (R Z4935 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1313,Z6182,Z1313,Z1313⟩,⟨(R u107 Z2226 107),(R Z7418 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,(R Z5076 u78 78),Z995,Z995⟩,⟨Z1534,(R Z6814 u118 118),Z1534,Z1534⟩,⟨(R u113 Z2603 113),(R Z7611 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,(R (R Z4078 u12 12) u76 76),Z272,Z272⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨(R u92 Z1658 92),(R Z6973 u94 94),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2928 113),(R (R Z7778 u94 94) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z382,(R Z4756 u78 78),Z382,Z382⟩,⟨(R u56 Z1210 56),Z5602,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2026,(R Z7193 u94 94),Z2026,Z2026⟩,(R Z3184 u64 64)⟩,⟨⟨Z724,(R (R Z4955 u12 12) u76 76),Z724,Z724⟩,⟨(R u92 Z1348 92),Z6418,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2311 45),(R Z7453 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,(R Z5108 u78 78),Z1028,Z1028⟩,⟨Z1578,Z6857,Z1578,Z1578⟩,⟨(R u49 Z2688 49),Z7640,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z308,(R Z4146 u78 78),Z308,Z308⟩,⟨Z1153,Z5301,Z1153,Z1153⟩,⟨(R Z1781 u100 100),(R Z7006 u94 94),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z2992,Z7806,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4838,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z5664,Z1235,Z1235⟩,⟨(R u56 (R u36 Z2061 36) 56),(R Z7234 u118 118),(R u56 (R u36 Z2061 36) 56),(R u56 (R u36 Z2061 36) 56)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4979 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1391 92),(R Z6518 u118 118),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7476,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1070,(R Z5136 u78 78),Z1070,Z1070⟩,⟨Z1596,(R Z6892 u94 94),Z1596,Z1596⟩,⟨Z2787,Z7670,Z2787,Z2787⟩⟩,⟨⟨Z341,Z4420,Z341,Z341⟩,⟨Z1175,Z5372,Z1175,Z1175⟩,⟨(R u109 Z1918 109),(R Z7036 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u107 Z3044 107),(R Z7835 u52 52),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4911 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1279,Z5777,Z1279,Z1279⟩,⟨(R Z2176 u44 44),(R Z7277 u64 64),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3322⟩,⟨⟨Z922,(R (R Z5004 u12 12) u76 76),Z922,Z922⟩,⟨Z1467,(R Z6722 u94 94),Z1467,Z1467⟩,⟨(R u113 Z2506 113),(R Z7541 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5057 u78 78),Z970,Z970⟩,⟨Z1521,Z6786,Z1521,Z1521⟩,⟨(R u49 Z2531 49),(R Z7584 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3980 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1103,(R Z5192 u78 78),Z1103,Z1103⟩,⟨Z1618,(R Z6945 u64 64),Z1618,Z1618⟩,⟨(R u56 Z2844 56),(R Z7708 u118 118),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4738 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1195,Z5515,Z1195,Z1195⟩,⟨(R (R Z1990 u110 110) u118 118),(R Z7142 u94 94),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4939 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1317,Z6226,Z1317,Z1317⟩,⟨(R u107 Z2232 107),(R Z7425 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1016,(R Z5087 u78 78),Z1016,Z1016⟩,⟨Z1538,(R Z6824 u52 52),Z1538,Z1538⟩,⟨(R u113 Z2614 113),(R Z7619 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,(R (R Z4090 u12 12) u76 76),Z283,Z283⟩,⟨Z1127,Z5258,Z1127,Z1127⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6977 u52 52),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u60 Z2947 60),(R Z7784 u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z389,(R Z4766 u78 78),Z389,Z389⟩,⟨Z1215,Z5610,Z1215,Z1215⟩,⟨(R Z2043 u111 111),Z7199,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R (R Z3208 u94 94) u110 110) u118 118)⟩,⟨⟨Z761,(R (R Z4960 u12 12) u76 76),Z761,Z761⟩,⟨Z1360,Z6438,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R Z7457 u94 94) u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1032 92),(R Z5116 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1582,(R Z6870 u118 118),Z1582,Z1582⟩,⟨(R u113 Z2720 113),(R (R Z7655 u52 52) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z321,(R Z4160 u78 78),Z321,Z321⟩,⟨Z1158,Z5330,Z1158,Z1158⟩,⟨(R u107 Z1828 107),(R Z7012 u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2996 u124 124),(R (R Z7814 u64 64) u118 118),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1244,Z5709,Z1244,Z1244⟩,⟨Z2079,Z7242,Z2079,Z2079⟩,(R Z3258 u111 111)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4984 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1397,(R (R Z6586 u94 94) u118 118),Z1397,Z1397⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (R Z7482 u52 52) u64 64),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3572⟩⟩,⟨⟨⟨Z179,Z3874,Z179,Z179⟩,⟨Z1077,(R Z5141 u78 78),Z1077,Z1077⟩,⟨Z1602,Z6904,Z1602,Z1602⟩,⟨(R u56 Z2795 56),Z7676,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z345,Z4560,Z345,Z345⟩,⟨Z1179,Z5402,Z1179,Z1179⟩,⟨(R u109 Z1931 109),(R Z7077 u52 52),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R Z7844 u52 52) u118 118),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4919 u12 12) u76 76) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1286,Z5852,Z1286,Z1286⟩,⟨Z2201,(R Z7285 u52 52),Z2201,Z2201⟩,Z3337⟩,⟨⟨Z927,(R (R Z5011 u12 12) u76 76),Z927,Z927⟩,⟨Z1487,(R Z6726 u52 52),Z1487,Z1487⟩,⟨(R u113 Z2510 113),(R (R Z7557 u52 52) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,(R (R Z5020 u12 12) u76 76),Z933,Z933⟩,⟨Z1506,(R Z6739 u94 94),Z1506,Z1506⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3879,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1091,(R Z5150 u78 78),Z1091,Z1091⟩,⟨Z1607,(R Z6916 u64 64),Z1607,Z1607⟩,⟨Z2828,(R (R Z7681 u52 52) u64 64),Z2828,Z2828⟩⟩,⟨⟨Z350,Z4624,Z350,Z350⟩,⟨Z1184,Z5437,Z1184,Z1184⟩,⟨Z1962,(R Z7098 u94 94),Z1962,Z1962⟩,⟨(R u45 Z3108 45),(R (R Z7850 u64 64) u118 118),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4924 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1301,Z6050,Z1301,Z1301⟩,⟨(R Z2206 u110 110),(R Z7402 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z5063 u78 78),Z984,Z984⟩,⟨Z1526,(R Z6797 u94 94),Z1526,Z1526⟩,⟨(R u113 Z2556 113),(R (R Z7600 u52 52) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z4020,Z262,Z262⟩,⟨Z1108,Z5202,Z1108,Z1108⟩,⟨Z1625,Z6963,Z1625,Z1625⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7771 u52 52) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4744 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1200,Z5550,Z1200,Z1200⟩,⟨Z1996,(R Z7159 u118 118),Z1996,Z1996⟩,Z3167⟩,⟨⟨Z676,(R (R Z4945 u12 12) u76 76),Z676,Z676⟩,⟨(R u92 Z1335 92),(R Z6314 u94 94),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2240 107),(R Z7430 u118 118),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,(R Z5096 u78 78),Z1021,Z1021⟩,⟨Z1545,(R Z6834 u52 52),Z1545,Z1545⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7628 u118 118),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4116 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u94 94) u118 118),Z5270,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u36 Z1742 36),(R Z6983 u94 94),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨Z2971,(R (R Z7791 u94 94) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R Z400 u80 80),Z4785,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1221 56),Z5632,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2049,(R Z7218 u94 94),Z2049,Z2049⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4968 u12 12) u76 76),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1383 u28 28),(R Z6459 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2334 45),(R Z7464 u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1042,(R Z5125 u78 78),Z1042,Z1042⟩,⟨Z1588,(R Z6875 u52 52),Z1588,Z1588⟩,⟨(R u56 Z2745 56),(R Z7662 u52 52),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z331,(R Z4184 u78 78),Z331,Z331⟩,⟨Z1163,Z5350,Z1163,Z1163⟩,⟨(R u36 Z1850 36),(R (R Z7027 u52 52) u118 118),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7824 u52 52),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z4904 u12 12) u76 76) u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1253 u120 120),Z5731,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7261 u94 94) u118 118),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u112 Z3293 112)⟩,⟨⟨Z904,(R (R Z4992 u12 12) u76 76),Z904,Z904⟩,⟨(R u92 Z1450 92),(R (R Z6674 u52 52) u118 118),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u49 Z2491 49),(R Z7492 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,(R (R Z5035 u12 12) u76 76),Z957,Z957⟩,⟨(R Z1513 u94 94),(R Z6755 u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2519 113),(R Z7573 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R Z5165 u78 78),Z1096,Z1096⟩,⟨Z1611,(R Z6937 u94 94),Z1611,Z1611⟩,⟨Z2833,(R Z7687 u64 64),Z2833,Z2833⟩⟩,⟨⟨Z354,Z4648,Z354,Z354⟩,⟨Z1188,Z5457,Z1188,Z1188⟩,⟨Z1967,Z7110,Z1967,Z1967⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z559 u76 76),(R (R Z4929 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1306,(R Z6086 u118 118),Z1306,Z1306⟩,⟨(R u43 Z2223 43),Z7412,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z989,(R Z5071 u78 78),Z989,Z989⟩,⟨Z1530,(R Z6809 u94 94),Z1530,Z1530⟩,⟨Z2575,(R (R Z7604 u64 64) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z269,(R (R Z4060 u12 12) u76 76),Z269,Z269⟩,⟨Z1112,Z5225,Z1112,Z1112⟩,⟨(R u16 Z1639 16),(R Z6967 u118 118),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2902 49),(R (R Z7775 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,(R Z4752 u78 78),Z372,Z372⟩,⟨Z1207,Z5587,Z1207,Z1207⟩,⟨Z2020,(R Z7165 u52 52),Z2020,Z2020⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z685 16),(R (R Z4952 u12 12) u76 76),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1342,Z6402,Z1342,Z1342⟩,⟨(R u45 Z2300 45),Z7436,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5104 u78 78),Z1025,Z1025⟩,⟨Z1575,(R (R Z6851 u52 52) u94 94),Z1575,Z1575⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7637,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4138 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1149,Z5290,Z1149,Z1149⟩,⟨(R Z1778 u100 100),(R Z7003 u94 94),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨Z2989,(R (R Z7796 u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z406,Z4816,Z406,Z406⟩,⟨Z1230,Z5652,Z1230,Z1230⟩,⟨(R u56 (R u36 Z2055 36) 56),(R Z7229 u94 94),(R u56 (R u36 Z2055 36) 56),(R u56 (R u36 Z2055 36) 56)⟩,Z3238⟩,⟨⟨(R u16 Z785 16),(R (R Z4973 u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1388 92),(R Z6498 u94 94),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2338 45),(R Z7473 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5130 u78 78),Z1065,Z1065⟩,⟨Z1592,(R Z6883 u64 64),Z1592,Z1592⟩,⟨(R u56 Z2750 56),Z7667,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z335,Z4340,Z335,Z335⟩,⟨Z1167,Z5366,Z1167,Z1167⟩,⟨(R (R (R u36 Z1863 36) u44 44) u52 52),(R Z7031 u118 118),(R (R (R u36 Z1863 36) u44 44) u52 52),(R (R (R u36 Z1863 36) u44 44) u52 52)⟩,⟨(R u107 Z3037 107),(R Z7831 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z495,(R (R (R Z4908 u12 12) u76 76) u78 78),Z495,Z495⟩,⟨Z1270,Z5766,Z1270,Z1270⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z908,(R (R Z5000 u12 12) u76 76),Z908,Z908⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),Z6713,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u49 Z2499 49),(R (R Z7534 u52 52) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R (R Z5045 u12 12) u76 76),Z962,Z962⟩,⟨(R Z1517 u94 94),Z6780,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2528 49),(R Z7577 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3975 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1100,(R Z5177 u78 78),Z1100,Z1100⟩,⟨Z1615,(R Z6941 u52 52),Z1615,Z1615⟩,⟨(R Z2837 u120 120),(R (R Z7701 u94 94) u118 118),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4735 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1192,Z5510,Z1192,Z1192⟩,⟨Z1973,(R Z7139 u94 94),Z1973,Z1973⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z628 45),(R (R Z4936 u12 12) u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1314,Z6190,Z1314,Z1314⟩,⟨(R u107 Z2228 107),(R Z7419 u118 118),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R Z5077 u78 78),Z1001,Z1001⟩,⟨Z1535,(R Z6820 u94 94),Z1535,Z1535⟩,⟨(R u113 Z2604 113),(R Z7613 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z273,(R (R Z4080 u12 12) u76 76),Z273,Z273⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨Z1660,Z6974,Z1660,Z1660⟩,⟨(R u113 Z2937 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z383,(R Z4757 u78 78),Z383,Z383⟩,⟨(R u56 Z1211 56),Z5606,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2032,Z7194,Z2032,Z2032⟩,Z3185⟩,⟨⟨(R u16 Z729 16),(R (R Z4956 u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u92 Z1349 92),Z6422,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2312 45),(R Z7454 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1029 92),(R Z5109 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1579,(R Z6858 u52 52),Z1579,Z1579⟩,⟨(R u49 Z2694 49),(R Z7652 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,(R Z4150 u78 78),Z309,Z309⟩,⟨Z1154,Z5302,Z1154,Z1154⟩,⟨Z1782,(R Z7007 u94 94),Z1782,Z1782⟩,⟨(R Z2993 u124 124),(R (R Z7808 u52 52) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1238,Z5671,Z1238,Z1238⟩,⟨(R u56 Z2065 56),Z7236,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3244⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4980 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1393 92),Z6526,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7479 u52 52) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1071,(R Z5137 u78 78),Z1071,Z1071⟩,⟨Z1599,(R Z6896 u52 52),Z1599,Z1599⟩,⟨(R u56 Z2791 56),(R Z7673 u52 52),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z342,Z4430,Z342,Z342⟩,⟨Z1176,Z5375,Z1176,Z1176⟩,⟨(R u109 Z1924 109),Z7050,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u107 Z3045 107),(R (R Z7836 u52 52) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1281,Z5778,Z1281,Z1281⟩,⟨(R Z2177 u44 44),(R Z7278 u52 52),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3325⟩,⟨⟨Z923,(R (R Z5005 u12 12) u76 76),Z923,Z923⟩,⟨Z1468,Z6723,Z1468,Z1468⟩,⟨(R u113 Z2507 113),Z7543,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5058 u78 78),Z971,Z971⟩,⟨Z1522,Z6787,Z1522,Z1522⟩,⟨(R u49 Z2532 49),(R Z7587 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1104,Z5194,Z1104,Z1104⟩,⟨Z1620,(R Z6954 u52 52),Z1620,Z1620⟩,⟨(R u56 Z2850 56),(R Z7711 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4739 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1196,Z5522,Z1196,Z1196⟩,⟨(R Z1991 u110 110),(R (R Z7144 u64 64) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z4940 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1324,Z6298,Z1324,Z1324⟩,⟨(R u107 Z2233 107),Z7426,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1017 92),(R Z5089 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1539,(R Z6825 u118 118),Z1539,Z1539⟩,⟨(R u113 Z2616 113),(R (R Z7623 u52 52) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,(R (R Z4092 u12 12) u76 76),Z285,Z285⟩,⟨Z1133,Z5262,Z1133,Z1133⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6978 u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u60 Z2958 60),(R (R (R Z7787 u52 52) u94 94) u118 118),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z391,(R Z4767 u78 78),Z391,Z391⟩,⟨(R u56 Z1216 56),Z5611,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2044 u111 111),Z7200,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R (R Z3209 u94 94) u110 110) u118 118)⟩,⟨⟨Z764,(R (R Z4964 u12 12) u76 76),Z764,Z764⟩,⟨Z1371,Z6442,Z1371,Z1371⟩,⟨(R u109 Z2325 109),(R Z7458 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1033 92),(R Z5117 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1583,Z6871,Z1583,Z1583⟩,⟨(R u113 Z2725 113),(R (R Z7656 u94 94) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z323,(R Z4162 u78 78),Z323,Z323⟩,⟨Z1159,Z5333,Z1159,Z1159⟩,⟨(R u107 Z1830 107),(R Z7017 u52 52),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2998 u124 124),(R Z7816 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z455,Z4858,Z455,Z455⟩,⟨(R Z1249 u120 120),Z5710,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u112 Z2084 112),Z7246,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4985 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1412,(R Z6594 u94 94),Z1412,Z1412⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z7483 u118 118),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3574⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3875,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,(R Z5142 u78 78),Z1082,Z1082⟩,⟨Z1603,Z6905,Z1603,Z1603⟩,⟨(R u56 Z2796 56),(R Z7677 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z346,Z4562,Z346,Z346⟩,⟨Z1180,Z5417,Z1180,Z1180⟩,⟨Z1939,(R Z7078 u118 118),Z1939,Z1939⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R (R (R Z7845 u52 52) u64 64) u118 118),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60)⟩⟩,⟨⟨Z512,(R (R (R Z4920 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1287,Z5978,Z1287,Z1287⟩,⟨(R Z2202 u110 110),(R (R Z7286 u52 52) u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3351⟩,⟨⟨Z928,(R (R Z5013 u12 12) u76 76),Z928,Z928⟩,⟨Z1488,(R Z6727 u118 118),Z1488,Z1488⟩,⟨(R u113 Z2511 113),(R Z7558 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,(R (R Z5029 u12 12) u76 76),Z934,Z934⟩,⟨Z1507,Z6742,Z1507,Z1507⟩,⟨(R u113 Z2516 113),(R Z7569 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3880,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1093,(R Z5151 u78 78),Z1093,Z1093⟩,⟨Z1608,Z6933,Z1608,Z1608⟩,⟨Z2830,(R Z7682 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z351,Z4626,Z351,Z351⟩,⟨Z1185,Z5441,Z1185,Z1185⟩,⟨Z1964,(R Z7102 u52 52),Z1964,Z1964⟩,⟨(R u45 Z3111 45),(R (R Z7851 u64 64) u118 118),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4925 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1302,Z6054,Z1302,Z1302⟩,⟨(R u43 Z2216 43),(R Z7406 u52 52),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R Z5065 u78 78),Z985,Z985⟩,⟨Z1527,Z6800,Z1527,Z1527⟩,⟨(R u113 Z2557 113),(R (R Z7601 u94 94) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,(R (R (R Z4050 u12 12) u76 76) u78 78),Z263,Z263⟩,⟨Z1109,Z5206,Z1109,Z1109⟩,⟨Z1627,Z6964,Z1627,Z1627⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R Z7772 u94 94) u118 118),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4745 u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1201,Z5570,Z1201,Z1201⟩,⟨Z2006,Z7160,Z2006,Z2006⟩,Z3176⟩,⟨⟨Z679,(R (R Z4946 u12 12) u76 76),Z679,Z679⟩,⟨(R u92 Z1336 92),(R Z6315 u94 94),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7432,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1022,(R Z5101 u78 78),Z1022,Z1022⟩,⟨Z1572,(R Z6848 u94 94),Z1572,Z1572⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7629 u64 64) u118 118),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4120 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),Z5271,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1756,(R Z6987 u52 52),Z1756,Z1756⟩,⟨Z2978,(R (R Z7792 u94 94) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z403 u80 80),Z4789,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1222,Z5636,Z1222,Z1222⟩,⟨(R u36 Z2050 36),(R Z7223 u118 118),(R u36 Z2050 36),(R u36 Z2050 36)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R Z4969 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1384 u28 28),Z6470,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2335 45),(R Z7467 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1044,(R Z5126 u78 78),Z1044,Z1044⟩,⟨Z1589,(R Z6876 u52 52),Z1589,Z1589⟩,⟨(R u56 Z2746 56),(R Z7663 u118 118),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z332,(R Z4186 u78 78),Z332,Z332⟩,⟨Z1164,Z5352,Z1164,Z1164⟩,⟨(R (R (R u36 Z1858 36) u44 44) u52 52),(R Z7028 u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52),(R (R (R u36 Z1858 36) u44 44) u52 52)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7826 u52 52) u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4905 u12 12) u76 76) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1254,Z5736,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7263 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3294⟩,⟨⟨Z905,(R (R Z4994 u12 12) u76 76),Z905,Z905⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z6678 u52 52),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u49 Z2492 49),(R Z7503 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z5036 u12 12) u76 76),Z958,Z958⟩,⟨(R Z1514 u94 94),Z6758,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7574 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1097,(R Z5170 u78 78),Z1097,Z1097⟩,⟨Z1612,Z6938,Z1612,Z1612⟩,⟨(R Z2834 u120 120),(R Z7697 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4688,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1189,Z5463,Z1189,Z1189⟩,⟨Z1968,(R Z7114 u118 118),Z1968,Z1968⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,(R (R Z4930 u12 12) u76 76),Z618,Z618⟩,⟨Z1307,Z6094,Z1307,Z1307⟩,⟨(R u43 Z2224 43),(R Z7414 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R Z5072 u78 78),Z990,Z990⟩,⟨Z1531,Z6812,Z1531,Z1531⟩,⟨(R u49 Z2588 49),(R Z7607 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,(R (R Z4068 u12 12) u76 76),Z270,Z270⟩,⟨Z1113,Z5237,Z1113,Z1113⟩,⟨(R (R Z1647 u28 28) u64 64),Z6969,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2921 113),(R Z7776 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4754 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1208 56),Z5592,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2021,(R (R Z7169 u64 64) u118 118),Z2021,Z2021⟩,(R Z3181 u64 64)⟩,⟨⟨Z688,(R (R Z4953 u12 12) u76 76),Z688,Z688⟩,⟨Z1343,Z6406,Z1343,Z1343⟩,⟨(R u45 Z2306 45),Z7438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1026 92),(R Z5105 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1576,(R (R Z6852 u94 94) u118 118),Z1576,Z1576⟩,⟨Z2681,(R Z7638 u52 52),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u78 78),(R Z4142 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1151,Z5291,Z1151,Z1151⟩,⟨(R Z1779 u100 100),(R (R Z7004 u52 52) u94 94),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨Z2990,(R Z7798 u52 52),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),Z4828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1232,Z5653,Z1232,Z1232⟩,⟨(R u36 Z2056 36),Z7232,(R u36 Z2056 36),(R u36 Z2056 36)⟩,Z3239⟩,⟨⟨(R u16 Z791 16),(R (R Z4977 u12 12) u76 76),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1389 92),Z6506,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2339 45),(R Z7474 u52 52),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1067,(R Z5131 u78 78),Z1067,Z1067⟩,⟨Z1593,Z6886,Z1593,Z1593⟩,⟨Z2754,(R Z7668 u52 52),Z2754,Z2754⟩⟩,⟨⟨Z336,Z4379,Z336,Z336⟩,⟨Z1168,Z5367,Z1168,Z1168⟩,⟨Z1890,(R Z7032 u118 118),Z1890,Z1890⟩,⟨(R u107 Z3041 107),(R (R Z7833 u52 52) u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z505,(R (R (R Z4909 u12 12) u76 76) u78 78),Z505,Z505⟩,⟨Z1275,Z5767,Z1275,Z1275⟩,⟨Z2155,(R Z7273 u52 52),Z2155,Z2155⟩,Z3318⟩,⟨⟨Z920,(R (R Z5001 u12 12) u76 76),Z920,Z920⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),Z6716,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u49 Z2502 49),(R (R Z7535 u94 94) u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z5046 u12 12) u76 76),Z967,Z967⟩,⟨Z1518,Z6781,Z1518,Z1518⟩,⟨(R u49 Z2529 49),(R Z7579 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3976 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R Z5181 u78 78),Z1101,Z1101⟩,⟨Z1616,(R Z6942 u118 118),Z1616,Z1616⟩,⟨(R Z2838 u120 120),(R Z7702 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z359,(R (R Z4736 u12 12) u76 76),Z359,Z359⟩,⟨Z1193,Z5511,Z1193,Z1193⟩,⟨Z1976,(R (R Z7140 u52 52) u94 94),Z1976,Z1976⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z4937 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1315,(R Z6198 u94 94),Z1315,Z1315⟩,⟨(R u107 Z2229 107),Z7420,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z5081 u78 78),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1536,Z6821,Z1536,Z1536⟩,⟨(R u113 Z2605 113),(R Z7617 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R (R Z4082 u12 12) u76 76),Z276,Z276⟩,⟨Z1122,Z5248,Z1122,Z1122⟩,⟨(R u92 Z1669 92),Z6975,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨Z2942,(R (R Z7782 u52 52) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z385,(R Z4758 u78 78),Z385,Z385⟩,⟨Z1213,Z5607,Z1213,Z1213⟩,⟨Z2038,Z7196,Z2038,Z2038⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u16 Z732 16),(R (R Z4958 u12 12) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1353,(R Z6430 u52 52),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R Z7455 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u92 Z1030 92),(R Z5113 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1580,Z6863,Z1580,Z1580⟩,⟨(R u113 Z2718 113),(R Z7653 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z310,(R Z4152 u78 78),Z310,Z310⟩,⟨Z1155,Z5312,Z1155,Z1155⟩,⟨(R u43 (R u36 Z1789 36) 43),(R (R Z7008 u64 64) u94 94),(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R Z2994 u124 124),(R Z7809 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,Z5685,Z1239,Z1239⟩,⟨(R u56 (R u36 Z2068 36) 56),(R Z7239 u94 94),(R u56 (R u36 Z2068 36) 56),(R u56 (R u36 Z2068 36) 56)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4981 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1394 92),(R Z6574 u94 94),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u112 Z2478 112),(R Z7480 u52 52),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3557⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,(R Z5138 u78 78),Z1072,Z1072⟩,⟨Z1600,(R Z6897 u118 118),Z1600,Z1600⟩,⟨(R u56 Z2793 56),(R Z7674 u118 118),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z343,Z4514,Z343,Z343⟩,⟨Z1177,Z5381,Z1177,Z1177⟩,⟨(R u109 Z1925 109),Z7069,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z3047 u124 124),(R Z7837 u118 118),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1283,Z5788,Z1283,Z1283⟩,⟨(R Z2178 u44 44),Z7280,(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3326⟩,⟨⟨Z924,(R (R Z5006 u12 12) u76 76),Z924,Z924⟩,⟨Z1471,Z6724,Z1471,Z1471⟩,⟨(R u113 Z2508 113),(R Z7545 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,(R Z5059 u78 78),Z979,Z979⟩,⟨Z1523,(R Z6788 u52 52),Z1523,Z1523⟩,⟨(R u113 Z2550 113),(R Z7597 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,Z5196,Z1105,Z1105⟩,⟨Z1621,Z6959,Z1621,Z1621⟩,⟨(R u56 Z2856 56),(R (R Z7723 u52 52) u118 118),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4740 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1197,Z5532,Z1197,Z1197⟩,⟨(R (R Z1993 u110 110) u118 118),Z7149,(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z4941 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1325,Z6302,Z1325,Z1325⟩,⟨(R u107 Z2234 107),Z7427,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R Z5091 u78 78),Z1018,Z1018⟩,⟨Z1540,Z6826,Z1540,Z1540⟩,⟨(R u113 Z2617 113),(R Z7625 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,(R (R Z4096 u12 12) u76 76),Z286,Z286⟩,⟨(R Z1142 u94 94),Z5266,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6979,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u60 Z2959 60),(R (R Z7788 u52 52) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z392,Z4772,Z392,Z392⟩,⟨(R u56 Z1217 56),Z5615,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2046 u111 111),Z7212,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R (R Z3210 u94 94) u110 110) u118 118)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4965 u12 12) u76 76),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1374,(R Z6446 u64 64),Z1374,Z1374⟩,⟨(R u109 Z2326 109),(R Z7459 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,(R Z5119 u78 78),Z1034,Z1034⟩,⟨Z1584,Z6872,Z1584,Z1584⟩,⟨(R u113 Z2726 113),(R Z7657 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z325,(R Z4166 u78 78),Z325,Z325⟩,⟨Z1160,Z5339,Z1160,Z1160⟩,⟨(R Z1833 u100 100),(R Z7018 u118 118),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2999,(R Z7818 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4860,Z459,Z459⟩,⟨(R Z1250 u120 120),Z5715,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u112 Z2090 112),(R Z7257 u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4989 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1440 92),(R Z6610 u52 52),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z7484 u118 118),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3876,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,(R Z5146 u78 78),Z1083,Z1083⟩,⟨Z1604,(R Z6908 u94 94),Z1604,Z1604⟩,⟨(R u56 Z2797 56),(R (R Z7678 u52 52) u118 118),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z347,Z4568,Z347,Z347⟩,⟨Z1181,Z5432,Z1181,Z1181⟩,⟨Z1943,(R Z7081 u64 64),Z1943,Z1943⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R Z7846 u52 52),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u52 52) 60) u64 64)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4921 u12 12) u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1292,(R Z6010 u52 52),Z1292,Z1292⟩,⟨(R Z2203 u110 110),(R (R Z7289 u64 64) u118 118),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3372⟩,⟨⟨Z930,(R (R Z5014 u12 12) u76 76),Z930,Z930⟩,⟨Z1489,Z6728,Z1489,Z1489⟩,⟨(R u113 Z2512 113),(R Z7559 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30296 ok30296)
