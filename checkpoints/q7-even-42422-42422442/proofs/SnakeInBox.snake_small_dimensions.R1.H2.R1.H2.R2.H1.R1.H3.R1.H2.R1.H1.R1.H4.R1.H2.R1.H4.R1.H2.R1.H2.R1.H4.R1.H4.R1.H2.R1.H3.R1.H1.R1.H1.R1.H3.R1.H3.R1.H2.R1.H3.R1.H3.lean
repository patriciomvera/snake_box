import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s27240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144052856904466556) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 918839882200711232) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 8781713109969049321492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 137455330025650) (lf 107764756545596) (lf 137455330025650) (lf 137455330025650))) (node (node (lf 13624254603) (lf 100066161573916) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 738678308946083848) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 1062977066146562152) (lf 131405666967755) (lf 131405666967755)) (lf 17114808558)) (node (node (lf 79724190736521) (lf 139646433132572) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995944592) (lf 1071944681640542220) (lf 105564995944592) (lf 105564995944592)) (node (lf 16913244364) (lf 6936741474914936373286) (lf 16913244364) (lf 16913244364)) (lf 3375445)) (node (node (lf 10551960965571011592206) (lf 864783493069537320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126003272882405530) (lf 7231916388498450808846) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 128108541542568) (lf 101166881374256) (lf 128108541542568) (lf 128108541542568)) (lf 10939432988))) (node (node (node (lf 1597587) (lf 711647912404434960) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 105561170018368) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532530700077023300) (lf 765703206855852070) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8523817079) (lf 9002947964452679057476) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 92365419511836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259883) (lf 6494001586253917896712) (lf 4228259883) (lf 4228259883)) (node (lf 53331750395977) (lf 6567806592340562624548) (lf 53331750395977) (lf 53331750395977)) (lf 3178765)) (node (node (lf 97317584773257) (lf 774706005379743774) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852154901) (lf 6789167508031340363788) (lf 7852154901) (lf 7852154901)) (node (lf 1876131) (lf 107763280150566) (lf 1876131) (lf 1876131)) (lf 3211625)) (node (node (lf 12953329809) (lf 100067101835308) (lf 12953329809) (lf 12953329809)) (node (lf 138551351550124) (lf 9003074035555431710734) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389501029) (lf 8781587024572645507120) (lf 8389501029) (lf 8389501029)) (lf 89620801847326))) (node (node (node (lf 10000375941) (lf 864791193677463568) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 138546787385416) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1098971778305130538) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114816755) (lf 130857453863016) (lf 17114816755) (lf 17114816755))) (node (node (lf 1171471) (lf 12214599708) (lf 1171471) (lf 1171471)) (node (lf 7449600039) (lf 8560136001704948105224) (lf 7449600039) (lf 7449600039)) (node (lf 12544308438262509879364) (lf 96768029491236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3178789)) (node (node (lf 5704491029) (lf 927828389891997726) (lf 5704491029) (lf 5704491029)) (node (lf 104465954169010) (lf 9002839847275296391180) (lf 104465954169010) (lf 104465954169010)) (node (lf 7315693637) (lf 8707691958588081111082) (lf 7315693637) (lf 7315693637)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 94566053740588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 6789140490831622602772) (lf 1581121) (lf 1581121)) (node (lf 9298226494919463764140) (lf 101167015591986) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 918841539252813888))) (node (node (node (lf 9740205138888510980100) (lf 1134986279256653840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 1144052852273938516) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 846777895753318456) (lf 130306960629957) (lf 130306960629957)) (lf 139104664527037)) (node (node (lf 927828394321764486) (lf 8053653532) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605737) (lf 78074720927756) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056395) (lf 104464611000356) (lf 2056395) (lf 2056395)) (lf 3522881)) (node (node (lf 2080612379) (lf 1134993975838441502) (lf 2080612379) (lf 2080612379)) (node (lf 12819341467) (lf 130851279847436) (lf 12819341467) (lf 12819341467)) (node (lf 7449944167) (lf 9003083058147849257002) (lf 7449944167) (lf 7449944167)) (lf 864770297587589136)) (node (node (lf 57727112241189) (lf 1144019870683217984) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171361) (lf 8707664924895688933396) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976913) (lf 107764488110136) (lf 7449976913) (lf 7449976913)) (lf 113262784675918)))) (node (node (node (node (lf 1106053) (lf 100065222033424) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 105561169920064) (lf 128104447402149) (lf 128104447402149)) (node (lf 112163408068740) (lf 134150351650836) (lf 112163408068740) (lf 112163408068740)) (node (lf 68727597867093) (lf 114361826410556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 86867055984668) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 828750301493657608) (lf 130304007577741) (lf 130304007577741)) (node (lf 114363102478478) (lf 15839002732) (lf 114363102478478) (lf 114363102478478)) (lf 140204511707326)) (node (node (lf 88520417992841) (lf 138546787581980) (lf 88520417992841) (lf 88520417992841)) (node (lf 16308953267) (lf 6493992581253686394892) (lf 16308953267) (lf 16308953267)) (node (lf 778271) (lf 6936768496512700645414) (lf 778271) (lf 778271)) (lf 3490133)) (node (node (lf 88521357615247) (lf 9371810772940340330536) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362575901) (lf 97866064740366) (lf 4362575901) (lf 4362575901)) (node (lf 7315742763) (lf 8560136023695180660784) (lf 7315742763) (lf 7315742763)) (lf 10939727900))) (node (node (node (lf 1409359877) (lf 819747500822167568) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 1135012667535917120) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1044926383753330726) (lf 1663051) (lf 1663051)) (node (lf 1693419988264484920) (lf 130855037943876) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 112709673787531) (lf 100067101212700) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288653839) (lf 7674611221371986198536) (lf 3288653839) (lf 3288653839)) (node (lf 5436448785) (lf 8560054952304818077732) (lf 5436448785) (lf 5436448785)) (lf 3375377)) (node (node (lf 6493974569610265067656) (lf 100066162016286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825508373) (lf 93467883945996) (lf 3825508373) (lf 3825508373)) (node (lf 1990891) (lf 9003083055948826001446) (lf 1990891) (lf 1990891)) (lf 3408241)) (node (node (lf 352291) (lf 7527136367765052981292) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 738678309751390228) (lf 69823350956063) (lf 69823350956063)) (node (lf 110016824868412175078228012) (lf 8781695110963702595632) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 1144021518340046878))) (node (node (node (lf 13221666949) (lf 1135007171320184848) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 112158239785036) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 846773497706807344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056427) (lf 134156257230956) (lf 2056427) (lf 2056427))) (node (node (lf 5301739535) (lf 105557948629020) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567661961230) (lf 107761266884616) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974919) (lf 9002812838871671652388) (lf 974919) (lf 974919)) (lf 3162407)) (node (node (lf 10805747849) (lf 918821191039942686) (lf 10805747849) (lf 10805747849)) (node (lf 1515577) (lf 103363488743436) (lf 1515577) (lf 1515577)) (node (lf 6778560549) (lf 8707709972986590625834) (lf 6778560549) (lf 6778560549)) (lf 3441021)) (node (node (lf 10847144904496058220550) (lf 1135001672419639340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11806208975238779568176) (lf 91269397528596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040495) (lf 9002947954557074407474) (lf 1040495) (lf 1040495)) (lf 107215269396544))) (node (node (node (lf 9740205152083120300036) (lf 9298086833846011674640) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59927477723149) (lf 1144052852273938552) (lf 59927477723149) (lf 59927477723149)) (node (lf 8117504253868195217548) (lf 12349341752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1139548161054703804)) (node (node (lf 26939175854093) (lf 112156629106716) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 81373255860236) (lf 3288702993) (lf 3288702993)) (node (lf 1810525) (lf 8707800041680603316260) (lf 1810525) (lf 1810525)) (lf 3227973)) (node (node (lf 10671579275) (lf 7084324435803647606824) (lf 10671579275) (lf 10671579275)) (node (lf 16845873331) (lf 81373390077966) (lf 16845873331) (lf 16845873331)) (node (lf 15638257831) (lf 7674647272159237783600) (lf 15638257831) (lf 15638257831)) (lf 107212048171024)) (node (node (lf 31338833174537) (lf 112162400829516) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305118384) (lf 9002839851673342902292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449747505) (lf 114361557975096) (lf 7449747505) (lf 7449747505)) (lf 13087014996)))) (node (node (node (node (lf 1597573) (lf 79170474573840) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 918839885153534016) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 801730904363253796) (lf 5302198343) (lf 5302198343)) (node (lf 8389566549) (lf 130854501072956) (lf 8389566549) (lf 8389566549))) (node (node (lf 42333143932939) (lf 1144001175226662940) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884109) (lf 1098966279136378888) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 6494001601647080685604) (lf 1712209) (lf 1712209)) (lf 3293443)) (node (node (lf 114909770817679) (lf 819747501761691678) (lf 114909770817679) (lf 114909770817679)) (node (lf 3825623077) (lf 7674584201973245181964) (lf 3825623077) (lf 3825623077)) (node (lf 1585320401457348688) (lf 97867675353126) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408225)) (node (node (lf 87971601793166) (lf 92367030583336) (lf 87971601793166) (lf 87971601793166)) (node (lf 4094009373) (lf 103363622961166) (lf 4094009373) (lf 4094009373)) (node (lf 15906726059) (lf 103365904662576) (lf 15906726059) (lf 15906726059)) (lf 139651063988252))) (node (node (node (lf 2483134469) (lf 756683908678221840) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 9372081002112122585152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 792727003643379754) (lf 15772262603) (lf 15772262603)) (node (lf 8389615731) (lf 9003056057440805912656) (lf 8389615731) (lf 8389615731))) (node (node (lf 112711552868493) (lf 94564442800156) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485327) (lf 6936768480020026228744) (lf 7449485327) (lf 7449485327)) (node (lf 6510223377) (lf 6567833613938326896676) (lf 6510223377) (lf 6510223377)) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 1144014371514466334) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852236837) (lf 7231916387398939181068) (lf 7852236837) (lf 7852236837)) (node (lf 1990819) (lf 6936768498711723900970) (lf 1990819) (lf 1990819)) (lf 3506545)) (node (node (lf 1466531) (lf 864785694508711980) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 801728704534691860) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590605) (lf 9003074054247129382960) (lf 139104127590605) (lf 139104127590605)) (lf 105565330604067))) (node (node (node (lf 2617319431) (lf 7600923328666862616592) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 1144026463994839116) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 1062946279820984368) (lf 130305886871749) (lf 130305886871749)) (lf 14020088513050675347548)) (node (node (lf 5301854223) (lf 105559559241756) (lf 5301854223) (lf 5301854223)) (node (lf 3288702993) (lf 8781695088973470040072) (lf 3288702993) (lf 3288702993)) (node (lf 1007709) (lf 8707691955289546227748) (lf 1007709) (lf 1007709)) (lf 3359023)) (node (node (lf 1220745) (lf 9298086841542593069086) (lf 1220745) (lf 1220745)) (node (lf 66524816023593) (lf 107761535320076) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241445) (lf 107763548586026) (lf 15638241445) (lf 15638241445)) (lf 3408255)) (node (node (lf 1035927981128999074) (lf 9372080991117006307372) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047669808) (lf 7674638249566820237332) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140203773452495) (lf 8781713126461723738162) (lf 140203773452495) (lf 140203773452495)) (lf 1144021520621748288))) (node (node (node (lf 756683911430455428) (lf 1143993478645710864) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304007577771) (lf 8707493781512778776584) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1098981673909780540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1139544861982818492)) (node (node (lf 44533509398543) (lf 113255335444508) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477585) (lf 792721504743063564) (lf 4362477585) (lf 4362477585)) (node (lf 6510321693) (lf 9003056033251550101540) (lf 6510321693) (lf 6510321693)) (lf 3457353)) (node (node (lf 33537050976269) (lf 9297933724652820332584) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819194011) (lf 792721504877281294) (lf 12819194011) (lf 12819194011)) (node (lf 8121032805) (lf 9002812845468741419056) (lf 8121032805) (lf 8121032805)) (lf 94568939094044)) (node (node (lf 26940786647049) (lf 138550679928916) (lf 26940786647049) (lf 26940786647049)) (node (lf 869298094524989600) (lf 104463537258516) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047094321) (lf 8781713129760258621496) (lf 7047094321) (lf 7047094321)) (lf 13087211616)))) (node (node (node (node (lf 1204363) (lf 1143993478645252112) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 927847084408291392) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 1044925284241702948) (lf 57729796874309) (lf 57729796874309)) (node (lf 16913441010) (lf 127556100358206) (lf 16913441010) (lf 16913441010))) (node (node (lf 42334217707533) (lf 92363808899100) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 6936714436824497684488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 8560036937906308562980) (lf 5436465225) (lf 5436465225)) (lf 3211529)) (node (node (lf 114908697043081) (lf 9297915704756752678942) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094058517) (lf 8707610877302113878028) (lf 4094058517) (lf 4094058517)) (node (lf 1892581) (lf 8560136018197622521894) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 104464276209806) (lf 9372080988917983051816) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953559213) (lf 8781587005880947834894) (lf 12953559213) (lf 12953559213)) (node (lf 16846250155) (lf 8707746005082144538672) (lf 16846250155) (lf 16846250155)) (lf 107212987498526))) (node (node (node (lf 9463472261) (lf 7600833256674315042832) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 6443139144) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772246155) (lf 882798996190953514) (lf 15772246155) (lf 15772246155)) (node (lf 17114833147) (lf 130855843250256) (lf 17114833147) (lf 17114833147))) (node (node (lf 7527046280383705464964) (lf 105565330604060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210703) (lf 8781442887394336833544) (lf 4228210703) (lf 4228210703)) (node (lf 14027440272) (lf 8560081973902582349860) (lf 14027440272) (lf 14027440272)) (lf 3359007)) (node (node (lf 1220629) (lf 864777996316704798) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 96766418878476) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 9002803834970951778346) (lf 7852597349) (lf 7852597349)) (lf 3424633)) (node (node (lf 95119098552453) (lf 1135001672419442732) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 1098966279941685268) (lf 17114325175) (lf 17114325175)) (node (lf 1135037413930598604) (lf 134152230699056) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 13087719520))) (node (node (node (lf 11208351879) (lf 9298023783451228373008) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 138546787385428) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 846774597218435122) (lf 114912724033677) (lf 114912724033677)) (lf 14020088509751603462204)) (node (node (lf 711647915559436422) (lf 112155286896668) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401449) (lf 130851011411976) (lf 401449) (lf 401449)) (node (lf 1007643) (lf 8560136017098110894116) (lf 1007643) (lf 1007643)) (lf 3375425)) (node (node (lf 1515681) (lf 1144001175227105310) (lf 1515681) (lf 1515681)) (node (lf 12953526441) (lf 114358605185036) (lf 12953526441) (lf 12953526441)) (node (lf 16443547845) (lf 114360618450986) (lf 16443547845) (lf 16443547845)) (lf 139651063988259)) (node (node (lf 1384489) (lf 105565330767936) (lf 1384489) (lf 1384489)) (node (lf 106115691389105) (lf 96766955749396) (lf 106115691389105) (lf 106115691389105)) (node (lf 139654017663182) (lf 134152364916786) (lf 139654017663182) (lf 139654017663182)) (lf 112163273048140))) (node (node (node (lf 2885804043) (lf 1134986279257047056) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 78074452492296) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 13154648132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 14093884496544365527102)) (node (node (lf 44533509398537) (lf 1144027563506122780) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751733905) (lf 882793497290637324) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389369933) (lf 129753378816036) (lf 8389369933) (lf 8389369933)) (lf 3359055)) (node (node (lf 10478164998020038606860) (lf 100066833203240) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855787295240175770) (lf 90169483231246) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047028777) (lf 8560118009296671146032) (lf 7047028777) (lf 7047028777)) (lf 107215269134364)) (node (node (lf 57727112224777) (lf 139650191573088) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 114359142055956) (lf 1613893) (lf 1613893)) (node (lf 1657384043480219696) (lf 134152767569976) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 139651063988320))))) (node (node (node (node (node (lf 90117) (lf 711647907975233552) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 927847081589669952) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 9003074038853966594068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007157) (lf 8560226102284798001212) (lf 2007157) (lf 2007157))) (node (node (lf 10403045515) (lf 864777994168942620) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 747685508200841224) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 1099005863165591656) (lf 131405666967695) (lf 131405666967695)) (lf 17114808510)) (node (node (lf 88520417992845) (lf 8053850140) (lf 88520417992845) (lf 88520417992845)) (node (lf 105564995911824) (lf 1098966279404814348) (lf 105564995911824) (lf 105564995911824)) (node (lf 794719) (lf 9002776811174164250662) (lf 794719) (lf 794719)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 864783493874843688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372394033306) (lf 7674638246268285353998) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 128108541542568) (lf 7010609521500759752752) (lf 128108541542568) (lf 128108541542568)) (lf 13086916636))) (node (node (node (lf 7158066364012550996100) (lf 711647914015047696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222793) (lf 1135012667535818816) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101532526851584983048) (lf 792724804620124198) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528306077753) (lf 114362363281476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017453136398098442) (lf 92367030124572) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288686607) (lf 8560036922513145774088) (lf 3288686607) (lf 3288686607)) (node (lf 5436448841) (lf 6789167521225479897124) (lf 5436448841) (lf 5436448841)) (lf 3195149)) (node (node (lf 114909770817673) (lf 9297933719155262193694) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107685) (lf 6936741460621285212172) (lf 4094107685) (lf 4094107685)) (node (lf 1925351) (lf 8560226090190170095654) (lf 1925351) (lf 1925351)) (lf 3309929)) (node (node (lf 105563922088080) (lf 1135007173199233068) (lf 105563922088080) (lf 105563922088080)) (node (lf 1564735) (lf 129751902421006) (lf 1564735) (lf 1564735)) (node (lf 8389501005) (lf 9002947953457562779696) (lf 8389501005) (lf 8389501005)) (lf 86869472206878))) (node (node (node (lf 11074117765) (lf 100065222492176) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 139646433230920) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 11409817642) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114816747) (lf 134155988795496) (lf 17114816747) (lf 17114816747))) (node (node (lf 1140973575) (lf 12214796316) (lf 1140973575) (lf 1140973575)) (node (lf 7449403407) (lf 103363220307976) (lf 7449403407) (lf 7449403407)) (node (lf 12544200348022960848916) (lf 6789203550022498926628) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3227941)) (node (node (lf 10000416900) (lf 86867056328734) (lf 10000416900) (lf 10000416900)) (node (lf 101167352135846) (lf 101164465455116) (lf 101167352135846) (lf 101167352135846)) (node (lf 7315693605) (lf 101166478721066) (lf 7315693605) (lf 7315693605)) (lf 3375485)) (node (node (lf 1026913085091496068) (lf 1135001672419541036) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260921) (lf 6936714443421567451156) (lf 35738356260921) (lf 35738356260921)) (node (lf 1135037413527748780) (lf 9002857882564526833714) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 105564055699520))) (node (node (node (lf 79791760605864921497911300) (lf 918813494458548240) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 138546787582048) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1044936279357980728) (lf 130305886822541) (lf 130305886822541)) (lf 139104664395965)) (node (node (lf 927828394254614662) (lf 138546787188764) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 6272559594774731063308) (lf 3288703017) (lf 3288703017)) (node (lf 1663131) (lf 8707745998485074772004) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1946378259) (lf 1144001175227400222) (lf 1946378259) (lf 1946378259)) (node (lf 16845889725) (lf 134149814779916) (lf 16845889725) (lf 16845889725)) (node (lf 7047274535) (lf 130853293113386) (lf 7047274535) (lf 7047274535)) (lf 864770297789153296)) (node (node (lf 31339370061863) (lf 12214501448) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557105825) (lf 9002812830075578630164) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449976881) (lf 8707800052675719594040) (lf 7449976881) (lf 7449976881)) (lf 113262784872526)))) (node (node (node (node (lf 1138821) (lf 864770297587531792) (lf 1138821) (lf 1138821)) (node (lf 101716705222823) (lf 1144019866924679232) (lf 101716705222823) (lf 101716705222823)) (node (lf 1026932878448541828) (lf 747687708834709540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389599349) (lf 8781695117560772362300) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624500363) (lf 86867861291036) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 936836692550746120) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656526) (lf 15973220462) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3162371)) (node (node (lf 97316511015049) (lf 139646433427484) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308920467) (lf 6567779557548658819084) (lf 16308920467) (lf 16308920467)) (node (lf 1585320401457348688) (lf 8560081975002093977638) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539285)) (node (node (lf 105014166282395) (lf 92364614467624) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389140541) (lf 101164599672846) (lf 8389140541) (lf 8389140541)) (node (lf 16040960235) (lf 8707709976285125509168) (lf 16040960235) (lf 16040960235)) (lf 13087211548))) (node (node (node (lf 2483101701) (lf 7084306408210998558736) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 1144019866924875840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5302231115) (lf 1062940782262845478) (lf 5302231115) (lf 5302231115)) (node (lf 1693419988130267192) (lf 134153572876356) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 112711552835723) (lf 864785690750451740) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449485351) (lf 93467615510536) (lf 7449485351) (lf 7449485351)) (node (lf 6510223433) (lf 8707628904894762926116) (lf 6510223433) (lf 6510223433)) (lf 3457297)) (node (node (lf 7674566190327676371080) (lf 100066162114590) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852204069) (lf 6567833600744187363340) (lf 7852204069) (lf 7852204069)) (node (lf 1925315) (lf 134151559610406) (lf 1925315) (lf 1925315)) (lf 3441009)) (node (node (lf 1351843) (lf 7600923344060025405484) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 747685509006147604) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639757) (lf 9003056039848619868208) (lf 139104127639757) (lf 139104127639757)) (lf 864785690750451747))) (node (node (node (lf 13221798021) (lf 1144014370574942224) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 1144026463994544204) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 882802294725836848) (lf 114912724082885) (lf 114912724082885)) (node (lf 2072701) (lf 134156391448686) (lf 2072701) (lf 2072701))) (node (node (lf 2080497675) (lf 918839882200645660) (lf 2080497675) (lf 2080497675)) (node (lf 11142328850567661928462) (lf 8560226073697495678984) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 581655) (lf 97867541135396) (lf 581655) (lf 581655)) (lf 3211559)) (node (node (lf 12416458901) (lf 918821193455861790) (lf 12416458901) (lf 12416458901)) (node (lf 4362543145) (lf 104463000387596) (lf 4362543145) (lf 4362543145)) (node (lf 15906709733) (lf 103365502009386) (lf 15906709733) (lf 15906709733)) (lf 3506557)) (node (node (lf 127005875314855) (lf 1144008871808598060) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 6494019607249497178132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 909391) (lf 8707908135768241799218) (lf 909391) (lf 909391)) (lf 105564055994432))) (node (node (node (lf 9731907719) (lf 79171280338960) (lf 9731907719) (lf 9731907719)) (node (lf 97318390292645) (lf 720652915320127496) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 882808891795603516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1139548161054572732)) (node (node (lf 44531361898509) (lf 112158239719452) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 738678309214519308) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321749) (lf 8781587017975575740452) (lf 6510321749) (lf 6510321749)) (lf 3293509)) (node (node (lf 1302683) (lf 774711500521963560) (lf 1302683) (lf 1302683)) (node (lf 12684976283) (lf 738678309348737038) (lf 12684976283) (lf 12684976283)) (node (lf 16040911015) (lf 8560090987698906873904) (lf 16040911015) (lf 16040911015)) (lf 107212048367632)) (node (node (lf 57728185999399) (lf 1135019268498227276) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118368) (lf 101165002326036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726417) (lf 8707908139066776682552) (lf 7315726417) (lf 7315726417)) (lf 13087211604)))) (node (node (node (node (lf 1138823) (lf 79171279880208) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 9371864829330008408128) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912811079) (lf 828752502127525924) (lf 6912811079) (lf 6912811079)) (node (lf 7852564565) (lf 134153036005436) (lf 7852564565) (lf 7852564565))) (node (node (lf 15944059559941) (lf 774711497837576220) (lf 15944059559941) (lf 15944059559941)) (node (lf 6936768500368374268044) (lf 10738532360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 6789149506826970382372) (lf 53331750412365) (lf 53331750412365)) (lf 3326211)) (node (node (lf 114910844559503) (lf 7084306415907579953182) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825623061) (lf 8707601870102859120652) (lf 3825623061) (lf 3825623061)) (node (lf 193520556818512) (lf 8560118003799113007142) (lf 193520556818512) (lf 193520556818512)) (lf 3440993)) (node (node (lf 104464343359642) (lf 1134999473396383784) (lf 104464343359642) (lf 104464343359642)) (node (lf 8389107757) (lf 104463134605326) (lf 8389107757) (lf 8389107757)) (node (lf 16846282987) (lf 104465416306736) (lf 16846282987) (lf 16846282987)) (lf 100066498166814))) (node (node (node (lf 4630618117) (lf 9297915697060171284496) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 927853678659469384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758980235) (lf 801734202898137130) (lf 13758980235) (lf 13758980235)) (node (lf 8389615723) (lf 127557308317776) (lf 8389615723) (lf 8389615723))) (node (node (lf 112711552835717) (lf 94566053412892) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 7231916385199915925512) (lf 4228210727) (lf 4228210727)) (node (lf 114912858316945) (lf 6789194542823244169252) (lf 114912858316945) (lf 114912858316945)) (lf 3440925)) (node (node (lf 10403094675) (lf 864777994706092062) (lf 10403094675) (lf 10403094675)) (node (lf 7852236821) (lf 7674638245168773726220) (lf 7852236821) (lf 7852236821)) (node (lf 8929278100447367282850) (lf 7674638261661448142890) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 1351717) (lf 9298023798844391161900) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 828750302298963988) (lf 140200686117047) (lf 140200686117047)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573)) (lf 105565331415104))) (node (node (node (lf 2617368583) (lf 864770298930003984) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723179) (lf 1144027563506171982) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 1098975076840013872) (lf 130305886871693) (lf 130305886871693)) (lf 14020088513050675347516)) (node (node (lf 113809185431691) (lf 105561169854492) (lf 113809185431691) (lf 113809185431691)) (node (lf 401453) (lf 127552476479496) (lf 401453) (lf 401453)) (node (lf 761883) (lf 9002839860469435924516) (lf 761883) (lf 761883)) (lf 3457327)) (node (node (lf 1515669) (lf 86867861733406) (lf 1515669) (lf 1515669)) (node (lf 106115288719529) (lf 8560226075896518934540) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 8560226092389193351210) (lf 16443613413) (lf 16443613413)) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 105565330669632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187618913452080) (lf 8560081965106489327636) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1144045712696983758) (lf 9003074055346641010738) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13087014984))) (node (node (node (lf 1138699) (lf 79172891050000) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 76974940848136) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 12617777212) (lf 1695823) (lf 1695823)) (lf 2089087)) (node (node (lf 26939175837705) (lf 113256140750876) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766697) (lf 801728703997820940) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820749) (lf 127554355527716) (lf 6241820749) (lf 6241820749)) (lf 3391821)) (node (node (lf 10478020865789331144716) (lf 9371720700947792756776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16845889707) (lf 1071944681774759950) (lf 16845889707) (lf 16845889707)) (node (lf 7047258185) (lf 97868346441776) (lf 7047258185) (lf 7047258185)) (lf 12215148572)) (node (node (lf 57727649128485) (lf 139650191573076) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 107762072190996) (lf 565315) (lf 565315)) (node (lf 1657385143260479568) (lf 9003074058645175894072) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 138551552344160)))) (node (node (node (node (lf 1335435) (lf 819742003263946768) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 9298086860234290741312) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 1062939682751217700) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443654372) (lf 129755123646526) (lf 16443654372) (lf 16443654372))) (node (node (lf 42334217805837) (lf 918826688060915740) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 8560027915313891016712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 8707610890496253411364) (lf 44535523123217) (lf 44535523123217)) (lf 3227913)) (node (node (lf 97317584773261) (lf 819749700784979998) (lf 97317584773261) (lf 97317584773261)) (node (lf 7852236851) (lf 91268860657676) (lf 7852236851) (lf 7852236851)) (node (lf 1925349) (lf 8781496947082539794470) (lf 1925349) (lf 1925349)) (lf 3539297)) (node (node (lf 10805829777) (lf 864791195556511788) (lf 10805829777) (lf 10805829777)) (node (lf 16980123837) (lf 114358739402766) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 107763951239216) (lf 15772246187) (lf 15772246187)) (lf 107212987596830))) (node (node (node (lf 10000343173) (lf 774698306382430224) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 138546787287112) (lf 11611234443) (lf 11611234443)) (node (lf 8634004080183119200394) (lf 936842191719497770) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980599027) (lf 134154378182736) (lf 16980599027) (lf 16980599027))) (node (node (lf 918828891648401546) (lf 12214403100) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600043) (lf 9002803816279254106120) (lf 7449600043) (lf 7449600043)) (node (lf 14027423888) (lf 8707655926492527198244) (lf 14027423888) (lf 14027423888)) (lf 3473695)) (node (node (lf 46731190509587) (lf 864777997927317534) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091751) (lf 8707664920497642422284) (lf 105015777091751) (lf 105015777091751)) (node (lf 7047258181) (lf 96768432144426) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 125905692598437) (lf 918828888426643500) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 10738630676) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413930598572) (lf 6936804531906789441586) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13087719544))) (node (node (node (lf 1122313) (lf 9371810759746200797200) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 139646433230932) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 1044932980823097394) (lf 130306960662733) (lf 130306960662733)) (lf 139105067245757)) (node (node (lf 7600770206283894702214) (lf 113254932742172) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477585) (lf 134149546344456) (lf 4362477585) (lf 4362477585)) (node (lf 1810635) (lf 8707709969688055742500) (lf 1810635) (lf 1810635)) (lf 3408193)) (node (node (lf 1515657) (lf 86869472444446) (lf 1515657) (lf 1515657)) (node (lf 105565532897448) (lf 8707908114877520871436) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443547813) (lf 127554758180906) (lf 16443547813) (lf 16443547813)) (lf 79169333723152)) (node (node (lf 26940786663461) (lf 105565330866240) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691389089) (lf 6789203541226405904404) (lf 106115691389089) (lf 106115691389089)) (node (lf 139654017630414) (lf 9002857885863061717048) (lf 139654017630414) (lf 139654017630414)) (lf 112163273244748))) (node (node (node (lf 9597722763) (lf 1143993478646005776) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 720657313366704136) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 1044949473497514064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 14093884494345342271550)) (node (node (lf 10035389090457605750796) (lf 6443139100) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 936836692819181580) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241755165) (lf 130852890460196) (lf 6241755165) (lf 6241755165)) (lf 3457359)) (node (node (lf 85837127663780156267462668) (lf 1135007172930797608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126004373065187498) (lf 93468018163726) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 66527500509225) (lf 8707691961886615994416) (lf 66527500509225) (lf 66527500509225)) (lf 13086818332)) (node (node (lf 31339370061833) (lf 138550679928952) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734412161093) (lf 8707908119275567382548) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846332147) (lf 8560145037491505184828) (lf 16846332147) (lf 16846332147)) (lf 138546787581987))))) (node (node (node (node (node (lf 90119) (lf 756683904920027152) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 105558754000960) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 129752305074196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528306159701) (lf 8707800054874742849596) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476787339) (lf 86866250678300) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 765699906710355976) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532717199) (lf 15570567272) (lf 131405532717199) (lf 131405532717199)) (lf 140204511707326)) (node (node (lf 97316511015053) (lf 138546787385372) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446778294416) (lf 10738565132) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 778319) (lf 93469628776486) (lf 778319) (lf 778319)) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 864783495485456424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 8560081961807954444302) (lf 1548349) (lf 1548349)) (node (lf 15638249640) (lf 7231970450385677025328) (lf 15638249640) (lf 15638249640)) (lf 10939531292))) (node (node (node (lf 1089541) (lf 9297870661063897497616) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 1144019866924777536) (lf 128105521225897) (lf 128105521225897)) (node (lf 12101532530700077023240) (lf 801732003874881574) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1693419988264583272) (lf 8781713136357328388164) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017453136196747268) (lf 1134999473395925020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449485355) (lf 8707610875103090622472) (lf 7449485355) (lf 7449485355)) (node (lf 6510223437) (lf 6936741473815424745508) (lf 6510223437) (lf 6510223437)) (lf 3244301)) (node (node (lf 114910844559497) (lf 9371720695450234617886) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094107669) (lf 7674611223571009454092) (lf 4094107669) (lf 4094107669)) (node (lf 1990887) (lf 114360350015526) (lf 1990887) (lf 1990887)) (lf 3178861)) (node (node (lf 303139) (lf 1144014372453990444) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 130851414065166) (lf 4362592287) (lf 4362592287)) (node (lf 8389500973) (lf 114361021104176) (lf 8389500973) (lf 8389500973)) (lf 107212987891742))) (node (node (node (lf 13221601413) (lf 100065222590480) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 927853679867445324) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551661581) (lf 801737501433020464) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089211) (lf 9003083094431732973676) (lf 2089211) (lf 2089211))) (node (node (lf 2080514063) (lf 138550679928860) (lf 2080514063) (lf 2080514063)) (node (lf 7449600015) (lf 104462731952136) (lf 7449600015) (lf 7449600015)) (node (lf 12544308438262509879316) (lf 6936777502612443775012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3309861)) (node (node (lf 2080563219) (lf 86867861635102) (lf 2080563219) (lf 2080563219)) (node (lf 104465954168998) (lf 7674692288364302270476) (lf 104465954168998) (lf 104465954168998)) (node (lf 7852564549) (lf 7674692304856976687146) (lf 7852564549) (lf 7852564549)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 1144008871808499756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 9002749779680795328532) (lf 35738356228145) (lf 35738356228145)) (node (lf 1957999) (lf 103366038880306) (lf 1957999) (lf 1957999)) (lf 107215269298240))) (node (node (node (lf 9740205152082650513412) (lf 918813495263854608) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 139646433427552) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 1062950677867495480) (lf 130306960629901) (lf 130306960629901)) (lf 139104127525053)) (node (node (lf 1187857) (lf 139646433034268) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 6493920523659648335884) (lf 35737416605713) (lf 35737416605713)) (node (lf 2056347) (lf 107763145932836) (lf 2056347) (lf 2056347)) (lf 3178821)) (node (node (lf 1946378251) (lf 9372080983420424912926) (lf 1946378251) (lf 1946378251)) (node (lf 12685041835) (lf 6493920524759159963662) (lf 12685041835) (lf 12685041835)) (node (lf 7449927719) (lf 134151828045866) (lf 7449927719) (lf 7449927719)) (lf 878307490117713936)) (node (node (lf 26940786663433) (lf 12214796360) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 97866467393556) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449944145) (lf 8781587028970692018232) (lf 7449944145) (lf 7449944145)) (lf 6443139107)))) (node (node (node (node (lf 1204357) (lf 79169669267472) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 918839882737614912) (lf 97318121824393) (lf 97318121824393)) (node (lf 125357547602052) (lf 765702107344224292) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528306045013) (lf 127555966140476) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 86869471903772) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 1044923083607834632) (lf 130304812884133) (lf 130304812884133)) (node (lf 130855844044942) (lf 16375873652) (lf 130855844044942) (lf 130855844044942)) (lf 3195139)) (node (node (lf 114908697059465) (lf 1144052852273938460) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 6789140486433576091660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1585320401457348688) (lf 9002803832771928522790) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 105014166282383) (lf 92365419773992) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311917) (lf 7674692289463813898254) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 8781496952580097933360) (lf 16846266603) (lf 16846266603)) (lf 138551552344092))) (node (node (node (lf 4630585349) (lf 7527028265980833103888) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 1135012667536113728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996939) (lf 1098969579281874982) (lf 5167996939) (lf 5167996939)) (node (lf 2056315) (lf 8707908152260916215888) (lf 2056315) (lf 2056315))) (node (node (lf 95117487743109) (lf 94562832187420) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259855) (lf 6567833598545164107784) (lf 4228259855) (lf 4228259855)) (node (lf 53331750363153) (lf 9002776810074652622884) (lf 53331750363153) (lf 53331750363153)) (lf 3522833)) (node (node (lf 7674638247921714299016) (lf 100066162311198) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852204053) (lf 6789194529629104635916) (lf 7852204053) (lf 7852204053)) (node (lf 1925283) (lf 6567833617236861780010) (lf 1925283) (lf 1925283)) (lf 3457393)) (node (node (lf 1368227) (lf 864785692092792876) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 765699907515662356) (lf 12953575607) (lf 12953575607)) (node (lf 139104127639725) (lf 127555160834096) (lf 139104127639725) (lf 139104127639725)) (lf 864785690951942188))) (node (node (node (lf 1105927) (lf 864770298124697616) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1135019264605683788) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 936845490254381104) (lf 130306155323595) (lf 130306155323595)) (lf 68727329366077)) (node (node (lf 43432789794827) (lf 927847081589604380) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 8781587002582412951560) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 6936804524210208047140) (lf 974871) (lf 974871)) (lf 3162411)) (node (node (lf 1319061) (lf 927828391100006430) (lf 1319061) (lf 1319061)) (node (lf 8120705081) (lf 7674728317161321299980) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 104465013653546) (lf 16443580645) (lf 16443580645)) (lf 3359103)) (node (node (lf 127005875298439) (lf 1135001672419835948) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 8707628896098669903892) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523735143) (lf 8781695112063214223410) (lf 8523735143) (lf 8523735143)) (lf 107215269593152))) (node (node (node (lf 9731907717) (lf 79172890951696) (lf 9731907717) (lf 9731907717)) (node (lf 103915728511147) (lf 6493884492663606050824) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 936852087324147772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1139548160517701820)) (node (node (lf 26939175854089) (lf 1135019264605519900) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477609) (lf 747685508469276684) (lf 4362477609) (lf 4362477609)) (node (lf 6510321741) (lf 114360215797796) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 1269907) (lf 774711501327269928) (lf 1269907) (lf 1269907)) (node (lf 16845873323) (lf 747685508603494414) (lf 16845873323) (lf 16845873323)) (node (lf 1908841) (lf 8707664940288851722288) (lf 1908841) (lf 1908841)) (lf 1144021517400522768)) (node (node (lf 57727112241161) (lf 12214599764) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194305052832) (lf 9002857866071852417044) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315726385) (lf 8781695115361749106744) (lf 7315726385) (lf 7315726385)) (lf 138551552344148)))) (node (node (node (node (lf 1204359) (lf 79172890492944) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 927847081992372288) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528711) (lf 846766900637040676) (lf 4899528711) (lf 4899528711)) (node (lf 138554908754148) (lf 107764890763326) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 24740957921293) (lf 100066832744476) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 6125057697579801018376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465229) (lf 6936723459416915230756) (lf 5436465229) (lf 5436465229)) (lf 3514795)) (node (node (lf 88520417976457) (lf 756691604454309918) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852204083) (lf 9002749775282748817420) (lf 7852204083) (lf 7852204083)) (node (lf 843877) (lf 101166210285606) (lf 843877) (lf 843877)) (lf 3473761)) (node (node (lf 855771900802187406) (lf 1144006672785342504) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8389107741) (lf 8707745986390446866446) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 7674728336952530599984) (lf 16040943819) (lf 16040943819)) (lf 107214598815774))) (node (node (node (lf 4630683653) (lf 819749699845455888) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 112156629106760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772278987) (lf 828755800662409258) (lf 15772278987) (lf 15772278987)) (node (lf 8523833459) (lf 8781713142954398154832) (lf 8523833459) (lf 8523833459))) (node (node (lf 774698310208405636) (lf 1135001672419213340) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 7674638242969750470664) (lf 2886000655) (lf 2886000655)) (node (lf 14027440332) (lf 6936768495413189017636) (lf 14027440332) (lf 14027440332)) (lf 3490077)) (node (node (lf 12013707411) (lf 7527136360068471586846) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 8707655913298387664908) (lf 7852040213) (lf 7852040213)) (node (lf 1876069) (lf 8560081977201117233194) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 3020234789) (lf 9371810775139363586092) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117023) (lf 846764700808478740) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307497500845) (lf 9003083061446384140336) (lf 130307497500845) (lf 130307497500845)) (lf 105565330628672))) (node (node (node (lf 9597689991) (lf 864770299735310352) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 9372081009808703979598) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 11812470832) (lf 121510062301381) (lf 121510062301381)) (lf 14020088513050675216444)) (node (node (lf 113809185431687) (lf 1135012667535654940) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477609) (lf 8781713103371979554824) (lf 4362477609) (lf 4362477609)) (node (lf 1007691) (lf 101166076067876) (lf 1007691) (lf 1007691)) (lf 3522863)) (node (node (lf 12416458889) (lf 86869472346142) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 8707800028486463782924) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 8707800044979138199594) (lf 15906676933) (lf 15906676933)) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 918839889314283584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421881) (lf 8707655917696434176020) (lf 106115691421881) (lf 106115691421881)) (node (lf 139654017663206) (lf 129754318340146) (lf 139654017663206) (lf 139654017663206)) (lf 13087211592))) (node (node (node (lf 1006739467) (lf 1134986279256850448) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 720654014831771656) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 12751994942) (lf 61028331806735) (lf 61028331806735)) (lf 14093884496544902529118)) (node (node (lf 44531361882121) (lf 113257751363612) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318390276241) (lf 846764700271607820) (lf 97318390276241) (lf 97318390276241)) (node (lf 8389369941) (lf 8781713118765142343716) (lf 8389369941) (lf 8389369941)) (lf 3457357)) (node (node (lf 10478164980977407000588) (lf 864791195288076328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12013887643) (lf 10738581518) (lf 12013887643) (lf 12013887643)) (node (lf 8121032777) (lf 7010591507102250238000) (lf 8121032777) (lf 8121032777)) (lf 13087719452)) (node (node (lf 31338833158153) (lf 12214796384) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 8781587009179482718228) (lf 1614019) (lf 1614019)) (node (lf 1657385143260282928) (lf 129754720993336) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 139646433230883)))) (node (node (node (node (lf 1597579) (lf 7084261372214724771856) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 9371873836529263165504) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1098968479770247204) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554908754148) (lf 130854635290686) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 80999653353768227677749252) (lf 927833887449874460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 8707601867903835865096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 91270471270436) (lf 6510223439) (lf 6510223439)) (lf 3293449)) (node (node (lf 114909770817677) (lf 7084324430306089467934) (lf 114909770817677) (lf 114909770817677)) (node (lf 3422855189) (lf 6494019602851450667020) (lf 3422855189) (lf 3422855189)) (node (lf 1990885) (lf 103365233573926) (lf 1990885) (lf 1990885)) (lf 3162467)) (node (node (lf 12953329823) (lf 100067101540396) (lf 12953329823) (lf 12953329823)) (node (lf 16980091053) (lf 9003056021156922195982) (lf 16980091053) (lf 16980091053)) (node (lf 1941613) (lf 8560226095687728234544) (lf 1941613) (lf 1941613)) (lf 107212987695134))) (node (node (node (lf 11074084997) (lf 774698307187736592) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 139646433132616) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1044928582776586282) (lf 1679437) (lf 1679437)) (node (lf 16980599019) (lf 8781713156148537688168) (lf 16980599019) (lf 16980599019))) (node (node (lf 918828891447050372) (lf 112162400469020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 96766150443016) (lf 7449436175) (lf 7449436175)) (node (lf 696403) (lf 8781442902787499622436) (lf 696403) (lf 696403)) (lf 3490079)) (node (node (lf 5704425491) (lf 9298023791147809767454) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 97865930522636) (lf 105015642841255) (lf 105015642841255)) (node (lf 7047258149) (lf 8707664936990316838954) (lf 7047258149) (lf 7047258149)) (lf 3506553)) (node (node (lf 774711505958748292) (lf 9298086849239174463532) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551833759) (lf 6493992585651732906004) (lf 140200551833759) (lf 140200551833759)) (node (lf 1067481769849749676) (lf 8707691962986127622194) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 138550680248444))) (node (node (node (lf 40134926016521) (lf 918813493921644560) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350157) (lf 138546787582036) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 1098976176351641650) (lf 121510062301325) (lf 121510062301325)) (lf 139105067180221)) (node (node (lf 927820697673220230) (lf 5637734428) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 532529) (lf 720654015100207116) (lf 532529) (lf 532529)) (node (lf 2056413) (lf 9002857874867945439268) (lf 2056413) (lf 2056413)) (lf 3440961)) (node (node (lf 101165808386184) (lf 1134993975838244894) (lf 101165808386184) (lf 101165808386184)) (node (lf 12819341491) (lf 127552744914956) (lf 12819341491) (lf 12819341491)) (node (lf 15369543845) (lf 9003074050948594499626) (lf 15369543845) (lf 15369543845)) (lf 107212047613968)) (node (node (lf 31338833174565) (lf 105565331062848) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691323553) (lf 6936777493816350752788) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144045712696983758) (lf 103366441533496) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1144026468625399884))) (node (node (node (lf 10403029131) (lf 756691601501437980) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 6493920521460625080328) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 1062963872007028816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605750792) (lf 8053751836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995944616) (lf 1044923083876270092) (lf 105564995944616) (lf 105564995944616)) (node (lf 8389369885) (lf 134151425392676) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 10478164998020038557708) (lf 1144014372185554984) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1126004373065187482) (lf 6567833601843698991118) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 108807751456828358694338600) (lf 8781478938181588418608) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 112163272884252)) (node (node (lf 57728186064937) (lf 139650191573112) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734143692805) (lf 8781695095570539806740) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443662515) (lf 104466221613116) (lf 16443662515) (lf 16443662515)) (lf 138551552344184))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774698303697944592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 105559559307328) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358017388738) (lf 130851816718356) (lf 125358017388738) (lf 125358017388738)) (node (lf 7852679253) (lf 8781587031169715273788) (lf 7852679253) (lf 7852679253))) (node (node (lf 13624270987) (lf 918821190502694940) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 792721504474628104) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855844045002) (lf 1099008062188847212) (lf 130855844045002) (lf 130855844045002)) (lf 17114710206)) (node (node (lf 114908697059469) (lf 139646433230876) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388627) (lf 6272631652368769122316) (lf 12282388627) (lf 12282388627)) (node (lf 1040479) (lf 6789194543922755797030) (lf 1040479) (lf 1040479)) (lf 3473749)) (node (node (lf 10551960982613777367054) (lf 9298023796645367906344) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 96766553096206) (lf 4362575917) (lf 4362575917)) (node (lf 15638233256) (lf 7674692308155511570480) (lf 15638233256) (lf 15638233256)) (lf 13087014940))) (node (node (node (lf 872488965) (lf 6346436645261274316816) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 105561170116672) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101532530700077006856) (lf 828753601639153702) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1693419988264583224) (lf 129755526299716) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 81000834017453136398098436) (lf 1144006672784883740) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4228259879) (lf 91268592222216) (lf 4228259879) (lf 4228259879)) (node (lf 53331750395921) (lf 7674611236765148987428) (lf 53331750395921) (lf 53331750395921)) (lf 3293453)) (node (node (lf 114910844690577) (lf 864791194616987678) (lf 114910844690577) (lf 114910844690577)) (node (lf 7852236857) (lf 8707628891700623392780) (lf 7852236857) (lf 7852236857)) (node (lf 1892547) (lf 129753513033766) (lf 1892547) (lf 1892547)) (lf 3375473)) (node (node (lf 319523) (lf 864785691287486508) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 134149948997646) (lf 8523358271) (lf 8523358271)) (node (lf 7315497005) (lf 8707908134668730171440) (lf 7315497005) (lf 7315497005)) (lf 1135014319085289502))) (node (node (node (lf 11074183301) (lf 100065222787088) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 112156629172300) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 828759099197292592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056435) (lf 130857722298476) (lf 2056435) (lf 2056435))) (node (node (lf 43432789811215) (lf 139650191573020) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328842870677880846) (lf 8707745983091911983112) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 778263) (lf 8707664933691781955620) (lf 778263) (lf 778263)) (lf 3326245)) (node (node (lf 2080563207) (lf 1134993975838048286) (lf 2080563207) (lf 2080563207)) (node (lf 104465887019174) (lf 8707709956493916209164) (lf 104465887019174) (lf 104465887019174)) (node (lf 7852564517) (lf 8560136020396645777450) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 1368103) (lf 94566053838892) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 90169885884436) (lf 35738222010417) (lf 35738222010417)) (node (lf 8523735119) (lf 104465550524466) (lf 8523735119) (lf 8523735119)) (lf 105564055797824))) (node (node (node (lf 9740205152083120300038) (lf 918813496874467344) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 1144052852273938528) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1098979474886524984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1139548161054703836)) (node (node (lf 9346855575561) (lf 112155823800348) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 8707529812508821061644) (lf 4362477613) (lf 4362477613)) (node (lf 137453719077018) (lf 8560226089090658467876) (lf 137453719077018) (lf 137453719077018)) (lf 3195205)) (node (node (lf 10671579283) (lf 819749701456068648) (lf 10671579283) (lf 10671579283)) (node (lf 12685041819) (lf 8707529813608332689422) (lf 12685041819) (lf 12685041819)) (node (lf 16040927463) (lf 6789203556619568693296) (lf 16040927463) (lf 16040927463)) (lf 79171280199696)) (node (node (lf 57727649128487) (lf 112162400534604) (lf 57727649128487) (lf 57727649128487)) (node (lf 7121298999747529801888) (lf 8707691946493453205524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449944113) (lf 9002947957855609290808) (lf 7449944113) (lf 7449944113)) (lf 6443139139)))) (node (node (node (node (lf 1335429) (lf 918813493921284112) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 918839883542921280) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026932878448541828) (lf 792723705108496420) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121131093) (lf 129754989428796) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944059559947) (lf 1134993975837704220) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 1062937482117349384) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855776895118) (lf 6272640672762163413028) (lf 130855776895118) (lf 130855776895118)) (lf 3227907)) (node (node (lf 97317584773263) (lf 6346436652957855711262) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094107699) (lf 6936714439023520940044) (lf 4094107699) (lf 4094107699)) (node (lf 193520556818524) (lf 96768163708966) (lf 193520556818524) (lf 193520556818524)) (lf 3375457)) (node (node (lf 105014032031887) (lf 92365419872296) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 8560136005003482988558) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 9002857881465015205936) (lf 15906726091) (lf 15906726091)) (lf 139648916504604))) (node (node (node (lf 1409392645) (lf 756683907872915472) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 1144019866925072448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214411) (lf 11141382182) (lf 13893214411) (lf 13893214411)) (node (lf 8523849851) (lf 8781695128555888640080) (lf 8523849851) (lf 8523849851))) (node (node (lf 112709673787525) (lf 94563637493788) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600049) (lf 6789194527430081380360) (lf 7449600049) (lf 7449600049)) (node (lf 5436416017) (lf 93469494558756) (lf 5436416017) (lf 5436416017)) (lf 3375389)) (node (node (lf 7674638256168252850312) (lf 1135007172259708958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4093943829) (lf 6936768482219049484300) (lf 4093943829) (lf 4093943829)) (node (lf 1990851) (lf 6789194546121779052586) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 1400995) (lf 864785692898099244) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 792721505279934484) (lf 12953575583) (lf 12953575583)) (node (lf 130307900154029) (lf 8781713125362212110384) (lf 130307900154029) (lf 130307900154029)) (lf 107213927219244))) (node (node (node (lf 1006706695) (lf 7527136352371890192400) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 1144026463994642508) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1044931881311469616) (lf 114912724082829) (lf 114912724082829)) (lf 68726792364093)) (node (node (lf 2080497671) (lf 105558753935388) (lf 2080497671) (lf 2080497671)) (node (lf 4362477613) (lf 114358336749576) (lf 4362477613) (lf 4362477613)) (node (lf 761931) (lf 8560118002699601379364) (lf 761931) (lf 761931)) (lf 3244331)) (node (node (lf 12416360585) (lf 927828392710619166) (lf 12416360585) (lf 12416360585)) (node (lf 8120639529) (lf 8707745985290935238668) (lf 8120639529) (lf 8120639529)) (node (lf 15638241477) (lf 7674728333653995716650) (lf 15638241477) (lf 15638241477)) (lf 3383707)) (node (node (lf 819747502366670982) (lf 1144008871808794668) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 93468420816916) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523735119) (lf 9003056040948131495986) (lf 8523735119) (lf 8523735119)) (lf 1135014321366990912))) (node (node (node (lf 11342585993) (lf 1134986279256752144) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292621) (lf 7674476113383164837896) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1062952876890751036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9335178535360133824700)) (node (node (lf 44531361898505) (lf 1144026463994478620) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288670225) (lf 765699906978791436) (lf 3288670225) (lf 3288670225)) (node (lf 8389402717) (lf 8707908128071660404772) (lf 8389402717) (lf 8389402717)) (lf 3424585)) (node (node (lf 1269899) (lf 774711502937882664) (lf 1269899) (lf 1269899)) (node (lf 12819259563) (lf 765699907113009166) (lf 12819259563) (lf 12819259563)) (node (lf 8121032807) (lf 8781451916583824146480) (lf 8121032807) (lf 8121032807)) (lf 107212987154460)) (node (node (lf 31339370061861) (lf 12214796372) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194036617376) (lf 103364025614356) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315529777) (lf 127555697705016) (lf 7315529777) (lf 7315529777)) (lf 139651063988308)))) (node (node (node (node (lf 1597575) (lf 1134986279256293392) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 927847082797678656) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912860231) (lf 936838893184614436) (lf 6912860231) (lf 6912860231)) (node (lf 138554908754148) (lf 114361960628286) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42333143965709) (lf 864783491727163420) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 6493992579054663139336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 7674593222366639472676) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 97316510998665) (lf 756691605259616286) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094058533) (lf 90169349013516) (lf 4094058533) (lf 4094058533)) (node (lf 106994141370981130044981282) (lf 7674692302657953431590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145)) (node (node (lf 104464343359630) (lf 1134999473396580392) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570745373) (lf 107761669537806) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 8560172052492199690288) (lf 16040943787) (lf 16040943787)) (lf 878307491057238046))) (node (node (node (lf 4630814725) (lf 7084324422609508073488) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 113256140750920) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 846770199171924010) (lf 13893197963) (lf 13893197963)) (node (lf 8523833451) (lf 129756331606096) (lf 8523833451) (lf 8523833451))) (node (node (lf 918813498284261508) (lf 1144008871808172060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 8560081958509419560968) (lf 7449436199) (lf 7449436199)) (node (lf 114912791199888) (lf 7674638258362913259556) (lf 114912791199888) (lf 114912791199888)) (lf 3522845)) (node (node (lf 97866870849683) (lf 864777995511398430) (lf 97866870849683) (lf 97866870849683)) (node (lf 105015777091763) (lf 8781442889593360089100) (lf 105015777091763) (lf 105015777091763)) (node (lf 7315726437) (lf 8707655929791062081578) (lf 7315726437) (lf 7315726437)) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 94566053642284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 1044923084413141012) (lf 12819292319) (lf 12819292319)) (node (lf 139104127393965) (lf 130853695766576) (lf 139104127393965) (lf 139104127393965)) (lf 107215270101056))) (node (node (node (lf 11208302727) (lf 864770301345923088) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 8053850196) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 828760198708920370) (lf 130306155323589) (lf 130306155323589)) (lf 14020088513050138345532)) (node (node (lf 113810124972175) (lf 1144019866924613660) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 129751499767816) (lf 3288670225) (lf 3288670225)) (node (lf 614427) (lf 7674692301558441803812) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 1319049) (lf 1134993975838146590) (lf 1319049) (lf 1319049)) (node (lf 12416639145) (lf 8781587004781436207116) (lf 12416639145) (lf 12416639145)) (node (lf 15906676901) (lf 8781587021274110623786) (lf 15906676901) (lf 15906676901)) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 927847088569040960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 8781442893991406600212) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407344877774) (lf 130853829984306) (lf 131407344877774) (lf 131407344877774)) (lf 112163272949836))) (node (node (node (lf 2885787659) (lf 1143993478645809168) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 6493893499862860808200) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1062957274937262148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 14093884496544902398014)) (node (node (lf 44533509398541) (lf 1135020364117164060) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 855771899526365196) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820701) (lf 9003074047650059616292) (lf 6241820701) (lf 6241820701)) (lf 3490125)) (node (node (lf 10478164998020038606868) (lf 100066833104936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16845791403) (lf 8707601871202370748430) (lf 16845791403) (lf 16845791403)) (node (lf 8121032745) (lf 7674674293757002055728) (lf 8121032745) (lf 8121032745)) (lf 105564055535644)) (node (node (lf 57728185999397) (lf 138550679928928) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 9002947938064399990804) (lf 1663171) (lf 1663171)) (node (lf 1657385142991847472) (lf 130854232637496) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 139646433230915)))) (node (node (node (node (lf 1335443) (lf 711647911599128592) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 105559559405632) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 11007164452) (lf 57729796874249) (lf 57729796874249)) (node (lf 16913440996) (lf 134153170223166) (lf 16913440996) (lf 16913440996))) (node (node (lf 81000833945388945089052676) (lf 92364614205468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288686631) (lf 90169080578056) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412305) (lf 6494019616045590200356) (lf 53331750412305) (lf 53331750412305)) (lf 3326217)) (node (node (lf 114910844559501) (lf 774706003769131038) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852154917) (lf 6567806579146423091212) (lf 7852154917) (lf 7852154917)) (node (lf 1876163) (lf 8707745999584586399782) (lf 1876163) (lf 1876163)) (lf 3309923)) (node (node (lf 106113677910161) (lf 100067101638700) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472877) (lf 127552879132686) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315742797) (lf 8707800048277673082928) (lf 7315742797) (lf 7315742797)) (lf 86869471944734))) (node (node (node (lf 13221568645) (lf 9297933711458680799248) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 8053850184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 1062942981286101034) (lf 59928820162629) (lf 59928820162629)) (node (lf 2072827) (lf 129757942218856) (lf 2072827) (lf 2072827))) (node (node (lf 918828891648401540) (lf 12214501404) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228177935) (lf 101164197019656) (lf 4228177935) (lf 4228177935)) (node (lf 64327135043605) (lf 9002803831672416895012) (lf 64327135043605) (lf 64327135043605)) (lf 3522847)) (node (node (lf 46731190509573) (lf 9371810767442782191646) (lf 46731190509573) (lf 46731190509573)) (node (lf 855785096552530086) (lf 8707691942095406694412) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 7852630117) (lf 97867943788586) (lf 7852630117) (lf 7852630117)) (lf 3187075)) (node (node (lf 1026915284316102818) (lf 94564443127852) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287656606) (lf 6567779561946705330196) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1135037413930401964) (lf 9002839868166017318962) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 918839882200645667))) (node (node (node (lf 9740061023700435124228) (lf 79171280240656) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477755949) (lf 139646433427540) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323533) (lf 11946688562) (lf 130306155323533) (lf 130306155323533)) (lf 139104664527069)) (node (node (lf 927828394321764490) (lf 6443040796) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 401425) (lf 6493893502061884063756) (lf 401425) (lf 401425)) (node (lf 1810587) (lf 103365099356196) (lf 1810587) (lf 1810587)) (lf 3506497)) (node (node (lf 1269787) (lf 1144001175227203614) (lf 1269787) (lf 1269787)) (node (lf 12819341483) (lf 129751768203276) (lf 12819341483) (lf 12819341483)) (node (lf 1892455) (lf 129753781469226) (lf 1892455) (lf 1892455)) (lf 100065222352912)) (node (node (lf 22542605918217) (lf 1135012671428460608) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 7674647256766074994708) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976937) (lf 104465953177656) (lf 7449976937) (lf 7449976937)) (lf 113262784577614))) (node (node (node (lf 11476770955) (lf 774706000279355420) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 81372987424776) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 13959954512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140204578824383)) (node (node (lf 10035389090457605734408) (lf 138546787287068) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318323159184) (lf 1062937482385784844) (lf 97318323159184) (lf 97318323159184)) (node (lf 16980353229) (lf 6494019617145101828134) (lf 16980353229) (lf 16980353229)) (lf 3539279)) (node (node (lf 1302559) (lf 864783492264230952) (lf 1302559) (lf 1302559)) (node (lf 1126004373065121946) (lf 6789194530728616263694) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15638249700) (lf 9002839867066505691184) (lf 15638249700) (lf 15638249700)) (lf 113262784528412)) (node (node (lf 57727649128457) (lf 1144052856032051324) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412128261) (lf 127553281785876) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846315699) (lf 9002893916859104002108) (lf 16846315699) (lf 16846315699)) (lf 139651063988344))))))
set_option maxRecDepth 524288 in
private def p27240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18841a78ed9135925ce2848ed48e8b189c777874492df19141dc816b1ce2224a4b3cf590c4d1ac62838ef887930f244b386b112e625b61d98ec8921f18bc413489382d60662413c3950c163b7a358c893104e0f24358819d0756243a413c96d0a0613c4287870f0e9e209c7b7890e904f25bc310896d0a060f243a6867709b21ae43588185018a06844134f6f879206743584969885e139a1e4c96907923b2276cc0810c1e3b624b4c97312d20e9c4b7896d0a0625a44498f6d9e861c5c38c86df1ed70d347b4c38907990f264b383c9077225ca1e4c3a312ce0edc1e44f418a0613bc3178f408793243c4b7862112da25a4281889309e23d0c0b08f2f0e1e1d3c35c874d030a19ec15883c892d713d44b54f5b828213dc30786b29ddf1d1c39b49718d6a1c643a5496b8c5e188425e86091eb51ac6449896d0a0613c428787110e8e1c0c358897112de25ac25e86091ddd3d9e25e860909891ac6358839b12ce3d961d68f6386aa0faa7b0c3b91d913d7624180de9df73b4c1e746b1912625b477d890f02c2140c4b48f430e221d1c35884f107123d740bb4f5f82821aca7aec14112d53d6e26287030e121d1c38c87370ea21d2c31286750bbe19427acce630e6d3d5e036806b00453d5630786269dbf140c2778ede9ea73bfc39a4f519e0a0f427a7c73b0e26143a7a6c31718251b8637186e09e970b6c1e84f498ea61bee39786fa9e8f18e43414f458c16189a7a1c4f10a1d3d0633b8f010a1d39c6738837e9e7f0eec72a4f3d8aea18a279dc50707563bda79cc08d01f5142e255850a9e6f15a42c14f1f87363c7a79ac551037d3cce256850c9e630ebc72a4f2f8dbe1c6438b850e9e5b0ea428385c905ba0f3c36c874f0d721d340c184cd0cf53cae2e485f68d7f1b8c35f4f2998c231c41958c149e4f0edc72a4f258662332a791c5a31c913b5676a81829e431d1c3a286569e3f18fc3354f078db21b7c3a787190d721c5c0c184d30a1d3b4e769874c9e073c1c35c46438906175a320c6430c8214ca35ec6bd1e060f3a78ec64507761a2278dc4b3085e11a2288c4ef0a061b643878743079e14442f786569e33152c2dd4f17885211ba78ac7190e2d3c4e2c58ec09e230cbc5ec4f0f85b60f3a786c5671d893c2e28480c5030d3c2616e83d08d6712f43594ee58a0e3b92783c74f0e1d3b96287870f0e9e1ae43a68ee49e0b1c5c781c7190dbd3b9e77387029e031c3c77fc74f0e993bb60a08eec9df73bec72a4efd8e1e020277dc3b712cd3be633b874d0e9e1b641e64ef78b9219e237ec50909de1bf47684ef585ba0f3a779c7470e893bc63a4870509893bbe0a084c48e0b1cec3824eed89ee3bae25e84c51dd339940404ee78e8e1d42772c183099a19da771c3b10d051ace26287050e761acc0bb4ee18ace1a0276fc6550dfb143c37e87449dbb1c6435e4edb8e8e1ac276cc6271daf1c5c38c873c9dab0f3435c8ed38e9e1b62768c62f0ca93b3e35c874f0d5d10e60b7843909cd06de01b81b69d9b01fc2e146c980c61b2439f86969d97165c2ea4ec98c8a1a0a763c04101793b162a585809d8715342c04ec18a9616f274ac10501690a461488e949d3b15a474e4ebf8cc2154c2e04ebd8ad6175205fc5530cd502ee05d800b017d11c62b5859708e2075a75dc54b1d7315a475bc20f0b013ad62b4820f1d153ace2b385d49d63021411f4e95808202f474a83a09d5f06c42fe830c8dd71c343754ead9d121b02755c45308ca139a754c66107413a9e1ec83029d4b01dc0524ea387e612fc2014ea180ea03a404e4e9f8b1616ea0b6c16f02da008a74ec05903ad1a8e3a086a29d370ecc2ea468b8d16001a74cc059047e148c0eb468d8d1a001a74bc5570b753a56332865d00f9103e1fa8463081d3a4e1f98545097e1012728c1ab1ca11c96230845109cd19c628b87250e7e1c72334c66909ba19c2748c3f5081d3a3e2b385809d1b06ac021828b03793a2e02c81d29d131cfc3644e878356012c2ae81c29d0b16e42c6c58d0b1e139a741c58b0ba907362998023039a0d12740c1ab0ab617f40e2800d061939fe2fe86169cef080c0d58e7f0382146428d8e769cff002400581d30a4608fa73ec591047d39ee36686a088170fd4025855d081539e61fa804b0aba1032366c73f0d9939de0e98471802608fa235c47109b611aa353c70d0d4d39d635286e98e661ba2739c1ab009615740e046c38e661b0a738c0850b87165c11f45bf8b7e146c2e146a98d5203863a786b881bf037c00980e09cdf17f430d487990da184443c46f18de210747154e6d9cda390a4dbc96f0af226da736ce490bbe392a378cabf0c462b6a2c3c72f0de116162c385190b092a6e0f381db153539ae03f826f016939a62cb85d68b33166411f4e678c92191c299459587ea156420745938b2a164c2734435886a139c2c9848e9ccb1c44731c7470e05398627b84c302ea1c1439d86b29cbf13c40ba850d1cbb1ac437ec7470e210f261c4834d07911a5634a86fc898f133426386768d0b191434245db8c7e19ba2ecc5db0a46176272dc6bd0e321d521bdc59b09cd0de61bd84e506f1059e0b381989cb316ac2d885329caf0bc425485b3812e03ea2d6c5ad0b6614ca72ac16b0325020628184eb0a1d01f603e808109cd394e296851b1ca3011c0e24e4f826a0c32726c1a5036d) (ReplayFast.packedGroup 6 0x3dac7f04ff189ae06027f7ceff0df218bc2e38675099211f27f6c58b0b793fae2b385d692cf259c2624fe9808a3a427f3c44909aa19427f2c4e108dd3f6e31786211fb53f8e3178ef08c7718ec2734fdf8b8a3f7a7f0c62d0c723f6c4da4fdf85be17da7eec4cd0c4d3f6e2e386749fb3010405a4fd79ef2183c4b34fd589aa19d27e9c62f1fa3188433a437786ee139a7e7c5250c293f3604285c29f9712fc3124fc98c4219da2c9c5cf0cf512162c9848508753f1e22285f49e8318847a04fc585be36927e1c83706020b7c55a4fc18aa616ea7dfc43109cd3ef603d80bc9f77188476c4fb98746224a732ce650981197632e84e69f6f13c428781611f6b1c3c07081809f6713ac3078fa09f63130c7318faf8e2214327d6c4770be61a5634a87309f57188431786769f5305ac0c84fa79ce21952282c5cb0a093e9621784868c3f172c23e46198c3e147430c4fa38a7a39327d0c50d1cca13127afc56b03ad3d0e2ce86688d231a443494f338b9219ea797c54f1d213c5e3888e631ef1398673086249e0f168c2f94e99809615740e24e618992108272fc5750c552a6e26a86568e9f10bc24447478b3a11b23a0c44d09cd1cfe3178f3a8e77153c20347398d8a1a9c05345058a0a3c5a399c4f71ebd140e2818f068e5f140c79744bd897a398238fc5031cbd1c762758eea8e33140c79941b78a9206da386c5031e85144e0d78e9888e306bc238450983ca2a6a0c2c509030908e62818512835306a411c440187e61002201c3f3080510161f9840488f3141423c44c5897a1312260c4bd098119de2838676830314240c041878a12061a33cc5070cf119d628386748cfb141c33e447f8a0a11fa23ec50508f911de282847688f7141423d46b58e321ad2347c7330d1d1a6e399869a8d1b1d0434646e78e821b9a37ac72f0de91aae39786aa8de71cec39c46ed8e8e1bca368c74f0da11b5e36b86ec8d3b1c3434e45178e7e145a345c73f0d15145e38e85168d271c7c28b40078d26001a347c68f000d07262b181a7834e0722285c5030a15060e28481828a1b140c286467b8a0e19ea749c0351d253a760d68e9c9d6306bc7584e8b835a3a2a766c1af1d993e7e2ad8e6e9f3b15ac7344599835e16620e2c1ab0389070e0d581c2880f0fd4203440d87ea10320dfc1ab037d07060d581c0837b06ac0de41d5835a07520ebc1ad03ad074e0d681d283a306b40e841cf835a073a21dc3f7087510261fa8408847f06bc11f430d83620c32727c1b11c9d3e6e1db88929f330ecc7a34eb5835a3ad273bc26b1ced3e5e2e58db69f2b10bc2364f539ea6189a7c9c6391f053e461db83409de318447784f8f85de17da7c6c161133718444cd46f78e961c6437b4ef1897a13f41ca8ef09f171c243a54f4f8b8a17ca778c65502823bc24cdc4fd072a3d7a287c5030a1d0bae4cd89b1136a188417589b30a0e13f41e489af135a269c304857b1e9e18923a2c6210c5e13f41ca860b0e8a195279ac1ab1e693e262bb86b88c7b1b641e7463b8c7a18ec29946ef8966119a371c73b0ddd1ade37186b69f0f18a439a874d8e9e141c3a686769f0b3b5c3144ef78a0e3bda78bc5f308ee167478b4f83877a1a0a261c4bd09853d3e7a787389f03025c0bc46b98a120f4436c86dd0e9e1cec35c8739030613343144f7b9db61b6a7b9c5791b593dae31089b49ed31ce439d872a8d6713dc3594ef9828205da38bc4ff13520fec4d642eb9df20bac381cf61133d0bae1e482eb0e2e3be44e3835113960ea431083891ed61ac436d84d10e8e1c0c7b989be8d23001c38686909df33be47b489cf1ec226827b4c4f105d61c5c28483c907523cbc1a58f688b8706bc2e14ef985d61c5c1e48351074a3be238bc9af136213c41758509079215dc28787170e321cf47bd8f7f8c42266c4da4f7d84022a7a7bdc34f0c51266e7b0899a9ee712f40a08f728e131c643844f738c1e1312356c6e30d591be63a786f89ee300e405a4ed58a0e188476a4e7d835e39f276ac5c90bee19ec41aceff0e4d0bae41a82eb123e0f2448e834b0a060e1476a4e7189b213440bb42eb906a3dcc73883b707920e147b88f2703363ddc17589ca9ef312f40a0860f09ee1312175c3c905d620f27bbc3b71d913dd638d86e107a53dce41a8e71070a0f244cf8f718a060d2c76a4f6d8a063db276acf430e2e1c6436f8ed49df30b5477c4e719ce23dbe1dd8ec89ce326bc4da83c91ce226c2396c72f0e59360e27f8666906b20d46c18f6112353be62818ef89b0718fc1dd816b06fa0dfc0d8816b07760664042823f0b2e1a124b7c96f1e3920d641a89cf106a3dbc4908f711b050bae17582fb074e364a6c1ce5503360f2417d82d5074e0e246c14f71876e267c1e4834b09e20e8c28383c905aa3cbc1e84f6f906a26c27a8c4ff0cd91b5637186d4906b0f2441a89b513960d442818f430e2e1c6436f83891dab0b541e9483587923b547a88835074e141c48f8f430e2e1c6436f8eef86a23bba41ac507106a3c9c1d3819b07923dac36f87190e2e3d0c41e82eb07120bec6c14835874e0f242838e550336267c1a88f430e2e1c6436f83d105d620d27a8c3c906a2141c1d18f6f076e247c7a182d51ea13dbe1d1850707920d4416a83d10dbe1c6438b8f43133d3be67a88f429ddf0b541e846d38e5e1b4a76ac9af1ce3)) (q (ReplayFast.packedGroup 6 0x34d665c824b1a6926de1e48577136d424e24485d6a0fb41f46578b2904c6352a83ed07d04a2092c58b507da0fa337a588cb1119ae09345a24b1184a2092c58850919a8a2c941318ca6a11f2c141318c1ea0eb423c83a8b23049e2c3a83ac25520e9423e5a38cdb049a3522846d08d04a2098c655508d964e092c589508b84aa3812844cd5b049633ca0c4c1e103ce32d2041c18901060362843c01d002202f23e9c7f10aea1f4a842c5570381420e1ac83e8a1031ab438d507f833a064a83ecb49049a352a83dc55b037d41e64d98580a0ef2bbc1258aeaa0eb099c6525073808606f2838c095104541be6b98d81062a0c4c1888db917b240346604faf9cba05e267bcedb1f5d32b66568cf7049232fa58acb1519ee098465f506d863e3022835ccc1162e098467c50699912095462150678622307a832cd4d1b26090c124824719c2386c8018b4a9fff3ffc314506383da32427c2c5771f0a143a830c2190379417e6b98ccb04b63752650cca120be35b41218cc6a0bf09241278cb0a0bb00640a14ca19a7a34b412d8ca097b72f6c82e8cc9065a2efa82ec32b06522f8a5edcdbf17b60cd4661505b8aae06fa82cc041028510962b5842482fb4054726417382e6134c0be505788f6133c286505589da1432829c4ed094a1432828c07b016d413e293852b0bad413628d85d6a097369408e8b38a0930e5c0bc504789de1432822c1b1035e0de2821c5fd2083154c30b503f89ba137c1bf443b8b1e10ea801c043200540f603d80dc9dc71914771419582d6065281dc0d5091140e63078c8ca06f14a430d49678c42259a81ac6110e3940ce3638400a06313fc817c5b70cd9001e0498006a05b120c25b502b885611ea814c00d1d5d409e1ca8e12a04b031416f80fa8bff17fc18650238c2227ea810c621118d407e26e83b50d0540762ba8c84a0371bcc31450198a5216f280bc6191919405636186a4a01f403c80b90151a62098c58e50178486096412b8b22a02b092c1268b2ea01f403c65a8b0904a2327a807d00f160e097465250138486096c12b8d48a023092c1278d8aa01f091c1228b0ea01b011c805c55b038940262ba8ed4a00f134428750059e0214324d9c54d13653fd612582571a753c967fa90051e4a3712802c31b063e337a7faccfd1fea384a3a6c74d0a19400e2ab828f0389259e27589669f170fec2614f539f163b4233bc60b0c5e3d4c33b50018c4227ca313c6271fff3b5c2864ffd8c4227e27fdc5fd1c9d16661be859906f13fe6005823e9fef09f473e4ff5862e37627f8c2f305393f7e11e85329f87107463c4fa7896214327bfc4f10ce93dae1cd89b48e9b1d34387471f894e025c38f4f4f9fc211f27a1c56903ad3cae3018f429e173c5c0404007812e023c20086d7000d3a5e02180b49cbf0b7c7954c65810a008a289c0850a2526d61d683e89367152c33449b18b223a5a4d7c07f047d26b61fb84e693573c54040405d80ba03f24d4c3ab1e15269e275850c8b370b7c06280fc8117166c045823e923b010c0e246938d261bac20048ab818e3fc423d483783e23602363c6d70d8d1eb66cd84bf17b11eae2aa8e908e8f05840c1473d9eb2189239dc0c503091c5e28b86759cba143a338c73d0c3f3c5428745fb8bf6185a306c07b0169181676d8ef31f4d18061948cde8b531bcc3718e608a2f05840bb442d808a1022214c4eb09420fec7d8442781aa008a212c05903ad10563118c6488273f943374091934e26bc4d684ab136210544d789ad134e26c420984eb0a161c4c37186f30aea0244255815d00b6109c21284c90c4a12fc5dd441582723eca209c4eb0a161c4c37983490c1e397a1fecf030a190bae037815c819b19c42d44091935e269c25589ad09d6143438787110e2a3bfc731872d11560bac0ec80910272130c26283fb0c0626a44d889b30aea1c5c06688370346104c21783fd136a18842e486750be618b42ce8666882726bc4d689a711560bac0ec8091027226c44d980cd106e13ac255850d0aea052438a872d0e1e1be425c89ab1f8610442e58412819b12ac275850d0e22398c261871707f626a41fc80e5033624740b080cd0e3e26ac0468f1a882711f407685f682770c243004091936622ac17589af134e12ac4d6809101ca26c42ba813b135212ec05d83fb012e2d4c39d8b4c827726bc4d689a711560bac4d9809101ca068c25584eb0a1a1c4c37989b10aea1c5439684ff027610bc1fe89b50c421894301863f09ce199c0c4859d1e9e123a1fec63909ce06247ef848e827726bc4d689a711560bac4d9809101ca068c25584eb0a1a1c4c37989b10aea1b8c3878eff097226ac2088f6b084204ec4da86211f962fe209dc70f0df2032423e84790b8a10a4344818b09cd02460ec84ab09d6143438986e30e22398c37687ad0f5626c404883fd135102462ba83fb084e130c2608421005204ec3068605082a104c02f86970d16145c048842d0b3e11221fec575106e066c48e84ab09d6143438a872d087a13fc06689ab096610bc24384890b8a040c3a385f2819b15d40b084ab09d6143438986e30e1e1be43d687ab08221084212861f07fa013c066805f0d2e1a6434586a30276028438f49b3935e26cc4d384ab135a13ac28687130de626c42ba86091efe18927f9c42f091d187e208861e9fc31bec38a4f6b8c72) (ReplayFast.packedGroup 6 0x25c1fd84bca357401c7e451a989f6026c0bc46a98d5206127f3cfe70799469e21784b308d9469616e822518a91a562e58694a34717148bf51a185ce0f4a8cbc5a50ca51af602c80d883071af40c14ef58db63bd27b3c4f51ecd40e67ee903907521864646860f1cc23db447f5039a32e3f7430c903914c1467e2bd862aa33b02c42354dab822636aa8cdc72f1de9466610e8e8ca32f3f747b089f7074a3db4462519589de143a8c9c4d52143104424b90a08d2b17dc34a847ca24b183c4f84fdd874a0e2c305834d079a1b743798fdd224a134c4b94fe79fce25ca80dc4cd203546461d28184a31f315454981f1183d3f9e7f386dca31b0e947b6518b9ec22312279c4a309e51ace307816102820e2435951898c1632328c3c6211f0945de1a79176931715d44c55185869e25fa279c4f307f615d42c35183871644728c0cb39157a039c5c3517f87721a1a8bec555080d45ee1ab82eaa2f3371c5f8831d19c13986305860f14b1161e26087071cc6161c39b8e60a2ef15dc3154fe78de63f723a8c6090ea11bb63768ef31fcd45d63518698a247448c39b46a98d5203ea8b9c24319bd45c62a5857ea2df182432a516d87563eaa8b5c575094617da7e7c5191f9d452e28c914aa2d3147c293857ea2cf08ac74e82349547149c29583f71545459603d916380aa03628b0c35905e60fc28afcaa1080d41e67709078a2bb146c2918580a2b7011c0e15159808e44f28abc07b01b145561ec8c749bcb178c6f250198a3a40628a9c25719f145460d581af0525453e2ba8e329be315d451e4de39af637c42f48de2a29b16442dc514b8a4616e28a4c64d1c7d185e28d85290c2d1d463178750a28f0a3c2df4deb9af637ac2f38df0a28b36046fb85e71bdd1d463a88faaa2870a242df51418bfa44ba89fc4930b9e401433d50558926415289ec5570389109e03f80b881a7034c213423b84760dfa33bc3ab0ced44ee2ad81c28cef188433b51399a9634ec12b8cae87b70f6c639513787621a12732c4ed0c1e399289ac32f183d44ce7048d5904a638da898c51903ad399625083fb1cca1432897c55b0c2d44b602b81d6a25706d460f50378a3640da894c60f098903fe20e80fea24f13640c2512587160f344b986db09b2448e779838b0c16195287ec2dd0c4217241d390fca057172c81550fb85da43ea890c38705ca0f4a88fc3a912e61364358511d8c16168c329511b81c23bfc0c284d91f91446665d90111a6d445e305860f144536c6762854b21cd35766f08df5088a2d0a656ccad1b62096c1218d5c9b6336c41278d38a22b416c0df855b0ccd444e0d881ad06852a5e6fc8beb097e37823cac055007201c23c1c7810f06008a034c575152d019e81586950bed0006033800100d11e4e3c9879500453e2e2798f8a9f0313ec7c051018b224402857c49d215d2abe0fb8aae9f4313ac7d050c1865a4302808c2432021145e2788516a1371564206506180fe426a4b5c03d20c106de0d281b68a0f141c4b54fb189d63ec238bc1410e2d444635e8184a21f142c25587150e5a17e2798c19d1e61121624b841108ed021e2738087090944364cd84d91de144160b5863f09fe139a38bc4eb0e2d42466aa8d9f048a38123a8c7511de61942716ce2d1b3a178c7174be997b62fa41888bc4954717542474a9584320702272c4e50cd9142654a91050a1232640f88aa296232c44848510b899a060a884c1b320ea0994846437186e2139a883c311167f2cb46a0825b1a5d2cb6121824f1af52c865968b3f04922c82882ca95156e32e40ef8d0a9f5f13ac7d789a6a207086c87b510184e216f232ccbb1063e2ea22d9c2df0b6510de06984370911194e32984d10cb143462d285f49e07058486847578a1a3c0c0c246bf8d7e1d5c2c9440f808a155420750ff8012002c07149bd93a2173c4de4951818a03244a84ff780fe3fda87ec3d11da619ea87dc2cf079143e600780bca10b010c84250f78aa2010c0e050f59eea0202879c56903a143c6009823ea1df15a419d81d0a1db1544110803d0381439610a90e480bf1b1434e805ea1d7018c874c69d0d89439e29185bca1cb15a402b81d4a1c715ac0e850e180b2073a86fc05703a5437602b81cea1b7015c86cc56903a5435e07390d5809e017a4bec97d07562442869d015013943463178ee4a19f0834866c057219715ac0e950c980a2069a863c45f205943161d389268b5f16bc299417582c213c40ba50c38ad63a2a860c32506523372557c1f303f22aba73ac033080239d404f50bf8056393285ec059091142ee2c882711d61190e2c5856b0c8542e60188e4ca16f018c85ac6d70d3d42ce2e78678a163104424b8478a0a300e408090509467129451950af892a126451a4a33893a12ac51950ad821a12ea855cbbb183e0ca4634463b89fe18ea854c54f214f00fc20650a5892e1432851c5750b5142867f08476a13f2cbc65a82671b153cbe01f8f2ea13b16442ab82770b7926362bb85751319426e13a8043017942662ba877aa12f09dc82d509584e240fa831c72d0e292a862aa85590cd1262e2bb898a952f15dc44c4a95952e07cc0f381ff15292a5e54b81f903c22a8269acd35212a364254bd063152d42566608263167134d669a8cdf04b22d2269ac25704ba2c5a654cca91a8e33641218d88995334d412282571951))) (q (q (ReplayFast.packedGroup 6 0x1dc5eec58903512f0e009800b00e12efe5df8dc317ba0cc418b8be2977f2efc5e18cdd064233125e1c319066633225dfcbbf17860c6c5e24bdd9b862f7418f8bec9b870cd4197831d1b8541d683a908d04d2094c583523d805a48f4031524798e631d41eb8c54a48b4914194831d1b8149165f5831117c9490e5dd831d18bd49069209243178e0c646655243865e0c5c5f2524199be2fbc18e8dc49f072b0c20e8e008c8310942b580df209e17642eb8f830a3619028a5c5e70bda391a762d14b1d8948fe27584ed09e2239a7dac1611f6a143291ed0e9036d48ee2788cf70a2d1d5e0b08756a4730e641f85237894e026491ad22b2103420407d52338c8a25a285ac53b083a000485a84009daf15d42858ed70c4948c601e81c38aa2070a32ec6650cb948be9178dad0bca3692917c5e90bce38ca84fc04f004e039c0314ddb9ef2050438586b702e52c3e84f8b0e9b7f376c6648dc3064636fa6edd22f19ba0c446ed522f861e0c5c6694fd58df23bfc7ea522d83e642e2667ccb3199e079c6494bc197820c84669509fa45a427c12b8259168d427e9168b3504c6427a916c26504ce096c5974b0fa45a2c3c5848269213d2c3e12f8b0ea45b32ec589825d19b548ae27684a70a1947968f28730a45330246fc832919f93f5623e847b09923f527a4c49f1156406a33ec187030a132c26684d709b211fc7a4867ca44f19143405225804e14dc2229223883a1002910c277227947e607291f9095e281a90fc2f11eea3e9a90ec5911d611cde39b818491571be407088aaa0571254815479582021e5290dc70f13530eac4d452198756172488551278ad63b2a4d4c0e1224e26a235ec0850d79449e0629126a42f12b411c42e185c20d2c1e9510b8e1e401e0708eff0cf219ec26c910a898f0ea436c86df0a063bfc78a9007098d26a677f80e10756131c4d44b0f84c22c3a90ac611232d484e387850ca05f18fc81752118aa23942907c3f707ea11ba906c651064e195a905c62f0cad48261d5862f216646bc3aa4fe19fc211e289fc4ab227d481e2d28656a40b0eac85951139bc210746f74eef874a3bba337d1130c720ee4340837d06fe0c241a285970cdd480e1a68f08a403094469d51ffa3ca1d528fec4b1047147ee1a683cc9407213424f8a02a3f312ac258884ca37b11bc235842f097146ce6578cf904aa2c5a8d2c4ad092e2142337c56b1f3a3964299842f0cde1564237512989664496217848aa0af16dc3374f8589d644a27acc60b2249373e1a68f749a4713ac2604cf18b4a383a673c34d1e8921a6068886898f70eac79949e39c12193471b49678dce1c82455c0c71156132c23e473789a614322aec6bb01c21bec38790568a0b183c7bc8f590c5510864f1842113b631ec4f189670842287c3078f850aea46f427f917b027223440b084f71ef21cf438087070e16398c26486f90e5a1adc39b862b19ce1414024840d0286426c2a7855d026a33c41888dce8a0b141478d8a168a0b12642824ce7811a02c48d2817a98f7278c2108a1f0c1e260c8bb87371cc63de446844218842278c45c8f0b13b110866738f85237a259c27f89e322f604e46918175011a15d42558421096610bc7d28c7b08da46162b39170884312ac278850f0e2a1cb438986e30e1e1be40ba808d1e161082691c8cf09563eca673d1b31f092b2e1c88178942b2b2c67381df1a4519d62ba910e884313fc50a8575084105d6278867502e91cf639e84c4a27f12745014f8593c6281c5028f0b1191259e4f18f85141e259c7c289e3143e13ce30784f29f0b278c7c28a0d1e16232a7c2c9e312ce12842768e650a1a1c443898edb0de6233c0b0913f144a18847c2513f9cca470a7c2c57523e9259e4f18a0723f6259a775c4ed227d259e4f18a0b12ce278c037897f230a188450084ed1f09259e4f18a01140a278c30784ed12ce0d240ae81391dd5259e30791f912cd47ee4f191b923f6278c7b089d4a3f7278c8fd89d322f604e47c38fb3140947ee27689e312fe28147c3860f0a1a3b5c8bb51f9828223228fbc5c7119947d63148625064e0cb40bb51a5872202427c3c4ab094a28024f1c9e30aea46947c351f38d62473c1e651f1826a011c0a151efa3be31a28d2c34d190a469463451ed8092426a8f5c2e7079d47a61338c50a3cf1b7c8f2cf150471478e255901aa3c312ac11c51df98aa0f1c63951dd8aba103228ac5152191406e38782389f0f46cc4f14973879a25cc80d86dc8ce318847c3862909a219c27c3c6211f0d469e27f80b10b6e469a8edc0470379476615a8c42a3af1b6c1e951ab9526307c0ef8c2e93c7278c46f86b3147128f636c86df1dfe3c548d549e393c6475c7b686b3075228f28ebc8dd11ca47561a68fba93c73d8445d86b313c5474e1838142a3a306c40d68346a39f1b6c76d8e708c3f1b7c269861ea39b418c2fb50fd869a43f28d0c38723413c261d28f08a39722ec7b088e4a393171c8e3c5d9191547160b88b04a3873d844ec51c1a07605b2210c41108420fe428251bf875606128ded0390c32445c64641d580b207528ddcf6111711a5624c841101a21a528dccf6113b546de259874ea36b0bd404851b38b0a40728d8c5230b75467e1a7919e9dcf3eac7738f66a35f3c548ca51ad8b3a2c8412a82611a5d465e1c991969ef70f3c7bd8178897b) (ReplayFast.packedGroup 6 0x80c6108563150a10741fc8c3504822a3c6208c310c46011c20a857d15de30ae39086e718552eb629f8af9181a09045d6896718792eb657c8c0d0482476c5b78a8515f230341208e7318722eb48398aef244a1b9474481bd001a41ec0df8c410a3a30c41908c33061a0ce461091dd80a2158c0f681a698632eb41968c348a7f2be4606859d04824a3c9468043037a090457c8c0d186214fc7288551252530ae0169223087a050c00c8ec68a7f2be4606859d251e4a340218b6f150a2eb429f91dd187114fe01481d904822be4606859d251e4a34021853f0dae1a7c615841d187a4a762a8891ca52717b461e453f8052090457c8c0d0b3a4a3c94680432016310429f8ea3083a30f42a881c496df2be4606859d048200f4949928f18624a3494e820718420aa45b7929f8202183294ec241253300f40de529395f23034834c24112d50bee11182fa9d2b004c05a4c87887a1002640c07b1d2930ae0328001009e03943068b6e95f3093c6214a8f848241ec2ad900b123a0764012804b007a2be49478a8f12ce080c8348c87190230ac2b1805100ca1a5c864ce89219141a612a8c39187a308420e922500a236c636b869f00c92be60ec8241251a2bfc57c8a6b12ce080c2a08afd15da107463bc05100ca1a6437385a7080130de25f8c7882e330dc0b89299048231dc4b58a8f951e09545424c7782e24a64120855715262a5601e8a9498d700fc3d5417182e230de621824d183d210e22080f510b914d629a8c0d04c630da29ac251049a305220ac241201a394429a8557082905c602d9299048241a4635817118824034949815c82e331ac120929920d2210c61b840b1872155c63b8c35042e456c5d68171097e218e43188e698ef090494c906918d636c461e862310cd210e2ab805b108531ae120929920d2155c205805b04a24a7463b8c6b108739444215293842e416a63bc241253241a42ab8e5118ee2eea6d8c21b1b6131de128855700b64a4c638884390860572431c099102110561208967004e011c20a81bd03b2080c4318255190231dc6438c2b0ac601442be87210e461b9c34e84010132018a431cc3f187a30e46109225083a158c431529d8ab6090494e8c4304a231ca94ec6610c2e1702433c867012a02644754c879902107463b44158482321c0238e510aa2155c0de82170829321e023824104aa31047288551037a30f410b862318691056643841519014a6e6468c850c4631a2433c8670136205294cd291252f2c1462a824718854a5629485c0a52712fc40880950132239a948c24101754a3e947826104aa30c2947cc3f048e3142946caf115fe0924577528b8752401a79dd2811cb63cea363c6c7036d495602c80dc9127224c0d151e786aa0d1224dc411093611f27e4c5cf24aa269a3a6c4970e9a42c437c86fb0e1e1d4c28684d11f911d3631084d5099e1d3237bd1e707a1195e278809505ca42021bbc6f70cad0dd61ba8376a513004c05b4413873a104a943c16b0336064a942c19b1f514a0e27f85b7249d4a0606291bea4ff0d341e95081a102143293ec0c101d206641d183cea0930254824473b874a1cea775c3a71dd549ee1c48716882713fc2db8412a4f3120c2ec52778ab6456a93ac1b1035a0cfa911c53b244549ce0b5864507760dfa64bc2250b0528569398c9703da2852939c1b303f2285256ccad91c8210747144d4f8c4219ea554cd4f083a2aa2938cd2505862e6a344d0e30d1149be7088d4b056e3472936d00f052602427c7c5771f1d49a61888dd2a4cf0b7c408525d85be215a87dd0fb01220b8c174882a92c349744b0861112a94976305860f12ad496e20e8e74932f18444cb51b184aa327a8b6c519236121e643c91498c1e204288bd117145a18445105011947a0f3a66dc11b020a0642652cca5202640446984ca5996a336c1248ca49d9f3b3c43650799bba337c0ee8d1c9df302ec27f807c9d5b45247214dbb9c26188c70646398c7241e2666c3311985331618d8dbe97db2fb418a832b19892fb6666831f1b75259e10d8f3490e30eb4727486f87623d1a11dc02302da08ea436c4f71df121ae0cd8f3e880700a429c841d097e100c431c9670af9214e01590c91d5a3932421c21717d920ee13f896a905f150c13390b8903f188476b4811a4ba21b44388853105e0e141cd886f102218bc30584fd0caa1d0c7988eff22da207a417c86d24ce49a4436887110a613fc408886b10c63cc440f81610e1a210c38883551db63dac92d834f105e0bcc41d926b872246a292dc87110a63cc440f88430756496a934c87110a649a478f863f0cda154c30d85fd10860eb41aa8340a4d321b4933c86f0c32182c7098395102149963058df8a40f13f41cb9206a4c70eb41f552618ace175428d8580a4bf0ecc6fe525b90e2214c1d683551bbd495e92b83d707aa360292bcddf07be364a77bc62f1ded21c692b8871074e496c16e886b102213c4397c72f079d497692b8870a4b70e244084fbf9f7e14ca92cc2dd201139c67388fd0a4af3d8442152559faa1c3a929c5c9200d49467078cdf049e352a927c63f073a19b231ec3a9200e18f2349c3f30d2549362b48e8aa497492c5da8c71065a3182925d24b17660c9c5dc524b864a0ccc6335249887e106c200508d848216f26e1c11f0175332618e832118392fb613f81be97c7)) (q (ReplayFast.packedGroup 6 0x1fbc3ee87910eb33c5c82a40358a5e147c30a87d10eb21fbc4008c210f22323401a819b0ed91e7644981948f330eec0b5801d002e21ac5e04793871e3b7a1e2c77f0f3a12743b587990f261ea42e383c50f4e13bc8028fda878b18843b784f10a1a3ffc38787130e2a3bfc379872d0cf618942f985f7078a180c2ce8797073619a23ccc5750f311e4e0088021003a005c7b087928d2703445cc465581a22dca0c2c161030918ce0128c508c633c9c3dc44c19faa484a20bc0d10b9e0eac2ae867c806b0e3c24f850d0e361b843888ef31cc61c3c37c84c11f421954329803509b2135431986310a823ebc93e90b108f2105c34947bb81a246fa3b5c76b0ffe1e940cd87bb0fff1dac3f887ff03421f34605878a8fff1ffc3b54c0ba4f61faa3ffc77f0ffe14ac00e8527002e05fc07188ab8bae302a3ffc0c101a24a143d247bb8f4a3c9c3dd476b8efe30ac3d287f10ed61e2c45585c50f7645fc2e787fe915713c424f88ab242530ae3dd801d002e30a606e8f9a984b18243f44c2381a22e92610c7ef0c122002606cd451a66095c6534c0b8b962dca5f4ccf916be09346af4ba7818e2e9a5edcd4b1b2209247074bc181ba06625d7cbaf17b60c5418f8bc0976f442483a49ad9b7e26b46668bec935b36fc1938bec87fb0ff43a347e39f8632123f0c63f0fbf05ac4d6477f8fc61dfc3f087111cc63de43ef47e18efe1c343f04baf97b62fa4189831d19a52eb6110923097570eac78144e589be139250ec5cb14392dc613f907a96df0e6c1cc85be96db047405d4b6b831a458a37ac26b1529111e37a84468b33166411f852906192c060f78d0e95fb08ac7a1823495f3035c2ec4af789fe25a2577d0a508223d3a576c49d1f912a4616e8a90935726ac3aa49cd9e4e22a2354c4a90d5127260608e56938707746bc49b99cb64a02491c16107123cb245ac4af107f0e9c92c47199392270c2758923107e22d44dc87191e2e273256ec309068126f62788fa69347025c9158e5d02e5248e4e489c30102270c4918091134626f41aa89b90e221c4c73186f315ba04e417589cd0792183c8cf4add938627247c289cc93a34a2c77e49bd83420244491c8b5139227344de819b231a248a4dec70d0e1e3bfc1e08421124621ac72a8fa913a20e8c06b89bd1a9d03362fa86350c6e03324b7c3a112dd2a4677d8678951f17247e943bd877a1a1a545c61919051aa60b080c50d510dee1bd83829513085486d4a83985207dc6054a7b98ae3d346304a758736498a535c02d24451aa616f80970d51105668981f31a0d100e004800b026204a424180e285f70cec871421da0b641ec33440418a9e3fa2012caf9183e009429f8c78805300a40324025882a09541248af904822bbc0128041183e0874578929d189d087610b89671d1a2bf2020caf9183e0094577841504aa09241208041189e2bf463180432016320c10e8e510a3a3a3410182fb062a316a17dce4f06ba0d1210ec2410086402c6418c63065a2eda020c41504aa1674120804112ce4a32020c24125390096577841504aa092457c8241004a107420c804114ea0bec10e8e8d037a00f4535421d842e087454342fb981e2bac54083df08060bea020ca7b181e2bac5408403008202d43068bc316d60ad45414a7b808e2a245788a87189a046453d4a89808e20ec535840314f7417405a4a75804a1074577841504922be453a8ba914f620ec5d74a7595f2307c012841d15de1054124859d151e29d4544832d188d2a2653a883b065a2a2253acc5310762a42201c117023e2a2a012caef082a09541248af9004a100c6078e8d15e1100e0128aef082a30cc12a82411d1a100c57b83d705f9100e15982bb05722bb458090c315b9009620a825515f209042018025005a2db45418a7515d62a0408b860d056a2daa53acb6d150609541248219056a29d25b6c2550492303c5438207181a0ad46114403882a09541248af90482100c2b18b6d181e2bc46118043040a402c6238c53065a0c545d78b6f18892db62018563082a09541208b6d042e080c6138aed0086402c616832d062a2eac6128b6f826a050a5b6caf9082a092412a840316da158c541804f03b215041208aeb1b621004924843d1b86305a5b6cb6f183e158c120820315da2eb45b64b6f8ac609046078af116e2308c0d5804300f60164102900b188e314c1968315123a2ebc622851f026a008a201c1d90a82105412a824915f209046188b6f1842303c5788c0d1846010c53a82052016311c6298623080615f46158bae984330c45b781d90a82105412a82411866080c6108aed16da15f4021807b020a1c8405c86e7190d30ce57c8c1e986307642a0841504aa092457c8241056a30c439087230dce1a74200843d18662a0c027806301ca30d410180bb15d530d605d8aec986710541248c54986307642a082410afa30c46078af11846010c102900b188e188c6294c31983e308610b8203184e2bb43118043201630b2541cc211506080c5404c21841a08646054c0d8482303c5788b71007a4a7a5b7c1d9082a09541248af9056a2dbc53a8c550432307a53ac24115022a1c5358a75175b010c6404b6f8b4e488c86486e495df10541298c72950b00d4751453f84823a6220acaf9181a090420a8e99187110562ce8af9181a2dbc29f8bad03b2085c10d8c3d0a6e) (ReplayFast.packedGroup 6 0x2a2e0d083e705f2161454546ef885e1bba780c4a51e0d34de8f285f28d571aac38a850c966b30cc65d8d37049a2cd277ec3cf235e1b7a77dc2db074e3bec7d5437789fa12a404b85a306ee3e0277bc311062a33f2775c23f011605bc2734edd82c23d6a3c9c2670f2504ce09981429ae33b747758d71062232fa775c32b062a32c276ecd7f19660c7c6b3460589fa181275fc0550906043475f4ed38a8200cc2004ebf810a0372751c53d03f23932749c51921cd39766148fec9caf041481e4e31804a2bfc61f824d183537262b3854f0afd371e2a8821b0b01370e27f84689b7f08248614cf78aae0a34728444989e233dc0b9437789ae13641bb84489b5741445614d8ba4ae33841888dc6935b3f042dd85571359353e6c88b911a830aa468e4d3199aa0c4c6654d1b8b0a3832689c1cb0689342e1598c2e99a712c44244ccf89e21ebe3d78f0e999b0b0c68e4cc586262fba65cc2b5057a346a64cc327064a1c72649c18d0222068a643c0f3014d320e3308fc08c4f13ac3134c5b8d9a1b02626ce7b01411b363668bdc988f087c0e14545897e3a4c2a284a111f531062c585d6987b013c07680629873083486d4b47848a2d1a571c241049239445714b2f987230f458e8253165d30f613482551a6130e659a8d3704a2362a590d1ad1642091c6a04c35a35a35ea619cc3304b209841238caa98672c1c5898243164d2c1e124825b160d30c62519008985b0cac9344c2b82c218bc79d4c298a32146c2ea4c25802e007406c4c23a436020251aca350952129442f4a3590ba12c451a4c2198422d4471184431c4d210e20d88429843308471b844116bd308621f844516b12fb61e88ed30cf126b64d68bed1b7d26b666289ac98170f74087818d0345019687480648acb002c82e43738aca214a1b8c37306e12fde01380f500c52f0620c87a890d303144344ba789de40147e94b9d9e023f4a07dc2e901f52e6603d8107090649525b9c02d21692dae2788fb48c8306b432047a9806e1ea2551c02721ad2a160428b6a9387150492449b184b248b23efc4ff0fbd10162a48404915709dc4d848938b163c62400c10122c915162a28a848fff084c87747f98c9640e23f7caa300691fa61409102892b0a3c84241cda4ea0732003c3f3000d019e24a80668fbf0e6c8174405806e10123ebc21521bd0ff627883fc8f73129c91a47b782c241223d7c6df0f5b3c547d346478072183209dc6470275162601c807f023202d20d4c58900ee1b9436681a88f53152481981b68f33150c72647938f26405441747938062110c07580a08eff096c1308aea8edb0c741908cfc882b1eb46dc41fd83fa1db466781e303d632e20fec1fd082a07bc0fb8d0a83fb324c64881fd19311db60ed81e113851dae55f81df19a91da62c88ebe8eaf41b45e346b39b922fdc1898de68cab150c85f46319b4a2d641308e368b272d6471b826719d911f66458c7f0bc2322206dc4f10ead031e1d38ef6806b1dfc01a80c701b6058423e85930e1a1c3c07086550c621f3a32ac0db0efe00d423e85930e1a1c3c07081610caa18c43db46558efe00d406d847d0b261c3438780e11ec2195490487d08cab0584318c0d12321164e3b5803501b611f435987c888fb00d406d80c70ed61dfc23e81610b261c3438780e10c621eec40046318b263c2c413862f0fdd164e3f9910d0fd111f6827913688f330943f940db818e1e343c384ef0ed600d43bf80110a5e008400e851f002e18543c1860901b61dec24b90a50e1e1c4437c8ef301a21dec208847d08f21354328909922d2178c7188dab1739036e3b580c70f1a005c00e802100221e0c304852f0a3e185401a817f0efe036c5d3875c878b3d843ba40e3a5060242063c0e310de0f1401a876b0efe108406387c90eca3d242e2917f0f6d031e071886f006a05fc1e2876b0a56108400b801d01b61dfc2938593018e22aa2c9c0350efe1da4318875c81c70f1429585270ba600d40bf877f003a005c07185cb0ca90f161e285931ec21ee2359c6b30fd1164e3b683c5006a1dac3bf85930b8e1fe22c9c7f90c420ea42c987551dba034433e476d878a1db43e444179ec21eda1e2c4170eda00d43bf849d0f263d843db83c50ee91e4e3bf849d006a1f441e28790882f00d420b877e8edb06843c9803510de1db43bf40fb812a03ea3c9c52b0a4e21bc2e987f90efe171c1fa8e290736384401a817f003a005c61180db021e040c0888db716c238e4220825d0fb24a0c3d7476d882e1db42e58f48882f127420b4631893a0f1627880d1074a1d5a01ac3c5006a18c401a83c50336007400b8c290f7100d61e28f3100691d6625f8ae8806b0f143b58793006a14bc28f87e10c2a1e643d487c50f9e18243ac47a98ed618843bf87a90ffe1e323d4c76b0f4f0e9c7a04793806a1f7c316876b0fc21e643e8880118421e4c3c847598efe14ac29387a6806b13a43cc816b0ed61dfc008852b0a5e008400e85270a3e005c3ac86150a0210f401a87d711261e343d48782912718843ffc70d0e1e3bfc2e783a70cf51f5e3bf876b02d61e6427487590a0210f401a852f0a3e185429585270f8a1f3c3d4c6090f4f17742e78e4a8eb31dac3bf83f7220a1e9c3e087790eb21f123d3c3f7220a1e643b5877f0f4e1ea43be8f0b0fad1ea63b586211dd61dfa3d3c3f7220a)))) (q (q (q (ReplayFast.packedGroup 6 0x373c4e04a5390220b6c31f84ff25060c046c98969074e17647cb8a52a00325544f8c2dd13e1038e27889371e4e3e6c0cd80c10a1e204438d84b10d5a03ec071499d933a0e9c4ac4dcf871249fa1c7c2db071e297c8008a60871f0e9c7b6838f14b927c638683891b9d26764ac89571e822552219c43313b224a44ce901113e110ce4ec892908662676435881109e227bc1c4834d243d10ce0b5863f25064044408830105b6267404a9105167210cc0458e971d5634ec6609013849e36ca808c19b250e4a141d180d70bb2322c7b685c914bd3e061ce8f80a0030e246e7919493e320444f983a707120b6c77e89f0871f0e3c77e4fff904e3ffc8005005859e4042800c9d9231a27ba7ffcf611f923fd61c484f1074a466a7e4ca251f870eac2e490070e1e1c327e0cfc113e537c669a8ccf9fee329265fc48f0069209e7e18cbf1be23cc44ab8955104e18bc6674df19e6225541d68f990736256431084f1122a2044258870d0e2a1cb472f8575128524561aa81a107ce250c17c8575095624541a78ffe997f3f0c65f8df1149220447e483991ec213c44e280c509623f5616f809521013f267b0861914be29843059026949306841aa83ad09e229241cc8fc91ec218648c48a5e9f93297451d8719068215d41698365004a443a7acc04723a537c665f816109e23e6452f870d1eb21c4438988111db61bcc25880c516d613346f891f4997f0eb43868cbf0756068463a4f59873629261aa83ad1eb126de38986f30e223b6c0b084f1138226dc5244fc39f8627cc4bbc70d0e261bcc388886f12ed3d660d083ea92ef3bcc4f889ef1eb218641ca91970c0a45dc4ce813912ee0e6417982eb24ce363a7e1cf31125219cc4f790010e1a1c3c63dceff18f53f06278816107563b9431789f09f6b3d844804dc185be0b1a667cf6112b132fe3878bab93522042525c4f11755292631091f4948f412426c920693cf116414e4949812a05ca473ca4711ce32fc3878eff1292279c5258a491597188463d4a0d812a2b2a4a4cdc11291248e1d5925291cf279c5258a4711ce3ed4506892312920e240cd8811074e333a7dacfb5034220427dac9e71496291c91f84b10a1a1c3c79889a912913c168fe8f051e953ebe2d28c889eeb0b7c62a4f1787464a1a77bc2f11ee918f62e482dd0c79248e47389e71246292a4f3cf6113cd370679389e6950716145414a558b92172c52a46c78d8e10122fec5fd2481070e02181c29a132b0c66f81f91c1932fe91f850e83c7078c0fe4cbba07610bc05e4cab8336035c7d44c2d9ace4162606cbbd066632fa58acc0d162a092c6554b159976335a585cb151616096c6164b1586220c5458a4cc79a123704665832b1bb12c2e5858cb104c2331a175c1a106b20baa662cef7061e331277bcdc5064a2f926a4cc8d066a2eea684cef719aa0c7c6fc4129a1c243740944b27a27a402c33440bd8012004c05e4b0183de36449008b3883df2c9c6a5825d1651078e0f181ef21ca2c046c081db1a292c060ee8b0083c7335466081fb03c62a7c8728c9c906f07bc66a8cc103f62a7a0f7c837157e07bc55e483783ea20da65dcc0d048a32da655cd450486361a652d139194a45cc6c84ca59fea0914660448787ee121c01a4c9f994a342464f824504be32aa64fccbb04a6327a684cca52026099488c4d01843e43da64ac88b01a223ca648cff90381323e6478c91048a325267fccff1a02090c6844cff84ae092c67f4b478756296a597c01b21f12c9e123824516912c8e5978b23164e091c5a34b279646352412e8b269647097c13082491645359e00c800d017934b674681bd007a04a2661cd3b04b6357a59fccaf1e863302596cb3f165932ce1aa83ee802b00540048142987f359c661825b1b792cb65968cb2986706f48ed8f1695ff009461f477f98661dfc60d825915fd30ce60791e915e12c266198b08986b09846964ae7865a2d0a572cae5048e09545ea4ae595ca09245734b21964230d27a1c243049233e2759c24304b22ca259acf4319812c762c58eb296132cd4584826723612c26584824f1639328e6608d3b049e304a59fcb3f194533461508ce09947328c1248cd09a6349146988bc69f43096c6024f858032003405a4f439a76093459c4f2d9b663ca61338b389d8f01fc7634c71962e33041238cae98c709846684beba4522fac195832d178d2fae5f5833519a931862ad891c98b3082479a4b2d965a34ba613c2cd20d6096c12c8b5e982732241f18db2976b0ec47478686975312c406d4a8397522a0c6134ba99752318c0ee8c18975307840f58c128593031406d41698abe3b2a06fc2370591037602a80df01ba05a483f4a7b82d60dfa438d2711c710c6e7a183ad07ae3cb4179831b10e22ea4814924a90e30c6c4388ffb0a3a456c794431b863629ec62c8f8506460c9c608927718b929ee1888315061e0c4c6388c1524ee2ed218dcc6118ae29ec18c831b176649dc6334f8598ae31641928bb09753492c89d8ba88bff0de42ff837e97532ea46308c1506522ed25d4cba918260cbc5d94ba986460c945d44f299e523e14198832718253e16633832318393e0631f8f4d89fe415a48cc919075626627a4c917075626527a1cf2d07320faa796d15505e60d547988ee312f93c5e0d0806d02b93c1e270867f091d3c0e2db84ff2379) (ReplayFast.packedGroup 6 0x42454249c3805a270a4d8c53d13612d1e7b68172919f0ddc4674a9b82263d7250ac05b14291ede27e87b695230d5c1814a8b98b642e2074c0e914f113065c882a91b21108e2ba842282e705cc2d9449f893e173c2604a619722297e1518d4a93e70fdc65f49a3988a314c18f8c0e8e5317cc7d6872909aa3c82494c3a713e51e967338fbe8f430ad46a54449856a3472209c5a3125105ce1c487a102e60e9c27b919a82e705cc3d0844924f6258a0b9c3890f4213dc3d287a1089205048868a6913fa0e3c43d84f701021c744d187110c06294476d8e6302e6130c046809507f2104c4e747a188921e845324a49874a292252ec09b10c92926167872e8c0b18148eb4a39874e3c3a4f9c2db1df927c60a28690939313fc78d49c59d9e4a023d0c38902821e82302c1410c091e8616e83a70f42473c1e749b99ea61312423c2b718851e9616e83a70e5d1e862e483a7152111264dc83890282211c3d089c90e2e020441187110962268c76d84491f62252c4e2808d07f23c0c49047a1871205044dc8847139213dc38b80810e3a1e843d287110e361c5430182dd1db6398c370872d079e0f4c0b984c307460d2404683f9125a45fc09d83450b8a15ac4f989f1129527ce27f8e5908de1bbc21885d693733d844fa4847871205044e4884713e6020438e87110e36180c76d86e110da05cc0af838924fa025416d8f9313723e044d049f393923e4c4fa484790d627247c9884693e312947e346058c2218124e4cf61139127be3088a629393408c77689f48b5f16d42d749c58a2e41c40b949b993ea26fc4f4416782ce0c324dbc1ef1b21262e01c8bc3016d113e227845d09cd25de0aa8c7291ff05841c488fe92b314944ac48ff91fe21b24acc5290bad255e06b912892ab035c8db49438af217da043c501010d12162e58484925312942fa48ff874a3b6c77a449b8b96032424d45b38b6627bc2d98a5709e20ddc51080e3094a143438d86ad11fe3fd44aa48ff871e3e6c4e488108b6716cc4f889ed0b6623fc494881105e2250c07180970f7203047cd9000928716cc7b090fd14b524a647f85b312520e3c8004929871e254a47fc5b3231a23fa48ac3511f1123fe16e8dcf074a1b6436e80e10de61d1c2668a39069a3cf23f0c1610c5b0eac4dc45b386ee18b45128621143e038c25290530e1e1c6c77f86ad1f9224dc79989d907463e6c94380c10b66204235ad28306011aa61dd879c8c5b0ddc8e1447b8bea1c9c39486f91de62a6c23d44a79dfe031a201c10f1b250dde1bb84031e622222201c377117e0ddc20188fb0c5a239c27684a510de2404286870f17560ddc3f0440386ee22fc1bb88fd1ec2240447f83ab06ee3d0447d4377894e18b4473840306ee1aa44088f3110de26f438a872d12b225542e482df22d6250a354cf31094e24a42018f3106ee21bc25389590c5a0e6c47384fb075a25543108914894f18b420186b511ce204425380970d511ad6201862d06ee21bc47386b509f61294286870f1dfe27cc56589ee8d6b068420181610c5a0ddc437839b11ce13ec1aa83ad07ce129417c82f70a1a1c4476d926b136e2712354d22b0e361ab4812437788063cc431688e70d52204404b84a724561c4438d8edb0d5a40944ab839506ed1aa679886a912521aa420189771f811aa60d086b5080619cc524440393da0eb41aa8f310806254c437839b0c5a239c52b8a5d07ce1aa41668a5b05f2262c5458b471da929762018f3112a621bc31688e703421aa64088b470d5129666448289160928ee2d387188807100c4f646b5875a0d54798862d11ce0fbc1f58b6f0d6a0b3452c895714ba28ec1d58c3094b318642d18e1b1c920eac4b046b58c32298452f860b1e45100e31688e714b2295c1ca911d0e961ad420181a106ee20425ced21b24552a2e25284a314710b461688b3294a700249444a0d85be26fe04b87b8896f123c25b498f824e046c5ac49719e820abc7e9483589b6138433547df9cbe20d47e9462d887a038c31687df13da0d5453a47df887a038c52b843d01c618b44f684039cc2296420189bf0cdf0e647b24403875a0d5447d84fd1e62254c8cb87430e961d2477f86b50de61cfc3db917714b620444c7917f068245ec17c806f060e050c82c84028c5b10f407188fb1e62254c0b081a1102218b44378a5b1e7626a426886af141a1f7c4df462d83422044798895302c229641ca862d12e2295a316c39907c60f844df85a50cde02541748db30c5a2ce483789c186ce3aaa4dcc9b91e6526762f28d8892e318647308e12904f36441ee8dfc8cdf13f4903897120910b1e26e84e108d1038e07188bf058e233c16e866e858f22fc79883ad111223f43f0881105be12c406291fd0e1e1c6c38a86d113521ab43968901204a21bc8bf91e7011a23fc2e281c721a217d47c782c7115e167444f823707320bcc14c47e191fa3cc44448355075a068446e84ab0aea1f8447f90470e22182c7799197115e0e6454547e1875a3e641cd890107ce0eac16690088cdf23f47da83a70caf28f4219c34d07a10e3e0cd8f2681c7239c4138fff09e210cc0718f610cae2674793819b071e204232bcf611442288c51285c9173a143a071c0e309fe13c480087e102d63c9c7cd83b70336030440882db14a60e242588fa7243e195c840871b06920234370866f073a)) (q (ReplayFast.packedGroup 6 0x9c6c880f319be34d40f8854902fa029a0fdce09004e03cc1308445014e1a94374869b14d6178c7068e11096a120c5c882a9055a34746fe87ff1bba07ec551485d894a2172781c4191e053c3e09284ba9e07110477ac53b1ce914de29b844524b5291603b8075148a352a76ac4bb1c1203d4221885d895621726e7c5551fd12a8620f841b1c1a010470047b78f6e373c7688aa09cf70a8c5c8810318e52a8670488e90946237a530c12118e526de1588e10931b110c2208e0f18d638023dbc7b711be23a46e784a31c12049408684b51b222e4416e82a3056223446a58e7b1c211ede46f88e91b9e128c70484b514c222c43db85a71c1e26342de8fed1c222a842c889b69543044c5c8910112bd2636550854b1319298676a8d9105ba23445308e11226e17244834ed591be0bd445085791a353b4e08a8c729da304746394ecf857a3842763c12718e53a8e3808d4a950b2a141578dfc94c3120c5308e7b89062e4415482ad1a3a37f42b58e7187623b2a6fdc2bb1a95376e1418d089b9f23a440984a90e8536ae5618cdf1a12077c2a58eb91a3932fe1818ea707ba41e418d4c7b9c1a318e2f58e0898b7384475f8b9098a738044e18e0897bb352c10c820d053634748288a91856a2e42547c07501ce0272534c3391e49296e2058e00949b11245c84a45a1762e42521c4831cd128fe6058c72947702dc03f8a5e946f0aac68e49eda3ee235a4e2c241060926ee68e89b9858638424c6cf831c1925d6138895e923f172448f4973a15e28dc2518a4490cb128c432470b854a352a078c0f701e203e4385495f857a352a0bcc1e703b60794706817919bd254e15e8b90923f172c47c486d849a2d223fad0cf1a391ede2df86b71c1d1d0e25d8e088e7b083c68e470b972236ac5a447099bba337c83c81f5219e2b0a35bc6b714762932380c2a51c211ade2d285a3137513de28e85290b7505ee27b8f670e161c1435b874902f613648b746f186223712371c02518dd0f9e12c8c14879f0904180438986ca41ba1a8c25918c50c1e017897483074a640de804702b901b61a8818310da01b41cd8307075a067c0d0835507ce0be42c283770712256c51f8991075615e46fd4389828213dc310860f131a1cf2183c37713ea3cc43108f790e0231ec495406d83060d441e783ad071209041aa806d18660bac7ac834080db21b40c18351079e0ddc0a084f70c320d545f58cc7060e050c03680491fc6298c52086211cc21bc439e43cf830621b41e783768d5f147494a43cf89ee05044fb89b913e90d4635783cf06a2060c43683ad0e851abe1e78351030621b41c4839b108a0ba41d58539904e31ca1e7c53903050d460c1835110e621b443a860b079e1d2c3848f7906ed0d460c1835114c63cc43fa895c86a30e2443686af030621b479883508d5f1b8c3db4183805e060c49c816110da1abc50f4915896610bc8e089688d7f0eac35f87ba83070e240c1802f143e066c42a80951bb6289a47fc13520b1213e01780950136213a436c86d005e28ac3fa8a6490db00bc4af8f3114551f9e062884a8ac306841f843898ac20e243f387f5138d1d0e1cd874287b70f6c6ee47f79ffa3f5a3f3c56106ee0e240b087e70fee29943f289c510e51fde2b083890feb3b741bb47e79dba27d21edc3db1bf91f961aa81a105ee1f92357c86d12461aba2b0c02f071205842b08a268fcb0e641d683e68e870eac6fe46e393521aba36dc2a31721060e79381828db3399c62d419f833e3c9a35ccddd0d630f94639468b873226d2302c02f13b115ee1848f9087130e2429ccf3112be256c4a981411ef21c043858eff0d6e17247384389871200bc0488539127115867ad8a1e8a7300bc5138a1f13b60e3c42a8ddb012e4a0c507442381223cc448f43d38c22183c53443cf89fa3b421c4c3891e6225744af835186a2256a1c4c02f145228ac513835189fa182c76887431dfe2a3a0c1c02f13b505e65d68ac282e739ec5ee413f83760a72017c389005e1c3438d86e102e60d341e9402f830604fc0b9834d07120ea40b081730c421ac41e6911f23e63f9c26886370c6a1b6436d8145028e4a2c88d8edb12e615840bc8539005e01d447f87e50fce1a420c1c13f0c0a05cc310834d1fae254a0bbc2ed122904fe1c489ed1ec22a441a881d90fee1fd40b08173074a0b740c183cf2222132c2668145028e1b6c36e80cb1db61bcc3718a5b09ee3dec0bb813f0d16290c34b8aa308450d464ca817306a205841d282d50d7215ec5214a9193da18145484b479ae60c746604a919ec2257a302cc530c0a32fc7b78a9094bb025452e4a918c0a2a4443b80951d46296a548c38f13f118163028b4715220e3c38687111cc605cc7bc8810968f3dbc5a343d385ba0f4a548c2db0e1a1c6c3708a90968f1814386871b0dc22a4416d884b1e2e2d1a548cdcf02e518164f68605071e3d8416e81730782272c1ce8389069a36445488ddc8c0b0e3c7b0838902e621dc53382db069a181452d4ea382e60e246ed49ed871205cc1a682dd02e60f4c36d8e631ef227b265fc70d0e361b840b982cf1b9d26e630489b8884715d47e5842298b73f7c1bf4c53a1fa05ca622c2dd24b9214e0ef8852960f0984583479380ea1e4a618c11320592f0e13c8ec6975700ac7514647888a3b4a080c1010c8d1da613d8768950b) (ReplayFast.packedGroup 6 0x117c7008b4903de00b4079817d1c223f345c88075013e1a943748a6b1c1a11046a0417d8bce383462c8a36800302dc04e8ac31b22010421e81c31c1203e41478b49004e029c352869b02fa38340ff841f000105f604e8d9102fa3dea220c2091e1905f605b8041013a364456181c3051e110413b8fcd02f911066c88e110e1638446c88ac31c1203e413b921d172204b4892847510710a3e56181c31c120104231828f1c02106c45641c3808210f422b845f1c022d2401680f3014e1a943748a6b1c1a110468e82ab1c22070c7bd444184123cf484b8d4a816f02745618d91008210f470780b71692009c13080f3014e1a94374869b08a2352c2208a5a88a33cf403d4441887a178c70881c31c1a07fc5358e01089611542208d1d054e1c02220c44115462e42220c56b0b2e120c2128f610bb9070e2b38a4302fb2e446a085670aa208242c140b79c1e02746c880b700f6364470785e31c2243dc1048d1d1d9a046614f8d4a816f364403d809d04ea352c02080b11b22178c70880b7023207640e14119813a36444028209023102de6c8809d158603b405b8b90813b2b0c6c88041087a337c015809d08822d2469a817d01e63804053846108a21a9436189b11c1a1d0c8c28e108e870a946a582af0e030dc46fe44419b22337c0f8802b087a117c2318e091c02152420d87a90802090465286d70d3e30f4792409d9586364466f81f10056010421e8e0f04b61e6436286a7013a321c5a4409d9b22383c52d8d911c1e2b0c2f18e11013a11045c882a31d9a352a220cd911f9a2e64078c1191a950276020843d1b22383c66f825b005607c43cc85e31c221b1437584591c0229ac70685670d3a0a545218b9101da4352020c743013a3c3c6c880f11c1a010405cc5f11c11010604e80b9007a01042ab8d910e023fb40e084411c211c0604e80b90082364413b8700901f0704220c207146d03c64af80b99b22027405c8e09101e2d2469a80f11c023cbc78340f199be00c407880410882029c4c6c6a50d863cea407cd91013a41445c880411fee297a05cc09d008202e4635898d1c011ede6a58a8518e502760208ac3013a1edc4078b4915422932407c55705063fb48308043092a352c640820319722e423dbc09d00821edc5508e09101e2f74706480f95862a84704880f169203d404e8041148a337c78186db1c0215547c84bdd8a963ae4880885d1a3a352c15b8e111e260bd4786480f901e2a8604e8ec709751b6e01590d31755128608f82890175027656184a10db62d2404e8a4d9c12102c7008441083623624afc0411ea6364204ecac31b221b6c5a480f3004e010425085570816257c7068f831eb21a9404e8fed1477179c708409d848209dc04e80771a95257e6c88041213a12d46a582a51c223c34241820914991b6e6c884a120c2352c020828f00863ef436d44a189421d0e70487b70e8612ac3db480f9c122b0c55087b70e87129446c44a1808212843a18d3516922b0c6c88cdf03e200ac51d81b722fa38023a1c0e51586364466f81f11b9e041c7008b91009e1d0c7068f831f5a090491e47439b22257c13e8a5e89432b0c6c88bdd169203cc3db880f101a12843a14bdd9b222b0c25d8e0901e22a8440646cd9d0e3802350c6a100ee1b320fdc10f18e501067078041169207ec70484430f6e12ac46c41fb83f63c3c5ee4dbf9c2238342ef8e0e97bb01045a48ac303f6383c3db8ec71da907ee7078d9103f6296e2f78e08887f0aa45c841fb887e07ec78d8ac283f7124421f80411b222f740208b491c1e07ec52d4bdd9692009c7078d9104c2337c0f8882f14771b143538a8f1722262e0888c72887f36440208b491c1e12ec70480f10886203a03dc5ed1c190106707804100f6047c08281171c122e44561898b20c20a043f48d4b1c1a107c15a8d1d040639cc700843f11b1262e66f8ec30482093c6a5807f0b861784708407b8082383c05d826f00f62f744c5407b81760a041208ec30e8501060208ed3008241445c8803914763642020cd91008241840218d4b1cf601ea05bcdbf023101ee03d80b680832b0c6c88e0f19be07c412d86550d8a1bac7da8ed100813ed65618e0f1b22337c12d81f10caa1b1437580bb052a01fc05b80451c02270c3a149778bbe3832213c9771bb9046614f8d1c8173364401c81191f6a109c05c8d4b00f701ec36d4fb5823209f46a582a51c2240b436d4fb1a0c6414a7d6ccdf1586013c6c881f11c023e0c91e8ca50bce3b34708495f8a9616f47f6859112be38427d3c33b1bf93c9690e8b9080e300e408c807090bb12c442e40419b22383c70489c31c020104783c5f11c1910d621a84e71e0e1752761cec31c023fa42a785eb1c193b0e66f8ac3083610fc3d481d91a12077c0fa8d1d1bba15a487983391d863c927cbc2a3053e2e4468e820721853e4666f824d2202352a7c4c00500c51c066a58f891722043481687009f130aa41528d1d1e2e38427bdcf3d1a953db62ab828315293d9e1358fcc9ecb177c7084f5983fe1a6c2f38063187a38440288b910c8634727a9cf3d213a352a79ec29f1a3a0a8c2b482091d162e4279dcf3b19bd26365a480331b22337c69a8f3b0d8a1a9c7508b91131a42b4704498d81ee26340534f3b836e26c40ec81db1c1a3474790c54b1e6d3c6e0918c729e2f081c866417d9692))) (q (q (ReplayFast.packedGroup 6 0x2b0c8678d1d056a11420d2c09d19be0a04021843d027a34742918d4b056a32045c8413d80b615ac10181d31ce601347008f8314d600b436b869f034a018a04ec5231a96093c04e8ac3219e34742918d4b056a2e4402a8e570906318a04ec43d17561b143758a6b1c0217ac22c8e08806f00e400085671b8e04f40ec80010072027468e870b19be077c56180371a960a6c15a8b9102160bfa01bc09d1a3a04f466f81df1586010400080390e162d240188e0f04ce1c240ec8567087a11b45c8805300ea160c052854f0d4a00dc700446d9cd210bc765810b00aa290c042830301b2407c236413d800200e42b3813d1b8e337a392c07704aa029209ec041000200e404e8d1d0e162d242b38e0f087a099c018882f0d8a1a9c10a80a7014a352c03a8e691722120c704846b01ea42a45614037806e04f2385c5231a962a442918d4b0d2f31cc6058545856637f2291c59703b50276000820f0b0900e60008e110072027468e840585862e4485d926e813b10147068001007202747b68283008210f410184951ce62d247008f83148a14ec73a81a581ca0bfa04ec0391c2200040208cdf034a1014706809d172242ec291409d937638442028e0d19be069401c8041013a148e6a5824d1692117c23ac5e51c11027620281a519be027401c8e11000242ec5c88ff701162d24213820d091e148c7048475036a2272291c12505fd109e7068041087a2b0c68480e70802107c7c184571c11101601c80011d7649bc00080391d76347470890bb0a29069666f8039008210f40d28e0d0a7a10146a584271a3a07842918b490a53085480a90b88a4710f422f84630a8a3822213c039084e2b0c708809d000208341e481f71bba0af45c882bb1f4e4382213c041087a2eac36286a70dd608545358426880b337c0d2809d080a00e2213ce0108c62d22202ccdf1c1a14f4020843d1fee39f45a480730062029435286c31c9a34240fb8426834b06946a5926f000203dc70841a5800200e470890bb1722148c61c8ccc827b1ba40d283f3080a1a3c09e814f17dd148e01c8cdf013a000485d8b911c2236ac1e482c30e79027601c8e110002010421e8241051209c45a48d4b042a1a9436182bd24de0aec5c88dfd1d6a383429e8bab21722b0c0ec81f702163a9c6ee40399c220004707809d0482148c01c8d4b049e25ac66f4039848200e454a8e770a36347475885148073383c66f826700722d22291c09d0482384470780010a4614a46a5825516921fa44bb45dd83b206f2294ce0f12ee000473b8d1d00821fa410d8e7308d6145408982fe8a472b0c7088e0f19be177468e89771c22077c0288e0f013a093c6a582671692090428a800100820414014822505fd00a6294810500fe148c0144529808a3202014ce091c1e38044e1841b0dae3f6434f802917dd148e758852b0a52148c28d808b020a06bc03f845d06020dc43d283eb016a002404145dd9c1e337c7088977013a0904707824f1a96099c5a4807f000208fc291851b1d6d02767088e0f013a25da10ac0311d49076e13789ae813b02740008e1103b6086c1358f34813b0004707809d1586089c2c24039822e00e4735409d99be384404e8b490bba085468e45dd80020b0c1608b91051f28fc6fe421599be00ac0008eb5041e15a45c890f3151e1a94361882f03ea160c6ee854d14d102767088001013a076e6a5926f01ef3ad44a9409d80020104137809d1a3a17841608e091bfa022c22e8370813b00041378eb5041e2e441e490f303ea377419d8071858a37f2000cd91013a1a5c038800101ee155c01e82771f9a177207bcf971a9502760388df119be364407b8e0d03e602747048071008210f414740f799be01c434b858b013a01042b380f7048234d46528fcd08a6424a07bcd9100021a5c10a8d1d02321a5c04e8e0900e200046c88041087a3fdc5a4803101ee029c35286c303b62e446a082158ace1f5a0edc1af00aa085458e8d1d0c8a076c0db8e0107ea00fc0b687248d2f02747088e090bd23642147c28f1692118c2a2cbc11c0114561618b90813b14540008d910a8a384478b809d1a3917760e08b91040e35022a2c0710a2a155c000803d1b220a946a58277101d1456038804108be2d2422b8e011b2234d44c685151c2201c4020845f1a6a2d2422b8e01006600046c8843d1d4202945c880771d7e352a28ac0710082117c69a8b4908ae380401980011b2210f479d86c50d4e3a840528b9100ee1eda10ac215249901c66c88e0f00e201ea228c101172101c60388bad000111063748544851f03dc0188739136105f62b5859703ae3d842ea40719c1e36440388a5a816f37f41b786f080e3383c6c88cdf00e22d2405b8d1d02fa01ea05bc0311b22096c00081db0f321b14353829f016d05f65448000816f3a842f18c5b1a9501c67078d91000201ec7078d9100e234742f18e11013b046475f843e80e3015c10a807080033644020843d1586027405b8001048205f470480f903862d240f78591051e38340ff841f08023ac45c84401804e01d484f9175013d0a3e56180411b22027405b8001048205f470481c303de0a3c68e82ab1c223f3421f428f8b22155c1048c90838703e421e8463092a38040ec841b03862dcc70641c3805a07641048d1d00a2018c34b86991d121b9c28a840082fb0904020843d08ae) (ReplayFast.packedGroup 6 0x63e0c78d1c834f027405d418f859a062e15985388053014c03982f905e6347470781d90436089c1128cdf1586150c2288d4b00522d24133845d17223f341b98e108053014476680bb1c2200a428a40539c1e062c70680530bda3642029ce0f0316383468e8563000200bc03981d9031e2d242c0821919be099c41780910d820a6c74485df0bd638447048ebf1722014c0d345819a3a062c7068e0f158616042ef85eb1c2238243238d4b056a2e4454d927324f1191e7068e0f0bd638241358ec7060116060c78b4903163834000802f1c1e01cc0ec8cdf04ce024417a845d0bd62e4470481a51ec9063e0c58e0f1c1a34742ef85eb1c223824291809d1862063a2a2ca5f1b2109d613a843f9f9a11b20c5c18b1b22347470785e30bde3844704856705522e44521811883173474000802f1c1e01cc0ec821b044e337c5618051087e2d24133882f01221b1417a829b0d3a11745c885451c12062c70882c10abf37f46498c728a8b03d45fb84ab10a9117641786c50d4e099c015879303d6382221fcd1d087e041422e8d4b04de0c0222ecd1d0d2e10fe5c8870b137110d603f82751d2d0ed66a2908b168907ae03a80e7014210f425d418b8ace290a02fc02b00be1952041c1a3031612e425d848108ba10d2039c0831c1e3644039807a82f30a9c1548dfd17220ebc4004073810634740398ac3175a01cc5618e0f1b2207ac0bc83c9076a0a72039cd91087e0aac0398e10887f383c6c881eb02f20f2466f82950caa1b1437582ab1c22159c747854f1c02270c7048a43087d11b61558e10876b1e5421f41eb8482098412d8b4921ee337a09bc2410169021609b8f56810707ac2368b491a3a383c04183b50abe02145618545024a31ea2afcb491c1e0bdc1e4825509ba352a042c02701ca00040178983130a02140e486990d461b9c3238e011ce609041358d4b00ee0ad40508b91094a044c70443b5969234747078001059a157c1358d4b06060ed418d455f879239cc04a809b105a16942388f511065020e0f58001005e11b45a48d1d1c1e337c133882f07921b1434e808301ca0bdc4c280850cfe07260288038810b15d468d40839a3a07ac2368b491c1e337c13383c9053620bc3608e890d8a1bac0e48ac3060632fc18d8dfd057e2e4402a8085010641fc06c41c98792337c2a18d1d00a232fc6fe82c11c22214c0e482bf0abe38345c885811486153c62943b58566209a0f5cd1d03d60ed433fca6115850ed60ef81ed19be38340398e1118e6043c28a41eb9a3a19fc5618303076a151470681eb0d7115162a880730a890ed61da83028cff07a46ee85dd82b231ca2a2c6f524dd14de04585d91f9a122226ec1bf037a146c7fc447189ba3f92236c4710a463474708846d04de0bfa238c4711a3a352c0828a9088e334746a582ff050232fc2a2446d820a14521dac6b120f10b5e7b090e285ab148c89b4215895e28d20e8c42f2179070602c8e56827b04f470241b783a2073c28c8009038104f66a2824f19ad03ae2cb8fea8147028c053c2db05aa2012051c89705ae202a039c5511d1d012e7b084708083010c025846e8007028c00180a68073009c0314037806e2a640ff8cd8806f07cc0f88ac08003000401c803700e63db414185571586259c706804103b207b40e08d1d0012432a020c001007200dc039828312ce38347b68ac3008210f40758b49148a009c09e8d1d00a206dc22b8e0901ea107c04f917500c506de020843d000200e401b807305063db456185570b1616ec4b38e0d027a34740758b49148a13fc2138d4b059a38047c1853b1cea0acc0728539060103ae7b68ac3087a118c3f484951c0238341018a6b1a3a1b942b190c880e700e4000803719be01cc0ec80eb1586433c68e81e11e1a3832075c05b1b5501ce66f803700720004020843d076a2b0c0db8e0900e6352c0758b490062093410a86a50d86393429e8e0d044e3c32075d0cf1a3a2a44144810080e700dc01c8001008209c485d8ff71cfa109c5c88b4900e613fc23080eb112638047818e0c836f00dc01c8001008210f422b845f08b638045a484271a96093410a9015036d109e2c582711dd618fc3228c290b750ed6000805b076a34742138d4b08a30ad434b8b90884f00dc01c8001008206bc13890bb1fee39f40458b911692007404484270a96159c31d8892876b016c01c80370b1601042b58c410baa10bc1da90bd1ec2075a1dac001006e00e4020845f0c862d245c88ebb084d063e3d08b9081bb352c03cc2b91bf900de22880010072383c01b8e0d00f22b0c63190cf1a3a086409280dd17221e8413582fe81bb04942418a9b24f20c0c1da80dc80f3383c01b8e0d18c600dc70680791a3a010400080391c1e02745a4818f172201d407385371c02112c22a82b5057e1c046a5418f800200e40208e0f006e383404e8b49004e114421e8a9b24f23d9c6a587250d4a1ba453582b31c0237f42258455031e19fc27340798082000401c8e0f006e383404e8b4908a2080c8618e771722352c03c80e70a6e1b32228c0371c1a00e40008cdf08a234240f087f488a3010400080391c1e00dc706809d169200c4133843d105e1b043628e890d4e0294053800500ea2e440d28e0901ea2b0c86781c91a39069654d8f6f24f1027604e8cdf00860a042ee809d19be0a042918d4b034a)) (q (ReplayFast.packedGroup 6 0x2e46c88b91136e353c05b8e0d1b222b0c5c881d9005215148938f9d1fee012c2408b4904ee337c11a82ad136237f4362833b06e21a747af845b213e00243d58f82816f2e442608d1d0412084c6ee8cdf1b22151415680b680e301c4166812b0052063c0d38d4b01ba430c75a85391c22337c68481d10a2a0bfa0e8c10505ee2d2412683c881bb00a40958071031e069c06e8d4a834f164413880f1220216ec27f807a81bb2e44767818f025600a42c5817905f603720c7c071059a04ac014818f2176352c0d38e1108a231ca0d3c029087e0ecc764418f80e22b0c0148b91031e03be07780e71c1211b45a4418f958604ac038820319be00ac1078e0d05e60be40ec818f1c2211d4039cac31722013c0148073087a115c7008f83034d063e5c880710256083c706820319be14f417982f903b22b0c014858b0ad610fc2eb804b1a96062c32381d10572497c0eb418b805600a42368b49049a42e436286a703d501c66c8812b00e238340c7818b218628ea0c7cd9100e238340958029031628ec212835307660fa20c5cd91172226dc6c88b91025600a42c5856b055a07bc2ea4071825615a40c580711d1604ac1048213095101c670880711721062e0148f2104260fa41d88b1c82573474014818f054e08c4706812b080a3842095c2cd005204ac85d818b1a9504ae16680291722128415a82bf1a96209c7fb827102560bfa250cac303da0b3401482bf056a37f44138d4b0636109c1d8845b1cb908c6153818f0052128485d823124dd128668e8b91137200a40c78f0c892b159c620446d88be1282153cd1d1b2211b468e818f098236441188e0d01720a9c0f79278846300a42a58bb51639018e0148bf700c62d24015849519bd063e1188655005242ec0c78d4a8cab34746c886551c120aac7088f071b2200a458e82a703df0ec46fe41c39b2200a41208fcd1fda32940e181ee8cab36441188d1d0caa08cc1a4846d24f2191434183a307b519566c880290c8311b429bc58b09063faa118cd1d1722353c17982310c820afc15a8dfd1a960ec429b46479c122b0c0148fed017615545a488431c0119064dc8b9084632e4468e8231137101ce03985be846334746a78581172200a4118845b084e1e82118c2f31fda155c1ac82308b032e4401491851371150e2b3857e8a73080c289c28320b512a64da91668767162c2b585d50766109222ec277243910fe2c58ebc85f715ac74d90e2813b02743c241a7a16e29aa0c6ca27005e240a0beca3312e502fe1238b44813b00bc3e3407b8b2218fc7754073896e01cc26d84e1017d01ce2de858f096d017e29a8af480af12a452740298052383c03980571cee364402f820900f5020e13a912680bf00a402b805f00e501c61588d9080bf05e473b808280af01cc0148071013a015c02f856b1d960ec4841405f80ae02740388d910052384402f8ff1055e0ac46fe8b91031a458202fc071005201cc6c880571c220abc1588dfd17220eb42894057813a076466f8e0f00e2364412d80730052069c2b58ecb02fa09d4026805717222b0c076805e834f01c4000802f19be383c6c8825b01220a740148e11055e0ac46fe8b9101ef0634639409d80e201cc01481790107383c6c885e31c2101c666f8073005201c4041856b013a0bcc0258eca813b383c03980830a462d2413380290ad6083456181d9000200bc0488ecb05ea09d422e8b90810700a41078dbe80e300a4039817919be383c7088071087e25dc01480731c1e3ad461c8b9115863cdc28d80f103b60bdc22e8b4880f3099c5a440719c2200a4000802f1c1e01c42ef85c91c1a26247b090f280e300a466f82fb1bba3844038815b1a1101c675a87ff00e22e42039ce0f005201cc03c8d910bda3834104853880f301cc6a58e0f00520b3410180791c2215ac86790c3158614e40e98b911c1a17ac70480830a8602741e4831b0572209a04ec2010d71020e1018ec7060501e610185df0a723832039cd4b000200bc707802919be093c0398d91052a17bc2f685e3012238247068e110b0a084c1f4854517223a741d9927880e7337c707802900e60764107820d1c1a2b0c2ef85eb1c22382403c82f305f2069c5a4845d1722120c320407999be00a40398d4b1c1e093c1078e0d0bbe38442b585eb1c120004017809105360bd45cc8b91057237f40418c7280e70b346a58e0f19be093c01480f700f20f2418d829b05ee209c6fd8e110ad601cc0e98e0d013a294a21fccdf087e00a207bcd4b1c1e337c1278001005e00a4048829b01ee384486783030162047c7618e0880f3352c01485811c22430c3848079172116066a58e0f005203de2ef80f71c190636081818c8a87090412a8b49013a02f229cc5511e6d145618d84518576209a21fc6b905f707d40fb8e0d21b62b0a03cc2fb00f10b5e08e8190831b01640c69156806f00dc65a8ab103f2362213acf61084905e62b582d71d9503c628c851b21e2074a039c20f21c625b4930405380123a52014c0731c1e347402980291b2203c40bc807b1b220aa45c88275043e0fa41558e110ace39c213acd91053a10fa0bccd911a3a11441548b9104ea364468e8179045d11466c88e0f0bc617bc7088e090ace290c26041a5848208fa078c02901e23642014c0531a3a383c16680291c1a177c2f58e111c1206945c882bf0a71) (ReplayFast.packedGroup 6 0x19d205bcf31009600bc0c74095828203ea025c481016e012c798802f01ca47e425d80cd1f36274c04a839d13b2457c71183fb13a90256072802f01220c0405d809505a1033624080b701ca12ec0178f3123f2012c32580c1093e0e742a285b322be388c1f983fb14221efc0664429828210a22afc5270a5617542434545805e283450044818902012c27f863f02d625a2025c6730095127e278802f1faa0242240c0b701ca12e4798802f0ade19cc2ec85c91c7102de05b8cab090102de798802f102202dc77644819e6200bc2408857102215bc2a244819e6200bc9429287071e03041d189dd0abe1d344e9404b9e6200bc0258a31221a2892025c04b1e6200bc24081e51e16288a240c4f11e62143c3878eff01ca18bc24f86211e823f4c1d1879d018212040718971137d127e798802f1fc62882025cf31005e012c0c7c85b071e2782025c04b1956127c408404b9e6200bc0c7804b10b20e3c4ef404b9e6200bc4d5804a831f3cc4408838f0c09012e0c7804b10ad063e943838f0746063a24fcf31005e32ac7f188588193032424f456fa34a280a2afc02f13ad065e0cb8af91c3915160a08fb28a73419c62f4537870a0faa28ac5df1b41135e8e28bba898329cc5a1820116b903ee1c88948819b1c3438a872d0e361ab43878eff09620b7c07d89bf1cbe172416f85710ade03347e844a98b3217fa250cb5d1686188c5b1449b9b763772240d1950e261bcc3888ef309e2182432885df0c491006073840088bb098422e421581ca0852013c027151d11ee65d805282f30ddc0bc4475859a2c2a1bdc64906f511765718b06835309540d4437399fe323a0efc1df06e511463c3802f0f9111264ed802f1181111e448802f127d109e8358c271e52304a202cc271e5a41aa1d9c3b324150f2659a8eb318e10ece8d7874a867b2ca41338cae861324e4017888a860b28c4017890c85f73d844ee428989fa0a2212cc25918390afe0128c8885730ab415c8d3a854f36cc7a18d5e851f091c6af4289937a1c4476d8ef3148d08c65a18d8104c237d2109cc43185e0a7c62a420b8e0e135c22341679f36059a074c0e914e507ee5dd8c37191907be48581eb9ec2230a0f2c909005e28b20ebc8f7005e286a0e8c93d005e223a0e1c6191c7506b61c2806c834f00bc461418f9f5627720c5c5b3119d05e649b802f111104ae40e802f10050466499802f110903e6426802f101903de504849b143103be6648c5d066a304206ec5c9143902e65438c4f03f2303a05bd14910ad029e01780a680e71cac2fc40638c5e18848918ce680973f6c42840399216173c47a4029805607e420f90eb175500060048001007201c40fd8302800300e4004807105fa2b0c0008e0900e6383420f80091722012c0278039005209041418cdf1a122eac874806280e7002401c807105fa00a42a58b9104e2352c79b844880032b0c0048b91009600e40388001005e00a403980b7060a376c4154073801200a45c8803900e201cc70880b712ea0c1205bcec7001101ce01c8f0d005100e60388001005e00e405b80731c1a00240148ac30072012c5c890bb1a9603940388001005e11b45a48095012e024463982831816337c6fe8bab0d8a1bac5358e0108ae40b415d8e1080e7002401c8071000200bc03980b7a3f23822039cac300962e4475a8d1d005242ec6a582b70a6e3842025c0ef005100e60048071158600040178029009642ec6a58039041e080c7068cdf005602dc42a830104820a245d58b490d8a291435380a1094a38243218e1105760a3a01cc0090052012c85d8d1d24de01cc7048ac300a2012c0ec800900e2000401780290172383420f81fb10aa0c04252824105122d245228027014245d401c40b9805242ec6a581d9000200bc10d8cdf016e215418084ab094a09043d48dc91c0102de000802f05ea0414436809080e70024014804b2176352c0388001005e044c42a84f100e60adc70840738226124406082cd0b3a17142418c31060221442db847b10b1012e00480b71a3a083c706804b1c2211d40258009016e34741078e0d0406337c29e8ac300562e440ec80290172352c1388ec700e5012e00480b71a3a080c66f820b1bba2e44014843f0096352c19582b906520c447098dfd17de371419e8ffa809709c402540b9801200a4000846d169207640388ac3005e062c12691b4816f2e440ec85811c1a26e45c8800900e22b0c000802f00520ad46a582710a46109c0488b4901362dcc700855508c24402004c071158600a46c88009016e039407980ed01f243ec5a48b911c1209f48638ea2816f00246c880b7017234748618e1101ba179c70640dd816e002405c924d1a3902e605b80091b2201c45618001005e079441580b91c1a17c44c58e08817300246c8802905563c3470840b7801236445c88d4f016e38342f38e1102f2297a05bc0090052152c79b8d4e8013364405b8e091e0e02dc00480290a9602e40d685690412084c66f8ddd01ba164474e8f61087e121c29983090de103766c88071000200bc6a5926d054203dc6fe40b98052152c05b8e09001236440388ac3000200bc68e82ab1c22070c048829f1a9609dc2ee822a816f002401480b70c8638446c88071055e157a05bc0091b2200a468e80b7045e117408c40b79a3a00a400486411b2100266c880b71c1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac09f866f075e206a09fc66f027d070e1d18536827f0df4004839f038614dc1d1850513ea04fc461450583860df4164850502c21604004839f0a6e0e8c09f45059182231c49184b12035070e1be82c90a0a27f44fa81c3118514162828161012a16067fe862d13f11416463859f11810df61648809108a3f0c42542c990de0022157c0c507562e4a0facddd065e3352076c2bb055e0b141608d2f16fe1af468340e9a30203a407680f315c107c668a8aa703ea3272055ce6113de295a004c0ab0011016e6118376801300244fb82c900b60bcc11d839907d20e8c798800903e10b2600488c483e321244978cd30591058e733816d00460df418586d8827f03145d4405d827e058a004c39900ba016c179823b07e20e540048ddd029233145f78329065a337c8a08e1280bb0174055c05b05e6141202ec05b118620241cc88c106ee0bcc11d86090c320b7c6bf8c991b1d016e02e805b114a02544c9405b83e202ac02e805b0b02025448b8c2b1329160604a8830815707c402e887d1142201425890470e1e3bfc02d873f114d016e7b0805d12f602ac2c0819d00ba244402e8829073213f44bc84b10d56166c02d83950001160602e88948a0b08ec345405d8732017211ec1610c4218b20ffcdef24c237da02ec05d03e30674055405d8b0201740f881ff047602ac28283dd03e2160402e823d00da0e542b8895c83e33d840f84581812a01720e1c0c50962070a2b8c34f0756377a282c1f1075a08ec1f441ff90e629944ad8c2b14c507c602e800713ea0d3c0f840c983ba2a7a02ec23b015614140ff819d00ba15c44da83dd0b02222c44684b1019116062cc85811212167e2e4892309621c9c7c745998b92240c1d585771c3a498470c458193521c3c25890468ae3200c40b881307563d0440a405d8156141440c819d11220314483890d0962411c38d86ad00ba2392282cf6103fd0c6e6798def03ea2b4a0ffc0ab033a231440488811182465425880c50e361ab402e88ba81ef0c6c07b41c38756036a07bc23b07e103264478803112215dc2e487de815708ec1cc92630ae20324055823b07320fc4166831b03fe0ddc0e1800707d60e8c07b81390a0a27e20e1c8c107d6070c1d18f41118d07fe1bb83b103fe001c7c689f683ff202446284f511821a1c25885c503fd02ae05585719e6215c4003892a8ae33cc444040ab815608ec2b88a53039e0a0418d8c2f183e077463440ab819202ac2b8826f06ee3cc411d83990b020fac1d185990a0a04e40ae916321ba30bc8ec8b748b33231c00389f88b0315c4140831b04760ec43228689150515c611d92388a0b3b9c4fb81c389d6070a0ffc57701f907c61bb85770a0902e605c81f1150207fc60c423b86aa08ea2b7c87d100a226c4538b9d114115161cc8f1f212a19a211dc23b10de0d241bb80c90a8a408476c88c08a8b02543fb453786360fb228bcf690c51127e56d8ac9097e29fa240c45713cd0ffe47785a312190f6e28e830c847b1204036423b9e623b8c1aa823d0476230211ec34907320d64771835507fe08f44be891107b6127c525897a893f0e544cc423d86920e64771835507fe08f4498892f047a1d14496423d89e208f4525918713f508f64ff89fd047a0e540d08c7287ff220446383ff118912061ca8a6687ff19dc46143f3872a01b211ec70d0e261bcc38780e109e2070c7a284cd1f6e08f43a341c3838621221e9c991016e228a180c991012a228a064c30113e9004e00e8013001600640644301812a230a0f8c0b903e607c454642d18aee390a11ec3ab0fcd08ee036839513ed05a689a8bba82cb30943f74163a08a0a6411e8d130a6503de26b8c728193411411d40c3894a3c048319046812b02544378006812b0ddc278850f0e22398c7bc800706ee03dc1cd863f09e2143c3888edb0e1e030c0b08141012a1c7438f86031352273c7a68a508187001c1bb80f7073618fc25884f10a1e1c5439687111cc63b6c05b892d0f3e1e8c4b18141012a0eb42e480c905be397c38e84c3124217d44a7853b0c06181c7a6859d1296176c38f89bf07fe167c26d903f02ca058c06080c30d2205a424740fda39a143a003c37702820b440ba80f709e2143c88687111cc6130c38a872d0e361ab438e86130c1e1c3c3fd80c513520b7c2588fb701fa0f4c4fd8147028a45fc00385c5083a17da168c37702821c7405b89608387143c38789a913fd0176177805c81ef0ddc07b81c305a221bc0408f0b0e1e248c43d42d1816e3c2c41141c381ee0ddc43c8eec831f0eb465940f781ee0ddc0c781411e161c5c38e83850722180c0e1863f13423d344f4842913c9070e1bb910d1e1627ea0c7c37702820d540d083ad06ee03dc04087111db614dc28b40f786ee03dc05b81410e3a183c49640f783420d5453a87e506ee02dc27889610282131473187050e221d240c78fe31ec203da0c7c50b128d03ee0d08a7481ef259490a8924816f00bc798804b10d61aa405b84b10b6613c428687111cc603dc0c78f79009605ac07d84ff2465063e0c784831e3903de0178f31016e12c42d984f10a1a1c44731870f0df23de407b418fa22e070a07dc0b71e62012c43586a9018200bc62289bf142102de0258f3110d600bc7b088408097012c798802f144a3cc4025802f016e26f43888e631ef228ba066ced71e56) (ReplayFast.packedGroup 6 0x2b6c38882231cc637e486084c4847f0594003852f0a3e1854295801d00c60e847098253047e35920e2c451000f001c3c380070c5905ee0b2878c800f00240318165000e1fcc1cb87f108f20ddc297851f0c2a00440108143038a3de40a08705178a05ec3a482670ca5059620b802f07ee0ef40b284510f2e3f0c3e84165882e0fdc1de800900c602540b2855f006a14ac293851f09661f642de90870afe1f4c2d3809b16b5105e1fb83bd0022008400e80170f221e0c3b78787082e18b60ce8774882f308c3ae878b0ef210844e885c5090e04444f943f787ee002400e852b073618fc32a43f788a20ef40088021003a005c05b87910f0602dc3c591d50ef10ef6337886f082e0fdc882877d0042005c008801d0f061e1c04087150e5a00d427587790f160fd4297851f05ba12943ba83bd1f36171430d80c10906035c2fa860f0c5a1114710466f882e1e1c0108017002200743c1886f0ef2020438d86e10ede480c3c5441790de00bc20b4655847e0ebc53d44278012109c03146518eba00bc3b2464784ca3302320c3e31c610e661cc86e28c730254036463396460a6614c80628c5b181c31645ff8bfe2f6c69d82531b6518b63ae90810f0d181e3bc82f10eb90a6e14d8bb700c5180626383a923f50f3626383a90799108e9218c1e85ef13ac179c50f0e361b8417882f70f5d02461c58ddc80c7018c179860100c600bc048886f05e6267c031802f01220bcc1d681ad1ec60bcc031802f0122068441e89c7139618843f082f300c600bc21146018e320fcc38182f380c600bc04880b7033a246c1798063005e02440ce86010e32243c77189a48c0300bc048870d0e1e3bfc4378acb13490bce031802f012206744d040639162018c25588ac80c7181c031887f243208e2031c06303362732031c8b311620bcc454819d0346180404887710c5a1c644b78063116d18b645888a9033a0bcc0d1862d1f2622da316c807116222a40ce809105b61804040871b0dc20e9c51c82f799320f42179c8a905e622c440389cd10fe0bdc456406389ea018a303c8b71ec222a2302d2051cb619f2300c377012200bc4574545859a15142b045ff97b6091412f8d5e8bbb49442ee8cf904a632ba2eec24b04ca357a2edc3b923a1175e507802f11d116b64bf88971226260c255923a8b3f307c1918c688b33244c017887c8b0348bc6db8e410be238e213cc279135d15c61a2835d068515be28a8d9d1b4e17846d445158a2a17ac2f28dae8a2b14546cf45619c5a17a42f78e3c8a8b179c2f88e348a6f28545674535816e01b228bc34b069a228a282cf7f23510fc646b83ab11050e7e1288d42873318cc1228afe86fb307c9238243188506764b6805d86aa017207dc0fb04ae099462840fb981e097c60d405d833a03ec02e41f584d236ca0cfc391036a30520cec05d033a0be40c7419d80ba06741aa80090342060c0cf83ad0b0a31a463a8c85183e07dc48c405d92da0fc41a983ad00ba0e64101834480bb3cc41f8835306fa0e6c04a805d06ee183c38e839f03e90fc600482ff07310e7e64c860087330d547b5837d812a067440b819d1e62223c48688e305ef486c8f042c995e22bd412b8aea833b25b402dc05b06aa0ddc3258007075a186430881a109de00241f782f90306067202dcf310012192c00382c910fe201c02d82f39ec222da164c37701021c447799214855f08ec1e4418f8342063a11ec2551a7508ee1b28cc68277182c09d405f8a6a41dc02f41ff99e638341318b5c833b16140ce8cfd1bf207dc72141e3865632320cec8a71146207c44c413f983e32241338b04827718bc76f40f78c1e265a076c1e321ba20da004c3990011037e16c894281b3248c8f1400980120bdc11d856080af085442e886510bd0026004819d01ed002609f80091f320e7c11d863f075a004c02b805d012a256c5328873055e036402c834480bb2234481890b102a26a4387921711c1015e11d8009027e0eb47cc805d00ae025409d82f301be08f448b85c90aee0d3c0ff40df904215c4418405780ba08ec004813f1f32025443b80df05e62654941834f00ae12ec6f440df801208ec7b5405d801204fc1d6863f073e017431080ed1116204c2e483ab018a18b416f867b02be1d4c1bf86d301bd03b6004813f075a017407686211f3247f438986f302760bcc94185450ade180c2bb86248277002411d8f6b027d03b640189230e1e02041bb405d80123e6440c8891120e0b7c06284b123fa1c4c38d86f30d5a3ce40048f99103208ec1d682df15ba05941cf80ed00ba180c1799177114d03b60048f99103208ec1d682df02ca0e7c09d854500bb206444880c5208a03b41a788a71a2616b402e40ed9aea35dc5bf80ed1eba35f20e1c815016e21ca09fc13f038603dc0ce892a8387070c0b0813f059221142c089f48387230409fc095027e03dc0ce8880827f0254164800910124a0c4638b9d117903de79880f7001208ec53a40f781ee04fc49540f79e6203dc1be813f03860fc404a888c87e30024258839f07e20eb429b43f18b9218842bb8f8f069e145a0e1c0f706fa04fc4968621096200241cf85c904721c3c38a8eff0e5a3ccc7c781c281ef04fc00480f71f32025444840f7827e002407b886f12c503de09f823b00120e7c49883f101ee0bcc2bb863919090df6004839f0476)) (q (ReplayFast.packedGroup 6 0x1ac01a805d015202bc746800901da003c031816d036a02141b28b3e8313068401a81d91d1a463a05cc1d90b0900d60ec8585006a076400484dd01da056c0d080b880b30e4402c4069833e01660ec80690af2238201ac1d901da0024031805906aa068401a40598012018c0ec80590b0a32a41b981e703b203b4004805900c60dcc00d8ca90a1207840c4814f177a105c18c85531cde32c201ad0dd006903b60ec80091866063c07644278012018c1cb8638882f303465a4415801234d403143f786ee18444624085800e053c04243d787260e1c46a4151926a00bc443414da27e281c24c8a16827300bc20a8983130210a44bf40f781ee0abc1d0828d17d6410c69840f7855e0e841468287070a04e41eb8151029a186411a8837198e0d747648e550b5a00bc1fb80f7113d10561c2802f082a260a1ebc3d70a4a45c220ac02f01c61c5c48943f7870a21f445388a50dfa22821ebc3d71c9e0abc1d0828d2082331a1ebc007055e0e8400783d7055e152c1d0828d0a02410466383671d090fd6676832b1c75078e63481e3183d0f5e2d785690ae10ef61c28638855f002427b904100ba0ef41578cc706ce0da475542af877a0e2400482af00c50ef61c4800900c63a64455900319ee0ddc20a83bd048e2d8c3ac8b50877b35945e784bf1aa10e2600484f707c641041c48e9919ee0ef21e2cd0b18e90ef60fd83768713002427b9041070a331c5f581391c9e06744b6837700da241c4828507120507c667e824d16c507a65ae8cf3049a356a064c1f10ed607a4064437d874600241be806286230c44125886c8623337c1288b1680f301e466f8b1704d233e203cc31100f2383a188c26506210df61be8351983e092c621431184c62d7a187c32118cd09b6136830f062611745e5430f986a2c7a136cae5049209541898b2a80bb002402e8063073609b216acb21061e0c4c16a4195832a0c446de83211be50c460ca832d0626374a187cd6d1676091c69e405d80ba2dbc64440bb980a0c4c6ea405d80ba2dbc1c2800907c202ec6098df5061e30148068e512422392428e8e3f062a188c6ea8e4f1ec206740368902861f0024031832d062639246ea8c6106ca0a3c5af40bb8736002435b80bb00c50bae004806304aa09841c48d3a85ab2b945e6419598062f8418a8be680bb2dbc0048063073601740ca826d8d6e02ee0ce80ba832b00240318cf9080a36cc1218d5f06ca2f0c136905e8177169c2d289ea80bb2dbc18782eb07c60f5c004806301760044082819522560024031805d05aa0afa187c3d7059a00240318e1b1b16338412783651a9901764be805d1e9102ee5b7800901760042175c00905f202ec5b78010854f0024031864116110a566509107167d09b618e8fa117b1099e1f0877e847f0f7c66341cf9ae211d461f835116820c7c58641cd9a8637d412a8b428353009463e401f849a3352007c1a9001e1f2c0d4800f003e1ddc78587c2838b310c60f824d160906a600f802f0f121e041a68ed90c4206a43c741b7983e317c18f8c8c83633bdc8fe41a98bb61dca04ec76d0ead007e007809c803b06bc0d59151201e018a00dc295193e018a007c01d0736007c1d6800f0012018c29685210b76006a00fc00f0012018c29685210b76006c1aa9274803706bc0d587bd0b4a0a9a007c007003a002403185310a5a06ac00f800f003614840d883d707be07343de85bb0b4a37546fa831119f1007682281af035606c40db83d903520074191830f199506de0048063035e06ac65241a98012018c0d781ab0362337c6e28ca506220f646ee417b9f02018a0b2c519209904a600381af18c903fe6c08d43049237d202cd05b037a010c3194035839e04a40db8059017a327c22f812e804300241ac82f905d601bc00a802115fa44c4728402184664844115401d8012018c66a8ddd0496350a00bc39100d900460048063084e0f8c09f400782ca001c00887cf0f9a1f1430480ff0f8214bc28f86150a5616e47914011838a00bc07f80110b8a005c3be82dd1f62104a00bc02f02f5004601781650f1a27cc243800702ca147c07f852b0b7208fc2978615006a149c00880d7022215fc2108e6d0c121e6a008c165038a06a411f851f01fe14ac2dc802f0a5e18540088021003a005c3c189f3184a121c248850d0e1e3bfc3048e490b46031c78e87dc847f03fc0b283f50a56147c3f587fd0fb616e42d18e2707f61f5207fc1c5000e08fc07f87791e161f1207fc0070a5603fc2ce81c5035200d4293802f04ce12cc24383c50ba9099e11f86070cea1dea11fc78b005e1f320d4c16509d613bc3f640ff887a03fc0d481c5000e059401780e30f9e18243e641a982ca0044010801d002e1e343c586090f0503fe0038165038a14bc28f86151c9208fc0d480ff1b72181c05b81a3191903fe00381650a5e147c30a8e49047e06a412083f51c56150421e81c504ce359407f8303050a09fc0ec8b6319fa01dc54541a9806a0fd4259919c81ff3594166824107ea38ac72485270ca20c0c0ec80ff0502371c10c8b631c862b6c0d48a6a81ff0fd471585270a3e0a6c67e808d0f521b1c25689a70afe1c6c72186ad01fd099e00381650a5e147c30a8e49047e09041fa8e2b087a071401a852704da09ac1378cfd08d6483c24884b309d20c0c2bf81d91c861ea4363841d134e) (ReplayFast.packedGroup 6 0x1bc17391a1157e360436f8a49021e046c78a84ed17162d0c8f08400879700bc1c2890b12120ea426391eb06350dee167802f070a3d847ee837b12150d2e451834b07990ece7b082ce86f70e941d9862f06f63bf2167c02f07820e14220831b0892230c1a6846f099a0e941678503079511be1a683c1089200bc76c88be888300bc4628fdd118510c61a681b085c30e1417043b389de0eca1e6c02f070a0f344854403805e23821cac53f08dd0dee28885e32515079e1d39004832f155c127410785ba2332025c37b0ae1000e4aa85d90042041c017804b1456065c0d68003072a38420cbc5c50b8e255c50b4107820e17144ab891e8323155c31d41078042041c48388d712aa0b742ec88f91b6e127471c81271915041e00180210322234408381971199041e25980d7020e44920cbc4ef0c5e1274286870f1dfe3fbc33c80c11f710646001802102d6065c27784a70e1e142c0cd8191013f030406b809e832f23441d382dd032e0edc46041978332100c0cb409f91ba2bb446d4003813e008432a88d5121a0b742e48003016202bc0f382999852121a0f3cdb709d2046c7d44003813e008432a890d0b92041c5b08003043a384413482511c8e22ac6b14003921a23542e48b6105ba36dc072843d050609ac0018e470d42358a083c9550bb1027e04f866f03ce09fc2b48107005e0b742ec891f1b6d027e083802f0cde039421e82e70a7e0a6431f85d312aa15bc69d8b391b3609540198077220a36cc04f8431089a114429886a51b4a2f642208db88adf14fc072883b097e176448f8b611ac638a47208ad900ee3bd214cc1070b8200f41c3800083cf07dc05885d5053211c40ff8e86820f008408381e711a1041e010810709aa02dc4aa88cd093a15ba2e9c5a72006360a083c4ff0042075429f8677090e400c28c851b0aa21bbc2e981068cef02dc4e488d311ae27b44668fd1093a1d5478a89a7119d19be0ea808b220915be2b788d1119a23244f690a1134d15162a288f30932237a2a2c4ab093a236a16bd1e50bf1041e0b58cdb0a8a041c16b456f919e012c50f456181ba00bc48f45458ade15142f685608cab00bc05b8a2888cf14fc233403591a6235401a88d68ca32cf4574832116c519065ec8d73064236e2120cee91a4506d612081b4816b090405a41b3848206ca042c241010918ee1208e9e80c709043574007800e018a240c48100c5004e00980628013002403144a9848212a231cc24122d918b61208f7089bb090426e40f1848203c2029c24100a501ee120807a89ef090427b461584823942306c24120e518261208fd883130624031460794b2018a2edc2411cf9175681880628b8709047de45c184822c9a2dfc241185916f61208d668b770904597447b848211ea05ec241017916de1208d008b6b090469645af84823a4a2d6c2411df1169e1208c608b13090474b457184823baa080c241020115a68d380628abf09047c2453384823c62298c241190514be12089ac8a5b09042c4452b8482476a293c2411e6914861208b6c8a3f090490e450784823b02280c241112513d61208ea889d3090464044c584823fb225fc24112cd12b6120907a890f090448e4479a49e018a045c241011511d6120900a88bb090489e445184824562213c2412031105e120911487ef090487643d584823f321dec2410b850e86120906e873b090430643898482416a1bfc24120190dce1208ecc86ab0904740433d8482394a146c28d00c50a0e1418062837306e40314287850e018a13fc27f00c50a2e145806286370e7403142818502018a142c28500c509f613e8062816702cc031427b84f6018a13bc27700c509ce139806284d709ac031427184e2018a137c26f00c506fe12081be837b09040de42fd84820bf217fc24105fd0c6612085be85eb09042e0429d853a018a14bc29700c50b8e2da8062837706ec03142938526018a127c2410b75087612083a083ff0bd403140ad815a018a0fbc5b700c5079e00b81d5a506018a058c0b100c506d62b28fd8816b014c05a816d00fe0dfa0d9c1171ee106865618aab04a229ca0cfc00907360872042ce7320b641cc04241639c0a335c12d8d8681f703ec6378c1504b63122035c59700d5001e0038162831f001c48a4189800e16ba069c00701a5060e003863a82db001c0b640b9800e3962035c0070a65008e003802280d30f7c1c4405b97d246cc127833c806b13d43a84021806a0be40c7802080b3005c4814035834200d40048063072231cc1cd805a806b00d402c405b9dc6016c04a8035084e264a02dcee3006a2294450805b11290166450819d112900d6034806b000202e401a800900b2018a01ac03503b200240318183031241cc6794189836609948448e3f0b22076a0c1c1d90012018c5ae826904c638fc82d8cf280d301ac01a81d9034200240318117253201a42c281fe81db0e5c520406b834200d41ef800903b2060c03581d90b0a0c6c07681f703f22afa076cf7d19a901ae01a83df00d60e6c1c4406b806a045c00481a107be07640c18010806b00d41cd818901da00d4035800909ee410403181d920b60ef41aa81b507ee33f20c4c0ed006a0f54764406b8012018c0358405034203b41aa8035001202e40ec80631a5a4a640df851903aa0b8c55e8d0f03da36b2042c471222901ae00381d90312))) (q (q (ReplayFast.packedGroup 6 0xdf41cd84de85772974474809910250176004805d01e205c405e82bb07ba2c0215dc0090602131407880bd16522d8415d8b4a8603155c07880bd00120f24004855701e205c405e83e306210bd648580b714c903c62c88171017a002407883e107361da41f182f50aae0c7a078c0f1017a427420a859100120c64437908d0aa6152c84e85af02e202f41f290bb0a620c044338ecb096e015c5ac4301893612841318cd519fa0be63118cf281e316440b880bd00120be42ab854b0aa603c41be839b082a0f9485d81270a62126c250848904c605f467642f9a11a0022078c37d02e20e6c2a58557017a0024298841521760be4090812701e212240be853706010df618c8008863f08ec69a41bf96062bac18f8af282e3002418c81710012427402e80bd1a6a06fc02e80090a6205c4437909d017a42ec17c861506f906fe00481710b22423402e909d084e0f640df83ec87b3154c1d681bd00320c342b28bbe86fb015c25b851a817f351405f8d8682e3002402e80bd1602002402e8319017a41f40cf82f902e22c1205ed0031fee00241ec855b00124a4408d80bd06f90f662ad8ca483a70dcc24540bd817a0024801855b199d02f600485af252202f41ec83e505f23fdc0e9845a86fb0df41f5455b8ab603da233c45d08cd018e2a990410bf63aac03145cf8c7e02d2076c5cf096212bc07688de8b9f173c2558875072e204a30acc29098918164a888691049180620e8a6b005a36c21cac08b0a2e0e522e9cc3b18da092c60b45cf90c20e5c406413d827a173c1298265194d173e6aa824b19d1171e5aa82511aa906fe0df80088ab7008494845318632163c41a855321190dc6045837087b716442ab82f486ff094c5af431186222ca20dfc02105fd06f62c8837e826f039409b400d837a06fc00683da89bf137c65245298c2a147472745178bb6002c91041f59b2207d459c435186a231ca26fc5ff20062c02249cc731912099460f442b8856124c1d280d10a2e061c39b84cb1fc1121639387310df23c5424284cf0a15100e24b91ff21651006126852887e30b241f841a7869a069a153c2a705350f5e1c883d687cf13d407b406b835e01aa1e0cb09052d0dfe0d2800885272c0414942d581a2173c302429d961e0a72059c0b305a90d062018a0883d73d844ef4129805e07aa02ac05502510b560dc829c85930f041d283a7088d0a3e6cf8265196d09b613682c904ba0f9a136c2c91892098c6074035806a233a104c0b7112d05b6113810b0605057e0b68380808318640af80410692169c1c2837f0c0619847cf82d5051e08241cd81a704c2234c49d81610e6628820afc0410b4e0dfc2ad859d02be3e7c136428f86ca0d241af8340841311d4005836500820d24256837f051e08241de8400851f0d94020835f069a0d241c2833f073615bc45c89271dba2762130c8d3016e289a0afc3650082169c1bf815f04c2012a0afc3490741012e59e831315d101060af821d0a62169c020865b0cc6012c6d985a70a62010432d866300962ce412a8d3b0082196c331808b09cd012e1478365051e0d7c025428f86c209841474361965209245af415f82be0f842d3853104632c14644826118a9057e2d3853104610106020866109ee44ba020c47509be138c02085a7095a180c1b58b2106ae0dac02e816b02be0d8476490650b8e0b3c0c582cf070a1ccc45c45c7a18a111a035c56700d514c633086170a6115be4ed80b71171151642a80b7101514e66c185be8a3731b457d8263182d04ee004813b1ec2146c45c413b827644342d9413b870a234c09d88d68a37002405b892702c2266c4ec451781c21c3c82a45038242045414b44e9805e0b3c44044258a7231a2200c401084a35ec6b6831317a9109621284e906262f5c2ef8bd289d335e42ef8d7c884b35bc2ef8d6a880310042f185ed17fa37341898dec880337ac200831317f6179c60044019b96179c6e842b985722dec1508b8685cf140c173802f130e244c52589888557340c1558d60867705541e542b79a7236d415b8d0c863b366c20c8da4851b198404e4287a1a6393213dccaf179e0cd46b2419386ce0d740c940f789d203dc13d828d050e145c2008425063a2f3c15082a5053e0a8c5f88c0717920cec5b44425850e0a34274840101ee09ec65782a1054a0a7c151917919f6327419d8b78863b0a1c14684e9080203dc13d831d1a7e0a84152829f054645e46eb8d1117120cee19d84248a2f145c33090428a2f145c0ac80f68a2f13a414683ca827304e428140ef81de19645dc451198860a8462a450390fa0b3c44b44e982a603da253ccc11b720c7c6b9446f99f6375c18f8e4a88b70f1462140f7863603da220c45b0e8110065a38bd886f7052c0db409d813a332c1bd8dd8879b387c670833517e10f2e6a48c1e876733b471d833517f10dee19a8be486970b3c46842e7922e0b3c4c140e3870a1c5c071414d829a00bc2a241db829a0b3c17381db09322512173c4ab093a25020edc94d059e285a012c285004a076c1b2851b090e108a170c02f0a2d0b3e17082cf005e0e147b0863d120d0b8601782e707660d2c1bd83b307960c6c173802f070a180445382e10dbe3c540408900879700bc1e0838503ca180448642e7859e3d84167835703b20dec0bf802f07820e141e5834d0c0231a448681a30636) (ReplayFast.packedGroup 6 0xf046a88b97057a0ad471490cf1a41055e0ab82e685d7390c1968bfe85cf20ec5d6808d007a0aec07b85b28577117411e42879c560cb45f9427995ce2ba2139c0ef167e3d0c809423d81de0b4c6d9823d1671091e23f8651048e1902031c66100c503be077831b01de002430c827284cf17bc62a42598b9a390471f85e31b5906fe018828681df06fc07784f504e503be0df80ef047f0f7c0e7c39b055d06fe0778365037e09cc15d823e837f022c1b6836b037e198c27341bf843a0e6c07783e307be0d9421281a588ea002c0d240ef839e03bc27a81cf008206fc20241cf81de09ca0dfc0ef04e640dc13c40ef81de3fdc07781cf037e0abc07741cf8cca198478f41bf81de0f840e7845107360d9430c80ab134609640df41cf86b20d94077838907c2108a077c0ef00821014077839b0c2e09e2077c2bb06ca03bc13381ce81df0aec1b28361175e0f8407742bb84e6002415d84b705d60f5417342eb873602ac73642e784e60aec1f083df00120bac2da82e685d709cc1ac82ba85cf002421a8230857709cc004839b06be0aec17583ee857709cc1b283e3061e09cc173800884e70aec1b2833d061e0dec1738272867b0dec13982bb067a14141698c54867b0dec139836506be0b4c3208e77042e0d1a15dc37b04e60aec173c33d05cd0aee1bd82730a2e17541a5808d0a7e0dac1b2835f05a6190426e8e77067e0aec093810f1842239c0cc83b485770dec1b2827306960b4c3208e7706be137419f85d5109e0e142fd88630576149c87a45d586f609cc10e834b011a0dec139839589fe0e521a5c37b06da0d941a585d51b06400c328434b86960dea2eac37b06ca4184328437b86ca02761bd809c8b9b452c6d985df0bda36da023c047188d171e6c3899d1b19137610b84dc895301fc25445538aa6093a0d2c6170349093e2c8824e876b0a3c2938a9683eb0b4c0fa4253876a171c1348253164913ee27d82568b67322464285ed18a90dee1bd8cc68afb068c1e54565806601dc5f184451899158e332858c8a8f34cc1298d868a7734cc1288b328627229405b8992861f0c3c29d8bb90626317229dc315065a2ec21a5c21d04e5082e1a58308832b14ec10540258c1a169c10b802503290a3e017828e8a8b07b4028860089f7005c2934257802e038c1678309111a111c7dd817881c713ec4694017870a00bc00b80e304ad141610b852a88f3046416788c8861f315c1878bb285cf15940d242b3805a107402886c923b90aae15585eb0bca33d2155cce90bbe33aa0a1c11b057d005618d801481930b841044015855603dc23c8619198e04d41b2835d002a23fc0a1829700760124159928703fe0b9c86c80c8856703dc6638365052e0d7400483850a0a14d43ce8eb5019215141598caf06563592159c54719c20acc64e4547865634ac1598e1e8a8b37e466a8d43168635742a3840085cf00240ff82e68a0b068c0f144798c8a116c30c8cc688b70d7434142ab97d6153407b8d311cfe198c23c42a585560a9414f8d28825704ac017845a81c7038c0b0850489f7233c27d88d6834f149c0d3828e8a4f069c45c44fb9f762342261c8d1097b04ec46a43fb944e04ec0f2428f851e095a1ecc5b311f90a562d988be82e30d24359832d062a2f7a008c21d02e20bac1fd83d907c234c414a83fb05d600441b0c07f04770084304417186c208ec17583fb07b20d9410e83c10042157c757896d033a0ba40b84361843a0d8417583fb07b20d94651436187b208741f083a084770bac10e83e1047608741f082eb07f60f646568b2d06562cfa175c3d907f6087425e836107c2010405582eb1c9112f610e84bd01570ddc05586110c1e025448444bd890e0f64020855107f639b41b98e49008236e41248d6486c30f641fd84bd06c22ce225ec21d07c20f64020836516c62d0c18a8b3c896f087c29343fb843a0f84157437d896e11fa147c3850b66058438b8f5b144d095e49c893b11063c2c0bc420b883a158c1be857c83e31074719412b825620620bac983005e228204bc09709f612f47c583fb0415058e2ea81f708e10196002923c805700ac03290be81e307c46b240cf82c60a3c12f825719d1032e408885501021c4473184eb10b61d84078880b0a8a050440e81750e3a130c019861302c2020438780e109d60eac8df8ee5200e1d1c06780cb0c6e18d42e689f085ab0eac16a45fb909e202c04c88ca8b5f33b41318b58873f0e7c250455b9bea09a45a1453783f2078455242098412260a298c53511a248dc465451b8c42189a25bc65104aa3924190cdd50642301223fcd3f179e0c846b2445b8256216a1a3c34706b5105667d8d63049a2d821f6cc9b19de07b454e43d987c608721bec41d0e421c8c373869d14d602640e4431f84a2310a188ce490c4638fa180c11f25210b0637d847e83cf1c3c82941ad90360b3c420412b835a0b04180812b03ce0e6c42441e7835a079c1608841025702dc1c2819d02561c5c4084301858218bc77888108583079c0d6880b033a20220f3c1ad005e079c40b87a71029079e0d6802f070a0c6c0f38814835b19cc0b8c1ad102503c63b3875b005e1d8c0ce875e817b14fc13f405d80120c640b8830107ba017400480bd01e20f8c188825120fa35342ab819f098a080c6b182c11a090c4600480711eda41f2180c0f10012)) (q (ReplayFast.packedGroup 6 0x10400780430b86121c28e80850b7a0044077835d061a059c7b082bf002e046c1f8906481ef03cc00a80410b4e003c02185c3090e14742de80ef08fe35945e7835d061a0cb40b38f6104ad0106042801101de0102079c00f0b7d021600780150522005410e866120060044077828d06ba0f34042810302360ae2042c015043a400c33083ca801f005410e863f001e021480180f313820a32079c00f010a005410e8011015e18fc0998eaa810b00440078015043a18fc0778d830b4e01060a181dc801f005410e863f002203bc020805b0cc2021400780f3198e116c07140f382a60212007c4ff0c7e003c4e48049031d038e00a80ef0bb2158420a40858082005410e80ef00b6198427f863f051a0d9c273842f089a05341d94041802a087400880ef0a7e272402080850cc211ac05cc127057d0216008801501e6087427f80850406085c31f866708a2038c1ae80b881e73dbc00140e380220c3c09381db019305c46f440b9802a00447648003068a13ea020c011002a087429f89c90c7e00f411e80410576114402c836706ba1104764812d000643fa02cc0ef048d005601080118022005402c800907c60f841cd82af0479016600a8385034603cc29a805901c600540d1805904c203dc10e863f02d60e1407985350256004407783490a4e0d3c1db8f9b0af603241c180c11a2602e41698530817303bc00780b880b3016407b821d0c7e00540d1816b070a03cc29a812b002203bc00782e501fe053c1a4852705c20edc7cd857b1a260e0c060923711d602e627f80b900b63e7c333414f81fe03cc09580f705ca01641c290f507b103fe079812b00b20e14218405981ee00540d1838501e614d4095805911a2241c1a691210c421b743798f5511f503de18d8385002a068c0798535025603dc4688903120a3bec48340f7870a00540d180f30a6a04ac25e80ff069a03da07fc015070a068c0798535097a04ac1c281b081ef0bd449481e481e700547b781a281e3080471f40bd817a03bc13f82551aa212fc6ad92250dae1a7c20e81d9040607246824077807a03bc555825515ad01a621e8600802b004401e80ef160a310c549801500ee039c0798b7518aa01a40e28c1f01ee32245f186cf0d8620bc5d591ab1d6a3212034c011160a00f4549801500ee03cc62a806904fd01de0958f3f1ec206b2034c011002a03bc10e9297057e14fc25f89c50cc2114410b81fb25360f6200ac0ef00120e6c94b8069057d004607f801101e2005401e807702ba108c1a4819306ba3b2430c8257063501de0da807681ff0044078801501de03fc142814f06ba144463a414f802203c400a81b681ff0044078821d0abe4a4431f8d8308a6441482c857c81e30a2c2d39003043a4a44031c63f1b05005600a806300ef0c6c30c401580c60a1400881a300ee056400a40ab807a2a7c53f833515b5005601e8015106e08d40ab831324ca0f4a03bc31b00c706d4031815917d5018e0089291043a06d40d1816b0abe018c0ee81590c7e34c457b8eaf06ba0d140e08f9a8023002403b839b002101de004855f20b2002407782bf200642ac1ef81ce807b02ac03b80f1002a00f407f814901ee0a142d940ff80ee03c469880ff015603c401e82851b0203bc6a1835d0542377a07fc07701e234c401e80ab050a03bc07f8caf19820d7466840ff807a02ac142832917b203bc5e7807701e234c41ae82a117e102ae03b803d015603fc0ee8117043a06cc31f85ac81ff01dc01e80ff022e04540e740ff807a06d403b80ab01e20f9c5f54077807a03c4077828b1076400c07f803d0516400c41d85a704222eb4077832d029e01dc2f682491ab501de01e900310760a2c2d380ab01e22f6403b83a0829f00f414590031076169c108832d062a02ac6028dd500ef08741b48538807b03c403b80ef1652078c41d803d16720a7c58d820722762d8c0a7827883c701dc0788b43162e0ca4574814f82922c12055c0f100ee03bc0558b4303c62c5c153832b029e2d8a0f1c0ab001220ec01e82ba815700240f185a71076400c108839b015508460778d651c9209246dc41e383c603bc00481dd07c60afa0f1c0f103c62fac47f8cc683c703c40a7c661055d03c60789199029e00241ef83e1039d07760778b3f04e6330a0e7c0ef02e7310c60f824318a9053e0b9835b01e205548cc814f01de310c2118339066e0f120b9c15501de088c108821281e301dc0aa8b0480ef01dc18d861901e1055e00480c905c20d3c1fd40f182ae03c40a7833a81e3055c5f5814903c5028607780f080ef055c077808d00b60f2403b81730446073c1f380a117d609340a48c1e839f02340ab80ef079201dc02d81730446073a0b9c23f138901de0b98157011a03bc03b83c9049a048460f407782e601dc0ab808d01de03dc14b810b17460af472390cf056a349a0b9c07702ae02340778d5f01ee0f2409081c4814303bc6578d6504f60cac0a78d4280ef055c04680ef0b3a0f04085812505ce01dc6578b7b1ab21e4c2f08d63219e34140f081dd1ab6350c2a78567192d01de0ab80ef011a16741e0805b024a140c03b844318fd01de03b815701de02342ce805b02e6055c077808d0b3a016c28180e5014200c460f42e782ae03bc046859d0782042c02d850305ce03bc046859d00b603942b28c4285cf055c077808d0b3a) (ReplayFast.packedGroup 6 0x24076843507ba19240cb82be81db010c1468008816b0b4c59c40958016002405a80ed012a4a4205ac043035602d41488649032d03b600487e90b6e064a04ac0950012010c1ce81ab016a3fcc32282990011025621a80430356002405a82910c8a176412c821900e2002425c80ed049901a61cb891e802f181452a8ba4801f08d41348e26801b067402c400b801600248348071097e14fc006819f04060764004814b046e094400b81a1028604ec58d805d00a201a2006c3770016002483480710a7e01640ce8095001e4504006814b04a223143088b62801f0024005800f08a2144c10b8517032e070430b83dd04bd003e005800920d201c425f853f002e003a001c0030b8d0a6e00184a8852f000c2a34293800647ba048c0030121094e0018252817f000c05f41638006058a136c00304d902ce00180b28523000c2e7413d800604f20afc00302bd0a3e0018f50851b000c2e0428b800614ba067c003019d068600181a0816b000c05a401d80060072003c003000d033600180cc850f000c24040138006004a142c003093500de001803684ff000c580427b800618ca13cc003162909ce00184e484bf000c925425b80060a7212bc00313c5095600191de849b000c899424b80064242124c0031621091e00189b28487000c149423f8006346211ec0030cd508ee0018dfe846b000c70042238006361210ec0030cd9084e0018b8c8423000c703420b80063632100c0031c1507ee001829a83eb000c5f741ed8006380a0f4c0031b1107960018d8e83c7000c66e41dd8006361a0edc0031a2d073e0018ab0839b000c5c741c980060e020e0c00306f106f60018d46836b000c1f541b3800638220d8c0031c1906b60018e128327000c1f4400b800600240c9845d001606f426f41a784b6038a0ccc00309bd06560018c728327000c0fa800882e3000c2ff800882cf097c323415d9ab209445ac41578c4635920a7c3e501e3000c1a8407d940e02dc464402d800603c403e81d520fa329408f80ab005a0e1c1c888d109562322078c0f100fa1ad2090c0030ba5006e001829308be006a03ec00309fe075431f812120fa3c7c2d8807d0006186c11d85fc8243000c2ee81d481e302840ea400180060002016c003005a000202fc00320f900b608b812100bd007e0018df0801f052c004800f1cee007a007c19f0012003c29583e509ae00b47d788a4805b00b41348b5d14e607b458d402d95ae38fc0f68d26801f00242ad800f098209a40788ad6801f00240168269095a003a0a5c00903b2086c101814b005a09a456b8e271c7e349c028860101320aca016cb5116be2d745398b1b0a8210740168c768297002402e8557087a052c1ca824e8297000c0d08d511a0a151409d414396a209446a8413b9ab609445ae4139826604e420d8aab048a2af209ccd9b048a3542099cda5048a3562038c00300e104ae0018d9081ff000c66f40fb8776066207bc0311f4503ce01788de81df00bc46c40e38006383a064c02f1ec2202205ec0031a6902ee65b83171ad102ae0018ced1c12092c6ac40a18006329203cc0030bba0dcc03c409b800633c2043c0030731021600185fe80ef000c334405b8006124a02cc39107262412025c0030bb9010600180fa807b33ec1328e46804b000c03c401f9abe09a4594401784a20dfa00ac00303e9004615282b6801f2b5c7138e3f16be349c18881948007000c008838f002d000e00a801f004a005c007816b063600449438cab250a18641ae8363123e003c001827f0bb211ba001c0170022129c6db8003010d009600a800f00120b7445c401f802e21ac0084017801e0c6c0078009002a016400b8883041607443d384471ec213a200bc00f00120054167831b098500560078009005e00541c291b900d9005600a870d0e22398c7bc802f001e04ec004831b14450056007802f00120c6c1fd400f802a08740078025002e00f4020801f0096198422880a1198e0cac1b38b170ac6141c17c8059005e026c5084059911a0b3c469404b8082005c01280ef00b608f4295820323e20d0c00a8017004a010400f803d034d010600b802501de010400b814b004a03bc22881c4807b00440cd8015002e009400880ef070a3cfc79385350a4e007c655803d0083016c282823c807b005c012845101c5007e07781cd1686350c228801e802f005c0208017004a003c077803d0b1e42342ab81c4807b0054025821d06ce197200bc01500960d741b38025001e087431f801101de00f402c83c920ca197415d800b0d0610ec655801707e1016600a821d007a1984008800f009601640558127076603bc012863f0cca0d9c273858f0a0e07a420f810f06ba109c0b3828f08f1016610e866506ce155c2c6908c807b00540258025001e0044072803d01de016c11e853f097e043c0938c211f3e239c24f8059001a3d847cd825702720804175405981de016c11e84bf0a7e076410b81cd050e2dcc175404b804a003c00a821d0c7e004407280ef010a016402d823d01922dc410b81cd009601dc05e80ba819303bc1be40598cca1984146841700b2155c10b810f024e1314846858f091605f40644085804a005410e863f00821994330828d082e016410b830e808303bc15f40258022021407980410b4e03dc07f812b02360092095c6410422092419040ff802a)))) (q (q (q (ReplayFast.packedGroup 6 0xe445a807c80f300e48c582a10392066c482807903a1001e0dd80068143028405380cc834b069456242c38fc62a4a133cc5518fe17c4642422d8ace12320dac881005e06d2109cc7f04ce32220a5c22d0295076e10982110586076a167c1d1072e070a164c0590001082e10580e2858329e45cb841d173d0afe6ca841d1b390af607280a280b7016c12440dd923e00bc06e42b9843a00bc47942b59fee00b2105c2b5041617b410041e9839e0ae40f440d381a6032215dc2bb0bde178410542bb83ba178c10842b9883a088a15bc1dd03d2106411142b58bc6177c0f442b3846a126403e42af883a01f2153c07b048508de12d914d0485032e141846a819300e406480cb069a00bc40c862110263b6440840c99ec2032411b41878b4a061a01ac4a300f90026004803483d700240f542a58012149a065c009019505b6004816c8543002418241518012054214ec0090611041e0048106853700242eb429980120fc2149c009088d0a4600489ec83af00240eb41d18012074206ec00901b9068e00481a2851f0024181428b80122782142c0090f6909b600487b084c300243d9425f8012284a12bc00913a909560048a0e846f0024420423580122332117c00913ad08760048a168413002451241fd8012287a0fac009145107be00488d08397002446541c9801223520e2c00911ad070e00488828383002449c41b58012249a0d3c0091455069670a841b1c2d0686284819f845e01a20cec2571c75055e18f8b04827712841428251073e055c09d4193801215ba0c6c00911ae02dc5154187871a038a0bac4ab00f905c613f8015115602f20b3c4db09c2087201cc171005e05d4446803902e200bc0b383a703dd059e0b8802f02ea22340e1816705ee0f620bac171005e059c0b7870f124607ba0b7d1e100f900e60b8802f007205bc06b8f9b118504a624b8aee807305c4017818708e604a401c890b05aa13640ba4129825205c20c3c171005e061c44684730072171478e418782e200bc446816702e201f47b7849705ea0e9c2019193047105de0b084f10aba06042658f4f0a1905d606882d50f761afc26a86bb09920b020b8c00902ea24ec0bb83d902ce269c387892302e105de03e84ab02cd05d6004826082e30bec517416f801223d40178a1882cf00240c6414f829e263c825414f98aa31fc08f8b04829b18fc10e414b83fa01a20a1cf7300d104fe00491ba8233002445c40f9895e453a079c1ff00d103c613d82430aae16e204fc2d900d101f603e802f2396002403e809f068101f600489d300123d84505800901e201f408c89230e1e0204502409f801200bc07880f3013e01e408c40f3801203e407980f0813f027c94240ff89d60e9c17940f3874e0b6c32b40f1801203cc50340a380120f3a03cc2dd069a01e2034c00900d2166407f802f01e2229c0ba85c913a2227a034c069001203fc01780f1114e0e9c0ba88a3147a0e3c05182e107a103fe0348f61001208244898175112e3f0c4c440f19ec201a2077c0090caa235203ec00900f9033606681f4814f029c05040cd866a06b2053c331065e3022050ccfd01fe0ccc5e3409580120bf203cc3a9098e0f42038c2f1074e17241e88bed0dbe13443d6406980120c1c44a405d8012232c05b85d680b7049c0e2405980120f5a029c0091f0e129425580ee807b00240a640218012112200cc00902fe006401081a300a607fc01e405380320ea451e84330752016433883c70b0a06c201ec3a902fe01bc000803d00a60f1c33880598be2179c885823880a700241df8d92807b28f4219835700de0f1c338856d0bda08cc8a28df503963a0a010c00900320ea451e802f0842008412a829318aa3d2c0538357101100861d48a3d059a10ca00cc019001200bc210881905e247f438780e10ff20c140bf82c9018a1cec0c384d3099a03344724019801200bc0bf81a3074a00640ff8020803300bc46382dd003200864538eef0c3e05da00cc357069a360200bc2db074a1bda006c0bd03320e540d2400980420022005c01f01d90026006801907ca002c00480bd001a00641f2800b001203b47fb80168033014c01e8017001a002c004826d027e0bfc2ed84f70aa60d4c00c830d036d014e00b800b00123fdc02d403d8012002c01e805d009713fc078403d8012005c01e800b027d00f631f8ff7051e4a4200bc00b001a00240a780a0801b002c0048059009601640058009001a0ec403c8684801b025400680590016002401280ed00fe148c3168071007a014c0459157091e01a400b400d812a01640058009075e05ac012807f0abe18b4038800d0535025602c800b001218fc04a40f180f600b202cc05d0016002402c81b501e200b427f837081e301640da80f10016002402f859106de0a2a02cc1430296410c005800909ee2fac7278149033a0164038414b81e2050c0a583dd001207042c8828a8297002c05e80088287017400585ab0c7e13fc0168571001103c6078800b1fee00240a581430381052e02e800b1fee00b400490430abe41645f540f18012002c7fb80f082870f7405040ed81da050c0d380fe8287059c8a940ed8256059c6d94095851e4a44012400b80160024306800b086a03b404a817081db400c0054095812a0eb4004800b086a16240b780ed03920d541ee82170a52097a076c0950016) (ReplayFast.packedGroup 6 0x48c06440ef822e0322070c1ff0191035606a80c881af035c06440ad815a0322054c0a90191037e08a80c881b7066c06440d982120322066c10b0191031627c86ec80a7014c0c140bb81760772061c00b02e102fe0b580fa8173192421c40b780160b3a05ac3db04ed02ce005824e815f002c0b140ab80160642051c00b032d025e0058532811f002c164405980160162043c00b063101c6005863880db002c280405d801607da017c257005e22f202bc25f005e23ba011c38d000100860118ace800f001c010817900ba002c02b405d805e001c01081790282070481a801680af015c0178007004205040e0871d0c0605ea02bc02f000e00840e0805d085201f2003c02f000e015c047867300ae00e431089230e6a02243128629064e01b202bcfc300721c343888e63005e01c47bc82088043021c0178021016e07f40a08099019200bc12a8057012e01f204cc00b03a9008600380b71eee0082049c0dd238d023e7b081a6810f0e3c003405d805e01740a8407b893238ba038cf61000d01be03780c880430fcc00b40139246079a003c00700fa004c0da807b019203142578071004101ee00981b502c201f4003800b005e008403d91e1045e1c3c38887130e2a15a40708edb0de61cb412b8039010e13343a38181055a0b148b54013805e064a003c02f0326001c0da801709fa01f401084ab07fa133401c860b1dad001e01781b507560a2c1d180210d0a171404780c9005e01ec117801700fa12ac00382ad0125001e278850f0e1e038404780c9005e005c525828b00f608bc0c283a30d0a05d42e885c50c8a13c428787150e5a00bc1308093059a0b6416980690026026406185f304ae1674058842f096602cc12d903b000d026603e80958aea00e2049c4f10a1e1c54396802f082643442fa82570b3a02c4259846b00fa39e406f80f304b5023e017801714960a2c136828509e2031425889bd05be0a2484080db0d562dac3878715011e024c1d1859b028e0514368872d0d1a1a3c34286cb0d9e171407e85f523ba2f8c6e04071805e036c1d580710515021e04380898aea01f2043c4f102c247d203dc49d0b9603440bb407187463d1a031c5ef0bc235f202dc12d0191003e01f859518d601da006c0bf0a7609741228b2480170034005805b00e20ad4948400d8016003c031400b80b601ec21a807b0016003484e814c801b003c005800c80f7003c05a827e80b7016c007827f00f6003c02d807100164274006c00d0c7e08f202dc071081e01f402d8115023a003c7fb8139000101ee007801f00e1017e03e805f00f60afc55a407b8832107c559405f80be01f2031c00b054e01c202fcd9d156e106c6cb405b801e017c043805f00b6018c00790610081018e02d800f015e017c03184750081017e02d800f1fee400c0b9405b801e08c4007800b00f64a5a011ce33083a388a007c0a30046016c007805f01de094a02fc02300b602e2025c2530fd204f2016c0f90071008e02d8023005a3db400784bf200614fc03e804b00be049c051405f80be3db4000900300b6055a011c05f0a7e3db425f900300b6008c007807d096a012a02fc05b001e017c23680aa80b701c42ed80890c7e022c00584e68047002c011863f00b6165c2b8405b8146016c08980230116123a02dc0a30046016c04a800f0132043c08590bb0002164c73c821b019a09a463e40998116122202dc08b020a047c0e940238146002c02d811f004610bc05784670059008e051805b023e11ec2de85bb0132010c21b80228133016c051811f0236003c090405b8146025400780990436016a04cc05f01460264092807d024e12cc20582c281330254007824904320574000404b8002012c06682511551012e0f68b5304a2354a007c0a3001e012c038c00b0299012e31f807109c6014c005804b015e063c01e404b8922370c29f804a80e32bdc01e4053835606bc0164025895e01f2005c00b09fe003e03e805309460a6a005c00b011a036401280d900e2002c27f840b026604ec0008269029e049c06482ff0132086c1018e3f1a4e003c2a28ad6829f002c03881330276000413480d9191104ee092821905fd04ce00580d9011a005206cc0710016023427f80d902763db4099413b817a049405140d9801600041318071011a036405e805f153e42ec5bc80e70192049c84740d98016023427f80d9213a12fc13f40d98016023427f80d90267427413f40d98aae002c000865f00e2023427f910101b20bfc093815681b3085c06c40718016023427f8071036609742d7815d1b4a155c73b90bb098a21c2038c00b011a18c42c99069001600041348e36801713fc038807d085a04cc18084ff0332418400541339c4606cc09d814f015604cc3f48f6d03e22b3a0a7cff7027706cc71b824d04ca418467640ef823606a205ac043051901c605a80a300e202d206cc13b007103365a68a6f055e2d4a03cc297049501c6166814e802f005c0178071054207d407781d101b201f2038c017005e07aa00bc079002e075c8c591c90541005e8c58017019201e4150890500e223b4259817518fd01c6829870f118a01e449180cc802f24148c5801700fa485c38781c900f20a840ca83c318ea248c0e883b71189005e0e4801700e20a8200bc4b103923dbc00b81d0819b3c9c0e840798392462c15080790192)) (q (ReplayFast.packedGroup 6 0x172c083402385ba014a00fc0170bf21c9c3988eff1e2a411c02982b90d2a031c14e8f1d0271007600e801f0012044400e80b104f603ac12d803f08e2026400b8551007215fc3058ee11f9e0374725401f81c2161200ec56d0012044403e84910016005c16985a50bf21c9c39886f91e2a411c15c80410822172c23b84cf0e510026004804b003a152c096401d80960074004807d003e008c022814500c61264070807118822d5c108825104c6355c07a8cea8047007403e80730096017400b801d001201f402c80e100e2008c1c68c41019a08340ed405980ba005c034857900d9012e04c807d00120074025805900c601a42bc801700da01ce2558499057101b61c581ec80c701a42bc8007008a05142ec807a80b30384005809a80970074004807d003e012c070821b044e002c2c980170932008c0a2404b803e11ac2a780630b0500760258009803a01f402c801d0012007c05085d902c239e4230843f163a04bc0d04009803a007c03e846b001201b42ec8b1d0e9e035406b809f023e01bc0d2406d803a0024036811f00e5002600f800908d6007403e808f00b33e9402c408f887e2c740a5815b034101b600e807d00b2035c892405981ba36dc0728e388013007c235806d002e047400e807d01ea02a41d18017175a00041c58008803b01f400f80c302c2007407a80590b02023c037809f0285023e02d82750341016600f8161003a03d4171808f00de0164913408f9d1e489a02cc05b019209d40ac822a803b007c0b082e300da005c00e807d048639e4163868101523a3c2b38059015606e40c4842f013a023c06940a99cf203540b8809f0716014c2558d5900420a7c1038d24811f0c2c0af406d80ba0582035ce79019501660b289590ace01ac620814d08d5012e0b1874e803f02c4005801700b2012c00f80df0206008c0ae800b002e16941698d9f00da44940228da0803f012c02c80b1011e044c1fb801e811f02c4080808e80970164058800b002e02a4082810901de00040118fa9016e012c0aec74f02b9012e0259125028a0114349404b877a01b4025405981620164077808e80b302c4005805908c6026a02cc0b105a601f415b8059016105c609581b10be206ca0b0c09708d5053673c81fa81cb126425582dd0439035618e8dac8157159c11085828143005405580bc813b035424440979cf2096a039ce1d1b2617a470b40458b96051201fc07d1cf2011401f810d0216096c143917c807f39e401f84092136025c22c81fb089611541ba809c807f39e40728287059a115422b8049007e12441fc80390142180c039814d02c100fe73c803f008a05540a4909b17d5011602281711cf2426c0504045807205c42488e7907f200fc0228287059a028430180730132058601c85750b521c4c00b8001208e193c2c3813c808b00fc0228e7901ca45f412d80e10b0a05d403b816082eb15642034173a03a00e20b8c171009211542044171809210248f68049012e39e422c844b03f60dd40db40978aaa025a053c5c9027501ce2ba90a300e5000e05380030be217a4100416d8bb209620b3c38b000103ee07d8c7e82c30584000416381f600aa0b0c069002e00e42bb8eac827f01fc09b4007800e04fa0aec0070565055e00381be8013001c0044153800e3252083c007020d053e00383fe828f001c36d4027800e009a052c0070149051600382348283001c478413d800e23ea08cc007023104ee00381c48273001c4834131800e070a053c00303da179c10840638a4a146404c861d014e026409c807d00c6005c04d80390c1604c412d80b105be04ea098c22501c212bc1fa8de680c704e42b38fa5014e026410d821f0262018c0038017054a0c9c1c5917f0522392a09cc099002e00e4305819d1c8617ac72440a7813204e42358e87014d04e604c81390137005c02c809a827302c403482ef027204ee04c80171f9e00e43058da303ca0e2c09d4139822a02c2053c069002e3f3c01c860b069e06b46fc8153014d018e6f18063027104ee00384b103dd04e66f28d768267001c0f788cf0a360712098c2bb01c504be2178f9505c6429c234412795aa17ac5684125808604da07ac557016609da04bc4571d21014e00381ee80830e5c1c681ee805700e463f802b001601041338c850bd615dc644806900ba085407040418056002c63f80410b3a01740be8097191617a462a8ebb0506014c034848d02da46aa04bc02b048e150a029c60701c2089c07a8a92808300ac123800b18fe11f4109816704e6159c74780e100a60852015c039002e049c020809708fa322410985671d1e16942d081251b8e0764113820f183e2a4c61780510055025e00b8039024e010463f809718aa17a46458567024a01f204bcebb185e04bc8ae8e8f012e322c1388846825f065410d82250b3d04b62c2857f00e20382093c089190901060ca854b0a9a0102092cc7f095e12ac251857f0536152c2a7811d1911048e00384008243001c0e5404199121934646401f803e010208fc007053104762ce85a50239034e08880d300b50476058846a81cb039425d411b81ca12e208bc0e503450456072828e819304c40644113825e0322058c0b10191044625980c8821f0444064410d823a0322085c1270191042608d80c88207040c0644105820a032207dc10f019103e608680c881e7) (ReplayFast.packedGroup 6 0x2b40f281e309de006c176850b0f5208ea00ec08d1de6167400b8653001e00d4062400f802e0e2c016400580c600b2001c06b04fa001400785e7004614f40f9800300422d645b0803f16a20aa41568b1b1696449c2b583b900fa44b400e402180ea055a001c021000603cc07c8b74804301ac001803f0ada0084160807c804301ac007802303e6179c07a82710ada00940878c8a8007003c01181f30a7a179c035827d04e200142b6802900b600dc4d880310d8a1a740018079009a2b32001c0050ada008400780230bce01ac13e827100b600142b6801b00920134001832f17e900de035827d000a15b40268b56805300140148b9a804703d4002802319d900a606c8c7e8047008c07980f5183d008e03580f500fa008c01f8a9f083a3392012c643033d008e00785e700d609f407a8271000a15b402d804d19d5003e03580f504e23304035827d001e09c40028b33004629b40798af0804701ac138800f04fa0014599803f166210740fc923d009e2b7c0878af0801f01ac07a8271000a15b4007802303ba017c2aa840d009201da011c00f0a7a03d403582710ada00fc01280230a7a15b40a381570a122abc1978317066229f45568abb026a0ce4757402380d609c401f807500462e040878c4a804701d42b6806b04e2003c01f807d083a008c0878a86804b00dc0e781e9044601940ab400f80d609c40958005001e01d407a806b04e20cbc18b802500522e0c5e8803b00a900a607c8b86804b009407c8b7d026a2d92012c0bb026a2f42007c06b011500162f88043007a01ac1388591000a003c6cd4005807a01ac13e80f504e217c42f284910ada009402d804d166e32f455c8147000a00a2026c0f500d609c404181a0807b17c42f58db3004a010c01e826f04d601ec2f5804d169e338c29e8051019a433c5ca8d1f00ea07840ab40518bd601fc563404d807a0384021826f04d601ec2f580851626021c5388029009a01448658b18810f00f4135826f0bd6021458980e1008601ec8678b1903c201a2042c03d010a01d4043808b8a7a01140ab4087807a09ac2f58cf8810b00f4070804304d601ec2f5856d010a2ddc06690c307da01a2042c03d01c2010c135807b0bd6038c1978331010a0334861853700d102165b391ed174101ee2f285eb0922389415580e3065e0cc460091ed1c8900f601285e500f615b401e80cd07aa01fc093403d811600f203fc41f00f900f62488489007901ee02185f10bd6124428a8d9906e6025a021c41900f9003e0078555008501e67c4815680ef3c44660406380720d3401c807d0aea01e425882f11e0a0e8c11c87150e5a1c4c37982d70bee18a4315859d0b8a1884301868700ee018a015c00b0056005a03cc03900ae04f4279807c80af015c00f40019ec2000202bc00d1ec2000407f802e8003000402b400f8002003a039c001046d01c600080f080db00040a8406b8002021a031c001029d01760008ec480b300048a3404b8002450a021c0010b7100be00088e6805b0004090402b8002021c0c3401f80020a6a00ac0010a4202f400a80b504fd006e00087aa801b0004017400985263d840da40018002006c004802d00f900062c2800d04520d5c04c80170002007c1c58192803f006c00481170055003600680250011003600d8009003e0ba4025805904f201e4006804308ca028c05c813680b3007c025801b00ba0164318405d8a9602ca02cc07f003e002400d804b024a033a025c2bd0011007e02580590502007a02cc01b1f8a0022025c01b00123f1400d806b003f006c67681b3064637a200dc0990072005c3059017003e006c04c80170922002408b814900020e2c0b580590c8a113a00dc0990922002400d8117002e00e430c860b181206b4192838b1ede04ca00dc01f0036012c14081690329012e7ba8008808b15dc01c40419d5a06c200fc01f00960024022811500fa010400d803f18f22c141618a930436083c0738c1f185e2dd42a4848303be322a00fc04b0012011408a81d900fa010400d803f087a08641138c79160a007c6428c1f006609c407b8c890d8a177c3538c8b014a120c03a8b74808b002416f8c5500830104022800905be006c01f812b015e005c248838b00b1011600d803f015e005c00480410922011402cc11700a606340538ba70071011600d803f001204540578017008a059c0a481550c322faa025c11b0011011610c8166808300247b78116804729dc5c0841d1709007e6428c1f18862c142b98122803b1074539401b80120af400e801f008609fc00f80430036005200fc0ed08be02f200ec01d0036002409f80148037006c004845f0a3e03a200dc01b003b09fc22f8084803714b40614009801200740b9807c801301f404a801b0082002401f810b021e03cc00e811100fa124400f802304ee011404c801700960e2c2f1864f028a014c0b6812901a202fc0984045801200740858dac8047002403e8111003a042c6d6810b021a09ec2ce849105ba041c0118045090a17ca00fc1e9039a007c15181bc803f09dc1058f9d055208fa00dc00900fa0074079810f0216010401f801b022206847ce810d04b6017404a859d0922007c16082b115b1012e00b838b008a34dc02940418012043408580c2803b0024088801d0b3a15b4248807d00ba005c24a801f0046411c38a872d0be6))) (q (q (ReplayFast.packedGroup 4 0x16003800100a600140098130800b003406d8004801b000402984a50ce6029c16f8b9d0262414c38a81930e5a3e6c2fa818b01821ee422282410c1e00e2004c0010006005a002cf27032500060168057001a000406d8f268003007c036800d005e000490c8080800700e4002800300110016002805280130d340484005800a05fc25280030c9613e42d180090a1a1c447798011022e00540078de9021a03cc087803f16862afc5c58de10066009c02786a50d362a8c03081d90b0a444a007c009000e13e4252850d0e223bcc2d1800e802b01ac71b810b00290046634800f000f001c09d400f8c5e4832004c03920a61c447799182800b00e425284f90b46143438a872d000a172400485c51e3a029c16e867500f900162fa8ba705ba04ec7b781308007192c30c80170006003c00880170c320e2c00281ac802300b42d180e31c920cc41998cf9008e3012007c003002e186401c80890081000e0018017000b182c01c4003800a003c03480030a96087c11280728007000c007806906ae018c08c4003801e01a4002806b0c32038400d800300e2090c2c582050021006e30c8e42801f076402e861905a200e2002c00f002e001427c801d0e2200d400b838b0a1a014a007c6190359001600e871100b2012c03580170c320014016800f003e) (ReplayFast.packedGroup 3 0x5fc0028001802200040b781410e361b840108c990035001600681530572172c02280148007000c03e8491001600e40048005003e04e2005c00300fa00e42ba8491001a002c09e82950022468c07e400b803a00e2004c00b0011001600c800480030004215800480431cbc002401f907e001200ec4f30001006e7848004802f3994000401580ce0002009d02b000100462768000801f0e94002400380020014008800700560384034807d094615e47198003000a001c008802b01c2005c0098247001d004e000807d000e004425180fa802301f400084a3001a3692007c22d0b05003616e80048007000c000400780c6)) (q (ReplayFast.packedGroup 1 0xc004800f001a001c0bf800500d201bc070800102a60ae400985cb002a1bfc2b686e10daa0b2c0e382330692006a000c00f001a0002002c00f001a) (ReplayFast.packedGroup 0 0x8003053a01f401c801702f1000e00380db1f523cfc06b80928003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27240 : (runProg 6 (evenMask 217) (s27240,get4 s27240 0) p27240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h56 h64 h76 h78 h87 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z5753 u100 100),Z1009,Z1009⟩,⟨Z1754,Z7287,Z1754,Z1754⟩,⟨(R (R Z2942 u105 105) u123 123),(R (R Z7781 u64 64) u128 128),(R (R Z2942 u105 105) u123 123),(R (R Z2942 u105 105) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5061 u27 27) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R Z6764 u16 16),Z1133,Z1133⟩,⟨Z2025,(R Z7388 u16 16),Z2025,Z2025⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z380,(R (R Z5182 u78 78) u106 106),Z380,Z380⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z6929 u16 16),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),Z7492,(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,Z3707⟩,⟨⟨(R Z746 u16 16),(R Z5376 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1517 93),Z7111,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7651 u64 64) u128 128),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R (R Z4166 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4779 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R (R Z5776 u106 106) u124 124),Z1031,Z1031⟩,⟨(R Z1858 u44 44),(R Z7307 u16 16),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u43 Z3005 43),Z7821,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z270,(R (R Z5083 u78 78) u112 112),Z270,Z270⟩,⟨(R u23 Z1150 23),Z6794,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2060,Z7412,Z2060,Z2060⟩,Z3372⟩,⟨⟨Z396,(R Z5219 u124 124),Z396,Z396⟩,⟨(R u26 Z1317 26),Z6961,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2510 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3794⟩,⟨⟨(R u76 Z820 76),(R (R Z5451 u27 27) u124 124),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R (R Z1571 u78 78) u90 90),Z7168,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u56 Z2745 56),Z7675,(R u56 Z2745 56),(R u56 Z2745 56)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5809 u100 100) u112 112),Z1095,Z1095⟩,⟨Z1956,(R Z7330 u16 16),Z1956,Z1956⟩,⟨(R u109 Z3143 109),(R (R Z7847 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z300,(R (R (R Z5133 u27 27) u78 78) u112 112),Z300,Z300⟩,⟨(R u23 Z1166 23),Z6851,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2176 u44 44),(R (R Z7433 u64 64) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3488⟩,⟨⟨(R u26 Z478 26),(R Z5278 u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1409 u75 75) u123 123),Z6999,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨(R u49 Z2528 49),Z7593,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩,⟨⟨Z932,(R (R Z5496 u106 106) u124 124),Z932,Z932⟩,⟨Z1625,Z7192,Z1625,Z1625⟩,⟨Z2785,(R (R Z7696 u64 64) u128 128),Z2785,Z2785⟩,Z4560⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4874 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1111,(R Z5862 u106 106),Z1111,Z1111⟩,⟨Z1986,(R Z7353 u16 16),Z1986,Z1986⟩,Z3202⟩,⟨⟨(R Z351 u87 87),(R (R (R Z5162 u78 78) u100 100) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1212,(R (R Z6900 u64 64) u128 128),Z1212,Z1212⟩,⟨(R u109 Z2325 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3619⟩,⟨⟨(R u45 Z622 45),(R Z5310 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1495 93),(R (R Z7035 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2576 49),Z7630,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4009⟩,⟨⟨Z993,(R Z5671 u27 27),Z993,Z993⟩,⟨Z1663,Z7244,Z1663,Z1663⟩,⟨(R u56 Z2843 56),(R (R Z7753 u64 64) u128 128),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4756 u27 27) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z5758 u100 100) u124 124),Z1019,Z1019⟩,⟨(R (R Z1779 u100 100) u106 106),(R (R Z7292 u64 64) u128 128),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,⟨Z2958,(R (R Z7786 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5067 u78 78) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1137,(R Z6769 u16 16),Z1137,Z1137⟩,⟨(R (R Z2044 u99 99) u111 111),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z384,(R (R Z5190 u78 78) u124 124),Z384,Z384⟩,⟨(R u93 Z1293 93),Z6934,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7503,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3713⟩,⟨⟨Z752,Z5381,Z752,Z752⟩,⟨(R u26 Z1531 26),(R (R Z7127 u64 64) u128 128),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2688 49),Z7655,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R (R Z4178 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4787 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1035,(R Z5781 u112 112),Z1035,Z1035⟩,⟨Z1890,(R Z7315 u16 16),Z1890,Z1890⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7831 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z277,(R (R Z5090 u27 27) u78 78),Z277,Z277⟩,⟨(R u23 Z1154 23),Z6812,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u56 Z2065 56),Z7418,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3392⟩,⟨⟨Z400,(R (R Z5252 u27 27) u106 106),Z400,Z400⟩,⟨(R u26 Z1321 26),(R (R Z6970 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u113 Z2515 113),Z7564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5465,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R Z7173 u16 16),Z1582,Z1582⟩,⟨Z2759,Z7679,Z2759,Z2759⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4847 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,(R (R Z5825 u106 106) u124 124),Z1099,Z1099⟩,⟨Z1967,(R Z7334 u16 16),Z1967,Z1967⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7851 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z5148 u78 78) u100 100),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1172 23),(R (R Z6868 u64 64) u128 128),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2222 43),Z7442,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3498⟩,⟨⟨(R u76 Z602 76),(R Z5286 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1413,(R (R Z7008 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u49 Z2532 49),Z7601,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩,⟨⟨(R Z960 u27 27),(R Z5501 u112 112),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1646 u16 16),(R (R Z7214 u64 64) u128 128),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7721,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4887,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1115,(R Z5872 u124 124),Z1115,Z1115⟩,⟨Z1991,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1991,Z1991⟩,(R Z3206 u128 128)⟩,⟨⟨Z356,(R (R Z5167 u78 78) u112 112),Z356,Z356⟩,⟨(R u56 Z1217 56),(R (R Z6916 u64 64) u128 128),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2329,Z7475,Z2329,Z2329⟩,Z3635⟩,⟨⟨(R u109 Z659 109),Z5317,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1499 93),(R (R Z7052 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2605 113),Z7637,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4032 u112 112)⟩,⟨⟨Z997,(R (R Z5684 u27 27) u124 124),Z997,Z997⟩,⟨(R Z1673 u128 128),Z7255,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u56 Z2850 56),(R (R Z7758 u64 64) u128 128),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R (R Z4676 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4762 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5765 u124 124),Z1023,Z1023⟩,⟨(R u43 Z1789 43),(R Z7296 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u26 Z2965 26),(R (R Z7795 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z256,(R Z5072 u78 78),Z256,Z256⟩,⟨Z1141,(R Z6777 u16 16),Z1141,Z1141⟩,⟨Z2049,Z7399,Z2049,Z2049⟩,Z3325⟩,⟨⟨Z388,(R Z5196 u27 27),Z388,Z388⟩,⟨(R u26 Z1309 26),Z6940,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7521 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3759⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R Z5409 u112 112) u124 124),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u26 Z1536 26),(R (R Z7144 u64 64) u128 128),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2714 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4794 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,Z5788,Z1039,Z1039⟩,⟨(R u109 Z1924 109),(R Z7320 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u45 Z3111 45),Z7835,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z289,(R (R Z5097 u78 78) u112 112),Z289,Z289⟩,⟨(R u23 Z1158 23),Z6820,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u56 Z2069 56),Z7423,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3452⟩,⟨⟨Z405,(R Z5257 u27 27),Z405,Z405⟩,⟨(R u26 Z1325 26),Z6975,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u113 Z2519 113),Z7569,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5470 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1602 93),(R Z7177 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2777,Z7683,Z2777,Z2777⟩,(R Z4473 u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1103,(R Z5836 u124 124),Z1103,Z1103⟩,⟨Z1975,(R Z7339 u16 16),Z1975,Z1975⟩,(R Z3179 u64 64)⟩,⟨⟨(R u23 Z320 23),(R (R Z5152 u78 78) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1204 23),Z6875,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 Z2300 45),Z7449,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3536⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5296,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1431,(R (R Z7021 u64 64) u128 128),Z1431,Z1431⟩,⟨(R u113 Z2552 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3882⟩,⟨⟨(R Z984 u87 87),Z5508,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7232,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2830,Z7727,Z2830,Z2830⟩,Z4588⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4893 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1125,Z6727,Z1125,Z1125⟩,⟨Z1995,(R Z7368 u16 16),Z1995,Z1995⟩,(R Z3210 u128 128)⟩,⟨⟨Z363,(R (R Z5172 u78 78) u106 106),Z363,Z363⟩,⟨(R u56 Z1221 56),(R Z6920 u16 16),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 Z2333 45),Z7481,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3656⟩,⟨⟨Z688,Z5325,Z688,Z688⟩,⟨(R u93 Z1506 93),(R Z7056 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u56 Z2639 56),Z7641,(R u56 Z2639 56),(R u56 Z2639 56)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1001,(R (R Z5696 u27 27) u106 106),Z1001,Z1001⟩,⟨(R Z1677 u128 128),(R (R Z7271 u64 64) u128 128),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u56 Z2859 56),Z7763,(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R (R Z4700 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4767 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z5771 u124 124),Z1027,Z1027⟩,⟨Z1849,(R Z7302 u16 16),Z1849,Z1849⟩,⟨(R (R (R Z2995 u90 90) u106 106) u124 124),(R (R Z7811 u64 64) u128 128),(R (R (R Z2995 u90 90) u106 106) u124 124),(R (R (R Z2995 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z263,(R (R Z5079 u78 78) u100 100),Z263,Z263⟩,⟨Z1145,Z6784,Z1145,Z1145⟩,⟨(R u56 Z2055 56),Z7406,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3352⟩,⟨⟨Z392,Z5206,Z392,Z392⟩,⟨(R u26 Z1313 26),Z6955,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u113 Z2506 113),Z7534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5417,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u93 Z1547 93),Z7160,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2725 113),Z7669,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4220 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1067 u29 29),(R (R (R Z5802 u100 100) u106 106) u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1936 109),(R Z7325 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u109 Z3134 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z296,(R (R Z5128 u27 27) u78 78),Z296,Z296⟩,⟨(R u23 Z1162 23),Z6826,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R (R Z2100 u100 100) u112 112) u120 120),Z7429,(R (R (R Z2100 u100 100) u112 112) u120 120),(R (R (R Z2100 u100 100) u112 112) u120 120)⟩,Z3460⟩,⟨⟨Z459,(R Z5272 u112 112),Z459,Z459⟩,⟨Z1388,(R (R Z6981 u64 64) u128 128),Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z7576,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3860⟩,⟨⟨Z921,(R Z5479 u100 100),Z921,Z921⟩,⟨(R u93 Z1611 93),(R Z7186 u16 16),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2781 u120 120),(R (R Z7687 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4496 u27 27) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R Z5855 u106 106) u112 112),Z1107,Z1107⟩,⟨Z1982,(R Z7344 u16 16),Z1982,Z1982⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z347 u87 87),(R (R Z5157 u78 78) u100 100),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z6882 u64 64) u128 128),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u45 Z2311 45),Z7456,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3614⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5302 u106 106),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1456 76),(R (R Z7026 u64 64) u128 128),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2556 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3970⟩,⟨⟨Z989,(R (R Z5666 u27 27) u106 106),Z989,Z989⟩,⟨Z1656,(R (R Z7237 u64 64) u128 128),Z1656,Z1656⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7732 u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4901 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R (R Z6747 u64 64) u128 128),Z1129,Z1129⟩,⟨Z2018,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2018,Z2018⟩,(R Z3235 u64 64)⟩,⟨⟨Z372,(R Z5177 u78 78),Z372,Z372⟩,⟨Z1244,(R Z6925 u16 16),Z1244,Z1244⟩,⟨(R u45 Z2337 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680⟩,⟨⟨(R Z695 u16 16),(R (R Z5358 u27 27) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1513 93),(R (R Z7081 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u56 Z2647 56),Z7647,(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4152 u78 78)⟩,⟨⟨Z1005,(R (R Z5701 u27 27) u112 112),Z1005,Z1005⟩,⟨Z1731,(R (R Z7282 u64 64) u128 128),Z1731,Z1731⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7768 u64 64) u128 128),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,(R Z4708 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4751 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,(R Z5754 u100 100),Z1016,Z1016⟩,⟨Z1755,Z7288,Z1755,Z1755⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z231 65),(R Z5063 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,(R Z6765 u16 16),Z1134,Z1134⟩,⟨Z2032,(R Z7390 u16 16),Z2032,Z2032⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z381,(R (R (R Z5184 u78 78) u112 112) u124 124),Z381,Z381⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z6930 u16 16),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7499,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3708⟩,⟨⟨(R Z747 u16 16),(R Z5377 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1518 93),Z7112,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7652,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R (R Z4168 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4781 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5777 u106 106),Z1032,Z1032⟩,⟨(R Z1861 u44 44),(R Z7308 u16 16),(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨Z3067,(R (R Z7822 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z271,(R (R Z5085 u78 78) u124 124),Z271,Z271⟩,⟨(R u23 Z1151 23),Z6801,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u56 Z2061 56),Z7413,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3373⟩,⟨⟨Z397,Z5220,Z397,Z397⟩,⟨(R u26 Z1318 26),Z6962,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u113 Z2511 113),Z7552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3799⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z5452 u27 27),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1572,(R (R Z7169 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u56 Z2748 56),Z7676,(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4243 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4843 u27 27) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1096,(R (R Z5810 u100 100) u112 112),Z1096,Z1096⟩,⟨Z1959,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1959,Z1959⟩,⟨(R u109 Z3145 109),(R (R Z7848 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u23 Z306 23),(R (R (R Z5135 u27 27) u78 78) u124 124),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1167 23),(R (R Z6855 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2177 u44 44),Z7434,(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3491⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R Z5279 u100 100) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1410 u75 75) u123 123),(R (R Z7000 u64 64) u128 128),(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨(R u49 Z2529 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3873⟩,⟨⟨(R Z933 u90 90),(R Z5497 u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1626,Z7193,Z1626,Z1626⟩,⟨(R Z2786 u120 120),Z7703,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4877 u106 106),Z164,Z164⟩,⟨Z1112,(R (R Z5866 u112 112) u124 124),Z1112,Z1112⟩,⟨Z1988,(R Z7357 u16 16),Z1988,Z1988⟩,Z3203⟩,⟨⟨(R Z352 u87 87),(R (R Z5163 u78 78) u100 100),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1214 56),Z6904,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2326 109),Z7470,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R u45 Z625 45),(R Z5311 u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1496 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4011⟩,⟨⟨Z994,(R (R (R Z5674 u27 27) u100 100) u106 106),Z994,Z994⟩,⟨Z1665,Z7246,Z1665,Z1665⟩,⟨(R u56 Z2844 56),Z7755,(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4664 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4758 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1020,(R Z5760 u100 100),Z1020,Z1020⟩,⟨(R Z1780 u100 100),(R Z7293 u16 16),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u26 Z2959 26),Z7788,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5068 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R Z6773 u16 16),Z1138,Z1138⟩,⟨(R Z2046 u111 111),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3317⟩,⟨⟨Z385,(R (R Z5191 u78 78) u124 124),Z385,Z385⟩,⟨(R u93 Z1299 93),Z6935,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7507,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3715⟩,⟨⟨Z753,(R (R Z5384 u100 100) u106 106),Z753,Z753⟩,⟨(R u26 Z1532 26),(R (R Z7136 u64 64) u128 128),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u113 Z2708 113),Z7656,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,(R Z5782 u112 112),Z1036,Z1036⟩,⟨(R u45 Z1892 45),(R Z7316 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7832 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z283,(R Z5092 u78 78),Z283,Z283⟩,⟨(R u23 Z1155 23),(R (R Z6817 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u56 Z2066 56),Z7419,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3395⟩,⟨⟨Z401,(R (R Z5253 u27 27) u112 112),Z401,Z401⟩,⟨(R u26 Z1322 26),Z6971,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u113 Z2516 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1592 23),(R Z7174 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2768,Z7680,Z2768,Z2768⟩,Z4329⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4848 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R Z5827 u106 106),Z1100,Z1100⟩,⟨Z1970,(R Z7336 u16 16),Z1970,Z1970⟩,⟨Z3158,(R (R Z7852 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u23 Z314 23),(R Z5149 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1173 23),Z6869,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2223 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3500⟩,⟨⟨(R u76 Z603 76),(R Z5289 u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1424 26),(R (R Z7015 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u113 Z2549 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3878⟩,⟨⟨Z971,(R Z5502 u112 112),Z971,Z971⟩,⟨(R Z1647 u64 64),Z7215,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7723,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4889 u106 106) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1122,(R Z6715 u16 16),Z1122,Z1122⟩,⟨Z1992,(R Z7363 u16 16),Z1992,Z1992⟩,(R Z3207 u128 128)⟩,⟨⟨Z357,(R (R Z5169 u78 78) u124 124),Z357,Z357⟩,⟨Z1218,(R Z6917 u16 16),Z1218,Z1218⟩,⟨(R u45 Z2330 45),Z7476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5321 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1500 93),(R Z7053 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2614 113),Z7638,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4040 u124 124)⟩,⟨⟨Z998,(R Z5685 u27 27),Z998,Z998⟩,⟨(R Z1674 u128 128),(R (R Z7256 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u56 Z2852 56),Z7759,(R u56 Z2852 56),(R u56 Z2852 56)⟩,(R (R Z4684 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4763 u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,Z5767,Z1024,Z1024⟩,⟨(R u43 Z1792 43),(R Z7297 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u26 Z2966 26),(R (R Z7796 u64 64) u128 128),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z258,(R Z5073 u78 78),Z258,Z258⟩,⟨Z1142,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1142,Z1142⟩,⟨Z2051,Z7401,Z2051,Z2051⟩,Z3327⟩,⟨⟨Z389,Z5198,Z389,Z389⟩,⟨(R u26 Z1310 26),Z6942,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7526,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3760⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z5410 u112 112),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u26 Z1537 26),(R (R Z7151 u64 64) u128 128),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2718 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4206 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,(R Z5789 u100 100),Z1040,Z1040⟩,⟨(R u109 Z1925 109),(R Z7321 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u45 Z3113 45),(R (R Z7836 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z292,(R (R Z5099 u78 78) u124 124),Z292,Z292⟩,⟨(R u23 Z1159 23),Z6822,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2079,Z7424,Z2079,Z2079⟩,Z3454⟩,⟨⟨(R u65 Z437 65),(R Z5268 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1326 26),Z6976,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u113 Z2521 113),Z7572,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨Z883,Z5471,Z883,Z883⟩,⟨Z1605,(R Z7178 u16 16),Z1605,Z1605⟩,⟨Z2778,(R (R Z7684 u64 64) u128 128),Z2778,Z2778⟩,(R Z4474 u27 27)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4862 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1104,(R Z5842 u106 106),Z1104,Z1104⟩,⟨Z1979,(R Z7341 u16 16),Z1979,Z1979⟩,(R Z3180 u64 64)⟩,⟨⟨Z330,(R (R Z5154 u78 78) u124 124),Z330,Z330⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z6877 u64 64) u128 128),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u45 Z2301 45),Z7451,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5298 u106 106) u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1444,Z7022,Z1444,Z1444⟩,⟨(R u113 Z2553 113),Z7618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3884⟩,⟨⟨(R Z985 u87 87),(R (R Z5663 u27 27) u100 100),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z7233,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2834 u120 120),Z7728,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R (R Z4604 u100 100) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4895 u112 112) u124 124),Z194,Z194⟩,⟨Z1126,(R (R Z6730 u64 64) u128 128),Z1126,Z1126⟩,⟨Z1996,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1996,Z1996⟩,Z3211⟩,⟨⟨Z365,(R (R Z5173 u78 78) u112 112),Z365,Z365⟩,⟨Z1238,(R Z6921 u16 16),Z1238,Z1238⟩,⟨(R u45 Z2334 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3672⟩,⟨⟨(R Z692 u16 16),Z5326,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1507 93),(R Z7065 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u56 Z2640 56),(R (R Z7642 u64 64) u128 128),(R u56 Z2640 56),(R u56 Z2640 56)⟩,(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z1002,(R (R Z5697 u27 27) u106 106),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7277 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7764,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4772 u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1028,Z5772,Z1028,Z1028⟩,⟨Z1850,(R Z7303 u16 16),Z1850,Z1850⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R Z7814 u64 64) u128 128),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z267,(R Z5080 u78 78),Z267,Z267⟩,⟨Z1146,Z6788,Z1146,Z1146⟩,⟨Z2056,Z7407,Z2056,Z2056⟩,Z3353⟩,⟨⟨Z393,(R Z5210 u27 27),Z393,Z393⟩,⟨(R u26 Z1314 26),(R (R Z6958 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u113 Z2507 113),Z7536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩,⟨⟨(R u76 Z808 76),(R Z5444 u27 27),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u93 Z1549 93),(R (R Z7162 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2726 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4232 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4807 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z5805 u100 100) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1939,(R Z7326 u16 16),Z1939,Z1939⟩,⟨(R u109 Z3137 109),(R (R Z7842 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5129 u27 27) u78 78) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1163 23),Z6827,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R (R Z2101 u100 100) u112 112) u120 120),Z7430,(R (R (R Z2101 u100 100) u112 112) u120 120),(R (R (R Z2101 u100 100) u112 112) u120 120)⟩,Z3464⟩,⟨⟨Z466,(R Z5274 u124 124),Z466,Z466⟩,⟨Z1391,Z6988,Z1391,Z1391⟩,⟨(R u49 Z2525 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨Z922,(R Z5483 u112 112),Z922,Z922⟩,⟨(R u93 Z1614 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2782 u120 120),Z7688,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4504 u27 27) u124 124)⟩⟩,⟨⟨⟨Z141,Z4867,Z141,Z141⟩,⟨Z1108,(R (R Z5856 u106 106) u112 112),Z1108,Z1108⟩,⟨Z1983,(R Z7348 u16 16),Z1983,Z1983⟩,Z3191⟩,⟨⟨Z348,(R (R Z5158 u78 78) u100 100),Z348,Z348⟩,⟨(R u23 Z1209 23),(R (R Z6883 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z2315 109),Z7457,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3615⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5304 u112 112) u124 124),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R Z1461 u90 90) u124 124),Z7027,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2557 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3979 u78 78)⟩,⟨⟨Z990,(R (R Z5667 u27 27) u112 112),Z990,Z990⟩,⟨Z1657,Z7238,Z1657,Z1657⟩,⟨(R (R Z2838 u87 87) u120 120),Z7739,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4902 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R Z6748 u16 16),Z1130,Z1130⟩,⟨Z2020,(R Z7383 u16 16),Z2020,Z2020⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5178 u78 78) u106 106) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1248 u87 87),(R Z6926 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 Z2338 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3684⟩,⟨⟨Z696,(R Z5361 u27 27),Z696,Z696⟩,⟨(R u93 Z1514 93),(R (R Z7106 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2648,Z7648,Z2648,Z2648⟩,(R (R Z4156 u78 78) u100 100)⟩,⟨⟨Z1006,(R (R Z5705 u27 27) u124 124),Z1006,Z1006⟩,⟨Z1742,Z7283,Z1742,Z1742⟩,⟨(R u113 Z2924 113),Z7771,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4721 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4752 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,(R (R Z5755 u100 100) u106 106),Z1017,Z1017⟩,⟨Z1756,(R (R Z7289 u64 64) u128 128),Z1756,Z1756⟩,⟨Z2949,Z7783,Z2949,Z2949⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5064 u78 78) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,(R Z6766 u16 16),Z1135,Z1135⟩,⟨Z2038,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2038,Z2038⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z382,(R (R Z5185 u78 78) u112 112),Z382,Z382⟩,⟨(R Z1253 u120 120),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3710⟩,⟨⟨(R Z748 u16 16),(R Z5379 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,Z7113,Z1519,Z1519⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7653,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨Z35,Z4782,Z35,Z35⟩,⟨Z1033,(R Z5778 u106 106),Z1033,Z1033⟩,⟨(R Z1862 u44 44),(R Z7309 u16 16),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7827,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z272,(R Z5086 u78 78),Z272,Z272⟩,⟨(R u23 Z1152 23),Z6802,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u56 Z2063 56),Z7414,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3375⟩,⟨⟨Z398,Z5221,Z398,Z398⟩,⟨(R u26 Z1319 26),Z6965,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u113 Z2512 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5453 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),(R (R Z7171 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u56 Z2749 56),(R (R Z7677 u64 64) u128 128),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4844 u27 27) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,(R Z5818 u112 112),Z1097,Z1097⟩,⟨Z1962,(R Z7332 u16 16),Z1962,Z1962⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7849,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z5136 u27 27) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1168 23),(R (R Z6862 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2178 u44 44),Z7435,(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3495⟩,⟨⟨(R u43 Z525 43),(R (R Z5280 u100 100) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1411 u75 75) u123 123),Z7003,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u49 Z2530 49),Z7599,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩,⟨⟨(R Z934 u90 90),(R Z5498 u106 106),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1630,Z7200,Z1630,Z1630⟩,⟨Z2787,(R (R Z7704 u64 64) u128 128),Z2787,Z2787⟩,(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4878 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1113,(R (R Z5867 u112 112) u124 124),Z1113,Z1113⟩,⟨Z1989,(R Z7358 u16 16),Z1989,Z1989⟩,Z3204⟩,⟨⟨Z353,(R (R Z5164 u78 78) u100 100),Z353,Z353⟩,⟨Z1215,Z6905,Z1215,Z1215⟩,⟨(R u109 Z2327 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3632⟩,⟨⟨(R u45 Z627 45),Z5312,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1497 93),Z7041,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4012⟩,⟨⟨Z995,(R (R (R Z5677 u27 27) u100 100) u124 124),Z995,Z995⟩,⟨Z1668,(R (R Z7247 u64 64) u128 128),Z1668,Z1668⟩,⟨(R u56 Z2846 56),Z7756,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4673 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4759 u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R Z5762 u106 106),Z1021,Z1021⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7294 u16 16),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,⟨Z2960,(R (R Z7790 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z247,(R (R Z5070 u78 78) u124 124),Z247,Z247⟩,⟨Z1139,(R Z6774 u16 16),Z1139,Z1139⟩,⟨(R (R Z2047 u99 99) u111 111),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z3319⟩,⟨⟨Z386,(R Z5192 u78 78),Z386,Z386⟩,⟨(R Z1304 u90 90),Z6936,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7510,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3756⟩,⟨⟨Z758,(R (R Z5385 u100 100) u112 112),Z758,Z758⟩,⟨Z1534,Z7139,Z1534,Z1534⟩,⟨(R u113 Z2712 113),Z7657,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,(R Z5786 u124 124),Z1037,Z1037⟩,⟨(R u45 Z1899 45),(R Z7318 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z3105,Z7833,Z3105,Z3105⟩⟩,⟨⟨Z285,(R (R Z5093 u78 78) u100 100),Z285,Z285⟩,⟨(R u23 Z1156 23),Z6818,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2067,Z7421,Z2067,Z2067⟩,Z3399⟩,⟨⟨Z402,(R (R Z5255 u27 27) u124 124),Z402,Z402⟩,⟨(R u26 Z1323 26),Z6972,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u113 Z2517 113),Z7567,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5467 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1599 93),(R Z7175 u16 16),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2769,(R (R Z7681 u64 64) u128 128),Z2769,Z2769⟩,Z4331⟩⟩,⟨⟨⟨Z88,(R Z4859 u100 100),Z88,Z88⟩,⟨Z1101,(R Z5830 u112 112),Z1101,Z1101⟩,⟨Z1972,(R Z7337 u16 16),Z1972,Z1972⟩,Z3176⟩,⟨⟨Z315,(R Z5150 u78 78),Z315,Z315⟩,⟨Z1201,Z6871,Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z7444,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5293 u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u26 Z1426 26),Z7016,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u113 Z2550 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3880⟩,⟨⟨Z982,(R Z5506 u124 124),Z982,Z982⟩,⟨(R (R Z1648 u16 16) u64 64),Z7223,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u23 Z2805 23),Z7724,(R u23 Z2805 23),(R u23 Z2805 23)⟩,(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4891 u106 106) u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1123,Z6719,Z1123,Z1123⟩,⟨Z1993,(R Z7364 u16 16),Z1993,Z1993⟩,(R Z3208 u128 128)⟩,⟨⟨Z359,(R Z5170 u78 78),Z359,Z359⟩,⟨(R u56 Z1219 56),(R Z6918 u16 16),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z2331 45),(R (R Z7478 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5322 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1501 93),(R Z7054 u16 16),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2628,Z7639,Z2628,Z2628⟩,Z4048⟩,⟨⟨Z999,(R (R (R Z5693 u27 27) u106 106) u112 112),Z999,Z999⟩,⟨(R Z1675 u128 128),Z7263,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u56 Z2853 56),Z7760,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4688 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4765 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5768 u106 106),Z1025,Z1025⟩,⟨(R u43 Z1793 43),(R Z7298 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7802 u64 64) u128 128),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z261,(R (R Z5076 u27 27) u78 78),Z261,Z261⟩,⟨Z1143,Z6779,Z1143,Z1143⟩,⟨(R u56 Z2052 56),Z7402,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3337⟩,⟨⟨Z390,(R Z5202 u106 106),Z390,Z390⟩,⟨(R u26 Z1311 26),Z6944,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2490 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3761⟩,⟨⟨(R Z774 u111 111),(R Z5411 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u26 Z1538 26),Z7154,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u113 Z2719 113),Z7667,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4208 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4801 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,(R (R Z5791 u100 100) u112 112),Z1041,Z1041⟩,⟨(R u109 Z1930 109),(R Z7322 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u45 Z3117 45),Z7837,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z294 u78 78),(R Z5100 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),Z6823,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R (R Z2096 u100 100) u112 112) u120 120),Z7425,(R (R (R Z2096 u100 100) u112 112) u120 120),(R (R (R Z2096 u100 100) u112 112) u120 120)⟩,Z3456⟩,⟨⟨(R u65 Z440 65),Z5269,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1327 26),Z6978,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2522,Z7573,Z2522,Z2522⟩,Z3858⟩,⟨⟨(R u26 Z894 26),Z5472,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1608,(R Z7179 u16 16),Z1608,Z1608⟩,⟨Z2779,Z7685,Z2779,Z2779⟩,(R Z4475 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4863 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5852,Z1105,Z1105⟩,⟨Z1980,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1980,Z1980⟩,(R Z3181 u64 64)⟩,⟨⟨Z333,(R Z5155 u78 78),Z333,Z333⟩,⟨(R u23 Z1206 23),Z6878,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 Z2309 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3543⟩,⟨⟨(R u76 Z608 76),(R (R Z5300 u106 106) u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1445 76),Z7023,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2554 113),Z7619,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3885⟩,⟨⟨Z986,(R Z5664 u27 27),Z986,Z986⟩,⟨Z1652,Z7234,Z1652,Z1652⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7729 u64 64) u128 128),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R (R Z4612 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4896 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R Z6732 u16 16),Z1127,Z1127⟩,⟨Z2006,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2006,Z2006⟩,(R Z3232 u64 64)⟩,⟨⟨Z366,(R (R Z5175 u78 78) u124 124),Z366,Z366⟩,⟨Z1239,(R Z6923 u16 16),Z1239,Z1239⟩,⟨(R u45 Z2335 45),Z7483,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3675⟩,⟨⟨(R Z693 u16 16),(R Z5353 u27 27),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1509 93),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u56 Z2645 56),Z7644,(R u56 Z2645 56),(R u56 Z2645 56)⟩,(R (R Z4144 u27 27) u78 78)⟩,⟨⟨Z1003,(R (R (R Z5699 u27 27) u112 112) u124 124),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7280,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7765 u64 64) u128 128),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4705 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,Z5773,Z1029,Z1029⟩,⟨Z1853,(R Z7305 u16 16),Z1853,Z1853⟩,⟨(R (R Z2997 u90 90) u106 106),(R (R Z7816 u64 64) u128 128),(R (R Z2997 u90 90) u106 106),(R (R Z2997 u90 90) u106 106)⟩⟩,⟨⟨Z268,(R Z5081 u78 78),Z268,Z268⟩,⟨Z1147,Z6789,Z1147,Z1147⟩,⟨(R u56 Z2057 56),(R (R Z7410 u64 64) u128 128),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3357⟩,⟨⟨Z394,Z5212,Z394,Z394⟩,⟨(R u26 Z1315 26),Z6959,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u113 Z2508 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩,⟨⟨(R u76 Z809 76),(R (R Z5448 u27 27) u106 106),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u93 Z1554 93),Z7165,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2734,Z7673,Z2734,Z2734⟩,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4808 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z5806 u100 100) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z7327 u16 16),Z1943,Z1943⟩,⟨(R u109 Z3139 109),Z7843,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5130 u27 27) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z6828 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7431,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3465⟩,⟨⟨(R u26 Z469 26),Z5275,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1397,(R (R Z6991 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u49 Z2526 49),Z7584,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3863⟩,⟨⟨(R Z930 u90 90),Z5492,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1617,Z7190,Z1617,Z1617⟩,⟨(R Z2783 u120 120),Z7693,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4506 u27 27)⟩⟩,⟨⟨⟨Z160,(R Z4868 u100 100),Z160,Z160⟩,⟨Z1109,(R (R Z5860 u106 106) u124 124),Z1109,Z1109⟩,⟨Z1984,(R Z7351 u16 16),Z1984,Z1984⟩,Z3193⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5159 u78 78) u100 100) u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z6885 u16 16),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u109 Z2316 109),Z7459,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3616⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R Z5305 u112 112),(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u93 Z1493 93),(R (R Z7030 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2558 113),Z7628,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3980 u78 78)⟩,⟨⟨Z991,(R (R Z5669 u27 27) u124 124),Z991,Z991⟩,⟨Z1659,Z7239,Z1659,Z1659⟩,⟨(R Z2839 u87 87),(R (R Z7740 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5057 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z6752,Z1131,Z1131⟩,⟨Z2021,(R Z7384 u16 16),Z2021,Z2021⟩,Z3237⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5180 u78 78) u106 106) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z6927 u16 16),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u45 Z2339 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3686⟩,⟨⟨(R Z697 u16 16),(R Z5362 u27 27),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1515 93),Z7107,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2652,Z7649,Z2652,Z2652⟩,(R Z4160 u78 78)⟩,⟨⟨Z1007,(R (R Z5706 u27 27) u124 124),Z1007,Z1007⟩,⟨Z1746,Z7284,Z1746,Z1746⟩,⟨(R u113 Z2928 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4724 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4753 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R (R Z5756 u100 100) u112 112),Z1018,Z1018⟩,⟨(R (R Z1778 u100 100) u106 106),(R (R Z7291 u64 64) u128 128),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,⟨(R u26 Z2956 26),Z7784,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z5065 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,(R Z6767 u16 16),Z1136,Z1136⟩,⟨(R (R Z2043 u99 99) u111 111),(R Z7393 u16 16),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z383,(R (R Z5186 u78 78) u112 112),Z383,Z383⟩,⟨(R u93 Z1292 93),Z6933,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7502,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3712⟩,⟨⟨(R Z749 u16 16),Z5380,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1530 26),(R (R Z7117 u64 64) u128 128),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7654,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,(R (R Z5780 u112 112) u124 124),Z1034,Z1034⟩,⟨(R Z1863 u44 44),(R Z7310 u16 16),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7829 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z273,(R Z5087 u78 78),Z273,Z273⟩,⟨(R u23 Z1153 23),(R (R Z6805 u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2064,Z7417,Z2064,Z2064⟩,Z3378⟩,⟨⟨Z399,(R Z5248 u27 27),Z399,Z399⟩,⟨(R u26 Z1320 26),Z6967,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u113 Z2513 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5464 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1581 23),(R (R Z7172 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u56 Z2750 56),Z7678,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4846 u27 27) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R (R Z5823 u106 106) u112 112),Z1098,Z1098⟩,⟨Z1965,(R Z7333 u16 16),Z1965,Z1965⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z309,(R (R Z5137 u27 27) u78 78),Z309,Z309⟩,⟨(R u23 Z1171 23),Z6865,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2221 43),Z7440,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3496⟩,⟨⟨(R u43 Z530 43),(R Z5283 u100 100),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1412 u75 75) u123 123),Z7005,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u49 Z2531 49),Z7600,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩,⟨⟨Z936,(R (R Z5500 u112 112) u124 124),Z936,Z936⟩,⟨Z1636,(R (R Z7201 u64 64) u128 128),Z1636,Z1636⟩,⟨(R u56 Z2795 56),(R (R Z7711 u64 64) u128 128),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4570 u112 112)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4880 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,(R Z5868 u112 112),Z1114,Z1114⟩,⟨Z1990,(R Z7360 u16 16),Z1990,Z1990⟩,(R Z3205 u128 128)⟩,⟨⟨Z354,(R (R Z5166 u78 78) u106 106),Z354,Z354⟩,⟨(R u56 Z1216 56),Z6913,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7474,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3633⟩,⟨⟨(R u109 Z657 109),(R Z5315 u27 27),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1498 93),Z7049,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2602 113),Z7633,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4031 u112 112)⟩,⟨⟨Z996,(R (R Z5681 u27 27) u106 106),Z996,Z996⟩,⟨Z1672,Z7253,Z1672,Z1672⟩,⟨(R u56 Z2847 56),Z7757,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4675 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4760 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R Z5763 u112 112),Z1022,Z1022⟩,⟨(R Z1782 u106 106),(R Z7295 u16 16),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u26 Z2962 26),(R (R Z7793 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z249,(R Z5071 u78 78),Z249,Z249⟩,⟨Z1140,(R Z6775 u16 16),Z1140,Z1140⟩,⟨(R (R Z2048 u99 99) u111 111),Z7398,(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,Z3321⟩,⟨⟨Z387,Z5193,Z387,Z387⟩,⟨(R u26 Z1308 26),Z6937,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7511 u64 64) u128 128),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3758⟩,⟨⟨Z764,(R (R Z5403 u106 106) u112 112),Z764,Z764⟩,⟨Z1535,Z7140,Z1535,Z1535⟩,⟨(R u113 Z2713 113),Z7658,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4793 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5787 u124 124),Z1038,Z1038⟩,⟨(R u109 Z1918 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u45 Z3108 45),Z7834,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z286,(R (R Z5096 u78 78) u106 106),Z286,Z286⟩,⟨(R u23 Z1157 23),Z6819,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u56 Z2068 56),(R (R Z7422 u64 64) u128 128),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3451⟩,⟨⟨Z404,(R Z5256 u27 27),Z404,Z404⟩,⟨(R u26 Z1324 26),Z6973,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u113 Z2518 113),Z7568,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1601 93),(R Z7176 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2770,Z7682,Z2770,Z2770⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R Z5831 u112 112),Z1102,Z1102⟩,⟨Z1973,(R Z7338 u16 16),Z1973,Z1973⟩,Z3178⟩,⟨⟨(R u23 Z317 23),(R (R Z5151 u78 78) u106 106),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1203 23),(R (R Z6873 u64 64) u128 128),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u45 Z2299 45),Z7448,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3521⟩,⟨⟨(R u76 Z605 76),(R Z5295 u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1428 26),Z7018,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩,⟨⟨(R Z983 u87 87),(R Z5507 u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u23 Z2807 23),Z7725,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z4584⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4892 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1124,Z6725,Z1124,Z1124⟩,⟨Z1994,(R Z7366 u16 16),Z1994,Z1994⟩,Z3209⟩,⟨⟨Z360,(R Z5171 u78 78),Z360,Z360⟩,⟨(R u56 Z1220 56),(R Z6919 u16 16),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u45 Z2332 45),Z7479,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3654⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5324 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1503 93),(R Z7055 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u56 Z2633 56),Z7640,(R u56 Z2633 56),(R u56 Z2633 56)⟩,(R Z4124 u78 78)⟩,⟨⟨Z1000,(R (R (R Z5695 u27 27) u106 106) u124 124),Z1000,Z1000⟩,⟨(R Z1676 u128 128),(R (R Z7264 u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u56 Z2856 56),(R (R Z7762 u64 64) u128 128),(R u56 Z2856 56),(R u56 Z2856 56)⟩,(R Z4692 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4766 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R Z5769 u112 112),Z1026,Z1026⟩,⟨(R u43 Z1801 43),(R Z7301 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7807 u64 64) u128 128),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z262,(R Z5078 u78 78),Z262,Z262⟩,⟨Z1144,Z6781,Z1144,Z1144⟩,⟨Z2054,Z7405,Z2054,Z2054⟩,Z3351⟩,⟨⟨Z391,(R Z5203 u112 112),Z391,Z391⟩,⟨(R u26 Z1312 26),(R (R Z6945 u64 64) u128 128),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u49 Z2505 49),Z7533,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3762⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z5415 u124 124),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1539,(R (R Z7157 u64 64) u128 128),Z1539,Z1539⟩,⟨(R u113 Z2720 113),Z7668,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5797 u100 100) u112 112),Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R Z7323 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u45 Z3119 45),(R (R Z7839 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z295 u78 78),(R Z5101 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),Z6824,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z2099 u112 112) u120 120),Z7428,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3458⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R Z5271 u106 106),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1387,Z6979,Z1387,Z1387⟩,⟨(R u49 Z2523 49),Z7574,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3859⟩,⟨⟨Z906,(R (R Z5478 u100 100) u124 124),Z906,Z906⟩,⟨(R u93 Z1610 93),(R Z7183 u16 16),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2780,(R (R Z7686 u64 64) u128 128),Z2780,Z2780⟩,(R Z4476 u27 27)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4865 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,(R (R (R Z5854 u106 106) u112 112) u124 124),Z1106,Z1106⟩,⟨Z1981,(R Z7343 u16 16),Z1981,Z1981⟩,(R Z3182 u64 64)⟩,⟨⟨Z335,(R Z5156 u78 78),Z335,Z335⟩,⟨(R u23 Z1207 23),(R (R Z6880 u64 64) u128 128),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 Z2310 45),Z7455,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5301 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1447 76),Z7024,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2555 113),Z7620,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3886⟩,⟨⟨(R Z988 u87 87),(R Z5665 u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1653,Z7235,Z1653,Z1653⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7731 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R Z4628 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4897 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,Z6736,Z1128,Z1128⟩,⟨Z2017,(R Z7379 u16 16),Z2017,Z2017⟩,(R Z3234 u64 64)⟩,⟨⟨Z369,(R Z5176 u78 78),Z369,Z369⟩,⟨Z1241,(R Z6924 u16 16),Z1241,Z1241⟩,⟨(R u45 Z2336 45),Z7484,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3677⟩,⟨⟨(R Z694 u16 16),(R (R Z5357 u27 27) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1510 93),Z7078,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u56 Z2646 56),Z7646,(R u56 Z2646 56),(R u56 Z2646 56)⟩,(R Z4150 u78 78)⟩,⟨⟨Z1004,(R (R Z5700 u27 27) u112 112),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7281,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7767 u64 64) u128 128),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,(R Z4707 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4778 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R (R Z5774 u106 106) u112 112),Z1030,Z1030⟩,⟨Z1856,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1856,Z1856⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R Z7817 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z269,(R (R Z5082 u78 78) u106 106),Z269,Z269⟩,⟨(R u23 Z1149 23),(R (R Z6792 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2058,Z7411,Z2058,Z2058⟩,Z3359⟩,⟨⟨Z395,(R Z5217 u112 112),Z395,Z395⟩,⟨(R u26 Z1316 26),Z6960,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u113 Z2509 113),Z7548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3773⟩,⟨⟨Z811,(R (R Z5449 u27 27) u112 112),Z811,Z811⟩,⟨Z1560,(R (R Z7166 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u56 Z2737 56),Z7674,(R u56 Z2737 56),(R u56 Z2737 56)⟩,(R Z4241 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5808 u100 100) u112 112) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,(R Z7328 u16 16),Z1955,Z1955⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5132 u27 27) u78 78) u106 106),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1165 23),(R (R Z6847 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2175,Z7432,Z2175,Z2175⟩,Z3467⟩,⟨⟨Z477,Z5276,Z477,Z477⟩,⟨(R Z1407 u75 75),Z6997,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u49 Z2527 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3866⟩,⟨⟨(R Z931 u90 90),(R (R Z5494 u106 106) u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1623 u87 87),Z7191,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2784 u120 120),Z7695,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4557⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4871 u100 100) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1110,(R (R Z5861 u106 106) u124 124),Z1110,Z1110⟩,⟨Z1985,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1985,Z1985⟩,Z3201⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5160 u78 78) u100 100) u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6889,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 Z2317 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3618⟩,⟨⟨Z618,(R Z5306 u112 112),Z618,Z618⟩,⟨(R u93 Z1494 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2575,(R (R Z7629 u64 64) u128 128),Z2575,Z2575⟩,(R Z4003 u27 27)⟩,⟨⟨Z992,(R Z5670 u27 27),Z992,Z992⟩,⟨Z1662,Z7242,Z1662,Z1662⟩,⟨(R u56 Z2841 56),(R (R Z7747 u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5058 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,(R (R Z6763 u64 64) u128 128),Z1132,Z1132⟩,⟨Z2022,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z3252⟩,⟨⟨(R Z379 u16 16),(R (R Z5181 u78 78) u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z6928 u16 16),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u109 Z2363 109),Z7489,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3688⟩,⟨⟨Z724,(R Z5373 u100 100),Z724,Z724⟩,⟨(R u93 Z1516 93),Z7108,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7650,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4164 u78 78)⟩,⟨⟨Z1008,(R Z5707 u27 27),Z1008,Z1008⟩,⟨Z1749,(R (R Z7286 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u113 Z2937 113),Z7780,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4728 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27240 ok27240)
