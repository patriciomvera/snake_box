import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s41355 : Store4 := (N (N (N (N (N (L 3589 26130210416748 15344344246284 3589) (L 7612490269928584 47269404 6485350702664716 7612490269928584) (L 17071647 7895887229528080 17071647 17071647) (L 114331 8948672842192936 114331 114331)) (N (L 9804452357 220441 29977296946 9804452357) (L 30783396517 14182429793324 14318389207096 30783396517) (L 14114132489 7471889128649752 14114132489 14114132489) (L 30726757 17340426125356 30726757 30726757)) (N (L 27552717445 214345 15349989276714 27552717445) (L 14642600491 14045667956808 14642600491 14642600491) (L 14919441935 14591636559900 14919441935 14919441935) (L 62772939 15418152484922 62772939 62772939)) (N (L 40708755 201607 16797534316612 40708755) (L 24877812373 15412515321872 24877812373 24877812373) (L 32940337861 16515264434206 32940337861 32940337861) (L 64874163 8951425916250184 64874163 64874163))) (N (N (L 75399 66975423 14519711049742 75399) (L 12803069781130 30115938332 14315163262990 12803069781130) (L 42966744112 13764315330584 42966744112 42966744112) (L 48719 14041341788200 48719 48719)) (N (L 20573393541 208165 32807665780 20573393541) (L 5513169417 30115981408 8315216164049956 5513169417) (L 8177645701662856 8880226095370264 8177645701662856 8177645701662856) (L 8601235784829092 8881053413451820 8601235784829092 8601235784829092)) (N (L 9505144613903882 210263 29985120304 9505144613903882) (L 62216869 14596229081166 62216869 62216869) (L 10892384841 13768878748700 10892384841 10892384841) (L 32408721069 8880642975636538 32408721069 32408721069)) (N (L 24333593235 33874049059 7327988395808776 24333593235) (L 31227443 7048438636105744 31227443 31227443) (L 60999 15417363447838 60999 60999) (L 64342709 8951426721556558 64342709 64342709))) (N (N (L 9710085 203659 14527764144142 9710085) (L 7824008820896910 13770109259806 12666437398564 7824008820896910) (L 28642218693 8877339877325848 28642218693 28642218693) (L 7931769028452512 8951009304419368 7931769028452512 7931769028452512)) (N (L 3938827 204081 15971281588260 3938827) (L 14107824649 14594750326842 14319173532720 14107824649) (L 10354461197 8952244107526168 10354461197 10354461197) (L 119401 28501387328 119401 119401)) (N (L 6581132813 221537 13081418431544 6581132813) (L 31988468878 17347424090208 31988468878 31988468878) (L 28105872017 15420031537180 28105872017 28105872017) (L 25168269071462 32264720448 25168269071462 25168269071462)) (N (L 8138259 17476662393872 7329775102217224 8138259) (L 24877551768 24196972560 24877551768 24877551768) (L 102039 32253706270 102039 102039) (L 126709 28364553770 126709 126709))) (N (N (L 10228231 203023 14524544479252 10228231) (L 26147 15415736553507 16240655521834 26147) (L 27041351 7470927055968280 27041351 27041351) (L 117411 15417367117868 117411 117411)) (N (L 72205 215355 14526159816742 72205) (L 15967659051144 27431573568 15967659051144 15967659051144) (L 28105345677 11842310131740 28105345677 28105345677) (L 63296201 17345004238926 63296201 63296201)) (N (L 21647138441 197999 15352410447934 21647138441) (L 32664021683 6554757911556112 32664021683 32664021683) (L 8459670569717904 17483234322460 8459670569717904 8459670569717904) (L 32409246441 17483234322496 32409246441 32409246441)) (N (L 9857679021583368 14594741413912 11291505739788 9857679021583368) (L 49112731 14175560040464 49112731 49112731) (L 111305 8881051534403614 111305 111305) (L 33355379 14523736024072 33355379 33355379)))) (N (N (N (L 9735 129781 15347297047564 9735) (L 7616019 26221245468 14312462639116 7616019) (L 33324603 16522776985616 33324603 33324603) (L 128715 14592732342312 128715 128715)) (N (L 9808654857 217373 29980442686 9808654857) (L 8034428933981316 17340436379692 15968461967422 8034428933981316) (L 5912387943877871624 8949632767390744 5912387943877871624 5912387943877871624) (L 30722597 8880228779724844 30722597 30722597)) (N (L 14038137640068 218445 16246161070122 14038137640068) (L 6588484109 32264783432 6588484109 6588484109) (L 6020121941324106766 17477865592860 6020121941324106766 6020121941324106766) (L 8812479994762410 7472855764734010 8812479994762410 8812479994762410)) (N (L 7400970914441363 215421 16383609986128 7400970914441363) (L 64318101 5921851526102032 64318101 64318101) (L 7755433910044820 6556134180149278 7755433910044820 7755433910044820) (L 16807945813 8951014136257612 16807945813 16807945813))) (N (N (L 99979 66976497 14521858541582 99979) (L 38125450252 63014428 11703824700436 38125450252) (L 35395 32252114968 35395 35395) (L 114383 17339889254440 114383 114383)) (N (L 27017941637 207143 15347303339044 27017941637) (L 14105727527 33874077820 8175440747327524 14105727527) (L 20747787 8880500973279256 20747787 20747787) (L 29150791 8952246791880748 29150791 29150791)) (N (L 38084231 210267 32002333744 38084231) (L 50157223 17482447125582 50157223 50157223) (L 10892382737 17342305170460 10892382737 10892382737) (L 32408717997 8881055292500026 32408717997 32408717997)) (N (L 28628560517 13423421184016 11015016163336 28628560517) (L 10915272581991446 16515260764176 10915272581991446 10915272581991446) (L 111315 12803045880862 111315 111315) (L 32943483573 16522794811476 32943483573 32943483573))) (N (N (L 39129733 209815 16246153730062 39129733) (L 30241275545 15419376713758 16239850215460 30241275545) (L 28641168005 6555858496933912 28641168005 28641168005) (L 51779 8951421621282856 51779 51779)) (N (L 11279883 199987 16383598451748 11279883) (L 24874667657 32261097018 8177094309748804 24874667657) (L 14651005453 11566088993820 14651005453 14651005453) (L 12673603213496360 34138553408 12673603213496360 12673603213496360)) (N (L 10884489743 207203 14527775154232 10884489743) (L 6588486161 33885881980 6588486161 6588486161) (L 32401365705 14595931543580 32401365705 32401365705) (L 32409243343 15420568410176 32409243343 32409243343)) (N (L 40185491 13422886408216 7330599735944200 40185491) (L 16525325875 15417359777808 16525325875 16525325875) (L 25473621 16519559417886 25473621 25473621) (L 125673 15343269451784 125673 125673))) (N (N (L 43848327 215313 15971277393940 43848327) (L 91811 32263458856 24738033712 91811) (L 60658375 8948670694709272 60658375 60658375) (L 118435 12804924929068 118435 118435)) (N (L 6047408653 211265 15971282112550 6047408653) (L 10492234943190562 28505319488 10492234943190562 10492234943190562) (L 31867640517 14041341775900 31867640517 31867640517) (L 8460291869348008 17345809545300 8460291869348008 8460291869348008)) (N (L 28089588361 209263 16247776925758 28089588361) (L 8527424074368146 7891764060893200 8527424074368146 8527424074368146) (L 42563 33885845532 42563 42563) (L 32409244369 33885845568 32409244369 32409244369)) (N (L 21649239689 32252134936 12665895284748 21649239689) (L 49113773 17336668028944 49113773 49113773) (L 42523 8952244912832542 42523 42523) (L 66451131 14525346642952 66451131 66451131)))) (N (N (N (L 34323 130687 14525347691532 34323) (L 8140299 27700010012 7331424906542092 8140299) (L 66944699 17486997158928 66944699 66944699) (L 59095765 17478950386728 59095765 59095765)) (N (L 4758337233298133510 213279 28374548560 4758337233298133510) (L 10351220159693830 47218723 16245755795536 10351220159693830) (L 31325522569 14588952215576 31325522569 31325522569) (L 61196997 16520099960876 61196997 61196997)) (N (L 14041896524420 221519 28366627888 14041896524420) (L 10558616212359180 14183643782220 10558616212359180 10558616212359180) (L 32132404879 27427641372 32132404879 32132404879) (L 16805841485 8950599403475002 16805841485 16805841485)) (N (L 11416119827 210303 16386429344872 11416119827) (L 14968359 7469963909544976 14968359 14968359) (L 45651 7893140329486366 45651 45651) (L 13097123365570644 8951426453121100 13097123365570644 13097123365570644))) (N (N (L 68101 129761 29967802382 68101) (L 10069194215795726 34142485532 14315164835860 10069194215795726) (L 104131 6062590089247768 104131 104131) (L 24202299617360 7473128226723880 24202299617360 24202299617360)) (N (L 27022144137 203051 15348377084964 27022144137) (L 6587435529 25007259706 15965226033190 6587435529) (L 53843595 8880638412233752 53843595 53843595) (L 64869095 25011716154 64869095 64869095)) (N (L 41754251 221531 14526162962482 41754251) (L 62750379 32267929172 62750379 62750379) (L 13040392721 27669331996 13040392721 13040392721) (L 8882986311862444 8952248670928954 8882986311862444 8882986311862444)) (N (L 14588969297028 21915271184 21510512648 14588969297028) (L 17068569 6556132301101072 17068569 17068569) (L 111255 16517680362526 111255 111255) (L 33353319 17487014984788 33353319 33353319))) (N (N (L 43326085 201993 29972572180 43326085) (L 15414813339792 17343522076702 15965240741926 15414813339792) (L 8036632798268098 7470652178059288 8036632798268098 8036632798268098) (L 58987 17349564495912 58987 58987)) (N (L 44898955 208179 14522670142502 44898955) (L 31321313957 17342315427898 31321313957 31321313957) (L 11688643994620940 21223193628 11688643994620940 11688643994620940) (L 32407670473 17344198932552 32407670473 32407670473)) (N (L 9573450028423176 202089 16247775352888 9573450028423176) (L 20899323729960 34154317438 20899323729960 20899323729960) (L 32401365649 14596199980060 32401365649 32401365649) (L 63299279 14596199980096 63299279 63299279)) (N (L 41758343 13425302336536 7331836686534664 41758343) (L 11056284949046314 12801166832656 11056284949046314 11056284949046314) (L 25473561 16520096290846 25473561 25473561) (L 119481 28361953288 119481 119481))) (N (N (L 43855495 198933 16795911120916 43855495) (L 5263725831013024772 17477338463272 31180509232 5263725831013024772) (L 102985 14592728147992 102985 102985) (L 124611 8879266707043372 124611 124611)) (N (L 4829408839209325572 220481 16383598976038 4829408839209325572) (L 45438603 62998080 45438603 45438603) (L 8318658068976836 17339889242140 8318658068976836 8318658068976836) (L 28628523 17484859112544 28628523 28628523)) (N (L 7329364009621640 200053 16797532743742 7329364009621640) (L 32931932851 10877012555792 32931932851 32931932851) (L 124627 12392095830046 124627 124627) (L 63298257 16520107300936 63298257 63298257)) (N (L 29165431433 17476664491032 15964430192652 29165431433) (L 48851116 8880225021628432 48851116 48851116) (L 12182189156897818 12392635324456 12182189156897818 12182189156897818) (L 65922747 15352396292104 65922747 65922747)))) (N (N (N (L 75397 13449173378055230 15352397340684 75397) (L 41760395 28505319452 21512085518 41760395) (L 8740696625 11840162641944 8740696625 8740696625) (L 66435797 16517682983976 66435797 66435797)) (N (L 27015844487 199973 31730778220 27015844487) (L 15828072088710 27700062286 6485353923890212 15828072088710) (L 7614145052117128 17475181248536 7614145052117128 7614145052117128) (L 62245541 8880641096588332 62245541 62245541)) (N (L 10607664647 214357 29980392496 10607664647) (L 45438605 32265832012 45438605 45438605) (L 8389164252632206 63006748 8389164252632206 8389164252632206) (L 12814616116631596 8950874281383994 12814616116631596 12814616116631596)) (N (L 9712814068605956 217471 16799283079276 9712814068605956) (L 16544279 6063276210278416 16544279 16544279) (L 42567 24200642590 42567 42567) (L 32947153589 17349573933132 32947153589 32947153589))) (N (N (L 18092549 199555 15349176627214 18092549) (L 25677872795 12803741611038 7331425980283924 25677872795) (L 11427678725 7188490004479000 11427678725 11427678725) (L 59095761 8950871865464872 59095761 59095761)) (N (L 7048439726935172 212269 15349987703844 7048439726935172) (L 14103628297 14043780519994 8316179042037802 14103628297) (L 8247326714725514 8881050729097240 8247326714725514 8247326714725514) (L 62770855 17479758838842 62770855 62770855)) (N (L 54345359 215393 16246163167282 54345359) (L 62738063 17483252431956 62738063 62738063) (L 30253883085 33855406108 30253883085 30253883085) (L 8882986310277292 14045636759616 8882986310277292 8882986310277292)) (N (L 14592728181380 15419373043728 16239307053064 14592728181380) (L 24877814425 16515797637136 24877814425 24877814425) (L 114375 14039999610910 114375 114375) (L 130807 8954177916565600 130807 130807))) (N (N (L 51726981 199949 14522665423892 51726981) (L 30107054224 12804414010408 12667242704938 30107054224) (L 8036632797480068 8948395816800280 8036632797480068 8036632797480068) (L 118501 24204312620 118501 118501)) (N (L 53288587 198969 14524549197862 53288587) (L 15967659052196 17480968371258 15967659052196 15967659052196) (L 31863445189 15414394371100 31863445189 31863445189) (L 63296229 32265824332 63296229 63296229)) (N (L 9575653213214728 200045 15350799829054 9575653213214728) (L 91699 5569595485728784 91699 91699) (L 32405562001 17482429013020 32405562001 32405562001) (L 66969319 17482429013056 66969319 66969319)) (N (L 7656974857 26212335640 8599298724896776 7656974857) (L 5660817893911712794 8879262948946960 5660817893911712794 5660817893911712794) (L 111317 8880639217540126 111317 111317) (L 33356411 14522125405192 33356411 33356411))) (N (N (L 5507387911 208149 28364587050 5507387911) (L 23264053893 23128211500 13080633310258 23264053893) (L 14114132549 17478946192408 14114132549 14114132549) (L 28627557 14179318136876 28627557 28627557)) (N (L 23257750155 202053 29975142442 23257750155) (L 8245948021818506 34124365859 8245948021818506 8245948021818506) (L 8318657665534092 23102248988 8318657665534092 8318657665534092) (L 62773995 13768878751802 62773995 62773995)) (N (L 14315164080264 209269 16246167885892 14315164080264) (L 24340417173 12801165244432 24340417173 24340417173) (L 15725791765 7189178004557854 15725791765 15725791765) (L 30729779 16520375737416 30729779 30729779)) (N (L 6484940155332744 26216517660 5992632050796556 6484940155332744) (L 97855 8950868644239376 97855 97855) (L 128733 7470929203451944 128733 128733) (L 16809519725 16247762769928 16809519725 16809519725))))) (N (N (N (N (L 5637 51035564140 29972568076 5637) (L 7612490269927560 47220252 11701114131468 7612490269927560) (L 33325631 16521166366736 33325631 33325631) (L 108235 24203264040 108235 108235)) (N (L 5509489161 211229 28368257080 5509489161) (L 6345029317903492 15419380383788 15967656661048 6345029317903492) (L 5912387943877872708 7894101596861464 5912387943877872708 5912387943877872708) (L 28625477 17477865603116 28625477 28625477)) (N (L 27560059533 203083 14526160865322 27560059533) (L 6051088909 14183106911304 6051088909 6051088909) (L 14918915599 15416273426460 14918915599 14918915599) (L 62772907 32261046330 62772907 62772907)) (N (L 47000211 211325 15971293122640 47000211) (L 32931932837 32250017808 32931932837 32931932837) (L 29718055573 8878027877404702 29718055573 29718055573) (L 65922739 8952250549977160 65922739 65922739))) (N (N (L 99975 66969279 21512103438 99975) (L 3899402765 62932508 15964430716942 3899402765) (L 21998972989488 14039194286104 21998972989488 21998972989488) (L 65119 14591099699240 65119 65119)) (N (L 22720877189 197927 14522132745252 22720877189) (L 14103629349 33870116899 12666410131492 14103629349) (L 104011 8950594840072216 104011 104011) (L 118375 8951422158153772 118375 118375)) (N (L 21378702987 213335 31197024304 21378702987) (L 31855037069 15420862808142 31855037069 31855037069) (L 13040393805 14593515615260 13040393805 13040393805) (L 31871310509 8951011720338490 31871310509 31871310509)) (N (L 28628560531 13420736819216 8313150821636104 28628560531) (L 13389335 7189176125509648 13389335 13389335) (L 36375 32259521566 36375 36375) (L 64334517 16522793238606 64334517 64334517))) (N (N (L 18098693 205711 15352397864974 18098693) (L 7824008820894862 14044987168798 13078754262052 7824008820894862) (L 30789702341 8947708622027800 30789702341 30789702341) (L 52837 7895890450753576 52837 52837)) (N (L 7084555 207153 15972892200996 7084555) (L 24874667685 15418170064954 7331430006815794 24874667685) (L 14649955853 17349560301592 14649955853 14649955853) (L 24753131276360 30112006208 24753131276360 24753131276360)) (N (L 10876100109 197987 14525359225912 10876100109) (L 31993713806 17484854656096 31993713806 31993713806) (L 30253883025 32264720412 30253883025 30253883025) (L 25166254492750 17344184225856 25166254492750 25166254492750)) (N (L 11795 17480957361168 7330049980126216 11795) (L 95803 13768092323856 95803 95803) (L 126615 17338547077150 126615 126615) (L 126697 28369796670 126697 126697))) (N (N (L 6036999 206095 14525349788692 6036999) (L 84643 15415754145832 16378094476330 84643) (L 20745735 7893139524179992 20745735 20745735) (L 120551 32259528748 120551 120551)) (N (L 3896777227 217403 15350793537574 3896777227) (L 87595 27691621440 87595 87595) (L 31867642573 24203251740 31867642573 31867642573) (L 63296169 17482443193422 63296169 63296169)) (N (L 28089589385 201071 15971288404030 28089589385) (L 12806028870802 10464704606224 12806028870802 12806028870802) (L 8459670569193616 32271024156 8459670569193616 8459670569193616) (L 63299309 32271024192 63299309 63299309)) (N (L 9857679021582344 15419375140888 11703822603276 9857679021582344) (L 49108635 14587878473744 49108635 49108635) (L 56988313 8951420279105566 56988313 56988313) (L 33355371 15348369744904 33355371 33355371)))) (N (N (N (L 34311 129773 29967278092 34311) (L 7616011 42762268 16236615327756 7616011) (L 17062196767 8881874289082384 17062196767 17062196767) (L 104091 15417366069288 104091 104091)) (N (L 4757210232804084740 218397 28371402820 4757210232804084740) (L 8034429470852228 17343525746732 16380778830910 8034429470852228) (L 31327621831 13764315349016 31327621831 31327621831) (L 26511909 8950597524426796 26511909 26511909)) (N (L 7189451020506244 210255 16247771682858 7189451020506244) (L 14642600485 17344202864712 14642600485 14642600485) (L 6020685853485732878 25011713052 6020685853485732878 6020685853485732878) (L 121453 7895068232945722 121453 121453)) (N (L 76309 217469 16385220598864 76309) (L 32930876053 6062589015505936 32930876053 32930876053) (L 8600134121530516 11840973199390 8600134121530516 8600134121530516) (L 16807938645 7895895282591820 16807938645 16807938645))) (N (N (L 83603 130801 15346492262414 83603) (L 19520230533132 33865660444 21513658388 19520230533132) (L 38467 17337741752344 38467 38467) (L 130783 17477328732200 130783 130783)) (N (L 22722978441 208167 22033489956 22722978441) (L 14107824679 34138572414 8316178236731428 14107824679) (L 5948486421909898250 8950869717981208 5948486421909898250 5948486421909898250) (L 29150759 17349565544492 29150759 29150759)) (N (L 41755279 212315 14524552343602 41755279) (L 44912271 15421659725908 44912271 44912271) (L 13040393745 17479744648220 13040393745 13040393745) (L 34020383437 8951424037201978 34020383437 34020383437)) (N (L 28635902613 24201994256 7328538151626760 28635902613) (L 10915272580418582 8878025998356496 10915272580418582 10915272580418582) (L 114393 7190414955148318 114393 114393) (L 8883330578753716 8881883415887956 8883330578753716 8883330578753716))) (N (N (L 43324037 222127 16247764342798 43324037) (L 30241275537 32255065118 11704633152550 30241275537) (L 30788651653 11565289984024 30788651653 30788651653) (L 54887 16522783277096 54887 54887)) (N (L 19682827 202035 16385209064484 19682827) (L 31321313959 32261047866 31321313959 31321313959) (L 14649952781 11840967949340 14649952781 14649952781) (L 24753131261992 14183102979144 24753131261992 24753131261992)) (N (L 6581131785 209251 15971286831160 6581131785) (L 8737020433 34154282019 8737020433 8737020433) (L 28105347729 32265771036 28105347729 28105347729) (L 63299303 32265771072 63299303 63299303)) (N (L 41759383 13423423281176 6697693350490120 41759383) (L 7932237339 32259514384 7932237339 7932237339) (L 23374409 8880226900676638 23374409 23374409) (L 125625 14518904167432 125625 125625))) (N (N (L 52236935 216337 16246155302932 52236935) (L 84517 17339899508776 25543343152 84517) (L 52792967 12806021739544 52792967 52792967) (L 124651 7190416834196524 124651 124651)) (N (L 10342375949 213313 15972892725286 10342375949) (L 10492233063875594 30107549760 10492233063875594 10492233063875594) (L 29715958413 14591099686940 29715958413 29715958413) (L 120427 17483248499796 120427 120427)) (N (L 28093784717 218023 16383605267518 28093784717) (L 16655124874386 16513113272336 16655124874386 16655124874386) (L 58963 34154282012 58963 58963) (L 63299281 34154282048 63299281 63299281)) (N (L 21649238665 32263450648 13078212148236 21649238665) (L 66418357 17474107506704 66418357 66418357) (L 63051 17349561874462 63051 63051) (L 66975475 15349980363784 66975475 66975475)))) (N (N (N (L 4650039322884967428 13449173917031518 15349981412364 4650039322884967428) (L 15482395 28476196380 8316587332369420 15482395) (L 34275686047 8954167179147280 34275686047 34275686047) (L 59095757 12804388058152 59095757 59095757)) (N (L 4758337233298133508 218399 29985161296 4758337233298133508) (L 44387975 47269440 16383194750032 44387975) (L 31329723081 15413589082136 31329723081 31329723081) (L 61196965 8880503657633836 61196965 61196965)) (N (L 73231 206161 29977240624 73231) (L 45438629 14595952257100 45438629 45438629) (L 32132402831 27696077852 32132402831 32132402831) (L 16805829165 7473130642643002 16805829165 16805829165)) (N (L 3898878469 211867 16798746208360 3898878469) (L 14968343 16513918581776 14968343 14968343) (L 45639 16515801307166 45639 45639) (L 64349909 16522792714316 64349909 64349909))) (N (N (L 3412485 123617 14523737596942 3412485) (L 10069198377858070 11566791020574 15964432289812 10069198377858070) (L 100933 12390752074776 100933 100933) (L 24202299617360 7895340694935592 24202299617360 24202299617360)) (N (L 5921439234722948 204075 14524548673572 5921439234722948) (L 14105727525 24982093882 6697697377021990 14105727525) (L 61710027 8951007156935704 61710027 61710027) (L 61198023 15418174521402 61198023 61198023)) (N (L 54337163 207763 14317563715634 54337163) (L 62740111 17345805088852 62740111 62740111) (L 13040390673 28476211228 13040390673 13040390673) (L 8460567284127916 17349569214522 8460567284127916 8460567284127916)) (N (L 14592728181394 26210238480 12665894236168 14592728181394) (L 14963225 11839094151184 14963225 14963225) (L 108231 8879264827995166 108231 108231) (L 65143 8954176305952852 65143 65143))) (N (N (L 51714693 206089 14521860114452 51714693) (L 30107057304 17476666063902 16377557605414 30107057304) (L 7473132551373956 7892864646271000 7473132551373956 7473132551373956) (L 54851 17487003450408 54851 54851)) (N (L 53287563 210231 28363481126 53287563) (L 31317117577 17342305175098 31317117577 31317117577) (L 11688643591178252 13765120637980 11688643591178252 11688643591178252) (L 32407670441 17481637887048 32407670441 32407670441)) (N (L 9575649051678728 207209 16383603694648 9575649051678728) (L 20897309151248 17488612752508 20897309151248 20897309151248) (L 32405562057 15420836846620 32405562057 32405562057) (L 34288293583 15420836846656 34288293583 34288293583)) (N (L 10878118077574 20417889816 8177086256685064 10878118077574) (L 11056284949046298 7471888054907920 11056284949046298 11056284949046298) (L 23368217 8880501778585630 23368217 23368217) (L 61190841 29972566024 61190841 61190841))) (N (N (L 52252295 202005 28363014180 52252295) (L 10280713976038404 17477328733736 31717382192 10280713976038404) (L 14112034373 15417361874968 14112034373 14112034373) (L 100003 8949635451745324 100003 100003)) (N (L 4830535838627795972 222127 16795915839526 4830535838627795972) (L 61692587 63014464 61692587 61692587) (L 7754883078391948 17477328719900 7754883078391948 7754883078391948) (L 29152843 33885874300 29152843 29152843)) (N (L 14313150027912 202101 15352412020804 14313150027912) (L 47539877 11564209944592 47539877 47539877) (L 108179 6555859302240286 108179 108179) (L 63296209 8950876160432200 63296209 63296209)) (N (L 29173822101 17480959458328 16239308101644 29173822101) (L 66155700 8950593766330384 66155700 66155700) (L 114397 6556135522326568 114397 114397) (L 65918651 15971274248200 65918651 65918651)))) (N (N (N (L 83589 6885977045520137278 15972885909516 83589) (L 49102491 30089954844 12665895809038 49102491) (L 21998972989488 24199051288 21998972989488 21998972989488) (L 66435789 8879266170172456 66435789 66435789)) (N (L 22722974343 202021 31733923948 22722974343) (L 86569 30112006179 8174203796737060 86569) (L 8177095005538440 7472851201331224 8177095005538440 8177095005538440) (L 64342725 8951009841290284 64342725 64342725)) (N (L 10611335695 217429 28371355696 10611335695) (L 62216875 17344739735628 62216875 62216875) (L 8389164252630158 33870116892 8389164252630158 8389164252630158) (L 12815647311435820 7473268081597498 12815647311435820 12815647311435820)) (N (L 9716662359303172 219519 16799286225004 9716662359303172) (L 31227449 12392092160016 31227449 31227449) (L 61011 13768095993886 61011 61011) (L 66448085 17487012887628 66448085 66448085))) (N (N (L 5511685 199939 14525348215822 5511685) (L 25677872783 13425303909406 11429486808100 25677872783) (L 5840188786643076100 7469964983286808 5840188786643076100 5840188786643076100) (L 59095713 7473265665678376 59095713 59095713)) (N (L 7048439728771718 198961 14526159292452 7048439728771718) (L 7663276553 14044994508858 14317562913840 7663276553) (L 105037 8951419473799192 105037 105037) (L 64868007 26890768448 64868007 64868007)) (N (L 7258857692533894 217441 16247773780018 7258857692533894) (L 62750351 32271058528 62750351 62750351) (L 32401366733 34124365852 32401366733 32401366733) (L 122479 14183076237376 122479 122479)) (N (L 77335 32255057936 6485212726839304 77335) (L 48589481 8878300876265488 48589481 48589481) (L 126687 14177439088670 126687 126687) (L 126695 17488632937596 126695 126695))) (N (N (L 6907426824589445 203021 28358762516 6907426824589445) (L 18979 26216529960 13491876431914 18979) (L 101959 12392631130136 101959 101959) (L 120549 14042977572908 120549 120549)) (N (L 44906123 205113 15349182918694 44906123) (L 15965644998792 26894700608 15965644998792 15965644998792) (L 27567950477 32253688860 27567950477 27567950477) (L 32407669449 17482174757964 32407669449 32407669449)) (N (L 19499129481 203117 14319174328382 19499129481) (L 30176819 5921439209238544 30176819 30176819) (L 8459670569720008 15421642156060 8459670569720008 8459670569720008) (L 62770895 15421642156096 62770895 62770895)) (N (L 9855475836790792 13770107686936 8313288797461516 9855475836790792) (L 50165427 8949631693648912 50165427 50165427) (L 56994457 8951007962242078 56994457 56994457) (L 32831091 14522662278152 32831091 32831091))) (N (N (L 5509485063 211225 29975199786 5509485063) (L 24337795717 23103045676 16241729263666 24337795717) (L 10890807817 12802240574488 10890807817 10890807817) (L 30724709 14591636570156 30724709 30724709)) (N (L 27552717451 204101 14523744937002 27552717451) (L 88621 34134096960 88621 88621) (L 8318658068973708 13766999693340 8318658068973708 8318658068973708) (L 62248651 14043757707322 62248651 62248651)) (N (L 75283 203659 16247778498628 75283) (L 48589477 19344144400 48589477 48589477) (L 11970669802988612 7259546749259806 11970669802988612 11970669802988612) (L 6669628066400871474 8951013599386696 6669628066400871474 6669628066400871474)) (N (L 7610840062175368 23128201244 11288797267980 7610840062175368) (L 17071675 7895474912664592 17071675 17071675) (L 113307 7893141671663656 113307 113307) (L 26130210416748 16383591111688 26130210416748 26130210416748))))) (N (N (N (N (L 9733 66451181 15346491738124 9733) (L 79387 51210268 6485625580573708 79387) (L 17062723103 8881049655355408 17062723103 17062723103) (L 128723 14042976524328 128723 128723)) (N (L 9804456457 212253 29978869816 9804456457) (L 8034429471640226 32257426988 13494560786494 8034429471640226) (L 5911824443228325896 16517678789656 5911824443228325896 5911824443228325896) (L 28625445 7191378906877996 28625445 28625445)) (N (L 27560057477 212301 14527771484202 27560057477) (L 14641550885 14595423774792 14641550885 14641550885) (L 14918913551 32257366044 14918913551 14918913551) (L 65918635 17342305173562 65918635 65918635)) (N (L 47001235 212349 15972903735376 47001235) (L 47532693 17336668010512 47532693 47532693) (L 32939281045 8948396622106654 32939281045 32939281045) (L 8813030826419378 17487011839048 8813030826419378 8813030826419378))) (N (N (L 75403 8989227831901374 28361956366 75403) (L 19520230533132 62998044 6907563439311886 19520230533132) (L 42966741040 14588952197144 42966741040 42966741040) (L 48671 15415736565800 48671 48671)) (N (L 27015844485 200999 15346766466084 27015844485) (L 7663276583 33870136956 15964957597732 7663276583) (L 20748875 7473126079240216 20748875 20748875) (L 29151847 16522784325676 29151847 29151847)) (N (L 38084235 214359 31730751536 38084235) (L 62216845 32266356302 62216845 62216845) (L 10892384785 15418152481820 10892384785 10892384785) (L 34020383461 7895892866672698 34020383461 34020383461)) (N (L 28635900563 26210220048 11014210853896 28635900563) (L 10915272581997590 7470651104317456 10915272581997590 10915272581997590) (L 60951 17341508810782 60951 60951) (L 34021427925 8952251355283534 34021427925 34021427925))) (N (N (L 18106885 206083 15971275821070 18106885) (L 7824008685366414 14182426123294 14315704852516 7824008685366414) (L 27567426181 6063277284020248 27567426181 27567426181) (L 54885 16521172658216 54885 54885)) (N (L 11278859 208177 16246159497252 11278859) (L 22726658697 15419384053818 8317005554812984 22726658697) (L 14651005509 17486999256088 14651005509 14651005509) (L 24753131276328 63006784 24753131276328 24753131276328)) (N (L 6581132809 200035 15349992946744 6581132809) (L 31993711758 17484863044704 31993711758 31993711758) (L 32401366673 17344184225820 32401366673 32401366673) (L 32409245391 17481623703616 32409245391 32409245391)) (N (L 15895 26212317208 12662652035080 15895) (L 8471209515 14042970232848 8471209515 8471209515) (L 8670640303869078 17475986554910 8670640303869078 8670640303869078) (L 126649 31999188063 126649 126649))) (N (N (L 10231303 211217 15349983509524 10231303) (L 85667 15415736567336 16790411339818 85667) (L 27037191 16515799734296 27037191 27037191) (L 124647 17341512480812 124647 124647)) (N (L 10342373899 219451 14527770435622 10342373899) (L 14376785419 27700010048 14376785419 14376785419) (L 29717011085 12804386476060 29717011085 29717011085) (L 32407655081 15421664182356 32407655081 32407655081)) (N (L 28093784719 203119 15972899016766 28093784719) (L 16655125145250 7188076613873680 16655125145250 16655125145250) (L 108115 17347405463580 108115 108115) (L 32409246417 17347405463616 32409246417 32409246417)) (N (L 21649239701 32252118552 21511561228 21649239701) (L 65894059 15412515340304 65894059 65894059) (L 111257 16522780655646 111257 111257) (L 33355323 14524541333512 33355323 33355323)))) (N (N (N (L 9739 66448109 14524542382092 9739) (L 15481371 51150876 8315762698642444 15481371) (L 33324575 8952243033784336 33324575 33324575) (L 128667 32259526696 128667 128667)) (N (L 4758337232222555140 220445 29982015556 4758337232222555140) (L 85543 17480964701228 14319999819844 85543) (L 31327621829 14039194304536 31327621829 31327621829) (L 62247653 7262022529488940 62247653 62247653)) (N (L 14041896524426 213327 16383600024618 14041896524426) (L 14642600461 17481633430600 14642600461 14642600461) (L 6020685853485730830 47218716 6020685853485730830 6020685853485730830) (L 16805844557 16519566757946 16805844557 16805844557)) (N (L 3898878483 219517 16248990390376 3898878483) (L 8597655513548948 12390749977616 8597655513548948 8597655513548948) (L 8599858840176788 7189452882466846 8599858840176788 8599858840176788) (L 25580319073380 16521182095436 25580319073380 25580319073380))) (N (N (L 99987 130785 14522126978062 99987) (L 38125447180 33874049052 12665897381908 38125447180) (L 101059 17475181230104 101059 101059) (L 114335 7472853348814888 114335 114335)) (N (L 27017945737 197931 29973569572 27017945737) (L 14103629321 34142513278 8177090014781476 14103629321) (L 54368971 7473263518194712 54368971 54368971) (L 27037223 17487004498988 27037223 27037223)) (N (L 27824824975 215387 14525357653042 27824824975) (L 62740135 15421668114516 62740135 62740135) (L 13040392777 26862452764 13040392777 13040392777) (L 32408705709 16522787995706 32408705709 32408705709)) (N (L 28635900549 26219716624 11291504691208 28635900549) (L 94777 8948394743058448 94777 94777) (L 111303 7471889933956126 111303 111303) (L 126583 8952252160589908 126583 126583))) (N (N (L 51712645 198921 16383592684558 51712645) (L 30241272465 32263453726 22322110502 30241272465) (L 30791801541 7048439709847576 30791801541 30791801541) (L 58983 8881877510307880 58983 58983)) (N (L 37558923 205107 16795915315236 37558923) (L 31317118601 32263468090 31317118601 31317118601) (L 11688643994620996 24200625180 11688643994620996 11688643994620996) (L 24753130737704 15420053569608 24753130737704 24753130737704)) (N (L 10884489741 199017 15972897443896 10884489741) (L 8737018385 34154301054 8737018385 8737018385) (L 32405562061 17344721098780 32405562061 32405562061) (L 34288819919 17344721098816 34288819919 34288819919)) (N (L 40185479 26219720728 7331012052807688 40185479) (L 16524273195 17341505140752 16524273195 16524273195) (L 23374361 8950595645378590 23374361 23374361) (L 64344761 15343537888264 64344761 64344761))) (N (N (L 43851399 218385 16247765915668 43851399) (L 10276865685341188 17343524698152 26348652592 10276865685341188) (L 60661447 24199069720 60661447 60661447) (L 120515 7894104281216044 120515 120515)) (N (L 10346570253 215361 16246160021542 10346570253) (L 5372024290913567754 30115938368 5372024290913567754 5372024290913567754) (L 31863442061 15415736553500 31863442061 31863442061) (L 29153899 32271067232 29153899 29153899)) (N (L 28093784713 214387 16385215880254 28093784713) (L 48589491 8876926486720528 48589491 48589491) (L 109267 17488603052060 109267 109267) (L 63298281 17488603052096 63298281 63298281)) (N (L 24872563349 17339225536536 13490529011724 24872563349) (L 66418349 7472850127589392 66418349 66418349) (L 38427 17487000828958 38427 38427) (L 66975467 14526151952392 66975467 66975467)))) (N (N (N (L 69253 13449173917023294 15350786721804 69253) (L 15480331 28496930844 8317824282959884 15480331) (L 66944671 10878086297624 66944671 66944671) (L 66437853 7190416297325608 66437853 66437853)) (N (L 20573393543 220447 31193907304 20573393543) (L 60641959 47220288 16795511613520 60641959) (L 31327621769 32252133400 31327621769 31327621769) (L 64346853 8950872402335788 64346853 64346853)) (N (L 4165213707 211285 28368203824 4165213707) (L 23264578189 14595960645708 23264578189 23264578189) (L 8389164252632262 28501387292 8389164252632262 8389164252632262) (L 12815647313021004 16520103630906 12815647313021004 12815647313021004)) (N (L 11416121877 213375 16386966215788 11416121877) (L 31224371 8877338803584016 31224371 31224371) (L 61017 8878302755313694 61017 61017) (L 64349877 8881882342146124 64349877 64349877))) (N (N (L 5509637 34157486304 15348371317774 5509637) (L 10069198377858062 13422887981086 16239310198804 10069198377858062) (L 11428729413 10878095211544 11428729413 11428729413) (L 47270116440 16520098912296 47270116440 47270116440)) (N (L 7047339141565572 207147 15349182394404 7047339141565572) (L 7661177353 26221248570 8175441015762982 7661177353) (L 54367883 7895888303269912 54367883 54367883) (L 61197991 32261105722 61197991 61197991)) (N (L 41754247 211297 14527773581362 41754247) (L 50155151 17345813477460 50155151 50155151) (L 11827525788405776 30089969692 11827525788405776 11827525788405776) (L 8882986311850156 17487008169018 8882986311850156 8882986311850156)) (N (L 7471476828873860 14044983498768 13490527963144 7471476828873860) (L 8739115545 7189451003418640 8739115545 8739115545) (L 126675 8949633572697118 126675 126675) (L 61031 17349579176032 61031 61031))) (N (N (L 43330181 208137 15346493835284 43330181) (L 30107057296 17480961031198 22858981418 30107057296) (L 8036082504795268 16515262861336 8036082504795268 8036082504795268) (L 58947 8954170400372776 58947 58947)) (N (L 40705675 214327 29974093862 40705675) (L 31321313929 17343529416762 31321313929 31321313929) (L 31864494795 14039999593500 31864494795 31864494795) (L 61198025 14183639850060 61198025 61198025)) (N (L 9575653213215756 209257 16795920558136 9575653213215756) (L 20899323729936 17488621141116 20899323729936 20899323729936) (L 30253879953 32266296348 30253879953 30253879953) (L 66969323 32266296384 66969323 66969323)) (N (L 78361 21917368344 8317823746088968 78361) (L 11056284949042202 7894100523119632 11056284949042202 11056284949042202) (L 59093717 8950870523287582 59093717 59093717) (L 16937801330872 14521856968712 16937801330872 16937801330872))) (N (N (L 6977933276680327 205077 29973626916 6977933276680327) (L 10280714512909316 17480963652648 31985818672 10280714512909316) (L 9816541705 32259518488 9816541705 9816541705) (L 8530729332999330 13766999703596 8530729332999330 8530729332999330)) (N (L 4830535840238408708 198981 22838796330 4830535840238408708) (L 49108619 33865660480 49108619 49108619) (L 8317833031813260 24204302364 8317833031813260 8317833031813260) (L 29152811 34154309758 29152811 29152811)) (N (L 14315164081292 205173 15971289976900 14315164081292) (L 47539861 11839088900112 47539861 47539861) (L 109141 11566095290398 109141 109141) (L 16593399697616 7473269960645704 16593399697616 16593399697616)) (N (L 24872563337 26213891100 16376747056140 24872563337) (L 66155692 16520092620816 66155692 66155692) (L 113363 11842315376680 113363 113363) (L 8954181570909370 15972884860936 8954181570909370 8954181570909370)))) (N (N (N (L 99973 66975479 16247763818508 99973) (L 49100435 30107549724 13078212672526 49100435) (L 21998972989488 12802238986264 21998972989488 21998972989488) (L 17347430951116 8949634914874408 17347430951116 17347430951116)) (N (L 27017941639 204069 31999213678 27017941639) (L 6587436581 30112040544 11704335356964 6587436581) (L 8177644761352328 7895063669542936 8177644761352328 8177644761352328) (L 64342693 7895890987624492 64342693 64342693)) (N (L 9501844199707654 218453 29981968432 9501844199707654) (L 31855040141 17482178690124 31855040141 31855040141) (L 8389164117101710 34138553372 8389164117101710 8389164117101710) (L 34020383467 7895480549809210 34020383467 34020383467)) (N (L 9716662896174084 221567 16799551514734 9716662896174084) (L 16541223 6555857423192080 16541223 16541223) (L 42519 14042973902878 42519 42519) (L 66448053 8954175232211020 66448053 66448053))) (N (N (L 9705989 201607 15349981936654 9705989) (L 7821947101064334 21918941214 11704364717092 7821947101064334) (L 5840189336398889988 7892177451498520 5840189336398889988 5840189336398889988) (L 59093665 7895478133890088 59093665 59093665)) (N (L 7048439728771716 201009 14527769911332 7048439728771716) (L 14107828777 14182433463354 13081412923440 14107828777) (L 10891859469 16522779082776 10891859469 10891859469) (L 60657319 27427641408 60657319 60657319)) (N (L 74257 218465 16383602121778 74257) (L 25546017934 32271074912 25546017934 25546017934) (L 28105874065 14045636759580 28105874065 28105874065) (L 17074804303 14595394670656 17074804303 17074804303)) (N (L 8139287 32263446544 7329637663262728 8139287) (L 48589465 8948669620967440 48589465 48589465) (L 114327 14589757521950 114327 114327) (L 66973427 28362980900 66973427 66973427))) (N (N (L 69127 206093 29969375252 69127) (L 20003 14044989790248 14316510158890 20003) (L 20746823 11840167893016 20746823 20746823) (L 124645 14180416527404 124645 124645)) (N (L 53302923 210235 14525354507302 53302923) (L 8175441434724488 27400372259 8175441434724488 8175441434724488) (L 31863445133 17338547059740 31863445133 31863445133) (L 61197001 14596225149006 61197001 61197001)) (N (L 21647138445 207213 14527776727102 21647138445) (L 10774259677545490 6062176698642448 10774259677545490 10774259677545490) (L 7895689420968080 32267872284 7895689420968080 7895689420968080) (L 66969295 32267872320 66969295 66969295)) (N (L 9857674860046344 14044985595928 11015017211916 9857674860046344) (L 50165419 13763241607184 50165419 50165419) (L 115417 7895889108576286 115417 115417) (L 32831083 28355616776 32831083 32831083))) (N (N (L 9804452359 213273 58540080 9804452359) (L 30783394469 26217578540 16379168218162 30783394469) (L 11964549641 7049676660438040 11964549641 11964549641) (L 27576901 15416273436716 27576901 27576901)) (N (L 27560057483 206149 14524550246442 27560057483) (L 6588487205 34124367424 6588487205 6588487205) (L 106063 14041878648860 106063 106063) (L 62248619 14181197185082 62248619 62248619)) (N (L 13380115 215971 16383606840388 13380115) (L 48589461 13763241588752 48589461 48589461) (L 11968745254193172 7470652983365662 11968745254193172 11968745254193172) (L 65923827 16521181046856 65923827 65923827)) (N (L 7612490269928596 26217568284 6485213263710220 7612490269928596) (L 8740697631 16520361057296 8740697631 8740697631) (L 114379 16515803928616 114379 114379) (L 51035567220 16795907975176 51035567220 51035567220))))) (N (N (N (N (L 5639 66448109 14522663326732 5639) (L 8141339 25007256604 8315212942824460 8141339) (L 16545311 8951418400057360 16545311 16545311) (L 108187 14180415478824 108187 108187)) (N (L 9808650761 215325 28369829950 9808650761) (L 8033879178167428 32263460908 14319194513470 8033879178167428) (L 5912387943877872648 8879264022688792 5912387943877872648 5912387943877872648) (L 30722629 16519563087916 30722629 30722629)) (N (L 11839114384516 216397 15971283161130 11839114384516) (L 14641550861 15420057501768 14641550861 14641550861) (L 6020685853485732934 17340426115100 6020685853485732934 6020685853485732934) (L 61707947 17479744651322 61707947 61707947)) (N (L 47003283 213919 16246171031632 47003283) (L 64318117 17474107488272 64318117 64318117) (L 8600134121530564 12392632703006 8600134121530564 8600134121530564) (L 125557 16520376785996 125557 125557))) (N (N (L 83595 130813 29972569102 83595) (L 38125450260 62948892 11291507836948 38125450260) (L 99907 15413589063704 99907 99907) (L 115423 32256327720 115423 115423)) (N (L 22722974341 202023 14522669618212 22722974341) (L 6587436553 33870116931 16239836553252 6587436553) (L 28089931 16520094717976 28089931 28089931) (L 27577895 8881878047178796 27577895 27577895)) (N (L 21378702983 221527 31733897264 21378702983) (L 16241060825228 17345008171086 16241060825228 16241060825228) (L 13040393801 32261043228 13040393801 13040393801) (L 32408718029 16521177376826 32408718029 32408718029)) (N (L 24333593221 13421542128656 7328125834763272 24333593221) (L 10915271775112214 7892863572529168 10915271775112214 10915271775112214) (L 6165082517612825622 17478947765278 6165082517612825622 6165082517612825622) (L 34021419701 8954175500646478 34021419701 34021419701))) (N (N (L 37032581 207763 15972886433806 37032581) (L 21650813585 14594742986782 15964972306468 21650813585) (L 30791799493 12392094257176 30791799493 30791799493) (L 58981 8881052876580904 58981 58981)) (N (L 19667467 197939 16247770109988 19667467) (L 31317118629 32261043235 8177093504442430 31317118629) (L 10891856397 8954168252889112 10891856397 10891856397) (L 12673603213496360 33870116928 12673603213496360 12673603213496360)) (N (L 10876100105 202083 14526164535352 10876100105) (L 8737020457 33885865596 8737020457 8737020457) (L 30253882057 17481623703580 30253882057 30253882057) (L 63299307 14595931543616 63299307 63299307)) (N (L 11783 13421544225816 14311925768200 11783) (L 8471209499 14592726050832 8471209499 8471209499) (L 111193 7472852006637598 111193 111193) (L 64869049 14518635730952 64869049 64869049))) (N (N (L 37556871 213265 14526155098132 37556871) (L 87715 15419379335208 23932724272 87715) (L 54366919 8878301950007320 54366919 54366919) (L 118467 17478951435308 118467 118467)) (N (L 3896777221 209815 15352404156454 3896777221) (L 10488934528992266 28496930880 10488934528992266 10488934528992266) (L 31864494733 22565376028 31864494733 31864494733) (L 61182633 32267921492 61182633 61182633)) (N (L 21647137417 205711 16246166313022 21647137417) (L 16654319568018 7469551592681488 16654319568018 16654319568018) (L 43603 17484844941340 43603 43603) (L 63299305 17484844941376 63299305 63299305)) (N (L 24870465173 32255062040 12253578421260 24870465173) (L 8809174868251802 32250036240 8809174868251802 8809174868251802) (L 63059 8881876168130590 63059 63059) (L 66976507 15349175054344 66976507 66976507)))) (N (N (N (L 34315 66443997 15349176102924 34315) (L 8140307 26894700572 8316175015505932 8140307) (L 50165407 17349558204432 50165407 50165407) (L 8811378329097370 17341511432232 8811378329097370 8811378329097370)) (N (L 4758337233296296964 210207 27959273040 4758337233296296964) (L 27020807 25011766842 15970877886544 27020807) (L 28104297097 14176633782296 28104297097 28104297097) (L 64344805 7473128763594796 64344805 64344805)) (N (L 14041895736452 216399 16795916888106 14041895736452) (L 14641547789 17481641819208 14641547789 14641547789) (L 32132931215 26890768412 32132931215 32132931215) (L 16805844525 8880230658773050 16805844525 16805844525)) (N (L 11415071251 221565 16248993536104 11415071251) (L 16544307 10877021469712 16544307 16544307) (L 8600133718083732 7470927861274654 8600133718083732 8600133718083732) (L 25579378755668 8881057708419148 25579378755668 25579378755668))) (N (N (L 6836920372497540 129777 14522663851022 6836920372497540) (L 81439 34134096924 13078214245396 81439) (L 102083 5921852599843864 102083 102083) (L 115297 8880228242853928 115297 115297)) (N (L 27022140041 199979 14523743364132 27022140041) (L 7663276581 24981304355 12666678566950 7663276581) (L 61709003 16520363154456 61709003 61709003) (L 62771943 8954170937243692 62771943 62771943)) (N (L 54338191 218459 15349991373874 54338191) (L 50157199 32267912788 50157199 50157199) (L 10891858449 27400372252 10891858449 10891858449) (L 8882986311862476 8881879926227002 8882986311862476 8882986311862476)) (N (L 12389946041476 13425300239376 11703821554696 12389946041476) (L 17068585 12392629032976 17068585 17068585) (L 126681 7894102402167838 126681 126681) (L 33353331 17349576030292 33353331 33353331))) (N (N (L 39131781 200969 16795909548046 39131781) (L 21650550928 17339227109406 12666705834022 21650550928) (L 28642216581 7189177199251480 28642216581 28642216581) (L 52803 8952246255009832 52803 52803)) (N (L 40704651 207155 16797525927972 40704651) (L 24874666633 17342305170467 24874666633 24874666633) (L 11686719445829644 12803044293660 11686719445829644 11686719445829644) (L 63296231 32264775752 63296231 63296231)) (N (L 10884489737 201065 16246164740152 10884489737) (L 10700453749739536 34154282051 10700453749739536 10700453749739536) (L 30253882001 17482160576540 30253882001 30253882001) (L 66970351 17482160576576 66970351 66970351)) (N (L 41758355 12803740038168 7331424369671176 41758355) (L 11052161375425562 17478944095248 11052161375425562 11052161375425562) (L 25473609 7473126884546590 25473609 25473609) (L 119513 14519709476872 119513 119513))) (N (N (L 52240007 220433 16383594257428 52240007) (L 10280714513697314 17477328719907 27959271472 10280714513697314) (L 8106588688450694 13768094421016 8106588688450694 8106588688450694) (L 120483 16517684032556 120483 120483)) (N (L 10346576397 219457 16247770634278 10346576397) (L 49109675 62947363 49109675 49109675) (L 31867640461 32256315420 31867640461 31867640461) (L 28628555 17347420158048 28628555 28628555)) (N (L 11014615144584 199029 16795922131006 11014615144584) (L 24877819557 8947295231422480 24877819557 24877819557) (L 108227 6063278089326622 108227 108227) (L 32408720081 7473132521691208 32408720081 32408720081)) (N (L 24870464137 17343520503832 14315162738700 24870464137) (L 66415277 16519555747856 66415277 66415277) (L 63003 8954169058195486 63003 63003) (L 66975419 14527762571272 66975419 66975419)))) (N (N (N (L 71301 13449173914926142 14527763619852 71301) (L 41760403 28476212764 11703823127566 41760403) (L 34141467806 11565283686424 34141467806 34141467806) (L 58043085 7894103744345128 58043085 58043085)) (N (L 22720877191 198949 31197053032 22720877191) (L 60640903 51210304 11429457447972 60640903) (L 8177645701663940 17337741770776 8177645701663940 8177645701663940) (L 62245573 16520368397356 62245573 62245573)) (N (L 4165213703 212309 29978816560 4165213703) (L 31855040165 15420594372684 31855040165 31855040165) (L 7825252091006094 30112006172 7825252091006094 7825252091006094) (L 12815647313020972 8880505536682042 12815647313020972 12815647313020972)) (N (L 11416119813 215423 16386969361516 11416119813) (L 16544295 8947707548285968 16544295 16544295) (L 45591 8948671500015646 45591 45591) (L 34021435093 8952251086848076 34021435093 34021435093))) (N (N (L 9703941 197891 14524542906382 9703941) (L 10069198377856014 13423424854046 16789066016788 10069198377856014) (L 13578310213 7047752515075096 13578310213 13578310213) (L 47270116432 8880503120762920 47270116432 47270116432)) (N (L 7048438653193348 208171 14525353983012 7048438653193348) (L 14107824677 13770116599866 16240641859626 14107824677) (L 61707915 16521168463896 61707915 61707915) (L 62770887 17342319884346 62770887 62770887)) (N (L 54337159 213345 15971285258290 54337159) (L 62750375 17483244043348 62750375 62750375) (L 28105874121 62947356 28105874121 28105874121) (L 8882779749193900 8954172816291898 8882779749193900 8882779749193900)) (N (L 14592727393412 15415078076432 14315161690120 14592727393412) (L 21449081638936 7893138450438160 21449081638936 21449081638936) (L 108183 13765120655390 108183 108183) (L 126707 17487018130528 126707 126707))) (N (N (L 51718789 198925 14522128550932 51718789) (L 15414813339792 24203265576 12254925841450 15414813339792) (L 8036632260609156 8878027072098328 8036632260609156 8036632260609156) (L 6381115388755739682 12806026982444 6381115388755739682 6381115388755739682)) (N (L 44899979 219447 14523743888422 44899979) (L 12667110115464 17479754382394 12667110115464 12667110115464) (L 28105348749 14589757504540 28105348749 28105348749) (L 61197993 14595956713548 61197993 61197993)) (N (L 9575653213215752 199021 14526166108222 9575653213215752) (L 10700453749739536 10464695169040 10700453749739536 10700453749739536) (L 32401363601 17344989535260 32401363601 32401363601) (L 34288291535 17344989535296 34288291535 34288291535)) (N (L 7656975881 20418691096 8388192490790920 7656975881) (L 11056284544029722 16517676692496 11056284544029722 11056284544029722) (L 56994505 16520364727326 56994505 56994505) (L 128635 15346490689544 128635 128635))) (N (N (L 70153 206101 29974151206 70153) (L 24338846373 23102248995 32791128112 24338846373) (L 14112034313 17341507237912 14112034313 14112034313) (L 117349 14041878659116 117349 117349)) (N (L 4830535840239196676 200005 28364529706 4830535840239196676) (L 61699755 33874049088 61699755 61699755) (L 8318658068976780 12804923349020 8318658068976780 8318658068976780) (L 28087851 17488617208956 28087851 28087851)) (N (L 14315164081288 207221 15972900589636 14315164081288) (L 64318131 24196954128 64318131 64318131) (L 15726848533 7048440515153950 15726848533 15726848533) (L 124531 7895482428857416 124531 124531)) (N (L 29167530633 22591328284 16789063919628 29167530633) (L 66152620 8880499899537424 66152620 66152620) (L 113355 7189454224644136 113355 113355) (L 129661 16246152157192 129661 129661)))) (N (N (N (L 71303 66975471 16797519636492 71303) (L 49100427 30089971228 13490529536014 49100427) (L 42966744120 20417886232 42966744120 42966744120) (L 49759 13766462832680 49759 49759)) (N (L 27022135943 207141 32002359406 27022135943) (L 7661178405 30112006211 6485628801799204 7661178405) (L 8177645701663880 16519557845016 8177645701663880 8177645701663880) (L 60132005 16521173706796 60132005 60132005)) (N (L 9505142734590982 221525 27939086384 9505142734590982) (L 45435533 14596220692558 45435533 45435533) (L 107089 24981304348 107089 107089) (L 32408721101 16520372067386 32408721101 32408721101)) (N (L 9716662896962052 51150883 11013942417416 9716662896962052) (L 16541207 11564216242192 16541207 16541207) (L 48663 14592729720862 48663 48663) (L 64342741 16521182619726 64342741 64342741))) (N (N (L 18094597 201987 14526153525262 18094597) (L 7824008820896918 26213908510 22053675044 7824008820896918) (L 5840189336935760900 16513920678936 5840189336935760900 5840189336935760900) (L 59089569 16520367348776 59089569 59089569)) (N (L 71179 203057 15352403632164 71179) (L 14105727497 14593536337978 15967641956400 14105727497) (L 14649955909 8881875362824216 14649955909 14649955909) (L 8671741968485542 27696077888 8671741968485542 8671741968485542)) (N (L 2285640201 220075 16795918985266 2285640201) (L 31993713830 17347415701600 31993713830 31993713830) (L 32401366729 14595394670620 32401366729 32401366729) (L 17074802255 15420031537216 17074802255 17074802255)) (N (L 12823 17343518406672 6485350165793800 12823) (L 48583321 12806019642384 48583321 48583321) (L 126663 15414394388510 126663 126663) (L 66973415 28363505190 66973415 66973415))) (N (N (L 3936775 197903 14523739169812 3936775) (L 22051 14591120418856 15965777612842 22051) (L 27038279 7189452077160472 27038279 27038279) (L 117443 14592733390892 117443 117443)) (N (L 7118946179815563 212283 15349988228134 7118946179815563) (L 15967659052168 27423184960 15967659052168 15967659052168) (L 31864494789 17475986537500 31864494789 31864494789) (L 61196969 15420858875982 61196969 61196969)) (N (L 28089589389 209261 14319177474110 28089589389) (L 25146254995 12389944668176 25146254995 25146254995) (L 8459670569719952 17345794844700 8459670569719952 8459670569719952) (L 8953355324476622 17345794844736 8953355324476622 8953355324476622)) (N (L 9857679021583380 14182424550424 8313701114325004 9857679021583380) (L 49112747 14038120562704 49112747 49112747) (L 59093657 16521170036766 59093657 59093657) (L 32831035 29966229512 32831035 32831035))) (N (N (L 9808646663 214297 28366684210 9808646663) (L 24338844293 14041901471788 13081438616632 24338844293) (L 14112033289 7190414149841944 14112033289 14112033289) (L 27576869 32257376300 27576869 27576869)) (N (L 23257750149 209221 14525355555882 23257750149) (L 6588487181 34142485568 6588487181 6588487181) (L 14919441991 14179318126620 14919441991 14919441991) (L 65920747 14593515618362 65920747 65920747)) (N (L 39660179 199555 16385217453124 39660179) (L 64320181 14587878455312 64320181 64320181) (L 11970669802988564 7892865451577374 11970669802988564 11970669802988564) (L 64349875 8881057171548232 64349875 64349875)) (N (L 7612489329617032 47203868 8314800625960972 7612489329617032) (L 17062723131 8951006083193872 17062723131 17062723131) (L 128735 8878304097490984 128735 128735) (L 51035567212 15343538936844 51035567212 51035567212))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x8e6a69a14d92e241e929e1c8a63e8e04e2b25d8ef28ea8d0206884c67f79fe29c5a73e8e889d626da5ce3758e0a30787c61fa8fee3c88e2a9d2d2e64bd92b59b0d07a4b88f1d402c5f69cda356131a6c28d080a2145870e1b9a3b28e4a74a39c8976276a3a2343a7169cf4e739cda35602884c6145870e8eca74a7f79fe20878e72407900a0674e731c3a3b21b9a3923bc86f69a6853639c8e6e37ca3ae3b6a3a616f8cf63c7a63e9d3d2e24c0929d9d2caea2bca3a29d1c85a27688b19cfc8523438af221f66c317da7368d5a6c28ec901a9cf67431cea3819cfc70e1fb673b1c7a3999cdc4c602a870a14566c33c385f68e385fe8e184c637e81b67f79fe20c5a6c214586e68e4a72e8e8a73a9cd89b19cec85a22c8e6e9a48c32274cbae2c549b327489b2307673740287ca1fa672f0be8ef217d88523438af29c5887e25d81de39b8fee9cb66c38e385fe8e185f6131802e02ca6c217ca3a28e487862148d0e2bc84c23bc82fa1ae918e41c90e247a833a077887d9a6e38e131a69a17da6668e888529ce850e142802e01880a202aa3428d585fe186a3868eaa6c237e85f21c3a3921f5a3b239b8d0e2bca7359cee69a17da6668e888528e38cee34c8d3a8eaa3b218686028d0a386028a70a068870a1b9a3568e4821e2bc80869cdc9769c5887d440d2fe46350970f090964406733198a3ad9cbcf220cea72b42392ed9c9ccae4ab92fe4a1672319aa34d9c7c85a22c671b0398b899c3c85221f8f2247da7074b392e99aac66e8e7669b9a6a3b28e384c67f7a7061c286f68d5a39a9aa80a218f850e9998d268e8a3a62bc857a43b9bf19aae7061b9a3921c2a3569a6a3b2131a34201da70e999a3a22148d0e2bca71621f89769aa89968ea8d3237e850e39b802e1f585f19aae3429c3a6668e8a69a8ec8d0e9c1870a8d58af21b9a3923bca3869aa90724b78f1d9aac18a9c186e68e484c21bda39a8e3915a9ad85d69aa8dea1c8a39e8eb866e8e067173bca71347d908742192ea3c7670f9c186e68e4a69a8ec8ef2130862619084fe140a3868ea8de20628d02175915a41c92ae4b7a70e25d89968e8885a22c8aea3c7670f38ca3a99c1e69a8eca6e68e88d0e9c18d328eaa70a8d089ea2659cb6189a6fe8e1670b13180a218f85059bfcde212fa6fd9c1e69a8eca6e68e88d0e21484c61428512189863e190806202aa3868d0a3aa8d584be0628de22658af2175887e45692fe47a669b1318d3a9a6870e18985099c0d0b29bed30245e669b34e84c69a6a386190a3aa37884be1c3863e9b9a3428e8818a2658d069be66ff06289969bece324ab907245685d59bde3ae9bcc6768d352bf42492bd9bbd2fe45166eb18fa3419b9c4c602c8d3e14466374ab8e31453d08245354ff131851634fa3a234ca3aa8e3a34227a899653fa6359b8e6d6378916e4a5ccae4249295037c85e0378a2635b88dd9b7c6029b6c7be8e166d737885d19b4cde2190a3a99b3d15a41c91761a8464717d86468e366cb20c86a19b1d1464bf91759b0c0a28d0802e8e384c6186a3aa9a1c7be9a166bf45d86a59aed29a36246479ad85d28d08de2191a3a99adc18a17f85cd9acd14a9abd30245766a70098f1e9a9906d9aac78a9a766a74bf92dd9a8e39a1c7a69f1b9a3919a6c70e14266971cba39d466d08646651b34bf91b142be67e42b664313186e6990669321680b234f88a99a3caea2bca3a29a2c85a02c8d3e22b668737e85f19a0c6e614550ef2ec8b19423d08e43b667f4bf915999ec7228e66677452a6734c0919199bc0ba14c49f71c8a39127ac9f62fb89e999ad2ba42ed26642e51f34bd91f1999c4c602c8d3e14366632bc98c1997d2b6996d2f644d6657342808213a54ff36094fe1458d321998eea748665337ea64f4058e6d4a3d0824a38cad992cd323ba664745692fe4ab66431ed86c61b2803232e851598fc58e1c3a3a68ec8cf698ecd4a36266378d0a34e0b982825da66333088baa3204e6b39a8cb639c662f12f80ca148662b4c9911d5f7d7de98a97ea29097f95f7d7de7b88a4a7bc662b2978a527c366270308d4e148623b314a5e988de23a88d8b89808e0228098b89988cfe63f88ce9987e5c6122894310c805d24dc9422d68935380c85a2c28d3622c4dff3808dfe307661b2f183fd985cbc6100661349b8d9b4c3922d365cd9a3218d95983cafa11292324be910d982c44a319a607442a6034c3926d97fc94a26765fb25a8a3916ec4c613285b997dc7720d583fd2cfcb4a2cf902997ccc52233895a29b8a2d97bc5de1a165eb2338a35979c95a27865e320798f5977d11e4c990f5976d02a975d12649f9335974c41a1e965cf06d85f2101c7ca30743f31018b620fc41b71f181b617c65cb3528dea3a165c70e7842e12265c3312840e96c65bf10d847d96ecb7e2d7a5b7058893996cc80296965af1dc83fd96acc3e2e48c69969c38a11965a3298899d967cc3e2988c632e88c61067c19e0698c1d966c3061b3659712d84e1) (packedGroup 6 0x46cc4b617e85cd42cd0b28ea90161f950b33788dda8e186668eb50938e690733e8a3a53e9cbae2e24e2b3c08fa62e24e0b039853127dc6728d340179a689f600585868e68e2a8e184be38285368e3864218fa3aa8d08de206285d6456907245d86a21a988320a0a7228e749f70058e2a8e184c627d8de237aa3aa8eb8d32424851602886729cc50930058e2a8e189f637aa3ae9a685868e686e68e4871e9aa507b42492f127de69a005858e8e989f6352a3ae161a39a38aa38612f8e0a14da38e19b86728e7a34e20c81929b385d53a1d1b245649f73a186e627da3913a1e69a00585868e6a38e3a1a39e20c8e0a72c4e87005a6428e4a69a1638e0a13189f619a866e9cc80a2145a64a73149f79a68016163a3a638aa38612f8e0a1c2870e8d5a3b23bc8cf627d90724569286007c5d60078cad27de69a005858e8e98cf614d929a4b78d923c788e29a347074bd92a1172c43e10e805d005ce0a00585ca1b7870627d9cb11c1e69a14d8e0a38aa3868e08016168a3a6353870614790724ab929a190863e8eaa34233ca6fe3638e328e888e225da69127dc5ca990801617286de38a8e0a8e7867e2019cce3a79cc51c1ce2a8e18dd63788dea8eaa3ae34c87064058ec6398470738aa6d28e145cb8e0a69a00585a28e98d4e38aa38614da392172915e41e914a98b873a8d3a39e42ca3928e0a69a14d8e2a8e184be00585a28e98d4e172915e41e914a1cea39e98ba34e14880ba4b1915a41c91761c18e0a8e386768eb86a63a1827a27ea5ce09d45cb8e0a69a00585a28e98d4e38aa386382853617289f61e186f61f850b319d94fd27dc4be17485ce328800e006852299d86b9005e3828e6801627d45cb38aa3869a0a751005e39a8e0a696005a641147c4be451915a148800e17540170058e2a8e0a38612f8e0a9a68536147a3ae37a85ca148a62e003a34e175915e41e92c68db87b611d864720b90223a045cb38aa3868eb8dea12f8e0a452907a457a682175451f38aa38612f851e19190b21729cad42cce2a8e184be147a6e1420d30242c451f9a6801638aa3828e18536457907a452a62e9bc40178e68e2a8e0a38612f8c963278d568eba67a1c8851e1cba3928e79cae457916241e9082452907e18f80168d082f60c1818a00980768d55caf38aa38612f8e0a72b6683062a6e999ee382355a3ae9a6a39a99e80a213da73219da69599ec4c69a685be34985169a7a38172bc5d6064a6f11c1e67a1c1a39272b804a00b84c61b7851632e86cd99ec7068e4802e1319cae9a685be349a6811c1dcae05f802e38aa3828e184be38284c61c1914a41e915e1758de28ea8d3214586f699e470705fa75672b802e38aa3828e184be382a69a14d84c6148a62e1c8873a004a34e8e6a39e09886768eb8dea175915e458907a42092c64658e82408882e1e186ba1c18ef21458d3a8ec67578e0a75a9a65caf8e0a69a72ba3929d5a75b353a3a6168a6799d5ce2a05f9cae8e4a7524589082465915e41e92c6452915a41c929a8e0a38612fa69a14d852298b87221ce80128d3a39a8e7826216886768e9a3ae37a8e82408882e1e186ba3238d899d4ce2a8e184be9b8ce0a9b485d59a8d162453a62d72bc17e0128e2a8e184be38286428ea8de2175915e41e914a005c6428eaa69a13b8e2a8e0a386382853613186c61b387861ed8eee3bfa39e8ec8d020058d4e8e985a272b401712f8522005a6e153fcdea8eb519341b802538ae6a28e78e2a53f91929a7e39a1c8a69d9a8d4fe464a6a19b7c2821a754ff18984c653f8d2614580a29cc865e9b7a39d9cce342382a38e8d382e60a0975d9b7e69a53f858e8e0919272bc72e8e654ff18991928e68e0a9a6a38e16f86528e7883272c4e731cb80ca8e78e7214851931899cae38186f646487869a685a28e98e0a13185f200b81a253f5caf1bd9cad41dd0760095caf9a685a2464878638284c61899cc63ba8d3237e851600b85f15dfc2e60a09795464e69a464a3921b7977e1689cae18b85de3ba9d6972bd1928e486de3829cad5dfd1928e486de38286665df9caf1ef9cad98fcd32398577f8d3a38e18a85de8d082e60a0977d973c4768db519346487069a685868e0873a8e7862697347079a685868e084ba1c187028eca3563bc82fa1ae65cf38287ba72b51939a68536161a382168a3a6353919241e914a402c4ba148873a032a39e197a34d382e69a8e384c617d8e0a32d8d328ea861a180a3428e181a217ca6de1eea3928e7900a8e685869d0500b8e38e0a34ca3aa180a38632d85f6131861a8d081a217ca6de402a39139ccd569cc4e0b17da38e131a7368d58e0a018807602185168d0a3a239ca3aa180a5ce8e14e732768e71973c6e68e486f68e6900b1c787228e78e2b194a381382c5f69cda3568e384c6402a3aa18686028d0a38602881a2145821e1b9a3921c3a3b28ea81a21319fde7f88e2a2bca3a227589b69738e0a3818c1e8eb87c698f8ef234087ea3fb8f1998fc6e68e486f6)) (q (packedGroup 6 0x13784e644b92fe46386ba3bc91fa8ec44df7f89fde8e380168de801a185a3aa17ea38617d84ce37e81b6184a34218e87ca0f38cee344851e39b4223027821d006ce028e3801e8e480168de84b641c827a402a382424a3a61598cfe088912e4bf915a463928613786ba008801a0be91b28d5a38619686568eba34e352828232ba34237681a2027a3aa18d820d137e38e005a37a424a3a6159822244c930245e912e4bf92c2456900a8e08e02137a39e12d8ca232685d28e1865a8eb8e8220186a1424c4de8e7801e8e48fa29ce5073137a39e8e3909220ca39a44d909241ca38e45f86a541cc4de8e7a38e20ca39a00590728de52af440912d424d0928e692ae44dd2f644d52af424a39a8e380168de917e41c869d44de38e005a37a44d822241cc56641c50938e380168de855e1a792ea0884e03005a37a8e38e028e390928d080168de8612088a38e137a39e007a3921e2a3864ab86568d390928d08282005a37a184a59b44c930245e86a553fcd1a3995093137a39e007a3921e2a38613387868e380168de863a18c90928ea8dd6342861653f91364bd92b68e8ce2e72bcfee1fa54ff8e380168de84de8e7801e8e4878a8e184ce1e1863a8ea861618c84b653f855e8e6a6568d586fa1f854ff8e380168de84de8e7801e8e4878a8e184ce1e1863a8ea861634287c14abc4de8e7801e9d0a391424c4ce068863217c506f12d878a182a6d5402c4de8e7801e1cea391137c4de39cc0168dea38e380c55e1599091137c0168de84b6137a382194866e19aa38e8e1a3ae8d385fa3c091624bd913608844df38084de8e180168de82223bb912e8d392fe19d92ad380c4de8e180168de85fa8e3451f406a3b1137c01e8e480168de84ce198a38e8eb8d5640291464bf912e0888612185a3428ea87ba18e4223005a37a12d84da1378062022808201e8d0a344a3a28d5a3428eaa3b22768e01007c0168de84b6007a39a8e3855e53f822244b92fe451906e8e09cae8e7851e8e1865e39ca34d147dcae8e7906e8e094fe088912e4bf801e8e680168dea38e157851e3bba6f541bdcae8e794fe088912e4bf915a005a37a12d865219b866a41ba38572bdcae53fd4fe8e35caf8e3801e8e68832005a37a15788b2088463b37e81a218e85f14bae6fa44c51fb4068d2a39b4223007a39a005a37a8e3855e47e92e9086c21a00b82215dfdcb21d79be14bac0168de84b613784da34492ea8ec52f34058e6147ec0168de84b61bb86ea8eca3563448082139515f40587e941be3ae8d38f0337a8e293bbc0ca12d8eee1488c8632584de1b28e293bbc4b6451914a4bf930244b915e1378c8a38ac1921754ccb3088b1527dcbc23738fa9277c852265887d26ecc1e06789b608746cb99f912d1b1d0161fb43e749991f90f3c9ba2778c1d0c2cd4e3644307235805d039c8522bc8879007e38e005a37a007853a8e0853613485668e98d6a14c80e203980427f79fe238a83e50bdc4b617e819217391624bd913613a401f8e384d2005a37a12d83ce0bd87861b2a38617e830a1b1853216586da4bca3a60c18eee332912e4bf915a4a191b2007819227da3ad332c0168de87c312d84dd0c1c0168de85fa13484b696683068d5a3ae0208672138a34e44b81924bf915a17346c7005a37a35c8d6a8eba3a633f83050c2c78603686c68d38efe0c2a3b11b2c7be0bd4307005a37a12d85fa37a830617446c713480420f9c6da1b3430f06491b10c2c0168de8d1212d85fa06485ce0c1d1624bd913613742f713483060bd80420f943071348cca1b686c90bde38e0f384d2005a37a12d9fe214c85968e98cfe1f0a38617e86da1b286c63bb82f60c3830a0c1a35602084da44b91324bf930241b915a4a1917a007a3ae19b86728e7848a8d3819217591b232980261fd869e08b9b31007cdea352801d1f0c3ce1f0865a195a38e8d384d21b686ca33585f218d86323ba977e8d048b344ca6fa1a847c3134804a0f9c6da1b143cf8e384d2005a37a12d9fde7f888b24bf912e1b694fe4bc84e2018808a020807a8e8a3568d0885a0c1835e0db83e60f38b0672b8cba3c18f020678b8a01788d622a89b630787c21b15caf134a5994bcc0168de8d124bca3b153fc4d2005a37a17d861217e86168d0a3868ea81a29a152f3005a37a33f8f9a8e952eb005a37a018808a020a3a28d58b0a0c1836d22cc6da22c52af8eb851f3558dea14752a33768e2d42cc1820a081e122ce3828e384d2005a37a22c86c64ab80168de878612da6da456914617485ce325800e14848b3456a3828e384d2005a37a12d804a00c805a0c1a35602090b24a886ca32e8cd63bb8efe8ec8d12139913644e92f64b392b64ba92f253f85f218da3aa22c8f223fb87e522cc0168de8d122ba8af28e888b225d8e3153fe3861478d4e41c52f3005a37a17d85fa17ca3854a8c0168de92a24abc5fa9b652a31e180168de84b6174a6d942cc0168de915a451a3828e384b6325852200380ca8d390b21e1a6da) (packedGroup 6 0xa27e5a6a26d04e741508b009926642268971d78845a24c40e9fbcc4a9fb4f4f3d39c01a23cd1a33a688b0de83bda21c80a20f68830568aae0bb687f9e69269a1ecc32a1e65a7312881a969687b11383162c5687773b821aa1cc1d6298a3dda16d26e4c3910a11467a7070844949ed06249e5cbb4bea85948ed27e48e577f47990dd485d32648543c71a697710edc3c62cb83b55d7cc4e124a7a549ec7d66c387d6174a84e730904e733927a62d876a9ed527b1f5881e10d8c5a0e58d7a12285d2123975e1a68c3e5df884a09c91de72e927e295927a31b686f2f7844da1ac3be9f791d95cccada5cc67872b6a785a19c1d629282a9147cada147686373b81d6116685f0dfa7e92c3c88e2c3685b4768849274cada30c8f4e27468570c5840a11357333cd9731a14cb9a9fc5c032b68c32700684b0e58c5a123847a10083fa091a849a13d05e73f684b0d0a815a11d27a49f91de21268431a68849a0fc22615685520ab8a5609c9cf1a0ec32a11367bf312a7bda0dcada70068338ec91d5a0bc816976cc46976664b311a6493d4cf323d48ce9a0ac35a0d2805d9ebcc3e3eca7ada09d1061146823445927e4c665db9768465424d092210681f0c5844d9dec2269de681b056a615a05c14204a805d46fd30e46f51a74c991a5a04c8ba490d3264908b4d44dc80244da77da03cbde9a5680b2f7a685478d1e647868074cc921f4b5921da00ce562a889ed9ffe5a29fecbda11467f704283c19fcc32a0ef5127312881a44967d3075a3e59f3c95a28a67af40aa6ce31a67531fd883d99ecc5a209a5bd700c3562c55bff2b88c1d6fdca6604280156fcc2620175bef2a28a356facfb29a159c30df83b9622c10a0ee51b33498509380c44e3809321456c42e01751273eca7d296947e32e78a6631945d3670915a7009bea1f8912646c988a1d8837e9f3915a7008c4699e90626fda7ea0c5832a6fc8ada174573330c8b15449d15a7009bea44999c146cd73246c5be34c993229a557331249bf62f2915a7008c4699e8fb29a593224c99be249a973296a9bee6fc83569e35bfb09c84896f9c25612c5adf47491de4c9927e447927a9d484651f8dbea670a7ae4569c0220187e262287629f1a4fe6f9881e4519add1f8dbea670915a70087e2449dade970912649f93369a18fb246cdbfe4179bf91f8cbca6fa99c29eb915a70083960fe83161f89bfe3eca6964c89326441a7669ea9be51f8d9c29ea9be610691b21f84ccb2b68cc99fbe6760de9282119912b47991292a7cc262a78c8146ad2fa46a67eb2e8a6769f9c3be9f8d2729f7d2fa43f67db3dd8f6e33a67d73f2a77e9f4e5d69a167cf6ffa7cb3eca6419f1cfca99067c3477927e49e8c699efd13611967af4569c029eb9bf64189bfe3ec9bea1d6a643201a6429a5509342493219eed1d220e67af9eb9be94b9d2f64b967af9eba7ba62267b3316a7b19eec75a4569c029edc8069db67b3207a5bd9dbcc469db67af1de9be19eacc5a9e9c81e35e66eb9ba911d9e8cfda3f58ce99e7cae23f58f0943bcada43b679b4c9911e97067973158fde20990499e4c25a28b678f2b68c2e2c5678b2b68b159e1c8822c367831fd88419dfc38a8eb677b07082dd9ddcada2c3677349f92799dbcba29b58c699dac37e0ef6767106844d9d8c44e9d7d18e43e4e73103837a39c84659d6e5de0ef417b0e888d62e2417705d802a05e6757447932647488419d4cb2e31a67433ae90499cecf263cfa7333aa8eb233a67233ca8f4233a63570ca8ace8d566fb3ef8ff999ee67a4569c019bdcc3e96a926a4c9911e96966f32f283f98e0cc468e066eb4c992698e0cc6a49a932644793228e06613311a6119b8c43209184798e3cb9a2b3a38d9b6e5aa9b5c83e9b4d27a49f91dd9b3d26a9aad3264c8669f3eca5aa49a93264c8a6859a6cfb29a5cc463d9880640a667b99e9bfe3ce9be19a3d26a96a5733123973231b66873118f6620690299a0c5ee33a667b3c3a6026fa66772e88c69992d02a990d3224c991d220f66332028c4a984d0728e6930a2ca930e49b8c69980cf66201a399973c8ce24f63b34c393098ebcc4a1fe842611963ab49ba5a98e9c1d6042a33d48cd2fa48c639f2b38b922bfa61296a639b3118fb241c902a8e4d30a4c393298e3cafe0efa38748b930e43e63831198b4a40a637b447932649a8c698d5cafe48c92fa443844d8d3cffa31aa34398093097f8cada3cf8dfe33a573329897317f7cbde3fe52eb3c38ff947ed27e44951b31de8bca0e583fa0c583566fc90626fda5aa981844d463d30e442515b4159bf9451c802970913720f911e424d32647450733ec8ff9402c40e9708e731138e0b4478e034c9910535ec39696f4d77313a631174cc322ec8b15138c08a138451f30b88822c444df04691464bf909906dcd7a35d8b89006c4ca35e8e09005c01e8e480168de84b67f79fe28e38e0200685f617e8616184a3868eaa3421338dfa18e81a206d87ca0f382228d580820be8e72))) (q (q (packedGroup 6 0x4b390e932bd2fe32b51934bf9191497d2fe4b050bf4bf90bd3bdd2da3bd4caf4a18cad496d29232b52574a28cad2f8d2622f852534968be1493d25e2f8524b4948be1491d2562f84b4f4938b4d481d24a2d3507f4918b4d255d206255402741f8025a0bcfca109a82da47c38a119cc4a11969032e88c6730f8c659e1cbae30ba785a33c39611f5033311903196ccc4a96c4b0f30c8b0d2a7cc4e2a7679f2f1a8cd97aca7e97a673f021a73d3c0c4be3c065fb314a5f9145c4c614545131318511228c85a22848af21688ad3c2cae23c243132b98311142c4c6142450f131850d141c4c614145331328531320cc4e3204b1f2b68b1d2c4cada2c44b1b2b68b1925cc86225c48a721688a522ac85a22a4a2f3148a2d237c85e23745f313385f128ccc5228c4a2b3148a2928dcc5228d4a3b3148a39412cc5641246d313486d11b5c4d21b546cf13486cd121cc5a121447b316847996fcc5a96f447f316847d120cc5a1204f7b3dea79d18ec4ce18e65c7316a5c5a17cbc2a09cdc23ea448b31684899d0c4622f68a116fec8ce2a0893d6fcc37e4c8cba2318cc3e0f0a7e23185097425928131aca3e2a48a7ea409ced2c3cada3d28b0d2c5c10e2ec8ada53c94fa3ce8c6a9b89cb23d183562c58b1a2f9a666224871a1fa87b61af93223ea8b8698683fa056813a6fc84a94c8cdc273f52034088fb241a8ffa3708f0e3ea4c6b73e8c3e0438bb22b68f3a7409cea2e7a6e231a926a49c93264be93224809cb23d183562c5a78e2c68be62fc8bf673b88669998a5a1c687ea1eda7422e18f720ff9d0603b9bea2429b1622e9bf99d0cfaa360891224180ee22e83fe73c83966c59bea9d09d059b8cf3a4c2c77a1fb522f316a6e1043e91a04351e74499d05447d11e4c9a825043dcf61749cfa04398ba437c32a35ecc3e1d9a85d043c10e73f4afba2a9cd1043dcfa3ce9d0273d810e2e48c3e2f08c6a49b930e4c294f253e8dc235e8afa0c59cb21de90567418fb23fe8f0e3ea8b862da8b763d683fe9eb815a054813a1fc881212aa61e7348436098805e1af83112becdc22e48c3e2f08c6a4a091e6437926e4c3922e49a93264c88ace53c94fa2bf8afa3c3886672c877a3ea90562e18b762df8f5a741893a24ba7ae6fa80ee056815204e8a3e2a487f26c597669879cee442c22607582a535ec10e3ce9d0273d8bc235e831672c877a0fe83966c590ff9a7a83d35ecf3a7409cf62e48c3e31a926e4c3910a49a93264c8a7667348d7aa0f410f73d85d273a810e2f28bba62e90fe73e410f73d810ea46d06673f66771039125484d31a49f9211043dcea73e810e17490ff044832a30fa67649c92fa43f87660ed410f0439cfda45c40e113410f3ce87ea043a83f4159d05043dcfa1748f3a73a98ba2e59d0230f8c6a4a091e643792724be920249b930e4c2926a4c993223eca83e41c8f0e35ea91e1d68c3e316839610d848e5d98a66043a7ce360857a3ea82ae3d6822640a87f21224d7b3ec8c3e9a78f666c5902a3168d79a0fcf3a7408fb273e9cea2e58c3e31a928247990de49c92fa480926a4c99322a458f0e72c877aa46a83ea47e69e6c5683f30f9cea53c85d2316839612384365d98a66043a7ce3608faa3d68f7640a87f21228226a0f826a0ab8532159a5328df809605b67cf2e5890e24488b62d088ba21a902673c9cee39d8a769f3691b1de8fb230fa10a9a78f666c5902a35ec7f235e69173ce9d023ec9cfa2e5a34f30fa34da44cc3e99d690f091824e017690b3a7a79599ec39699e690730f8c69a40e5fe73c67639d883b5a3fd30e4c28ff9a3ec6fa1e068f7312837a11968f30caa765a3bd8ca0ca9d3da3aca4e6314f3b4138f3946cc4c646c68e30c5a7893cee84e174875ea388f3a4189d513cee84ea388f3a9f1906273668e70c583f9a38e84e174875ea385bf36fca61da38e84e4178f3a737a8c275668df4be9201a36d30e0c5910a9d968c31ff8fcaa308b2a99268d78de8835a34d2829d9911b4799119a33c396123815a0fd68cb103a5a597acea297a68c74c98c464c89029a30cc3e3f28c6a6f89269465d2f646568bf30fa676a2ed26aa2dd3264c8a8ab3f28c46204a8a9a2ccfcaa2bc41a205a3838e08b2e2caa5d9a2acf6640a6877a1d9765a28c48ea1ec39631682560bb847a04a814210b89419e4cc5a2338a829e44f4f2ed8f4d97acc5a97a67f3080805d97ac27297a67bb2b38af96fedbfa73c5cbb72e90fd8e3c32a8e3679b200a79a9ee637b46391d5631c8ba2434f3b4188f3949ed2164324f3b49e840e174a8a23cea37a631876a0dea5c2447932643d91069fc8b8e2e6a87a74e67f39fc83be74ea8a70c597332ec97318decf3a8de8ba241798c9700c802a244f3b3ce905e7524f3b8de8b923ce8bca4179cc67009d3d3cecf3a3cd9cbd8ded27aa28840e312a37a96c68a349e840e3129cfaa2898ba99da8a649a68a349e9cfa1038bcaa28a8a74c9911ea2768a3441926a96a9cf6a1ecada3cda879) (packedGroup 6 0x1229d061fca7ad989e7769e2835a22a659337385c22ec8faa2df8f7224e906a223a7365cc62670df98b94c9d22a0ef83b662e8ba2a4092729f78aa6a3780ee2ec801630b8a9629e9cea73c88ba72c8f469e3a776219889a2418d829cd85c1479cfaa2198d822414aa762e875a9da43b703b8bb200583169879cb230b8f461dd8b1a73f8dc62ab83b51bcc99a2f58ffd0efd8ba1bc9cfa2e883bd1bcd1e667c43bf62e837e0059cfe371922a98998baa40926a485926e482932649ca7de03b83be1d685c22a99cea9a486f223a88ee96446f31d6a90249a8c3e2ec9cb23d1a7763ea8b1a30c8f5a3dc86f289969232ec85c23eaa6923dca77630c90694c9c0ee2ec80160c59cb23d187762c69cfe37185c24c9a691989d22a03b801662ea74273a8ba667ca35a62e80ee0dfa6257f8dfe20796627005922a67c8c5e12998baa4092729f7a8de49a8c2e9878bb20ef875a72c8f469dd886698962677419d02490a7ae1c7a265989e74273aa92a2418d8230b8bb2a48a6269dd82023d18f3ea4bc516170692b22d88ba73c825aa49c95a28b6923226889e30fa74273a8bb22418d8298981c24b385c22f485164908f469facf5a3ea6743220a411987cbb20c5a61e9e264738e1a7b948ad9f248aa35b73e91e71259b16418905a10391e6740522b48a99f262e9cf60ca8b9a48fe90249ca7de670522b67c98ba73d8b9a03ba47273b922a48f8c6673e8ab32ac9cfd48fdcee62e9cf60ca8b9a005926e49c8d9a9f7a7ba2bfa35a21a8f0e73a8bc2373893a2df8faa0df875aa14522b67c98ba0ca8b9a005a7429ee922a48f8d9a98a911a49b8c6673e84966c5840e0de8462112822607082e59d0c86621aa41273a647391c8aa273f66ff3d6a7667348f66741a79639d8a0e2f6844d91ce472a469cf991cc0ee67c98ba73d832a2e68ace0058c3e317a902129926a49b9272366a7de9ee88669049cea23aa6fe07082020ae92ce1069cd20dfa85249087363d99d06209a5c60d8a4719bfc0ee31784a6989c2560b9641337389358d6c01672c87768d685c23738d22228635b13e84f69c75fe300990b52a9cbb24c943b79a485c1005d9f20438bb200597660ed8aa628f8d7673e8a66a1d8a5673a888273f9cf23709bef233892d2a9c3b617498ba005976604199f2043a35a73f8aa673a81766fb9cee08681d68cf5bef2e98c2e2a68a7673e9cf2a4088ba49ca8de24288666fb4aa75d981062a99fe18d6c3b617498ba005976604199f20438d768db9cfa05da626a1d43b7005a91a12c401717498ba9049cea044a6fe005a41273a99f20438d7673ea7422969cee30b9bee00599f20438d7673ea41273aa7422939cf22969cee25685d262e8112999889e8d683b69f0e7e2a44635b05c80ce0358a2d0ede35a0ed855e8d843b72eca3660ed8f960c5a78d9d0c01667c810e35d9cfa17498ba9049cea9c3c1126b7401762ea41273a85d204480169bfca3e73f8ab27f8dcfa6b7c7666fc40170059cfe62ea41273aa84e74090564199d0673e84a63eca9122938a5a49a9cf273ba6aa096895a28c8e767f8401773f98ba9049cea17480160b082ce6b75bef2eca61e9dd5adf62e8ba6174811267ca84e740810e2ec90564199d0673e8fb2a40926a49b92729aaa3b2a37a7de9bf890e24288666b79cee6fb857a0ed83169878b196b7cc2e27a9ade9dd66ff22d8b4222e902673c8e7628d401704480159adc0920268b1199bc0d62e26657226a775989e786987cf4672c6413904a60f2ab9cfd982c3162c665f702a8b19904e84e74098ba73f90664158dc273e9d06a448fb249a926e9aaa3b27f88e763baa23f3858ffd7f8cf664095befa44926e8ec926a30f9d02904a23e3ff8986492844635e5adf3c38e163fd532724f89366fe88b6219888273c9cee2528a462668a0e3858e763ba52033fb92014c3cf267f85303310a7414bfcc3e9fa52fb30fa7c139ccc4a39c52f730f9add4b8cd0e9c352db132a66d4b5cc5a98752d32b3a60d4b3cc3e98252c3183a6fd0f1c68e0f152b33149bed1f8cc3e1f844e334584e105ecc5a05e52a333c92a138ac4ba38a49df34189dd4aac55a989529312fa6b54a2c4b6995527f2eda5f511acc4a11a46bb13086b9148c4ba14845d712f85d5173c4be17345db12f85d921dc85221d487b214887921fc85221f44eb12d84e9284cc422844aff2b38afd2bdcace2bd4c6f30f8c6d40acc4640a4463312846111bcc4a11b502f311902d409cc4640950373119035286cc422864a0f3108a0d285cc4228544e712d84e5136c4b6136524f49f924d436d27e436511749f9115009d2f600950e74bd90e5428d2f642852574c0925541dd30241d52874c092e147bd30247b51334c09131499d3024ac520f4b5920d435d2d64354ef74be8ef5481d2fa48152474c39245482d30e48251734c39171492d32649251bb4c991b9473d1ce4b4526347392a947fd1ce47f52274999225431d26643150a749990a546dd2ce46d50eb)) (q (packedGroup 6 0x22a69c328f801e5d98a662988a5673a9cee73c88cea6fc95aa6ecea228a6807283a80640969b79ad85c1a0fd202a0f67432a4a741a69e9660058f0e37187764199cfa319926a9aaa9a64199cfaa558faa1fc8b8611f69b329fa961a6bd0664159cfa9a79d05a6ae8de24269a72d88afa11f660f2f08b822e1893a9838fa9a68cf369dd699f31f84b1a66c2261226997268920e44469933738dbe22a698f3f49cd1a62c0ce05a69873ec9025a60e5c6017697f026808e27a697b2578ce9a5dcbd640969732f79029a5be62a9aaa80ba02a5a5a59e91aa594e8b2598e8a28a696b10d84893d4c81a3d4a685a59c01e12c68e33c3a8e1288cdfe2888971a56c226a5669632338a2da56cafa122694b3d68f72a5269573ea90563d6a94b9eb9d05983cf0e983694725889e56fcd8ba1d69bf1a4ec8ba284692b36292564a7692302688a52bec82a2078afa741679334a8e61983c8662bd651f2578c1d007c01e73f4f534cd91fa11b401f419801d25ac25e28c401f0078a3e0059cfa3d49cee2968a4673a9cf2057896a09782ed25ac01e73e8f5273b8a5a73a8a3e005815e73f8dca24d8a4673c84a69e4825a25a82e6029821d3d4dcfe73e801e28f98ba9839cea2939cf2256a92267ca92a03b8f527408e5630d89ee0ada6fd3d4c95a2e894f253ea51ea4183160ca926a73d9cb298aa93a28b8a322d688da3a28f529e3693b089825a6c5a9370de840e118692b2e882ee089825a6c5837a97769230079cfa9839cea2939cf22569cfe28f84a6096a6ff3a88a31983c01673f9cfa0078a3e62e815e3728936219888273d8ba296a926e366a9569ee65dfa41840e49aa62a118651f2e8a51e089825a6c5837a10383ba977846148dc15e48d651f28c8e763a69d063eca90649a92729aaa7de4098b4a0ee611f9b3a90548dcbc23739bf9456c32a73d8c2e9874ab3366926ea414aa721aa7ba266920e48d48ef9ee8d9a0b8d26e319401f0b88ab200741030e7805d03ecfb240a401f62e9cfa2e882e2007801653c94fa23ba90249ca7de03e80ee04b81460b183ba0dd837a6c5922e456847903ed8ba0df9cfa23ba11e73d99f262e8ba20b8a90249ca7de2a9926e8ec918e49a921600780160eea51e6c5a6fe03ea60e0408f463cd87ed040cbb20409d0230ca77602b88aa4178dbea48689b3058a39040dcea73ba76673484360408dc62a28faa73c8b8622e894aa518479040c4363fb8ab60968482209906903edcee2ec82e2007801614d98ba53d94ee72c8f462c6a60e73aa69204080fa91384da44b845a11381ca10491919bfe6fe3c38f36740a77ba1b8ff99bfcc2e2eca77627082560b7651f67c98baa40926a98a8ba2007840e118a77a4b3611f62e837e00598ba2e882e2a4092729f78aa649b8d9a67c8afe3c3a7ba219931273a886a73b8a7a73c88ba2b3918e49a921698a8c3e00792428479b1673c88ba9bf611f103a11e07092cd847d30208982dd4c4cbc2373923fa4d89392c1c1be01748ef73e831662e8ba20b8801667ca9020ca927273d9cb2a378bb298787763d18c2e2c69cfe2198dc62ab8a8a73aa69273c85c222e80ee24248bf4c48ff90b8e91a22f98ba73e8ba2a4092729f799c262e9cfa007a94a48f9cf622f99f2a409272a37926a98a8ba230f875a00580ee0eb82e26c58b0630c88ee72c4b070079cfa62e8ba222fa94a48f9cf691899f20eba90249aa62a03b82e26c59272a37926e4638bb28478c3e1d6801672c8f46a4e9cea23b8b0694688fe23aa51e4908dc6a5848ef2ec8f46a4e9cea847a77621988ee49089063d689133608fa923bdcea3d18bb223ba92a9478dbe98948bf005801e62ea94a0ec83168db815e73a814648f9cf673e8ba214d8bb23199272a37a61e30b9cb23d18b1a219a69222a890a244a48a33b88be1f091424988d8948fdcfaa26a95a62e8ba248f689ba569cfa2b398ba2e88c3ea52801e00580ee0eb8c6649a926e98a918e366a7ba219a41273a88ea23f92429478dc667c82e26c5a9623d9a899a58d06a9d99cd2209873694342e310392ce11881c208982e1a57c95a28a695b62ea9570ca99f1a54cbda284694b007a949a53c39e0c4694b00583be94069470898a11a50c7f212264730caa85221aa471a4fd08a496693334888a98d6cbae9e262671e187e94c9d192438522b02c8d3e14543b72528a0d007c01e4c9a93200782da0ed922a62e8c5e2e8a90249ca8de9f7a2662ec80160c5a61e72c8c2e3d18b1a219a35a73aa692244a59336085c18d6caae964401f67ca35a0ed98ba2e8a90249ca7de007a26789983b9007d8ba48aa90249ca8de2e8a9320ed8bb200583169879cb22fb8c2e3d18b1a219a93a73aa692242871a22d88ba0079cf20b08a2da4ec15e373893ea4dcb7e3ea693300583bf1dd9cb10edc3be0ed932731f9cf90edd22a0ef83b60b280ee2ec801662e8c5e2e8a90212992729f78aa64c99cfe3718aae1709cb23d184fa9898faa2fd8c322e18f5a3dc9d02) (packedGroup 6 0x910cb861225d033578d1e33a5cff203842649aa62aa475cfb46b91aa47e932ea025cf3109881673bcfca8e05ceb0288515734c52616b5b1734a99f337c8ce9670c2366708a15118c23611857670419add3abd1fe4504ea73ab8ea633a54fb34b88a953dc40e11954f32378b8953bc38aa0b4017a4680153cbce1621989f12c5d10698a92160f6e96611843bf34d88a1043c38a118401773f905e0f69cfe005810e2ed9cfa7408b163cb9cea2e799f20efa90649aa62a9aa94f60fe92cf0d587ed3d2e606a414f2f2c583da73f80160438bb637281620ef83f29858b822e1893a2c28fa9392c39a05b4b0f08da4410f6dcfe0439cfa00594f253e9cd23d38c3267c8f3a9d083520f583da2c39cea3928f2e3d28b0a14592ce2998a5a5d99cee3959b154b3e74267c9cfa2c39cea2e7a90649b918e0c592cea569ced4b3c0160439cd23d3a7420d48e4a3d285162c28f2e73e99f22c39cea2e7a90649aa6aa48583da0f583163ce8c3273f8ada53c94fa395910a73c88ba6c584aa53b8c5a27c81c208392ce067841aa635b172a885c22788da6a5e4e4b73e99f22c39cea2e7a90649b918e005810e9d083520c59cd230c9cfe2eda776392a59228f8a662938a5a5d99cf273b848e2569b1627b840e9e96593005810e2ed9cd230ca77667c8b0e9d083da0f583523cea59222aa692a4bcd22170659373f9cd2005810e9d083522c38bb630ca77621999f23ce9cfa73a8b9ea419272a3783da0f58f4e2268516964a92e360890622e9cf23b38ee6a57692f005810e7348f4e9d083522ed8c329dd889a14599f20f683d61708f39964dcfa73a8b9e22da5922414e4b3958e4a22a4b0f005a7420f683d6043835273499f23ce8f4e73f8bb62c38dcaa4b674373497320435d07066820d734e74274054f700583762e1839653d9b16741840e11987f22039cd23a7a83f3f790499fec866075a7fa267674373ea74273a8b9ea41926e8ec926a9aa92162c59cfe005810e2ed8ada53c94fa1df8dc64159d063ec94f64ba8faaa558b763dda94a1fc9b16a2a848e734976610d8a66122822609c9cf222e8a1253b894a73b8c2e9dd8c1e226a62153dc0160e594f59d0cb16005816273f8dca73e810e2ed877e9d099f2a709ceea738316a56918e445926e4c68c6ea0fa98728f8b7e24f695b005a9161169b16075848e5d968ff2338a299ded18e8eca779a27cbd6268684f05585c19f3e77231b66ff04d839aa7366e325292499aecf6e3c2663702988a573dcb860fe48e722e83b5043dcfe73e88e6043905e7405cb32e48a5a21a88ed043c31673d8b920438ab32ac8afd043c0162f29cf63c39cb21de99f20438dc696a8faa49b8b864638d9a73d83162e48afe3c3801653c94fa67c9cb2043a7660d0834e3719cd23eaa956a5287f26c58436979c48a43fc26209a805d239e84e2399cfe43f9cf962eca76256a6fd43fdcf674080162f290fe6c583960fe99f21df810d53ddbea6c548e773f905e23954ef00583962518c16a568a11442ca7697948e72399d01377ccae98d4afb3779249239dcfa62e9cea73fa89e5d98a6673da5aa4a0977e49ca8de49b8d9a49aa6aa2e4801653c94fa9b88b1614d8dc667c84aa0e5a9ce03b8136053905674188e6a618afa73b910a4b548e73168a6696a9272a37926a9aa8c3e3eca7ce3ec886e21c80160e58bca299a5aa4a0977e49aa6aa49b8b922b38c3e53d94f253b94fa2398afa4b582260a981c6a3f8f0e3ea8f5a49090260e3838635291929ae69870058bca2bd890a3c388b62d088ba3ea9cf23dc8a762568a2a7418e76a614b172c580159b8e6e2005689f73da5aa49aa62a005848e67c9b1643fa89e74052b33a892b1a7bc52603a4b172c599f1a7ae6ea31969e71dfa9e305583f19b8c77e9b899f1a77c40a122689f103a89da76cb5a2e083fda75cf6603e69d336f8ce9a73cbca1df83fda72cd3e9c769c32f18b820e5893e2ab84a9a52cf72a52881a741683f0058bc6a0f69af2e1840149dd21e49d69a70e58401a59cb46284687729183b5a18c86624e58bb73e9cf667c98ba043661f13d805d983ca9624c82e622281f601758bb00581622e4877e373a90649b8d9a62e83162bfa7ba3c388664c45bf32038426a4759c32f6846162ee60e986515b03485b1005dcfe419a84e0054c6b9f8a901005c016740401f4a6925e3a0401762e801e5d99cfa73f8ba2a70a90249ca7de31a9cea04299c262e801e5d999f273e9cea0429bf2a699cf62ec9cfe0058dc6a4092825dfa966456a61e73ba87672c8bee0758aba3d182a63ea8ed60898b7e28e4c6b62e99f2007976673e9cfea70a90249b920a4638c6aa6ba86131ae9a673d8bb273f99f273ea966007976662e83164569ceea1d9cb20758f4631a88662c669af62e9cfaa40926ea699cf69e18f0e8ec918e67c98ba456a779a69e84e67c98ba0ca9cfa2e89d0273fa9c2a40926e4638d9a9d98afe7349cb2a698436a6b9b15a69e9aea699b15a71c0a6)))) (q (q (q (packedGroup 6 0x83d430f7e4913245e912e99f830e8369ff241b9fc61b6a6ca7f3430f0c3a09641ba06a1b6a6ca81c5f9312d84e213687c20208cfe3449f910c3e0ba0c38c8a378878a1f0a27644c86da45ea6ca8a86a8b7efa24e87ca0da3428de281887c21b2a0b92c2c5f62c2913245eaa8a80540073148c5a05f800609d84da09ea59982ec1921755eefae0a016ae092ca17d806e136912e99fa6ee1928632893a1f2adfa2323788d0a01b84da45092be44f90a644ba67e3148c4e175800e38c897641ba2261ba86da82ea22e0ec811e04588e209e9eee2aea241ae0d2ca17d806e136913245e912e9bbab82aa2864aae1ab8e1a98c523138c5a09e828a12aa04e066867619a827684fa0ee02e94b9ae3cc4e31686a6ae2c27a12aa111ae1c06e136913245e912e99f86a63148c4e316827a0a284aa813a13683d819a09d906e036a10283b86da1cba109aa2c5f61a98c4e316aa89ae0c5f63138c5a18c86a6aa2c27a12aa005836cc52316819a8365f933429f9180fcc52313a03e2ae631f37a85d57bbcc523138a622928a5e7bb60db0ada32d80fc27a1a9603733f8d4aaa287c180acd4a36360030a786a57e4e0da8c74b0b13687c2344a03e33fa036345a02a01b80827e48b0a8006b7fadfa25219b867686a8eee8186b7f37a8f02175a062003866aaded4ba86a6b7303294b94a5c6ba00892958bdcc563169c266b9880a70e60db7fca0da8cda2f62c2cb0aabf45230328521ad2cd5e3148c5637c8ec23af54bb35585214b2d2ca52eab6d4b2d4ba3138c5aadc94ba802ab4a0eaa15217da15aade827a37886a645f9176428a67e1758006003819204592ca8156b7b52ea00a192a18daddc82e85c6b7312aa0e9adbcc4e31684a683a6b4b52e8632802603b0328d4e14852cb0ad9fad497cc523168d563a092ca497914e45d85221a980ba032827a09da05552ec62652e6033103844952eeb6e18fab4a13b850213f84c63008bfa3138b7a3168be62d586421b9870e1c284a612aa03a0c4a78a056812a0b082da22b81be80c89ee80a805e26294b9adbeb4a3138b7a3168b561bd870aad96b6b1de84a5ad9c3fe1296b6349aab59ad7cdc224f6b5b2e48c65ad5e85a31b6b533d98b929eb6b4f3138c5a12a51573639262455632f0338275877e32e19ba1dd9abe6ae1a76b4b18fa005ad1cdea17d8c523138b7a3168b56acb818a09e82820a585d612aa04e7e99162033a65a09d802ead0a0ea1bd870a13b83fa0596b4301e84d9acfc6ca1756b3b3138c5a09e84aa84f629bacea29a88b856685a6b3bacea24615ba159acec55e15ea185acdcd0aac9a65f9978e31acccd4aaca6b2f062ab19acaccfeaa2ab2701ea595ac8e69222a809a1706b1f247a691ac6cdeaac5c6a69abe6ae17566c7032a6c5ac4c6a69c081e59b1cd4e1a9a6c61484c873218c9638c6b0f06285d5ac2cbbe1268a9dac1c8ba2938a113bfcefe1b36abb02382b6aae69a337c8e5d3a4cbb230ca9a1236ce922368a29ac0cc2e2568a76393889a2786aff2488d2202688ad48fcbc248f6afb2e78a4e3196af70c081aa0176af32e78c65abbca8a3ba6aeb4cc9336487a7722838b263194dbf36f8fa9ab9cfaa0ffaae30268d2224888a918ac62a028821dab7c05200e821dab6c09634c850dab5d77e4a06ad32e4a9e90acc1d60ac6acf34e8509ab2d0faab1d18e11642e346382e1ab0c19eaa4820daafc0a6aaec19a0846ab7089837611e67ff49b920a463a7fdaacc0aa2c76aaf02a80b22c46aaba0ba905aa9e6766d16aa39dda78a02b835d975c81a975a8c9aa7caae372893daa6c52a35f6a9728d8a322e08c16122451f2eb851daa4c09e0298b11a43ea72a438943a9c848612083a2250425309282520176a8f051812e0174c6b31aa851aa2cd8eaa1d26245067a70e2840e206a7a61196a8348282e1a9fc4361206a7b2d88b8224e6a773d9a7ada9cc42e0e7847da9bceae21d694f10ba94da9ad26ea446a672878abda98c08e0846a5f291aa5b2528a15040c3a20406a57075a3b9359c32a2e6840e3596a530958485a04cc42a04638f0dfa38da93c1d61146a4b3ef8ffda91e65a42d68f73898ffd9d6c0aa9b3cd3a1454d670dea75aa3d492740ca6ce319491724989162e24d633598d622e26a433af868164ecb922e68b9664e6a3f3d9a8c7a318c659f9e7e69676a3b21aa7b99abe6ae45e6a37200aa334be883da8bcde2340a64738ca6461756a2b1068451a89e67e1756a239f7a851a87d12675668c7a319269a86d1164726a17463a3a90dccc3639589e10d9c37200c8365a84c32a4bf6a0f98aa8c9a82c27297c6a0749d8a19a80cbc2370892da7fc37e4bf69fb463a765a7dcaa20b969f34499d45a70e6fa8ec9121a63c02e05a697b49291052a9cb962a969670ca881a39c4e03380a8a9a57c27228e695b196904998fcdfa98f6957981a911a52ca625d9691b96aa82fa5b9269a02c8623074e9b3a68a299e9e6ea96a65d797590319d0e9ea6fc659398a9bf1) (packedGroup 6 0x35c85317f3c53683a853a159a0ee85fa12d7efe2328a285767f55faf7f39fae856856a7ef5faf15d855e7eb5fcf88ba16a1589fcd871cbfe2fe8e8e38461bf8a2855e85c61b720ba11186ac77a7e6500f40384e9867c4aa0b383fd80fe03e83e6197333852e01745738569fbe15ca245863cd6a14c40071f480064b2cc56316906e2c2cb0a4b29b89001c7d23158c5a20b8005852e14a88ba15a14fa1a9852e18e852855e86d618f152853a85a52c334192c1001c0062dc8b762de8be62d5a18e85c862619086f61c3870a18fa232880a2d28a2a2e29e2a02215e8576340a2ca7f592c2abfa2b1863c00614da232159853a158a2ca86f9fd685fcd6a858c0d214c611b37885d582ac57e7eb608701e84e980fe0ee152a1097fce12e15ea1097f1cdda38c5f9b3138c5a12942f702082f57e4df927e6a14a159a1d57e6c55214ea1857e4e15a891854686a5eef02f811973bc1ae73b427f09f96e702f81154fcd3f2a0596e553bcf6653b5cef3148c5a19585ae0b0a32d71ecc4e31687721295aebad3a1115c4c52a16c525f2e79e7941bc8063158c5a1fd88026da500fa9181e118ccc56313900e41a430f2e7aaa9001c00617d8c5631687d21f7863213b8626190906e0c3a2f61fe87fe6c2430f22a830e88c509f0b083fd0c3c8aa880a2d20c3818a378ab1522acc56316882d18cc8aa18c8006856909e85c8676197a196ad1a151427c6328568c4e316909e20ca16aadaa0e9427c7d21f7863222aa15a00181c241b909e854864ead1a196ad2867216ca14a1b6873a858509f17d8c5a18d85e21958666863a14a8658dda4978b0b20688126d448ab0018632427a05606087d217d8c56316a15a22aa03e000800a01980767eba0aa2c287121ba869e867a16245f91763bc919642f86ba08e880eadd509f1f787d200181c23008bfa13184ee18986e61bd870e1c281be41b8c563169712427999267299e610987fa73b57133158c4e3169afe727a7d670b509f2f98b569e2906e3158c5a4279b066c29ae66be87fead4509f41b8b7a300831242787fa8bd509f103906ea2492f6210a03e420a382a2c8fb270d50833158b7a2d5975a62c94eaa0583fd41bcc563138c5a7149aea7159c4a70999ce3c0cfbea2b48ab22a86321f4800617d8c4e316a0568569fae060a03e2c2869e45e908283a84a612a82da056815685f9c3e7128a5a0794b0b3158c4e316882e85c883283aa16a0fa84a522ac63200185f603b8b0a060827e22a909e429908246181e63c086a68564f0325d80063138b7a3168be62d584fe14086421bd870e1c283fe9e284a69c7a136265a1192c2c6323138b7a3168b5681586f61c283fe129a04d22ac0ee18c87de1f480060708c563138c5a02f827e04583aa12982de83a84ee5b9973e5c497565d3975a5ce840e1fe8fbe8e0463300181c217d84d601eab4244f90a622a8f0218c864e385906e821a06118ccf0222a85f6001ab4244c917a13581c21939c7a18c8b0971ec0eead0913e42990ba44ba67e9bb807a3148c4e2de8c5a2d5a1f27e69f927f1818a7bba0fa12984aa0ea83fe1dc82ca049a2422968a4271e4f0322a85f6001ab4244f90a644b90be9bb807a1f48f027fca25281aa1aa821865681860873138c5a02f827e04583aa129a0f981ac0c252e5ff37fc866288c5ff33158666818818202f827e08e881a20092cb2039e0d3c0c8aa17d8006ad082963c048ab17d8006ad0913245e8c523169ff24b288aa05f86a609ea32e80f52cb3c08c4e316827a12a9fa522ac00607084d64b28e1617d864e7fc85e222a603f3138c5a09e828212aa04d22aeb4244f90ba01e8c523138c5a22a81e609e828212aa32e81348ab133ab4244c917a2f98b5625d8992265a03e8b9885aab8809a8c2a06a23888a622a8d369e2a82a1a980ce0a0a08581aeb32acaa316353865a873603f265897680f88e224a891e8bbab32acaa2fe353865a8715ff3001807a17dab4244f90ba4b29ff244ba6ee3148b722dd8c4e2de8b567efa1f281a9eee25d8992265a24288d891e2ae82da83e5eef3138c5a7bb81e581ac00e060a0621998656adea2517fcc5f6ad0912e99f8de2ac352cb41ba24e001906e4b2818a17dab4244f90ba01e8b722dd8c4e2de8c5a2d59fbe7e481e625da0fa12984aa050815a0b6a24226394fa88d5fc71be86ea88b871e8895f933138c5a7bbc27a12aa0f94b2e24e18da1f141bc5f6001ab4244c917a3138c5a18c8b0a3c0827a12aa1353c0d13245e85f61a94b0b17d863641b463317d8006ad0913245e84d61f781c23158c4e31685c6193ab461a9827a0a6ab3a12aa1263b290690c3cc4e316ab89001c5f64b29eee2c2864a18c9f9244ba6ee99f830e7e680067fca2168b4a0da8258eee3c0a1dd7e6e1f2adfa231001c5f61929f9244c917a45092be44ba67e18c906e37885d6064817e34286a638c827a25d821200a808e0019f9941bcc4e316906d0c3df9244c917a3138c5aaa2830e41bc6a609e84aa)) (q (packedGroup 6 0x3008bfe31687ce27687f24fe939651ba892541463342081720cc87d63138c562d58b768b08faa1c4863a1c385b217080d2023906a3b88b723d08f469d1892e05a827a18c9f9a14d800639b821e37e817e276a0fa84fab1a83d49db2d5908205c8b763ea871218e9f9a1c39c7905cc77605c48ab12e92a915cd2ae1ae417342080062dc8b56535877a15c8fa24b2905e22a808e034817205985320b48cb23318d7224b8eea2768e6d22ac5721de8fa24b294d61bd80061748b722d59f9a83e909e71ea12e7e986963b88656849893e0bb89025d045731de88aa1de94d61bd908215c808e03481660b39fcd15ccfa27fa8571535d4d63e886f67e454d71de8fa21bd86fa7e6ab6e828a0ee84b8cfe0208d4e89152cb3158c4e31698aa7259b02729906f2e8aaa922adf9a83e46332dd8b563b186310ccd0820cc906e4b283aa18e870a1c4835622aa1726ba9b12746827a84482ce0ae9fd681e806e5355c7b71ea0e9746ccee3458d12342a3028cd80a69d15c7b83e85fa83d5b1386fa2314b2cc4e31684a64b2546b34980a214352cb41b8c56316a1b518ecc4e2de8c5a2d5a19e0fe43334b28c56316882e18e86fe1b686fa1bd80063138c5a85ca0ca897a2e202082fa34484ea44e90ea8449c7a12987ea0ea8f3a0cc463b1bd908222aa17288c861617ea2d218ea201427e0ea84d861683e50834209ff251a9fbe427a062184861a815a0961c39fad427dfbe6c4946a7fc90823138b7a3168b567469ffe8859fae8018832893861e856870a4279f99801e22e186a2a17ebcb763158c4e2d59fad7ffcb763158c4e2d5a232184861a85ca2d21c39faf405906a3b68fa9746dd1a3138b7a3168b567eb5fbf6c4946a7fc90823138b7a3168b567ffa01e80588328099d1a7ebc70a129909f42784a96c4d46a7fc9082813a006842a0fa20c85fe844865e83d546b7fc90826c4946a813a0068449fae19aa03d7ebe10a197867619aa0f684fa0ee37aab0e458a65aad0a0ea1c886e68405cef1b2ab4151adb127fc908273ba07a8189fae877a0720018c4e31684a651aa236861a0557ebe06281c8006823a2ca15e85d173bc0063138b7a3168b5673ba23212984aa0b088aa0ff87d61c29fae174a2c21705cef3138c5a73b82c212a5cef0018c4e2de8c5a2d59cee12983fe1c2a01173bcb722dd8c4e2de8c5a2d5a022ad99fd60a580067ef85d21c29cee16ba20219cab2e8b660137eb85d219a85ad6c4dff20019b128049f9a1fc8b763158c4e3168b561f584aa885906a3ea8dc63b98db23b3946a174a2420b09fad804dff2842883283e5b133158c5a6c49b2e1fe9ce56c4c80a1ff9b117fce1aa1bda00683a9ff2184a0f9802cef21ae5d1b746a00a815a15a17f865e854600b1848606818865e87c5d1b7ffa01680285fa197a0115dbc56618485d1420d08286a976d535e22613954c7852a17e7eb546b0018b7a2d5870a89d83fd420cb762d5a252420a29a519c70e3ea5083089976e746a2523138c5a12983aa12a827a8b28c022fe8b762de8b568b987b61ee87d606f8faa3c387120ff831242094c6535a63251a9466a0554d753694d6a0554c753394c6a05508331594e242062e70018b762d587ea4048fa98b2cb762d58faa1c385c288dcc4e316a23612a62c33158c4e8accdc641a62535db9d1a089a1de894800689d88aa1eda28b3e4871989dcd2689d62533138c5a89461df3158c4e316ab4e0b98ee6877906918cc6323ea62771698096143617f166a17d894c3d61296247362aa861395d1b746a02680788328055d1b746a2461f592c9891dd1a88582262dd8c563138b5641a8faa3b98dc63b38db2890c0063138c5a12a84a61fa82e60f58142143871a1ef8685885cc022ff8c4e2de8c5a2d586ee1c387120c48f924b2a29a1f384aa12984ce09e83aa0ff815617a88064205d1b0018c4e316a232ad3a216746870e3e4a1be85c861217485c288dc156129621788c8282ad380063138c5a40584a68b483aa186a2367ef9fd6885ab4201ba22702fa22644f62378b48c4e31684a62fe8be60b681568b089ee3ce899267e5d1b3148bfa2dd8c563138be62d5906a3ea8ee63b68ece8b089ee8b4a2da18689922809d19889d0a604562173138b7a3168b561f584a60ff870a4b2a171850c8026655ff33158c5a1bd86fa1b686fe83aa0a2840a14201e8d1213a82fa3bc912e44086ba1e187f686d576f83ea0065db875a0018c5631686f61be86da1bfa0ea828a102850807a1848d1213a82fa3bc912e44f910242e86ba42c91469f19b2d5dbc2265db82ea83e827a80180063158c5a84288328449ff2877c7d620b5ff33158c4e1fa906a1ee8ed63b9a0f684f9ff2875c5feacb618715785d15dbe00683e80060a0976e184861a17fa0ea84da0f61bda10a20ca11282ac7ba457576f0018c563138c5a5c5977a5ba976e103880aa2ca3825d88fb21f59775742c9967426087344a0857fae0aa7fa856286160ab159a0a9873c5e2017616b) (packedGroup 6 0xadbc8baabc926a485a875adad1d6212443b0d08439ad9c5de19e6b4f0e2880211b67d72f183529f56b4ba07a789ad1d1d6463a86daced2f620f6b37a1fa5a9acbcf0e2ea6b2b153a069ac6c68e62c6b17411a50d97cc22697c52b309792b1ac3c3169d96adf09282ed83ae0eaa066ad30368531aa4c09e0d862cb2df8b5e372a2c9aa2ce26a3fa823a088ffda49ca7aa496a8717d87e9a9ee956a8a6a477be8a4e7cf60eb2e0a0e9a90ca9622089e5a80c0ce01769ef210a30b8de84515fbc1d621a92d15f8de1e8c29e2d1afd80a5f8886a5fb443b10e86bda74c7d217469ab01781f209282dda65c14e0d383f1a58c9c298d693332b92dda4bdca21a39d55a3fc1de11468af2a889e999ae66a38c489b2268b1d3cccf323c252c717fab11320ccfe13a4a9b3098a9a32043c70f192c65d4689f1ae8c8e13a68631a58841a16d83213b982da0cc1d211467e705782f19f5c8929adaa92aab80b59f1c7d268267579d58465842d112446920e4c7a109239ca4223941332208bae0c1813224c675b220893584bcfbe84b8ff99d1ca723204d772aa8d759b1e9aa49c495f25785ee38466732618ffd985ce26076a89ea3d65fba0884512c5c2362528b1611465b722da86191ac1d6a65aa4d8bfc94a8bf63837d68f4e778635734b88a1383ce0e25c6337292a5fd8cbe622307631798aa5b1269d21226962ff2928a11332e2fe2694bab2ea8cc90c1c85e0c1630b21a9e5109bc8ce09b630349191218bfc8663c39f918bdcdca3ba62ef3ec8fbe78362e70e2a7bd8b8c94a04962db1a388498b4c54e211623b452a6721ae515342291512a0ca8288e62cb057893d2ccc94a485924a2cc83b58b0c1b614c4cc732c8cc5840c4ca8405c7b3388cda2189c798a8ca3a3b58a2d8a6c0d219e625f05885bd894e6aa40c624f247891a170a24702ca9c9890c8a6228a692026a92d494d20649447031c080aa14447b312f84c21ec623702aa19588ccdfa17c622f246a931889cd321444cc73318e5d885ce267564efb3be8fe9880cfbe3ec9c3987ce46a0eca371877cd36029a71d86fc37a11861b73ef8fb279a4cbb32e8cd639761ababa9031867ca46319619734c8515861cd3a144496b2a28ea225a4fa731488ce3e94a37177867d09be0a228d826e017617334f9ce9456d15a170615b8d0a6f9854cbda9684e433908ce9456d15a05a60cb38981da2684a7f29fa0c9852c37e9f9613f3078dfe3ae897184dc8061fd9b6984be83221052c70f18696174525749592c5844c696212610ba278ffd840ccd21338cdea9060fb17c8cb614541ff2178ade2e241f307c81fe01746bf1afa0f70e4831183bcb522db83f973dcb5e73d6057815853103ac39a03a48d7235a9ed83ac93e24c8d229c760db033808e05b41272b39245048d42a50c805d000c1220008125832cea2a3f60a3099a5f9825c81ea9f608f2a0a96181eca863208b5a2d88a2e305847980dc56680d6073187ab35818c5529b14f530e28f51815c4ca8655fd717fab0d3bdcad63bd4957215895518acc567f541a30688629138c4b613849df01f89dd23bcb9223b47a32ea87a11c5c7169d6603f1b08f79809c6b21eb85c61b9864d808cfb2202a381807e75611a4fa72b68fa5805ca4e22e8a0d288e62a3128fbe8eb84262ce924906ccc1e06c8a21804c16249f600710d8c5a3f48c363075fff10d84797fcc48e0e5840248ba8157fac94aac15fd72b7885e2f28f722e25fcf2e18fa97efc25e28e5faf54396917e9c1563745f9b2a889e5543d632389950d7e4cbaa308a775746c8622178a860978a2d734ca964ab5c7b3fa8c1d6fbcaae4ab5b13216885e2f189396baea7a9855743205902a5b9cb4a11956072a88371535cbc6216885e372a5b5531ca3e4aa83724b2d2ca2918a5a58152cb5888a4e580437321688620dc52af216885e0568bc624c52ab216885ea80509fa16ab59420cbb22c44e97ab48465300c4ee1704bfb570886a5744be729f9bed1e8cc222c4479f1e88bde1e74b7b36ba9d12ddcb9a8d54b5789d8fa9043c23604349db0588dce170463ba0b8c6d18ccbde9fb43331fcaa750bdc28a5b941730298d2e9d1412f04b9cd1013ce963a38ce9001c3321f5817242080063158c4e41a82f60139fae3b6870e1c4a29a18e85d27e692ae71e404f0bd83321f58c4e315906a05c90820018bfe2fe8b762f98b5618c8faa51a8ee63b38db23708d9e27685d24279f9a18e86ea02783563c288ae278aade087804e0688b733848ce9276c17253146330bd817242080061c387123e4a29a18e85d27e6909d0bdd08205c83321f58b562dda2c23ea871218e9f9a1c38786170a0da18c92aa1eea0fa83aa136828a04e83d8d0a0bd46330cc87d68b081723138c562d58b763ea870e16c85c2034908202384ca1c4863a7e68b7a30086ee0c48f423d1906a2dc8ee29d1892e05a863207d805e27692af1ee92ab842a0fa20ca111276d08205c83323138b562dd8faa1c4863a1bb8006))) (q (q (packedGroup 5 0x81ec25a81e84962fb8bf628b8b8211e4a333a88a31995ca56995ac35b1bc396124848500cc03200b87be18985f233586d1b1ac06633c8996b19c8fe21d6c6320190929a66c5f200838ab16c40e9d56c57478a751b14c77aa12e84a10b9ff1b13c32a39c446b2028469aefcdba36aa7a111ae6aa98a8469a8eea3a20587fa7ac6a3b77e880a7916657485a62aaef48d73cf8bb2995413f04f88d584dc80284d607b125a0792bdcb922bd62cb2aba2c99cbcb96a8e60db0ada0d94fcc07e9cb53ef4fb93f14a5c4c24a56ac32b6aac191ccb9a91c530f4c3a7857bcca667bc615b856a905b12cf369e16c4703b8dce24e5743109a6aa98a8fca5d06c430e2ac09670c236295a95231b87f249a904a98a921639d99c1b0fcdb23ea446b11a846e2f78b3da54ca5631ba95249a5eeb2e78b927ba48d3234892d4c0ca5608d8b9e1f888ba49aa9ea4859301a0fc822a0f56e798aa6aa40b90322f796e5b0ec75a3ea6c3749a8c6d226e6ce2268515b0ccfb23ff6c2f3c39071b0acae62b886cdb09ceba28c6c234c3ac05b07e9323c66a372e88762a8d6c1b17a81bdb05c0ee4c46b97ae59e81b04cb7a1706bff041abfdb03e772a446c0b3d9a5d9480cbc24806c072eca78db00c2520b967cf9f393359facf0e9fa6bff1d983c1496cf123c59259a54d21698a823611b846a2d1a951afec37a11b6bbb1dcabb9afde18e1a24db705883fd368cdb63686bf346286a5afbc15e1706beb6fc97a1368cda233a680b2b7a809894e25249a6be76598a4e6515e775ee8a5679d6bdfaf79e81af8ca6629397c1af7ca665f36bdb04ea61928cc25e29e895a28c6bd78d08ffdaf4d0ea47d6bcf2b98ae21b540eb14980e9af2c68e5de6bc71a5869a1746bbb058a619a6fc0ee0ff632f29da9bd236cada314895a29d88da8cb5bff2278b11442c95a29f4e3f314895a29d88da4428e4e38f9bfd318ca660428c61670ebba6706bc347b929d670ca566706bbf08d99c2aeecb462866bb704282adac0def61479f418cbeb028cb5bff33aa6226ff43db25282360f64e9b2568a763a6680330da8019b1ca4e9b1aaf9a65c772a6569af103a91d2d7cb5ea6b6bb30e483420fd4aff0ca8afdaebc32aa45421f19c85bd067c19e0876bab2039dfdae9d20649c6ba32f39205ae7e78a2c78bae9a46b9b231a93dae5ca4e7aa6b9334ba71dae3c06e34284e5ae2e64aad1eb4620f6b8707c82ddae0c61e9396b7f4bd8841adecd3e22b6b771998ee9) (packedGroup 3 0x2ea6c87b21ac89ae6c8c2ae66af710083fa0338092abd45130258d261446c932b98ada0db42e307582e2a8a6c8f2958c6dacbcb2e2d1890da0dcbb6a0d6127848a1263075ef32959ef1285d2169aa8a1583ed18e8eca0f9ac9d1064c1a0fb9d9a6fa0c5ab2d1b4d0823d540331b986261ef80321b4804a83e6553159ab25951e546954855294c6c8b91fa48215ea48db21ec86159855e9416c87938856e9346c8306d94f1b1fcf661d46c7b2988c6d9b8cc429b8527b49ea865b1dc3020d76c732b68ae23d56bb7299abb5a5dc25612282e697183a207c4a172868a162d0a975)) (packedGroup 0 0xb22d2ea))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,58550849),(5,45121580),(6,52252839),(7,24824671687782),(9,7154040715702963204),(12,32527701669),(19,8531211577296034),(55,32130567823),(57,5840788570236004868),(58,6978139837763719),(62,26267918593086),(64,6836922120737924),(67,19664381686801),(72,3824198903642761244),(73,14680279575991322),(75,12667109581447),(76,515986545802140491084009092),(79,13835337014407),(92,31865277069),(93,13766483845257),(94,8670227179323015),(103,2309849960703174187652),(104,27425327757),(108,2310156276534588028047),(109,8142874722520726),(124,3500891359399975558),(127,16934844335766),(134,27425579149),(135,8425032588271240),(136,14041897835146),(148,6836920374337156),(155,2198916836665126888580),(159,4757210232670917124),(172,4902736442195976712),(184,1750498388071954961),(189,4757527992739828228),(193,7085755747341444),(194,12673602937704487),(195,17071116831),(196,12252775786643),(204,13142498525784),(217,28501422229),(220,17418428717763),(237,11759150178277958),(239,16864779538629),(241,8456091637678641),(243,4511953607518925965),(246,3085761198472155640849),(249,207685),(252,12665898739848),(257,4006951489215747738),(270,25146241683),(280,10068163423644689),(281,19662099985430),(282,28398206598670),(283,19662099983374),(286,11016497343630),(287,13078217176214),(288,13078217176206),(289,13078217174158),(290,13078081645710),(310,20072003291652),(311,5316783586016496644),(312,20075359784997),(313,20079519484420),(314,20079520532996),(321,12392635386500),(322,15692245061797),(323,15691170269828),(324,16035841395337),(325,15692245060228),(327,28642218644),(328,20217226874383),(332,30914203270),(348,20150122735122),(366,15967659050632),(370,6838640511356036),(371,20486200251914),(372,23129511976),(373,20492642702858),(374,10492234943190538),(380,16105367230090),(394,34276717206),(396,8465531026969),(398,17071120415),(401,6600002872597599334),(430,21043475932690),(431,2328115997146575047184),(433,62220460),(434,153381),(435,32527967890),(436,2328711811237892155540),(437,32529540754),(444,6857161249587763780),(448,15692915100309),(449,203625),(453,32928516757),(487,21586252686378),(488,30254925972),(492,11056284949038618),(496,20079520534565),(504,47270105617),(541,11406618723912196),(542,11406619797654020),(543,11406619798702596),(550,2032986140179483142276),(552,15696548434117),(553,14595962014340),(554,39487557129),(555,15696547383940),(556,20143409485864),(559,56404276340),(564,8178677569393348),(565,30793640653),(566,1140123308583853669303450),(567,15833181032070),(569,22967089928777),(571,6677218756628),(580,16937797120105),(581,4439755275993715350),(585,2291987938795364414),(589,15970888681608),(592,3501489495608204420),(597,13940306100655626),(599,8812479994763963),(602,32400839825),(604,16108059989642),(617,13412677823531020),(620,4511953607518947994),(622,1182643179879544151153284),(628,17414668774036),(630,13837355272345),(631,22279762250253),(634,16245767637132),(637,16937793188009),(643,11759150178276422),(644,11757088458443790),(645,14539887831195150),(646,11759150178274318),(648,14539745556461087),(650,16383207118022),(651,14321487285390),(652,32400841361),(653,16380785941158),(654,16383071587470),(671,32400839881),(672,16383071298190),(678,16591649610400),(679,15490927116433),(681,1948551218563944980),(684,7984501533204),(701,23380216818244),(702,7444246582619841562),(703,11970669802961433),(705,489323741118994167041690756),(706,17479753039935),(707,3752634158430305809),(708,15147331848340),(709,739295611761484898828),(710,16796599290004),(711,16797136160916),(716,3811454284590497962522),(719,26267917777943),(723,7786378383466204182),(725,4440141888270453385),(727,16998448837256),(732,605607921918219961953244322),(733,7982875423769),(734,8530729726726818),(746,32808217236),(760,15208045156537370),(761,8495405637407428),(766,7473131847715392),(768,8175443047174792),(792,1750497904208129041),(793,47270113360),(794,1750392832129249814),(795,92324432),(800,20080191621636),(801,25028546304044),(811,7011619336587609122),(814,17349986081484),(817,17349582638796),(818,3066220258226368451596),(856,8213862748890262),(857,2994939759442457),(861,15490523414673),(862,13029880340),(869,48345944104),(870,213845),(872,4367979984651125922),(877,3898194803944664212),(879,8672153878753449),(887,539357039721086848620578),(895,8425243860378778),(896,8735300006932),(898,147229),(899,14183645927050),(906,10492233063878159),(911,1140123200426475392943258),(912,2236405857491958192802),(914,3608801210791957124),(922,17349582624940),(924,4264775922196),(929,160555),(930,16592989691590),(932,66431684),(933,1750392832935080982),(934,17555867409094),(937,4602202692574348450),(939,166693),(955,1551072688359951),(957,14821020293719602),(958,8954181571695802),(959,32930621074),(960,4477018224475677),(962,17212950832818),(971,7754676501011013),(972,8813030684322482),(974,17409157126173),(978,74760792),(979,34013014681),(980,17077648910),(990,34289608370),(1001,16933634019990),(1026,8732293652),(1027,923131140967958320132),(1033,26267917806702),(1034,26267917806654),(1035,26267917802558),(1036,26267916753982),(1037,13449173917031486),(1042,17557085609150),(1051,17071095321),(1052,51036093044),(1053,7081983121665035268),(1054,208757),(1055,7498148007314492438),(1056,29583837332),(1057,27434804627540),(1058,7298155903778819076),(1059,207637),(1060,51422460976),(1061,12426138184068104),(1063,3418735993173004),(1064,203529),(1065,207625),(1067,153357),(1068,4829585862192536068),(1070,207629),(1071,199439),(1073,207631),(1077,217873),(1078,219921),(1079,6677208513049),(1081,203541),(1082,204565),(1083,32805062804),(1087,6836922119429764),(1088,199475),(1090,32400841417),(1093,219933),(1094,221981),(1095,38528103436),(1097,17078435354),(1098,221983),(1100,201509),(1101,8739647519),(1105,8738848285),(1107,203559),(1108,5316572067735800836),(1109,10386619027722280),(1110,2143431677812311924868),(1111,62223532),(1116,213805),(1123,213789),(1124,7009925527627107332),(1125,203571),(1126,204595),(1129,211767),(1130,215863),(1132,16035842445477),(1133,204601),(1134,211771),(1135,213819),(1139,208751),(1144,222017),(1145,794219294222813719460614726),(1147,201541),(1148,203589),(1150,219935),(1151,208709),(1152,6854142209325858429),(1153,7588219999861902358),(1154,213837),(1155,217933),(1156,195405),(1157,211791),(1159,217935),(1161,207697),(1162,26488166565),(1163,11016496292491),(1164,215893),(1165,27835847313),(1166,219989),(1167,8600956737515656),(1168,7444104811786046486),(1169,14680279575204890),(1170,14539542086849562),(1171,15102492040270874),(1172,577218765265775162307606),(1173,6615302569379005474),(1174,3728498226572526126114),(1175,7472843820673088),(1176,208745),(1177,201581),(1181,181071),(1182,6037608363921252878),(1183,7506732203191432),(1185,201589),(1186,20080728492565),(1187,7155734524663464994),(1188,20486201562637),(1189,3759428843260194354227),(1192,12815647582245420),(1194,32401101507),(1195,14320680120977),(1196,32400837777),(1199,208749),(1200,14647842317),(1201,701860496006857364484),(1202,7262026318266961),(1203,17345941680789),(1204,1588262417285523468),(1205,1792762621681473227908),(1206,30914203143),(1208,2237909832024754692),(1209,203637),(1210,51067026042),(1212,16524545476780),(1213,22071987420698),(1214,84197976),(1215,6673312001044),(1216,3418322737310737),(1218,33871452313),(1219,578954737626121003531322522),(1220,8598825759494792),(1224,3418389173513224),(1225,4992312894565125124),(1275,1552287851583564167184),(1276,1121363236900910130276877),(1305,8671327491812005),(1306,16034767653517),(1326,20218434833926),(1329,8918235232387665),(1333,16588422861465),(1339,33322527),(1340,1163827537165161588665478),(1341,19662099986966),(1342,16313948932740),(1343,8460567285438636),(1347,8458294292183661),(1409,17418427926161),(1465,28398218411039),(1476,15973971219108),(1484,66431636),(1488,55465244191),(1495,30248091289),(1497,6676537422353),(1499,6063270977096205),(1503,221969),(1527,8458432946446417),(1528,2328115997152212191802),(1531,813190677333598021649),(1570,5047132827281795089),(1582,32400841358),(1585,5912387943879447048),(1614,15420046226005),(1648,4602484630971235857),(1660,4367909821669803170),(1719,6676537422344),(1722,4186426006745199240),(1732,15969947562632),(1733,4422058708693517474),(1784,55465276481),(1785,15414813601935),(1786,51304528415),(1787,16588422853265),(1788,75003423),(1789,7327708281582097),(1790,8177645567419016),(1791,7755433908709509),(1792,6674521537049),(1822,2347283951862628054170),(1835,48846973),(1836,6677217972756),(1838,37732249648),(1844,14114521690769),(1850,15692245060237),(1851,20553039628813),(1852,17071109663),(1853,16998448837268),(1854,81591839),(1855,92567071),(1856,4422058708291650722),(1857,11839114910340),(1858,1885176834432374691853),(1862,30253352593),(1949,3718012876016095296),(1978,7473269964059214),(1979,4758337232224129540),(1980,8458432382542353),(2020,32808217284),(2022,4349224717300867724),(2025,2217814751798360351369),(2027,8882981872425069),(2031,16383071587473),(2033,12814753958238252),(2035,16798747553943),(2037,20492644013581),(2039,51035564059),(2040,184068807210786622028647428),(2042,11758256690336270),(2044,1995749638349871457425),(2047,12872058743950),(2048,10701621980844041),(2049,8916104796272287),(2050,21043878585874),(2052,7508108207534742),(2053,11759152459977801),(2055,2291251243922446),(2056,4477018226048538),(2057,1485003058337806436300314),(2058,12674015933009960),(2060,19520499755020),(2061,3912690523461669),(2062,20217629527567),(2063,17556279490229),(2069,5922470295571588),(2072,3697732239499279),(2074,20218434833929),(2076,3842391033268749),(2078,15489853898385),(2081,20081802234381),(2083,14252096430734),(2085,25140739726),(2088,31998184587),(2090,31859759275),(2094,20492642702863),(2098,5985183859571448337),(2102,13766481484425),(2106,267908617170582453593424859268),(2107,14524547674772),(2109,12252776573075),(2110,14687373664482845),(2112,17487013430926),(2114,10036150496434700),(2116,21998971410961),(2118,20493045356042),(2119,100450904),(2121,4511354510035203152),(2123,4406026710840880),(2125,17479753040447),(2127,1206513609408294117520522),(2128,6062578417293340),(2130,1750498179086034961),(2132,5984198489774236172),(2134,8605529321531),(2136,30914203273),(2138,32122162822),(2140,13561941281421),(2143,61165193),(2145,16860475116164),(2147,31316856454),(2149,16310720350852),(2151,24202298039885),(2154,1173497824662152582206),(2157,17487008168571),(2159,10068163423646225),(2161,16593130995370),(2163,3500891980023008388),(2165,3908838338076685),(2167,16864779537037),(2172,4257037736536470041),(2176,8949634914645544),(2181,4584113307403999821),(2185,16310719302276),(2187,16039743163012),(2188,16311525660298),(2189,16310720350869),(2190,20287561688594),(2191,51064928890),(2192,7473132551368873),(2193,28507736741),(2195,3826420063579500713),(2196,24275051928638),(2199,8176611679882393),(2201,66148411),(2205,31317904009),(2210,8210627420571796),(2214,13079554888327),(2216,16589230017678),(2220,17488631152809),(2224,4006810747158736006),(2226,17006110003857),(2228,5766898775354527241),(2230,21998971410985),(2232,7516303142908893722),(2233,4475102182938),(2235,17479744419392),(2237,8495820638884521),(2239,11757019469455886),(2240,10106311203656730),(2242,43091506188),(2245,55448976922),(2247,20493313791498),(2251,32400841414),(2253,11686650724753932),(2256,195425),(2259,8606339613272),(2261,16315023724741),(2262,16797136163476),(2270,164637),(2272,4584574281278079060),(2273,174873),(2275,7982882503193),(2276,196477),(2278,8744181753918),(2279,15594727956),(2280,6563797185067534380),(2281,1478266332063900906001),(2282,109101653),(2283,19662509981206),(2284,213885),(2308,14320680391304),(2320,16999253881998),(2330,1948375090130596881),(2332,1533938094002418198),(2375,4511883240118262426),(2385,4185825808123712036),(2388,5263905602373962253),(2404,108295711),(2405,10280714513697284),(2406,20141394907152),(2407,24202295128593),(2408,5984198490590290444),(2409,38419578394),(2410,92324437),(2411,3897490083562465416),(2412,38403325466),(2413,8177644745035333),(2414,8706509853774489),(2415,13081841319574),(2416,38403325469),(2417,25543124622),(2418,25166254218283),(2419,8177645703238280),(2420,11056284949046301),(2421,8743240089117),(2422,2292129221326943254),(2423,3418935574932494),(2424,6731161883669528),(2425,1792762621682012202116),(2426,32400839327),(2427,16380785941134),(2428,27836912143),(2429,8599858836490885),(2430,51144569868),(2431,11686719715051532),(2432,17078478913),(2433,181021),(2434,16796599289877),(2435,267891659097075360667434291334),(2436,8744181219902),(2437,6857161245828864529),(2438,7084723748284552),(2439,1792600738799421035654),(2440,8847113526539938),(2441,2254617815286635663541),(2442,211743),(2443,10351220562611727),(2444,4477020784591391),(2445,14595962014349),(2446,24753937369128),(2447,8882986295580325),(2448,17077666360),(2449,1967305863134729738),(2450,4476814886206520),(2451,16317982808236),(2452,16317171194027),(2453,7572182285841),(2454,203557),(2455,10316525698324524),(2456,1958458704430852222997),(2457,26486067365),(2458,9472100768192556),(2459,4439367835568378503),(2460,13378667723134477),(2461,17078435357),(2462,17548607307417),(2463,199467),(2464,4367592539003115170),(2465,51304526879),(2466,28506688165),(2467,108053077),(2468,27432946341),(2469,51304526913),(2470,51304528449),(2471,8744176232991),(2472,10527142423055887),(2473,283427915421608034148289540),(2474,211839),(2475,978832084474884268042),(2476,153383),(2477,15147331818117),(2478,33618519730),(2479,26669745197072),(2480,27022487767124),(2481,1750498318818510856),(2482,10700386105317416),(2483,16860476164740),(2484,181057),(2485,47395929144),(2486,6677214821432),(2487,5478632319866641933),(2488,14539540475451930),(2489,26488164517),(2490,181023),(2491,199463),(2492,12665898740884),(2493,6677214019098),(2494,51035564091),(2495,22722979975),(2496,156429),(2497,204661),(2498,24203315853),(2499,6676545819161),(2500,22349563349076),(2501,22349559670835),(2502,4439367835572841607),(2503,15696548432516),(2504,8636282440346274),(2505,6579273772360041506),(2506,191253),(2507,23376050819604),(2508,8988677133927586),(2509,30646815381),(2510,8988883288425634),(2511,22280833894933),(2512,6677621405215),(2513,7931631050267296),(2514,191341),(2515,191337),(2516,42966742584),(2517,2291251243922454),(2518,8177439544283784),(2519,146201),(2520,1972321198024712),(2521,38133316116),(2522,19253279339028),(2523,4475089784959001),(2524,220001),(2525,16797136956100),(2526,28672829438484),(2527,38403339807),(2528,42966742576),(2529,32805067465),(2530,16797136956052),(2531,16796599294612),(2532,8883330312688812),(2533,17556546614943),(2534,4474294779421),(2535,13833995626641),(2536,8989294401258658),(2537,8740414963229),(2538,25140739737),(2539,4477021053038654),(2540,25140739734),(2541,8740409733145),(2542,23376455567380),(2543,2291252317664278),(2544,73712153),(2545,16517820602396),(2546,17078452792),(2547,100450896),(2548,4257037183014418961),(2549,15146926027397),(2550,17005177570466),(2551,215833),(2552,181017),(2553,7332184734114444),(2554,15971957927541),(2555,6674118882329),(2556,1894291770786889143430),(2557,5047132831443332113),(2558,5990786215315782161),(2559,6362500858473882124),(2560,8918235100029580),(2561,1173570164624520418374),(2562,17209723291290),(2563,51304497691),(2564,7444104398663094806),(2565,3500503712831706249),(2566,7084724688596113),(2567,38156909082),(2568,38284883052),(2569,8672155489374904),(2570,3843905110712587398),(2571,92601887),(2572,19522378806289),(2573,16797136153241),(2574,19527747515417),(2575,34290130107),(2576,21998971408913),(2577,47395926064),(2578,1995749639655945745041),(2579,8175441434194577),(2580,9857472864203286),(2581,38158543389),(2582,3266422002887440408),(2583,16937803682488),(2584,21998972983825),(2585,4902701257823887886),(2586,11300238277225492),(2587,38150093332),(2588,3752634023272528401),(2589,11759152459979334),(2590,3753831812229313169),(2591,47395913245),(2592,8493267803251342),(2593,22007295275039),(2594,9857679023157780),(2595,4367839247170372770),(2596,6674118883865),(2597,21998972985385),(2598,16383070516878),(2599,2827614091846519890948),(2600,7331702757995153),(2601,66431509),(2602,100204091),(2603,8495679036007052),(2604,8740408147485),(2605,108330555),(2606,92601915),(2607,17071109657),(2608,8740409734712),(2609,2292129226039533630),(2610,38419578397),(2611,13078217176217),(2612,47394339348),(2613,19593791303728),(2614,56007882269),(2615,215881),(2616,15147331807765),(2617,7612490269928469),(2618,5912388563428479496),(2619,4330926569321150997),(2620,19527755381273),(2621,26130210396717),(2622,24874397845),(2623,19526677969434),(2624,47270109209),(2625,92324440),(2626,17556547401375),(2627,3501489495608205956),(2628,92324377),(2629,38125976084),(2630,17071122975),(2631,38402539034),(2632,14595962014345),(2633,14252498297486),(2634,1053377639825344581666),(2635,4548084516021895729),(2636,6723388960435897378),(2637,19657938711054),(2638,11757088458445326),(2639,276136600307031751799606276),(2640,10947105725503),(2641,7754883076790411),(2642,6676134769169),(2643,23932512403),(2644,6676408712721),(2645,74760729),(2646,8989227819292327),(2647,16383071587487),(2648,14596633102989),(2649,8738790193689),(2650,13081841052814),(2651,108330527),(2652,26267916729371),(2653,984044991445803140194952),(2654,10035942459479066),(2655,16245767606917),(2656,1792762621680398437508),(2657,8706511868334161),(2658,7047339143139972),(2659,7047339142091398),(2660,16039070225028),(2661,12460950106757),(2662,13078081645583),(2663,28093788304),(2664,8882986581084364),(2665,7612490271502984),(2666,917737665011197658860676),(2667,38402539037),(2668,16589230019214),(2669,2143793094708754204805),(2670,16589365548230),(2671,7612489329616905),(2672,38553315387),(2673,15695473642125),(2674,14595961211524),(2675,11634166278280),(2676,12874879621160),(2677,51304528446),(2678,13699912116360),(2679,13078080592923),(2680,6485559570933905),(2681,11635106588817),(2682,38545961040),(2683,2291251243398156),(2684,2346561610158342946330),(2685,8493540665006216),(2686,55984273940),(2687,13033812500),(2688,3500503231390880388),(2689,12427653247962126),(2690,27836912287),(2691,55465229853),(2692,3418732771947030),(2693,74760789),(2694,161565),(2695,4584113307248508442),(2696,14818469328728598),(2697,26746115085834),(2698,38133316108),(2699,4124072169461258),(2700,6677617474616),(2701,13036174873),(2702,8951011707747871),(2703,4476812073672766),(2704,3970676057998434956),(2705,4330928912239732817),(2706,51035559995),(2707,19526673773585),(2708,13078217174161),(2709,2887520679655385105),(2710,11759150178277902),(2711,11759152459979278),(2712,14038137640073),(2713,4331880128472752271),(2714,109101593),(2715,10315903189158404),(2716,25543392915),(2717,8744176234558),(2718,6673715704332),(2719,13081841319566),(2720,44719976528),(2721,66155565),(2722,4406440633842202),(2723,3500750621911618697),(2724,14588969297037),(2725,8388202041261710),(2726,8671741968485545),(2727,4349083704390656648),(2728,4403268670215762066),(2729,8456640046889501),(2730,17071124511),(2731,15147331832453),(2732,8600133714397829),(2733,11016497278479),(2734,27417975433),(2735,14045251968653),(2736,2309849961116699009165),(2737,55976405004),(2738,37722793996),(2739,16860476166309),(2740,30914203279),(2741,181009),(2742,16309645560457),(2743,14315164079752),(2744,31326309001),(2745,1163956555864177715260564),(2746,13483186692595274),(2747,8495820645179025),(2748,47270109257),(2749,1021823814835203175951503),(2750,47270108745),(2751,31328406153),(2752,2346454686437760605256),(2753,11758256689549838),(2754,30252806801),(2755,38156924445),(2756,701860531191229453316),(2757,8988466796863550),(2758,2345768273002654620184),(2759,14389802781321),(2760,4187376536704610473),(2761,14511451804038685),(2762,20218437193225),(2763,11547631627283976),(2764,2003297547340237325),(2765,6677214805533),(2766,3417359194799642),(2767,20149045319178),(2768,20072003291661),(2769,4332152869108244),(2770,5124689310814321178),(2771,38403325454),(2772,8744176233022),(2773,6676534277132),(2774,47270111824),(2775,8494305050463368),(2776,55323175504),(2777,13081844731022),(2778,55851642928),(2779,3876957477182025),(2780,20218434833935),(2781,8495682663044751),(2782,14595424340612),(2783,3417359192702490),(2784,8314513383508493),(2785,917737665011197660434566),(2786,2291984841712876052),(2787,20080727443977),(2788,16315023723140),(2789,8458432382542400),(2790,276136581482163432424215556),(2791,8600133716494996),(2792,7588397571796667414),(2793,6363240901217127446),(2794,7471879996603935),(2795,19527748041241),(2796,7612284111496840),(2797,4903334301642531342),(2798,7084519738125460),(2799,8989294796833954),(2800,185157),(2801,11842315641361),(2802,2345840049121715835408),(2803,55407795),(2804,166677),(2805,47411688556),(2806,7084723748284551),(2807,8458012549489216),(2808,7257889295340096),(2809,2346454510790781477400),(2810,10075531584224784),(2811,8176611679881361),(2812,27906695778320),(2813,8389917740702854),(2814,19662099984910),(2815,9857677008317457),(2816,1921961886897453207684),(2817,32805067412),(2818,4476807361082390),(2819,112509465),(2820,2236278240605369353352),(2821,8598825759494665),(2822,7120114410920075),(2823,1145809835512000709666),(2824,578954737626121002583405716),(2825,34279889553),(2826,55404723),(2827,51067027069),(2828,51036093036),(2829,108053072),(2830,16937801330745),(2831,8672155492790456),(2832,8743764377114),(2833,7613663612588553),(2834,34013027017),(2835,5849485163033),(2836,3897948306243662481),(2837,58133345848),(2838,2291251243923990),(2839,8736751133),(2840,17078452784),(2841,5840366358307803652),(2842,11407241090701833),(2843,15487425393294),(2844,17350251357876),(2845,12390349482628),(2846,47270107665),(2847,10915891057282070),(2848,1163753641891093769170054),(2849,15967657738281),(2850,13385551903259258),(2851,47270108689),(2852,28367202948)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s41355,get4 s41355 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s41355 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x4078e6a39babc293ba4da2bcadee5b381d2076a73e47d90ea76b86e60ce82fa9336def181a47e17d8d329cd90edaf0ccd61c3aace9b38f5614d80b20258dc62baa4da8d8a4e28d6ccfa23f887a2c0ebc236546d38f2860691f8d3217d8b0240686d23358e6d2c0c5f634ca7369158b0286586e6933adee9c7a35a9a46def93ba4569368b1eb7b4b0393baab202ca4da2bc96ce07481da6a446d39cd870e9b38f561b48b02aab6def2bc8d0e9c596ce076a73db7ac5f60866de717dadde086add99b3c70e9b36de3a72a4b5b77edde186860e92a6ddf93085fe9396ddb8f2a3e6180a3c5b75c156b6e6dd31a6a895adfc83e476a7de9da6b5743f92d5976cf461dda2b13e9c40eadf4e8b9998b19233cdc22338be63e98e8a223a7d95b9c80a5b94b3b10681d2ad54b372ce8b369764b3f4ca91223f28b3e8eb6dcf345887a3abceae1384543926a47e150a361aacc0b2aac6dcb12c84aa0e5a969359c8021d88d65b71c10a29482a5b08cc5a2b68fde30b8c1e2588bb23dca7966ffac2235badc30408b899d5c4269d56dbb2f2adb9b6fc8ba2948a19832c94a8326dbb1df8401869e22a88887228696db7200880e7816c970748696b256db30caa7b9b6bc80aa246253894a911484d2123ff4ccb444911a483931e3ff90062f58cc9b6ac6b2b69c4ee1c66da3a3f8bdea3d6d9f3488b19b66c316b6448bf48c8bde22f6d97220892db64cf46b016d57089ad55b63cb1ab62c3161166d87373ad45b60cf7227d6d7f294a9398cdc1d68cd6d7b0ddad55a5ecc462b3841aa3c8fcaa5e6d770ca8ba2a348c65b5ce82a9e26d6f30c8c1db5ac40e8086d67441918e9aa926e40a8b2aa416d63385ac31b57cbca1de83fd7ffc3961239ffdb56c396b55c81ea5a6c532f2ac51b54c14e0ff6d4f3d1a835b52c6d61c66c97b258c6db1dc84a0ab875aa6f4b1710381d62928b15241cbd6241aa432bc8ff9436c1560ff4c17095a095222d0da47743032cba90504cc88a3058bf62a5851ea90aca60c0ac7607d8132a0a488b3058bf62a5888a08089e5052c88a0528931b51cbc224f6d43270aabd5e9c3965e96c6733eac6549ec94a49e8a11b4fcc2e22089e1b4ec82a09c904a3048c1a28e8b8212262b38ac8fa9b4dc3920d0acf1b4cc62a57f6d2b9b5a9116c3cabe9e18ac1618e79a201884647491de9aaa7729a6ad2a6189b1e96a90626c858632018846474a6aa9a6ad2a9e69b0e477a7723d39062618a9126c86d2f0c58ba9b4adb2a9e69a0d7f7dfde1146d2713484ce1f36d2371386925f36d1f1fd9b6199bc39a99b6d1b378ab3eb336d17b45a47d403c61e342900d94ec60e94e6d1792a86068f26d0313284ce1a0613f315903e84f67bf202840e3eca64a2d2a7bd2d3d11a2d36c0ba3281d2447693310c84799d1c38a103ac0999ec48e99e66bb33aa6223ca86c29ae4597165a18d974c06a33d88fe2bc887a603ebc23644b43485a6aa0ed8b42409580b2e8a7ad5f1cc269d156cf5b397c5601cfbe97456cf601905e5b358031d8a76d5d2d2fa21056ffa4c8f1d5b3d80ab40980e5bf98025d296ce2e8a987a4197db49aa6aa9a6574b602ad026038fb25bf98023d9a642201a7ae1d6875e2e7974aa6197d9b44c762212578f9be83161ac8f0e1c657231dd84ee2de85b15bfd062602905a603978e5c8a6765bf6d0b3ecacedb41e51e33a6c6f1c2864d5e9c4922efad06b1b578f416980e418980a3ec978e5e9acee5d796cd5e3d78e4189809b3ecfcab3b578f1fd978e603a9d64ce91e2b3e6d07abd847d5e3d05a5e36cfb5e387f69d4acb21d696ce416980e53ba9d65c8932a0e58492463a6f2ac396fd5e3c7f6600acfe5b3978eb3ead0a9d4875e5d2a9865f68b9ea41ad0649a6d0f171864da61cbca37381626019056603a9d698093363c3a77227da98631b6d0b474ad079aaa8aa603ad034159805b3fcba24beacb1b3ed8021d6a752477a772a418ba21de96cdb3dc77e27d6cf31dea6f1a5cd1d24be92f69aa8b2aa5c6cef1d8a641910e4424126ceb4229169b39d18ea3f65af2db8b5296b6ce320784899b1cb9e22ea6c59a8ca46319a6e249a5be711f9be61224e2b9a88e2915ccc8a328857213a4b732b78ae23018c0a2dc6cdfaef9049b36cd2222b60bb378a0b9b35c91a22867132bca7120394a6b2808a69a27d1629969196a276cd339689e9038d07a3c7401b00685320388b89b33c60a4a26ccb00f802e05b6cc70778339b30c2fa0cd6cbf34480821396cbb00b85e21436cb733f84e5b2cc7629d46caf2028e719dac7629da67f72e9a7f5b2acbc60c1805e04e89310b1c3961009ff20b1842e11e43db485a62a10383d981eca8681e424f0e6848e0938479b29c15a2f18c2e220851e2a5a7d624c83460c181f6a514e4b0fe8e4a0fc546b18f94699cac2fa2bc8ef20cda72a3c86bd30cdabd221f52e32bc8ef24b84217014803a0856303252a301b28c40e9bd603380c918e49b8c6db27ca62076ac9bb1eac97ab582a9) (packedGroup 6 0x1838602385adda17d8d269cd807234180a273aa6ce1b9a4d2915a4ee93383b22bc82fa9ca8e26af44223038802a18082228d885f689da4e1088d1f600a860291f420f1e186d5038c86600a860e18091f617d80e223888fe23c822291f80aa1c5870a8f2a36293782d2086820e272803e012816a0db83e29dd422300a8602915802a18091f691f80e223c88fe341802a1838602385822232ba4ee8f2a362937a70a0b48536162ade69268976353a73e0f992a6362422300a86021c3a4ee1b98221142e716407887d088caf202180e223c88fe341802a1838602385a3ca8d8a4de93382d29c5ade625d887d038c02a183860247d85f6038a47e8f280a29c2a6ce1c2a4ee088a455038c02a47d80e201c8536341860e180a47e8d8858a142a49a353915698b40e300a860e18091f617d855a3268d4e91fa3ca92680a2161858a9b3a4d28d880e293b455b14d8d0600a860e18091f617d855a91fa3ca14280a28d8a6ce93ba5d2364a4564a7870a47f455b14d855a341802a98b85824a792a647b90a621d897614d802a18091f691fa49a1b4858a09e9eee8d8458314d8d06364455b3419155142c5f691fa3ca90c80965fd42230218d06039a7120f98c9a4a98d85038cd0601c85822c088763898f1a9d38d9500ac22292c8cd692d8d0603891f691e8e1617d86f632b802a16785a28d7adde92f90aab769256865402b93286f6141a70a142802a02a80968f18cb2349a4528d7899692f8af2226855a14ca495226dc0a9e19c11088ccd692d8d0603888e247da47a17d875a088889a141850a02a8096349a4528d79aea92f85820ec988d495d29e91480a247f422347da47a335a4b634180e2238889a14d8e1617daddeb7680a29b3a4ca73a8d2692f8d964a791ee039a452088a35e0578162b79a7860d940e702180e5226c89a1c280869144cd747da47a17d8d3e02ca666145989a92c8cd68d7858a495a495335d89a335a4b1626d1f691e80b217d8d3e1bd8515335d1f691e80b217d8d3e999853603888e2385989a925858eb77a4beb768d969cd92a691490a601a83b2335589b47da47a02c85f634f8516495c7221b9a4ad47fd1ee088489b1c2870e914a4ca039870e9328af21b9a71692b40e3495a35e47da47a38585f6b77a4aab7680a2038946a999850692fa4b61c286f623f857e914a4b20fc83b262640e317d91f691e8e16b77adda028a6ce9328d02495a35e14d80e29cd870a3498d3e92fa4b623f8b02088c07223f887ab198aea25d836e0128221038c5f647da47a385addeb7680a29b3a4ca34092568d7a45201a90aa92da692ade89d62ba889a1b986f692ba4b20be8ef20ec833603890f142ac06a14d85f647da47a385addeb7680a29b3a4ca3408af280283e647f92a642aa19692c83b29c58cd692b88fe1b9a4be8cfcd2673a619714d8586168a49692f8d4e23f8d8d802c06a17d91f691e8e16b77adda028a6ce9328d02039a73e23f8e2692f8d26168851692c86e60eca72a92b525747da47a38585f6025a27692f8cf2b77adda4958536162a4963538d8a4a6a6ee148a42e5fdc2b6741525717d80969b3a4cab77adda89da4be999850692d86e61c2a4ae9148ef20218af29c5a7129cf88f225da4ba0b4ade547dc616182a4a9407c9760864e3b0bea009335c11e00080be09e9d0690b4caf17d8d3a73aaddeb7649df2bca7162774b5b9bb88a927ec9962bc9949274c5f6b79adea1b48b1e34c89d29cd806202c809627e85fe914a4b68d782962d6a4ca2bc90ee5b34b5b34c870e406aace39a8e6e14d8cd63d58dc62baa35a92f49fbb7a86d22c789d202580b2018ade634c85f68f6a33e27ea3ee1c3901aab38e6a39b85363358f563718aea8d6a3e127eedea1b48b1e27480968cf80b28f685f6b798d329cda3ba8f18f0e2bc89fa2d696ce1a5829e8f78ee27ae4b5b3c3aab240787ed2c7cb1e8f185fa8f04b1f18485fe91e49d317dade634c850e14da1961b4adea9b3a7361b98cae8fba3ce8f18ef227ea692a7288e22ba89d239a8dca8f88cf69b08d9527ee3ee1b9a3ce3bc84c234c85f69cda3ba8f680862bc8d0e9c5a73e039a64e238a3ee8f68d0e8ee8af221485f63758df237da3ea38e87a22c68b1e2d6901e39a89fa28aa3de2978a4229697f527ecaba3b789fa8f8a5ca352925538ec5f65b38696297a3de38e8ee239a4e3b38e9eb932bede617da1961b98d329cda6ce14386d217fa4ca914a4ae47d8df29318cae2ba8af2b7851f791485f68658d3239b93f292da692274a9c932bc6d217f86e692bade634c85f69cda45293290160be8ef2130807634c85f639a8e6e37591f69a4a4b62148d0e9c5a73e077898e0cea4ba4388ede32b8d4a92f51f714d88e2372a4be33d8d4a9b08d8d1b4edeab7985f692aa3ca181a47e34ca73691580761b4901e39a8e6e37ca4eaaf0a4ee47da69299980b2a7288e237285368658aea93886e633d8d4a9338d8e3bca6c39b0929d47dc5f6181a47e34ca7369158076)) (q (packedGroup 6 0x8e6548b3f4a3614efd5024efad0a572542354093be57296462e895325949422a61964d508d53259495024ef95ca5918ba2508a912b6b926e49c948a463a7de588957a3f4a36230c9642592c32a9da562354093be216a8f28dd4d872ec8d8554cd056592550350895325229622594950259195caa32912a4cea69a8e6d06259355335889652572880654096461248bbe0e58c4e418964e07f8f5a03e932a46395321de94220fe83168e6a76655e639b540975e591638f0e58629588d5024169645540cbca57294222188ade8e3948a316839618a81fe5948f5a201a39a5908b9296aaa7649a926e593a6aa463a696a2a8bde55ea006588a8fe1f695018e6d5ca201885a3a4964e8e68f0e8cf95318e3d5ca508885a103880254ca6f6590a38b3d1a33d8ddce9259063633168436a02633f2eda375144c5a61446187a2d91052ffcc0a2ff8b8985ccb9ea3a60338fea40a182a41d7bbc4520a9840aa665d5f1fe9e69755c2d60864e53b39926d390ce523905d4f34a8ce9141c0aa1c28505750ccf623f80e50f8cef2466a7060f85d333789fd5749c70e8615d1349b918ea8a5ce3a418b2a03e5ccb0e5add5702c26e6cad05e6825aeb1258c15683c05e43fa931424d092a2a58cf2019a1162ed83212696e9622d06209b577709c98b9545c53e95f55132bfadb24c2cd0eb074e3f3f298890ace82ab64426f85c9d4e0ac9b2a09b98ce41b9d5e38f9c0a7384e3f0ac9b2a09b98ce2039ae90acdcca09b98ce0ac8e3e1259d4e005951209b98ce0ac8e3e00587621259d4ea449282478a752738930a75788267bb55131d8ad294c2c26e63392cf1d8a7b538fce3e85c9d4d38fc26e63380161d882b2a449282478a7523059ce1361cf462c642b309b98ce85c9d4e2e897760df9a0ea44926e49c8d9a9f78cd617487760ac9d420caadb22bf929a0ee88663c3ac1674442b309b98ce85c82b229bc76200542b33d1826e6339d4e5dd9a0ea4492729f78cd617487762e8837e3189d129e19d2608681d612ca3d109bc01609b97760aca172753a5aa4a091e28cf9d5e201add2174926a9aaa6962f5a8aa738921629b9b2a0e59516544881ea5a822609c9d32732ab0610e9d1243f834eaee4a6f68382b285c9d4e8d8a5a90ace172753826e5dd8a6e749ac7a49b918e0acaa4e68342b30ac9b2a1039a0d29bdd426838a6e3619ce129bc2b26ca9d424b39d12683840e85c9d4e14783460d4831630b888209b9776545951238f8c6e80c926a070a62a8e28a6e0439d3138fc26e5dda17275395165448a3e295acaa7559d3210f8e3d47dd1f6b1e4d874b39d1214788820c5a8d236142b34c282b18e2e946b2a4d8785c9d4e09b97764b39d122ed8c6e2958d86755637f075ac7a98184590acdd4200587ee85c9d4e09b977668383964b39d120d5851e986abba74980eeaf18a62b1eaad60ac52cf09b977685c9d4e1f89a0e85c9d4e09b977629992ce732826e5dd926e482918e2edad923d19d269fe8b198ddc3562c6636349aa62a970801509bc26e00561975b9a68d09bdcca5459512b149b2a85c9d4e09ba195361cdc2361635f0d5ad9109bc26e6caa35b0e5848e9ec426f2f29a0e545951210388028cf9d5ea5ba5c29bdaaaa3d9926a44a9d422e79cca31b933a0d58f46744843ab648a3e40c8b1a7498e762248a4609b9d318cfd056755619773884261fe94ee6fca6f6757a62a75091d249aa752a419cca1d78b9e3d185d23dcacf67445cfb0e29cfab1f61734199d55802cf462ea5eef7bb8c5e0ea84a57bbcc5e0ea951654484360059a0e6f9a9122d883762e1880649aaa124bf9d5e4859cca7508316a0f8f46b088e763aea03e2c69d2674ca732239888e7445c0b3dca83e3a79d556bae89268359eb4169b2d626c3960958479622d09240b57f74169a114bbd06668249bb26e99e94a6cba6622528713284c616c511f075840e447a5b1495e71ab2051ff1d8a38d382c40ea458e0a11951f7981aa4d364e8ca364912147be4a215ba475455c70eab350ab9d783b9407e38a8df853a8dd4f1b1d8837e3c1e8f29d7a8510e9c04601683a607f4efb95a85669574d93463aa4d0dac0920da4d872f99d31335cba232bc37eaff48db30b88d92c0c0520168442a0249bb0ca9cbd226d18ea3c46d320da6d2ad645839f8a769156cd1a3b08e6101ccefa3fa8f061c6402b47d802a180807291f4223270a22d038c0a626e40b3348a9c501cc07200a860293680e200a860e18085f634f80b2999a736145a6ce1b9a3ca934a4ee915a4ce3408ef2088a4de156a4e21638581156cd0214d855a8d8858a160c722926455b3bc8902365929a4a791024a183e338e8f1a1e19cad088c0b217da66614d89c29a4a9caac786d22388aea8d8827a3c783b200090a64bb40e301c802a183860247d85f691f86f6936a1728f2407300a860e18091f617d80e201ca47e1bda3ca8cfa4e101cc02a18091f601ca47d064c4be06480be4644073038802a180a4e2088802a) (packedGroup 6 0x92f885a12388622b7a0064ef9552a2ba4a2385a4ce934926e49c918e8eca7de936ac323ff93e6361a86d936d3de59a8ba259264d3a449395933d45a4e6946231ba4cb3ecabd5554e4be12388622b7a006070a4c6554945ab429461931d3de4e597da4f95553a44926e463845a0c5832a3619552b64ad0a59a5553b429551361cd8655664bf3dca90992dc32aab164b33f7882610d8ce201687d2177a4af1b387cd92ac3168df63938e48ffd928c85a2188c2e7e64b0f2928b0d926ca564de642f123839690b6497123a47b0e5a81990ec7f6a7b6433a55a8f1572c7f6572642f20aaa51902c48ea9463ef042a7618f8caa2081acd18e6ca92396ad3d6fbcf469e14d8721683160ca8d8659c54c7293961e59496a14e6ca4e50796525144127531812657f9bee04993b24e695da4ef941a8e695b62f0a91249b918e8eca3e241395ed8f8c85a9d9a6fa0c5832a3c38b1a574639b2168a4e8f8a9022ec926e54b918e3d1a399531dbee4e6812621695da4ec8ba2204941aa9d95e657b94c63a4a3e18fad26a86763e3b5d95d18f4cee23984f8f2f2803a0118f8e3718dc205b84016fbc1264ef939a6fb93668f4947e0e5ad325768a568f6e7cea2a63d3576880ea545b130588dce6c463cfa7a94f56fbd39a4ef81266fb6377216960a3a4961573fc42610693e96fbdbee2169cfe57b8e928dda62a9aaa3ce6fc947d8f3c396a2aad318ddd5da293ab625745cff5769cfe5709cd256d8b9e293a3769d0947d8ddcfbe8dd5cff5769cfe5768b9e6fbd5b66fb95e573fca463ef9cfe51fa3770e5ad32204aa3d73fdcfe867539b0498b353e2c4962a74b3741995e5049c1262cd8b3f41884434199691049cb362cf939a4ef81261e1805a01484424198f8971ecfbea8aa7663ff80760628feb07990ae8464f8b3fb8c4e1e18ade58c8c2671e4b034159639049cfbe1098c422528b02049912296c4b8f416a3792c0cfee31387863368ce241690663fa96623088b012cdcb3e4e68b8e4ef8f8a2cd94cf5a2905659e4b373f2894a1098c422cd4f8b2e3962e2e3967a2cf939a2e387fa1e193be01480463e284aa09d937208da43a415882d3e2caa20dc96826fc912a4cea69a41596892cfcb8e2cf8786338805a1fda3768e386d63e2967a5a28fca8f3848e5109372550877a41796829a6a602990932a4ce8f0e1d7918e47894ce9d9a8620c5ada654163cf8e38f8a5a2967a0e59442550877a9bc831641796829a6a9fa4ca4f8b3e2a3af41994513e2e38e1248bca316839607fa37a41890665a48f8a9a6a6f2a3693298ded0665a863774f19ccb41993d571ed05a71e56471239cc94e6cb8e52492af41994992e3d3be2e3939a4ab9646528905e52656474ef8b8e4e692ae2169cf2591862a0dda3ae98a926a96aa3763a49052598564710987fa317885a5aa8e9259152af4ab838a8de52af8f392aea2e94a98f3c62a0dda37a8f1d05652652afabe8c6eb23948228f92ae4d3637b3ef87fa109a3ae9d5912298a91be8ec926a1e987aa3ffa6fa96a8c6e3bc8de21808d02291a3173c7a74a38c539b2e38b3e4ef938e10993968c592694e5eafa8f18c6d2e3cb3e4ef8b8e8e3939641393dd4e5cfbe8e38786338805a1fd86d68de938a106aa32a41875a1d7926a49b92824e6939246e918e8ec91e21eaaa2a9d98ffa21085fe0c58f0eb6993958f1d3b628f92aa4f5637b4e28b924f08b9e4ed8b223ef803a016841a54c93ba147835e9e15533291a6e2b0d4b8f2cf93be21695328de93e61ff938a9848f0ea2aaa764ca8b8e2e4918e4f0a39b982a7658decfbe1e18ce201686d68de926a49b92829aa918e8ec91e23ff8ffaa2a8f0e556877a51887f6a8aa7669d4884218683161d7951a1c684ee53a637b3ef885a96aa37a441911a9aa931e3fea8aa3c396728cf95598decbca8deaafa316839607f8f5a3ef885a9d98c6eb23831628fa3c61ffa3998f1d3864ab961d8e6c396980a64a3c3875a2c683fa12396cd8dec85a51894329808f0e8cf940954ccb3e54c96aa4f7a8aa4cda7728ddd3beabe961631b8a3e29594c64ab981d54cc85a3a49532417966154ce5aa49aa6aaa2a905e5a854c74ef8a4e28f94c64aa9615508c85a5988e925a44b3f50895312cdc7fe2cf8b3649156532ab92a9591d68a9bd967154cd646594945a5889462a2a93364189531594d6463c6acfa593c85a59c8e925aa56432169641591d6463ef964eb42acfe5a2564f0ea87a2b3b9671591cfbe3c6acee51856435a08e925965623216803a016805201181223a49459572c4269bd55339dc9116a3ca5aa510542354c837e1d88f06416942154cd53250c841a1d887f69d491d247591ba463a3b2413966a3ef9806a8aa6fa1ea8ffe1ad818a183957b3788d023c7aa264b755332168bb2416957a2c68f4654c557b4168316b3f8762510a7668dea75154cecfe5505423b3f94411e8c85a00e805a1e89f920d7cf460d753bf50893be4169651540cf0e9be53bf50893be))) (q (q (packedGroup 6 0x3178abe011805209d93be0dc8c5e526963212a8b0d213cc5e41a44a30438ef612893be0dc8a56317885a217884e57095ee3a495d25068b920758c6649b9282482977e8cd8bfa56d8bc25798dc224e80ee0a982264cfc81e420edca825484f04390823bd93be0dc8c5e00e805221382124cf8abe5a89632295881e1f6934207681d64fe5343201a4214cfd05e213c10e0dc90823bd84a24ef8a56317884e5aa934258d894a31b926a49b92829aa920a478906a3d988069a59032b748fc23f18e7e536881e371933e944a58e2ae94d612c533fa4a8cfa33c89994c0ccfaa4a50833bd84a292f904e5a44ef704984a256a905e4e844a304984a25668fee32f8cda1288e5e3178abe4ef83722958ef6948950e92c90693bdcef631784b13bdcfee1288c5e8e39069128d3be04983721288a5631b926e4828ef6570a0ca00587d254b4ef73fb93be04983721288a5692f8c6e49a921649ca7de49b920a9aa885a21790828328ef69318ba24aa837e1d8a94a9fd83c253a961e03b8dc62f089394aaca5643bd7da31b4ef792f93be2958396b559feaa968e76207a69a3bd50839a696393bdccce011951a58785de535853219f44a355dac8e49b918e482a3b2504885a075a336a93845a2f783163fe8f0e2bc90ee56043734da937a4ef93660dc934e128937e4d2ad6a4159385128ca462168e925b3ab5a49aa62a97093490dcc1264d793be92f93864d98a4631b926a49ba6aa463a69a4df934a9a58bdea3f87da4d4410f4e5810e0dc937e41793790dcd3960dc93be4d9934e12888024e190564d2a49aa6b88ef9ba8c6d128dbea4cd91faa3293490dcd4c64e593662188ade80183724d18ba2216a90649ca7de0dfa76a1d8831642096cea1493490dcd37e216a38e4e193663d988069eb935a2e4a38a5b3410f0439396128837231784a90dcc4a24ef8a563bd82364aa948223b8b9e52683725288c6649aa6aa41594aa9a6947d4aad3be3bd823612892aa52648ef4ef8ef608d84a24e58c5e2b088ee3e3d05652a48ef51f880623b4ef74ef94c63bd8f8e3dc8fde6704f8f3bd93bea54881a8dd4ef7011939601484a209da04e216a43e2f2803a4c0862a07f94aa5268ef64aa8f8e520a44623fa34a05b877e90d873223b530312883768f18ef70119396014827681193be31094aa3d9949a4aa948222e8b9e490926a1f848ef4aa905e52094a22e7aa75128d4c64e593be9eaa38e2188ade8018a563178c6e49a92169aa84a25aa95ee9a58bd65a492aa585881eac18226b7244a38e3839610d84a2518955a23b8226b3848ef0e5ad328e38a56b2587d254644a38e38a563178c6e49ba3b249aa6aa3168bca0e581fe3d6885a3ec902a1fcadca52382264aa84a29a595d230bac2e9dd44a329584a121ccd0238c8f129c944a32e48ace3ec8c6e49aa6aa4098e7e39e902a48592722f28c42213a6964cf95b622eab0654b9242254877a1cf83860e384a223ba6c621bc316a6f44a321b8872422a93e4968ef5043d3be29584a20d793c204388622b794c680193dead6926a9aa93024f98fb29a593b14c0e4be4f5410f4ef8a560d793c2ad6926a98a938a4e3840e04344a34c093be0d794c61288ba22958c6649ca7de49a8c4200e805a01480460df9552048941e5148ace22ea4be4908f6651855530df8ba2554832a582a7f61d895d1554c37e4a6a76a56d53032e893be295885a2178bc24aa835e31992729f794524c0837eaff83bab1194d1523d6a29a595e54c0d2aa0ca9661128d3964ef835e12892aa5268ba22958c6649aa62a0de84621039451128cba22958c6649aa62a00e805a0d88c5e128804605a948e0de84624c0840e507548f52093ea523810a55454c7049959a4e581264aa94c655b52ab2a492a9531d35e5319569554c32a8d454c71f8926a9aa905641795b29a695a94e8c12656653974e5812655a939604994124e5812653193a21d8837e0d7aa1256054c74e581264ef9cd255b8b9e293941255a8c6649aa62a9aaa5c251da38e56ca69a56a9606566539b293a1254e5e4d24ef95524e5939a518881a3d994c63eca8c62e7a4cd531e91a5885397554a4d24ef94c64e5840e593a6f68ddc80257f5397103881aaaaa96e41ba6f62e7926a4e59cd28dd54c7554a4d24ef840e99d94c631b926a98aa5b257f5553934955252a947e3d988069379cd25208b9e9eb94a25819499934d552415a4d252664df4fa938e0d7837e1d8aa12523435f216803a0168bb230ba7760d7908330b9081934d05651493be415a4d231b926a98aa5c257964af17788223f78ce201687d292b64d34e68a4e579840e58488029fb9cd24f555535548c15933d41e2e89cd24e255534ef848e554a4ce3f7a36230ba4d257964db1d8aa11934d45293492729f793d62e8964a59864cf5548c5e2188ade8019069928cba2160555392f8aa2216848e2188ade80193be55495fe50693b257b8fb2934926e463a3b23ff8e16a2b89e20708c2e116832a5745553) (packedGroup 6 0x2b9819aa8053c32b68ae64efc3d60d853bb2b68ae6aa453b783183b27f453a382d83b27ee4603180861218685fe9504603180a3fe17ea40d180c602185a3f14e5c612186a1894e3cd2ab1c537f264a2f111ac46a49a536b2f18162973535f103a01d297de8229797cd4d6cdea81aa6b21754b1f2c7ad15403c80aa5c4c6301e900d0b8ca620b844e32e98c6109fc08a1384067019827d1e8cb921e840eb04d80e94d4c08ab73534b2e6adb14d1c6129544da33458da14d0c60282e532318ba63d156cdf215653170afad412bfcb9a2bf40e734380e5383dd1a04341bb06e8e0d235cc2e2354b333108b314b2cba285252af893a241057c15eaa74da3022887d221cda22a48eea2788886013520f16c83ea16d5157a709bf1436ca62b2650c34308bda2f5a822a9350c307589a291a920e2f793163ff503b103a831407c38a3824f8f0239d053a2d1563a244e3345aa6e138428701e89920a181e53bec616186a3c1150c5423e38efa91d4f8f153854a4074f8b30b9bfd3bec55e9274ef7343a71115bc56e3bda5461528556952456f3e28efa157856e9584f8b94ca52e15ea5353bdc53a1519515394cc5a3078b6e11f4d8713d8719336c57a3624ccf3aead3930ac156a734bd320a8eba09cad3a40ea4412f3ceba0e5882a09cad3a1228b7ea264b8f2dfad45112c1ce0cb84492d0c4ee1dc85ad2cfc7724364b0f394a19d2acc03a011816a01482124ec95c250693668e995b5231c75aa3947a30ca8ab1137c396902444330c9489076ca56b25412722eaba5043c12607692ae04341db137810e416810e076a5c244a933a2cfa69a8de41db8eb810f04394ce04395da04394420438126524a8ca44a933a9a696824179679049c10e04993be00e88622b7805207684de110958a4dc87a24f1a38e5a2880651088c65a0a00658b821229281d6207a4224178abd231c8069a6933a55091e2a1887d254147a304381da110812656284de0ea84b21e8ad0a5a2a4be59e47a351083aa4dc803a2188ade016805259096822ba832a801836258b8212a95444313781261108b8e1249cca8eb87a21d8837e419959a598a85243da6aa9a688c65a4427709d88492c0c76272ea769231cc2a52244431378b8e04984424199599110e7aa4188442419ad0a4f544df2cd810e57641db04381da57681261258c1655a41db04981da13790663059599137c1da049810e23141db049810e07684de125848e4f194421d8837e2c0ad0a5904b0391c960e5949679137c8622b784de125848e562962e4f1a006b429681137c4de231cc1656244df2ee90662a796310dccbba3e24277a8891d9076c10e04981da09d905a5624277043a4be4169679076c10e049968a6ba95b1043d3be04381da09d837229184de2c08b0e231965292f961e2e7a35a4f99462a408d8616048c70dc8b0210d93be291894a117827a3178b423dc904e9e58fde92b8e768d89faeadb8c3a31b8aea49a926e485920a8ecaa5aa1d899a26888c6060807e08e90c247c887a34390065084b432c38b028d693e651887620df8d864bf4b0f2c095e692f95fd2c0c12656c905656644df4ef81da04984de2c0959a594956eabe926a9aa8806a75905e56a4b030499569137c10e07682760dc93be291894a2c38f6686a8f662c39022291827a2d084de10d8c162078b012d0cb0e2d08b9e22e8a463108c66a31926a49c8bce4859fea4818226b5e4b438d693d659493b5137cf663108ba20df8762319a8c64c8926a49c92822f391a69f791e249087529da884622e88c6aca806a15384dd2c3ca4610d8c161fc90222018b03317885a1238c6e50693b249b92726f98d9a9f78b622e1952e2c095d23a4a5da3d194b62c6831635e4b030df8ba20ca8afea149cb235e8f0e1d695b627d94b5128ca16b0d43730dc92ca59496310dcc12655d837258ea4be58c437304995764ef963259496025708b9e22e8c42abc92728d693ba0df8f66201aba2a8f4277043827658c81da09d83724ef949a049959a5798a4631b92824788f723158822a0f8e76adb96122f083a62f0885a2178cce011815a6c4893a53485322008fa21d7a5668b4a3950dcd3be52683725a843db056a6190dcca4618e4277076810e4ef965209d94865208b9e867926a9aa905652a947e9a6905e52842774ef810e0769652310905609d95b657095fe22e8b9e0e2881a3d9a19e49aa62a4908bd2a47427704381da59492ca09d961e2e78c6649aa62a970946109dc10e07696524b28639085cb9e23992168fa41db04381264ef8052011837212882762c38ef6076905639d93be295a65652194a252a8fb22d041db07694a258d8b1651641db0768f8e2c08a56a548c6e49a83da2009419076d3463ec8f523368cbe52194764d0821651b8e6e38981da8ed534729582365219476528905652a8fb22d08e764d0946e832920e4c5a8f52d0c94aaba8b42409926a2ca8c654d0c5de1a187f2a7593369dcac8d3bdd05e2c34bfb4a0977e0a94b0f)) (q (packedGroup 6 0x87e8fa2883856617487761fb40a72b88ade34699f1022cada022807a8818172803400f83ca1ee15793e68688ada00380a60348aa602382ce82c808206385f6185821a88489762738172882a20634584e644f83e621d88e223c816e166a20d063caa682c80820b393e6868808e034855e2b684da45092620638222883859aabf85d205ba206192892a09fa212262a209088c55e365418f2a9a0b2020855e136914249892be4f9a1a213280d202382ce4f188e205b859a8838cfe1b1a20623ca20a06393fa884897615a40a7003a1ee1578ada7ed8222029a20e08c828b23888fe240a206a58a20908cc06e15784da44f90a64f9a1a280d81868868672817422301b8ada17d86168848172063a2068828d1623d84e644f83e64298876061897681782ba08640a77ed806e15793e686884ca2b78ae6136913e0f990a6029818681780da066805e027a0b208883b20a742232b78ae613280da066805e027a0b235a818e8848d0a4c586728818b7221e8d1e2bca21d061c0be0a28119029dfb601b855e13691424af913e42982224f9a1a22b688e2029a0b21c493ba027a21e0eaacda88188f6882818e884818688686720bda05d061c2d63448dda38c8976084819a4fe40a77ed806e15784da45092be44f90a64f9a1a2132875a2b68b6e2d483160ec83fe029a20634588f688281860a2a05e19ca21a063a2123768e3221a8ee665b418f19289ce755418723da20a0b58ade2b68ae604596ce5ae80be21aa05e5b2849e08290fd003e1ee15793e68688ada803807a18484da44f913242e90a645e82320c79fb60a584b623881868818d22b3688a202b897682c81e60ec800e045418701e84da44f90a642e913a9c190ea0888d1606183b2045800e00481e621a8335061c8f67e08aca82c818e1c486ea887a1f63bc8f1e23a88fa21a81e60038186045844e0eb872a2d344b70a580021d8869d0c7cd6a87ba00e18484ca1358ae22b78ada166aafe174a2061938d1a3908dd2238892a09f898e8824233803807a87b855e18484da44f90a60f990ba08893e686884ca1d684d63038c0a3018bea883831e12d8aa682c8232881892e26ea73e09fa21e23c86ee404a20a0b68c7e12a8ac619389f21fa93fa11d87cd2b1cc7e3028c062b88ade2d98b6a3b88d2a2b0906a3a98a3a11d904926ec9762638996882a2120b68c7e3b88ac524be206883807a18484da44f83e62d98b52238892e80d827e039a21a25d89968878ed6884901a34aa9a108cd3e686880d233fa00e01e855e18484da45092624af84ca3038c062b78ae6026805e06f82321b1c09a2b6a92222b897634ba21215acc8636244b7883a1ee803861201e84d62b69fb617082965db8116000864e00388e223f81e688189768d5431f883a1ee088875a2da8b520c79fb60eca0b21c48fa90c7c3aa80393e686884ca3038c062b78ada2b980d212d831e881809a01781be0b0a98a5b3891e0a6a2090c7ccfe803807a1578612136914249893e68688ada4d488f288282da5b382820c744b72a9a0b233f807a15786121369142498913e42e93e6868832a42c831f817867298ea21908cc8e280d867288642234f9a1a21d68b6a2d486c682c82227ed91b687b855e5238faa1b1a0b202091b683ca1ee15784d64f9a1a20889fb6523a20eb2d913e0f9912e33f856a0ea80d2132875a12d8c062b78ada2b9938e884861634d808e4f182ce017915a81789ba05f88e207e8232877887a88142330ca831e68c96eea6c9a2608c94064644d374e3864e34d548f2b6859a704832a67151b70889fb64f9a1a285f86c687b855e82c80824f9a1a28838cfeb2d913a45091b6498a1ee883876e3628832352a1fe19ba2194fecc062d98c7e2aea2a22b1456b1b1a0b2020a1ee157a20eb2d912e4f9a1a20889fb603484ca13584b63018ade2b68ae652b9c12523938e88486161749c1a19381f202393c65cd805e05ba05e671817ea6c8322703823246442231b1a0b24f9a1a2132875a2b88ade2b68b6e2d480ee15a83b20ff988e63893fa887acbe2bc913e88190a65238d6a348a1ee0298cea088a00e0a5861200098b62388e46890422387b84d6884861619398b5029cada029acda08888e20a7e20a0a78001523c75a51dcb6a2d48fa94fecb521b1875a2db80ee0ffa0b20ec856a62380824f9a1a2135938e884ab8e44f90a64fea05e02f81160a2a1ed4fec0ee1328c0a30186723848ae22b7ac111b1cada2b9946e0db80ae1b1a20680384d63018bea88489f218789961939cb51b1cada0d983aa1d68b6e2d48ae60db80921009fb615a80ae8818d1651ba00e01e84e644f90a642e86c6019a05e2b685f687b8296045800200388f6079a20a21a93f934dd38e884a00e3018bea404ac7234da20627c899672d546f027ac914e3d01a4e353e74f9872287d941f2b88ae64efc7b61b54aa72b68ae602493bd063e20a2b681e207b818206389962a9a05e4fec2ca5b353c34f0a0f14f9c72e87f53c70238ade) (packedGroup 6 0x8a9935a86c428b13180a600385fe028828a0a7c70a190a0c27e78576174428b17f807e214818a2b68b6e2d483162bc83fe1b9864263085d20a2876a005428b12f9fca895a2a603d82fab3aa31d08cc282812422399fa119028c5a689d88660708c062b68bea1c286e619089f285f80a2895a27282fa1ae88889962bc854a71840a385f80a22bca0c21c8a0ad028c00e028808a4b0a0d5028c98e265a30e8a7892a028818f1c8a1d9028c5a634984c62b88ade35a8cea3748e8e2dc408b343a7169cf400f2b6800e85380a2022a276144aafe18f86421c3870a1b9a206803a212887a0b287d80db34389dd022c00e85380a20258c062b68bea022a206036a00e063a21e08882321bd859e82ca2262bca21227c899676b4223003a14e51d818f2b88ada34e870e4048f55059c6f63ea40db883808a8818cfa003a14e028809618fa6ce88781661c286e6036a0b287d827a2bc80861424167003a14e028809618fa6ce2da8b529c2859e3ea40db003a14e028809618fa6ce887a20e022a20633e8ada1c286e682ca1f62bc80863bc96ce9c482d223ca209022c00e85380a20258d3e036863e0229ce9036cada003a14e9a280a22478d3e89180963018bea27b864248a808b14386f61b9858a022a1f9028c00e85380da87e86f63018ada2fa80a23498f9a168a21e9c291b29b98702803864288189f282ca2122658af276b40a3003a14e036a1fa1bd9fb687ba20e15f80a2803829605985f6190a21233c818e88188feb1a89960f992ba4a98c86363418f003a14e3018ada2faa2469a289ee2a48a965e5416788380a2003a14e036a1fa1bd9fb62d98b5248aa20624e88fe063822288da21e059a0b1063e206803a1ee3018bea88489f21869d09059dfb6003a14e036a1fa1bd922a88188fe87b857e2b68af27509c5a47a858606340a387b9fb615f800e85380da87e86f6028863e0a2a70a51b85169b3922a161a0b233ba21e881a1a27508d4e60340db7ed800e8538b6e2d4875a0a7a0b20ff83b2059a20e0af82d680380da0a298dd0b5c1667ed800e853875a0a7a0b20ec8b522db83fe87b8ada2d982960b5a2469a2893e2a48a965b542d77ed82be059a20e003a14e1d6829e82c83b22d48b6e0ff8b66881893a23f98dd0afc166003a14e05cc75a2d48b6a51941677ed800e853875a0a7a0b20ec8b522db83fe87b85761318c062b88ade2b68bea349816605c858e35a98a233a82be1c3a21e2bca206891a68a999891a39189ed0afe00e003a14e3018bea46ca6e6190a20627ca212265989d0a7cada2b980aa1c2836d05cd3e68684167003a14e34980a218f946a145858e1b9808b022a1a1046c97689140db2b68b662d4893a24f89c2891408b1c8a1f501bcd3a3ea400f00380da82c400f01ba21e0038f9687e406f01b811a02282c283c408b046808a17d80820b5a20e33f84ea44f83e601b816688180e623ca20a0b6a0f1059c06e0228c0e3018ade2b9809a05ca1a213280d207c8b05046c08a17d80820b5a20e33f84ea046a206059a1a205cc2d68838d4e151806e0269142498912e9bb808a1358ada148a05e05c88ae238829d05cccc234b93c6193416701b809a003a1fa16480d205c81650a7ccfe1518309046c08a17d80820b5a20e33f84ea44f83e644e90ea44ba6ee01b800e87e8ae22b68ae62bca73e03996ce238811a14d85928688d4e148a05e0a7a98a023a00e075833a0bea1f61b686cd0a7c00e87e806e16482d6135920e83c411b25d8ada5b38176b3283aa0cf81d6a98a00d036c06e02493c101be1ee7ed806e02285f6158831e44c917a036a00288240db7ed80da0da82d688340db7ed806e158831e44f90a6003a1fa061a05e036a00e0a5811a030a1a212d829d036dfb6158806e0c7913e429818681782f60af856a88383ae0368ed2a9940db8839fb601b85620c7912e9bb800e87ea21aacaa1a203685950ebc08a17d83ad15ac56201b831e44f90a6061a05e450926244ba6ee33fa02a886867222aa1a112dc08a17da00e19cab32886436b02284d60a2836a19342f70bd9fb50ebc976270827e88142f787b82f60eb43df3468ede37443af01b85620c79142498800e87ea20a0a785622408d950dacada23888fe88189be8d5431f02285f6003a1fa9658d1233fa21e3e6a20d029cd5e02942f731fa0f10a2cada0a242d70038fa287e42bb2bc899674742332b68ae61be83de0da42231bf938d063cb5a86841730faa0f1022c00e87e808a3e5a21d022e1ee0638612185a00e88482320228d12003a1fa139912e44e91029c181723fb87ee1b686fa87d822282c41732b6817288182ba1b686fa87da0b23bc8af23c842bb2b68172881946e82c8af24059dd1063c00e87e818e0a7cfa2883418f344a1ee08c87c244c917a45092624af913a9c1818e09b90168848ada38b8e363258ca225d8d8e3c888e221aa20698da9228039fb60a586a5063cfee0634233159853a158a20e868a17e7ed42238998e39063c00e)))) (q (q (q (packedGroup 6 0x19ca2d5046c0a21d680c61c8811903ac0ea017411b1318b6a2d4a1e202a8f0e046829e876411b17f8d02062a11a45b92be3788ada04640c702885fe0628ada37aa31e458916e45990e64af80c61c8a0ae02a8076090a1da340811b4b08e32046a1c1090c642005876240583e2b308f1609b41731408e7613185c62d98b6a35f8241031ce7603185020b48d6a05c42d313185c6090c6422dc40c7031818a17fa31e45a916237a875a17185d2999857a15d824289d9fda1c3807e7fe424306284be834a2ea01d82fa1c382d28c940c71638171028c00a1e685fe06284be02880c60908dea8c7916245a916e4af86f683080760be870e8aa82d616384ee8a5801699080e50b5cada0b4a28e891a66625d86428a78d0238c42d33bc8852343908a4a38d464b642431bd800a1e2a28619ba2a5047cca617540c7028800a1e287961e68786031a0a5039cdea8c78d4a45b91ce3a040c7859a16e01d9f7a14685fe0628aca19b866a864a05237aa31e0a0916a45b90ba43191ce42c80e620b845e08e824202e80c62818596493a18246b8d4ab1f8e81039c18a17fa1928c7a67e45d916e473916a431828237a902287586aa3a085364518d464b68239028c00a1e2878617f818a047a146859a0a685b86fe86680e68648dea8c78d5645a916e43191ce83980a219140e70be80761e2a16e7de87961e685fe0628aca039916a42e90c61d186768148282032823e42c81e608ea30253d40a31178476028a051039c07617f818a12fa11a7f5a18a3298c960b5914a0b4a1823468ec2357867681480ca148919214d854e47a8dd27ea88e224880e685d42d3154a03a0b442d701d818a12f907603282d319da0510afc552860411f002878a1e186f613185fe0628b6a2d4a1b28a1870e047a11a8c7a29e8a9829f0298fa9047c18a45a916e43191ce841811e20b9022411a2a637a8d563a0411f117847681b80a30a080ca08e400b17f818a002811e0a786f6830870e028a2a90a7e16682986fe173a19a458919638e411f00285fe06284d601e829e0be811e830429f15ca89e176411f17f818a82986fe01ea0e234484ea047912d0a2c6f67f240231328c0e3018ade2b98d7219c853206fa61d002c5fe06285c612f81c23038c062b78ae6002811e44b80fe0a280760be802238e86ba32a8ca21c8871e176916200980ba02a84ca35c867214c81be19b805e13da16d0a2c00a1c8871e82b866e831411f99f85cd002c00a17f818a83782fa047a19203f912e99f91021768ca21ae411f17f818a1c3a33a028ce3a008d19a45985cd002c75a17f818a17181c23018ada2faa31e458a67e9969176002802202880fe829870e838808a1c8a0ce82ba2469a2aafe246858e0a789ed03fc07a15784d9028d19699685fe06284be01d82fa38e86ba1c8871e3238caa13a802602e80a214da18e02ae1e61c3a145028e6de028a052851866a85b402317f818a8c7a67e45d800a02a9162465a65a37a84be008a0d28c980760be870e1aea182323855e96540ab15e86a1008cef238e86ba834802215e8d4a33da929002c18a17fa31e4589196996916e37a85c602a800a834857a352ab42829870e8388cf63bc9295002d0a2465875a1ac8ada3e4a0e21c6808a3bca0ce1aea68aabf875e1d8800a00488e20479f9d02ac18a17fa31e4588706465a65a1d686b212f80760be8e3a1ae87221d78c8e32a8c9a139802602e8d8a02aa28a86040ab028870e8c940a3028858e13b84f69b3a1e5028c5d286384fe749a1e501fc08a01f858e1b9a1a501fc08a028800e0628d2612f828a17d850e02a8b522db83fe343807e2148ada7eea22a82d83b21b98af2628a2220bea716b3080e643880fe464428b02280a2349828a190850e02a8b522db83fe2b6a22a82d93a2998428b028808a0708bea2198c0627c8ada2db8b520a283fe82da22a89293a227e428b028808a0a281c2b1b428b3498b6e2d4850e02a83fe036a0b6045c1c22fa886630189f22b68af26309d1e0ec89968a740db0708bea2198c0627c8ada7fb82ba7e7408b02888660708d260038c062b68bea17f828a27c81160369fee265808a1439d1e02a8af27e7408b7fb8996070ac6e1b99f9e0229fc1036c1c200385fe2b68b6e2d482960afac6e1b983fe03685760b4a0d62bc83b262842d317f807e06289963fa40db8a7a0c2036a255022caf202242bf0708bea2198c0627c8ada14385d202a857683082ba8a741170a2800e17f80a201f818a34984ee0af8296045a29e2659d3242b81e5045c00e34980a20a284ee0af85fe2b68b6e2d481160c58af20ec83fe63041170038d2616384ee0af853601f84c62b88ade0b48d5e33a8dd6045a73682b41170a585fe06280c27f5a6ae45890a21d881150afc1c22fa886630189f217f8ada7fb89967478af29cd9f9d0a2c00e17f80a206284c62b68b6e2d480a60a2853616384ee0af82d20c58af20ff8a6e63042d3163853600385fe062870a8379f9e4d6a0ad0afdfca) (packedGroup 6 0x31a31a860a2968c18de2264855e81c40c717181c219384d217f818a2b88ade05c857a03185d235085b235c941e33a8dd607aab3e32041eb15e85fe062a17a85b829a019419301e80768294173002a29e8598de2159a071031c4d217f85c60708c0e3018ade2b9857a17485b217080d2026805e19c81bd030c0021b686ee13480122da8b520a7408b33f8cf6866406720ca6ae3258c8a1ab917e1c18d89008c98e4df400b8a789928a44003004800a82f807617f818a1718002857808a44f90ba00890b207a81e283fa06625d827a0a6a26a3b58c7ea99402317f8076171818a000a15e022913e42e8ada2d98b52008806689a829a0798976264a272ae4a35600d809a029893d022c0ba03fa255019c022171818a17f80023b580660228df234ba9a21f78e65022e15eb46a27101fc22244b406785785fe25d89be89c8d0a378a65eb33402383f85c606285fe000a15e01da26234584ea44b913e42e83e6429802289f86fe895855e019827e07988e209e829a0a0a26a8198a1e3b58c7e2b0406725d898e265a27289a8d2a4068ecaa684023214a0fe01d8ada2bca73e075898e5b3a26a0b682ca7f0a06615881920c68065000cb6a2d486f61c3a25689f8002898807e3ea400301d8ada891a68a25d88e200881e642d8706428808a7f085760ec8001022c8e22b6aafe89b857a36540230a6829689a891e7f0401300285fe0628ada2db802202286e61bd870e89ea0be86ba25689f8dea8c78076355854a458935a38a914e4399fc2819872e52ea25a004a0fe0b0847612783aa0cd8af2898a68aabfabba05c85d1028e2aa2bca28d022c022002808a17f818a89ea1ae857a31e14e9ced022cae22b986da022a166851872e4efa16d022c5fe01e808a44b80fe136853a86c408b17f818a2b88ae699f820e173402300285fe062802282fa0de02886e68c780c28294023002807602286da002807602285fe06280221b986ee8cea2aa866a31e030c6ca03f4023002807602286e600280c201d808a17f818a031a31e458a65a0908022859424350785fe2b88ae603fa16e047c832005811b1f486d5031c4ca17f818a2b88ade8a9a1928c880fe35a912e99f85d63758de233a8d1a8ca40c33c38b6a2d48911022c5fe06285c689ea31e458a65a1c180ba89580fe857870e89f808a89b8d4a33d8cd9022c70e89f84ca35a858e349808a2dca262190a66502ec6f61bfa15e008a27d028c00a17f818a82fa0de830a31e1b786e2458a0a6838a65a821402334484e9002c5fe062800a1e2802201e80a283180ba1bfa0e234484ea44ba67e8c7a0de19ba0ae14e8eee19da04102ec0a200884d61ac85fe062a0c21c680fe44ba67e8c7a0de1c8a0ae1328d72046a11a83540a3008807a17f818a12f82fa02880c28c7916245aa65a13684ea14d856614e8c92344908a02e80c686ca18e8a540c71bfa326165a1e5030c0a20be802201e800a1e285fe06284be09080c68a9a2d6878853aad08eee44ba09a99f9fd6329a13a46484760309ff60fa82c212740c71e2811e031a28619da06d031c2d21bf80c68b7867682740c701e85fe062ab4244c917a450926244ba67e0be84be34480c674c9fd63298c9646480c20b5a0768439fd20fa82c217fa99e8ae830b0a686a50b5c6768249f960b58d8a82242d72b685aaabf80a681f8af252f42d314e80c7031a1b9047c07a17f8ada0478566158853a8749fb286c8f9aabfa1e68708ef23448af213a908644e411f1e5879a17f818a2b2ab423bb912e44c9f7e99f917a04785d5090c0a2008807a002878a1e5879a17f818a2b284ca0b5a2868b59f861bfa2de34484ea44b913299f917a0909342175a2ce02982d28b142d70288022002866e0be807a1e5879a17f818a12f8aca7e2a2a61bfa33a34484ea44b913299f917a19aa09a1758ca646480ba165a3220b4c56617f811f37ba6deb158be1028c022135800a1e286b217f818a2b88ade1d6855e03f871a44b914244ca67e498917a8c780a2132a11a1758dd63228c96047866e8ca8d2a33a8d6a362a321047c4ca8b5a2ce35c811b2b88ade6c540a306285fe8c78722878a1ba0288282031c67681640a317f86a5008c0a200880c61c8a145031c0228298076028875a1ac871a002878a85b85fe0628ada19ba1928c7916245a90a243990ba0319faa0a585760ec8002079acc2238897621a83be85d40c701d85fe062a31e45a90ba83984ca3c3878a85b9f7a1e5879a17181c23038c062b78aca2b68ae6034866a06fa052017828242c809a079a17625d8996260898e862924e85e901a4c682da40096ce1af8b7605496d9008c0a2031811a002878a1c382d20b585fe06285c612f81c200880ba034866e8319fd24ed80760be8576019909a99f811e46442d70a0878617f818a2b6a0de8ce80763bc82d6175916245a92e642e81e625da2468be8d0e0bdcaf23c742d7378a32a190915d0b4c0c6046800a1e282d219c866a8b542d31e2a09a19ba075090e076)) (q (packedGroup 6 0x34a8dfa33a418725d898e265a17a8628ede37e863653f40d343190ba0a081821338ae22b78adaabf8d227ea8cea02f8dfa08f939628081e685e8976b35407b03681720048002003827e01e86124e58692195a18215ea16603086fe857a19a0228ef22d98c0628ea0527dea19203485363038c0a2da8b6e14c865232c904a85b848a0618e3a46791a2489907a0a182f685d42872b6809a22bab92238891e25d8a6a85e41871cf87422b28ada203878e1e488126f19bb62bb8a06282925101ec0da05c80760048002003828601e8c0e3028b6a2db865681486520a090b2412a16e12290ba0619186177a1361aa407b01d855e159a2961bf807a44f90ba42c86568224287036827e05c807600480020038c0e3028b6a2db828615785668a5a12a1b686fe0faa26e01ea3263bc912e44e8d12440a70638e87861958652412a2c61228f1e84d88120ca99310a1c27e860a0e615ea1660faa1923038c0a3018ada2d98b6a2db865628ea052194904a122a16e12784a60b6906685ea8ee28085dea8e9bad09fc27e15985627f9427f7ea857e8604187684881a665411785b85627f440db14d81868588002003818607a85361c381167fb9ffa189861a99980da7f641171c38002003818607a817214d8b6e2d4857618986f6999a2aa0ffa29e8a3861a045420f3018ada2faa2469a2891a27b41eb1338ae22b78dfa34c8ce9061cd6a061857615f86f68a5418735a81867f9857a0a2418732c8536000800e1338ade2b98096034a1ce1434173000800e05c801214d81867e785761bda0c1061c4ce0708c0e3028c062b78ae62da8b6e2fa8096034805e195865217a85e2b2e904a122a0c69998d32835807e27c861a7359b1a2059d2905cc4ce2b88ade2b68192829861215985628349f9e1958d6aabfa04283381820a08d1613a913e42e81e601f80ff37ea88d004c00200380fe004a0a605c853a07a417303f8192004a0a61848186810817213641eb196a0ad061c002199800d004c002003866600440a714e82bd004c0fe0648012000800e2b680a617d818612e81ea083a052030a15e060828203286360bea18a09f854e1549faa860aafe85d88522659fe109fc282060a6be03284ba9bb91923278521083c5f614e84da44c917a09086da819873a08342430a086a507ac5f6859a06e14e81820a080ca18d84da8a7912e44c8c6242f917a08e91469b7418702985f603f81920048002003863609086da1bf865a851a1e686ba05a87681820a0928a44b913e44c90be44090ba429917a38e81e60a18976265a1ca87081860269fb2198856202fa6de86e87fa08e41872b6a22e229a1d2238891e15981867ec40a703f8192004800200380a609086da1bf865a879a1ae851861234484ea005912e4408e3a1fd81e9090c65a86c40a703f81920048002003851a029a1661848066047e28a07840a713381c23018ada2fa811e14e854e154a1827ea86fe029aafe86693960a7a189047ce06133811e0708c062b88ade2b68bea1bf824209fa19a8608d5e0298cea4e5a18a348829f27c82ba85d427f03282820608612136912e44f90be42e801608e914642c424381486121dd85d1047c6da1bf811e814a0668278612136912e440801638e87f6083c66281d411f0228d4e148914a44c9346857873a198a16d03fc6f6000800e0048ae203fa28600c865a895873a86c40ff00086620034013000800e1988002003801203f861a0478ae21c8872e00ca259047c65a8768ec600840ff00480020038626196866203fa1ba046c83200540ff000800e38180121898ae21c3875a2da84ce2b78b5215285d213e8cea3578fa9008d0164c84013008875a2b88ae61f4ad4a000800e008866617d875a38184ce1bb8012046856e03fa052851a1820a0a06103fc00e1338e06004866603f912e9bb811e083a1ae80ea26d083c7221c781eb198a1b9047e0661c8a059046c002196800d01fe0d6265a0cd008c75a000800e38184ce019871a19680121d681e20089395019c7beaf340232b88ade4068d2a013a791004cae22b79d01000c0221d68002134801217f8ae22b986e6019811e04681e202993be01f41e316c856e174411b2b88ae6046411f2b88ae604740c71f48015019c4d217f80c620c80660a081e203f855e22c41e319ca051019c83217f818a1aa917e45da65a99f80fe846a18a029a18215e8065031d41e17fa16e03180fe15781730a0a599031c672507a07501fc5fe062a16e8b3807e03f40230008022030c6e61b6a16501ecc8213a8d128c940230088002134801217f8ae22b9807a1bb86da830a29e3b280a68a5811a2b69d3e5db80a226f92ad01ec07a17f818a342807e13a4023000801217f85c60708c062fa86e61bb86da03089ee193819203181e2008800a05c41e32fa81c230189ee862a17a26481733b39d21008c5fe03f855e44b913e99f90ba17f85d22fa81c230189ee0628ada2db9d32835a30e0a68ece07981e2008a8eeabfa61a89040c7) (packedGroup 6 0x8a7a2a63428dda02ea0728a389764ab800902dcc0e3028c062db8bea1dc801684d848a39482561fa8fee62284b102ac07a00b80a6004808a008819200c84da45092be8b3a2d63428dda8e840a7004808a01e8022064802e00c84da4509262000800e1f485d21dd87be1f480162da8c0a4128c0e2db871a0478f92195848a02988022019b2d029e2ce8b5a2c6342a639028e2ce8b5a2ae34280b9022c07a008819200b8032136913245e80020038b6a2d48dfa405863617480a202987be02a865602d808a39880c31dd8dbd02dcee21a9829a8aea1ca1cea26902ac002003863600b80a61ef81c2008807a02885d237e80121338ae22b78ae617a868a149852a0178cea34a8d2e1c6859202d40a7000800e18d915d028c63682a408b406a79101fcd22b3540330088012022a18200b807a000800e00ca1923528ada18da18a33c8dda362929e498926646280ba38c86a685d8976264829685e9faa019c91ea48403301e802e1748022004808a8298192000800e2b680320289016019807e1faa15e1dc86fe1e1a8ee8668e3a3b8910285e91760c240a383985d2864a18286280a21fa8fee4a8988a4af80a6462824281440a73038b6e19786564839be612940a300587ba85b88321dda16500ccc0a2da803281480a21ee801641298ce85b40a32b88ae619786561b5a16e851873a85740330a08031022c02200b808a004a192862807a0288f923b9a19a85e8d020a689920299fc5028c02282980a200b8ada3e4a19a02a87de3ce9d3ea3b8af296baafe85d40ab0088f9286680a201e80020038fa21c680c21ef80aa1fa40c38298ada2db9c8a0ca8af262aa176abfad5d02ac00200384ce2b88ade1798b79028c02200b808a004a18a829819201e8ada02899de6ae8f928668af285d8776abfa1667eaa5ae0ec9851028e1923768f923b9a19a85e8d020a6899299a81ed022c02e01e800200380fe3468dfa18d80a2174402f008800200385f64e5808a00b40a336992f1022cd1a37e8eda4bc402f000800e008939637e8012184a0a617d807a1338ae22b78b662da808a00b8cea0288d7d00bc6120088002003801201e85f64e5808a00ba1768298ada34aa19a2bc9c8a3939c6207799d5028c02e85da19237e84ce3028c062b88ade2b68b662da86561948a3a814904a0288cea34aa19a2bc9c8a71d8a023b8a179028cb6e1958c0e194848a85ba05237e8cb20288a0285ea6528f487d6395a136713402f37ea1921338c0e3028c062b88ade2b68b662da8b6e34b8cea35f865628ea052194904a85b848a0288a0285e89be00ba71d028dc822069af5022c612008a182000800e4e58dfa829819201e80121338ae22b78b662da8066857807e1bfa19a02280a234baa9a33a40a30be84c217da1762bc80aa4678e3a1e180a102ac3e6423acc621f40a385d8852864a23205f81ae81480a2851ab720329151028e1762b6a1823038c0a2d98b6a2db8b5216486527ea893a412a16e12288fe84dabaa6e3407f0198dfa1338ae22b79712753871900cd0b29c086a5008cb52008870e2da8165008c07a004800200381c23018ae22db8bea2d4802208389f218980321c386f689d83fe030861a174858e028a0de7e7a0ce01f8dda02a81e5028c0a2898a28e1c8a1c1028cada2659d1e62f8af202883b27fe40c32d48b6e0ff81c20838ada8359fee8bca2728cca29e2bc83b2628858e06340ab0a580a74afabf1008cd26000800e0708c062fa8dfa07a862e0088da63b7a66614389e600bc02e39b87d688c40230008022003407b000800e14d807a152854e03480a618b80a9029c0d2030807a153853a15280020038ada82980a68599faaabfa1761bf86368668af23b69d3d034c0c201e854e14e854a0048ada034a0a6029a1668649faa862aafe85d8d0626580ba4ad91f29cf86fe86640d301e8552153854a000800e0a286261bda2768a540c301e854a18680c24e586f68a740c31a485f601e854e14e854a14d80020038ada02a819282980a68599faa1b686fe857a19aabf8d1a37e81c23018ada2faa17606192e22bc8fee5b38e6e7e68e6102aeada0a2407b01e8536000800e2b8a0ae03084d603485f6186a66602aa1da870803237e8d324fca1ad034c0c201e81c23018ada2fa80d2036a2469a2820e27ba1d2247857e7ec40db01e80d287680c2135a0ae004a1e28708d0626580ba4ad91f29cf80a9034c0c201e853600480020038b662da8dfa18b8d3207a850e35f802e3b685f21f59321030c07a851855e159a1b23e8a1d102ecdda2658e3101ec53600480020038172036807a1958d6a03f939602e855e158a17e7e59fee06082824a28c6244b913242f917a4b6823a45186a902ecd6a03f939619580762b6a192814828203492ba44f9186467a18a37686aa08fa176abf9faa15da16603086fe02ea19a38e87f6194811508fc186079cd0638c40ff1338ae22b780fd034c28206080761338ae22b790ba0f980d285d81869cf81e68669396))) (q (q (packedGroup 6 0x7749d829a69dd6191d056773463765da4be65b462f18b864669992ce18d460720187622e88605191c62e41786464139f61191c37ea44928247892729f7926a9aa91a62e88f667ae87629da88069a5a2520f0ac7e0c6874a211863f3f0854e88ea06918dd04e6b0462f417996d182c1d211646074be884517ede8e1819f1617e9a91181d0667c645fb76b8c5e1829e261fd841a17e9b9e58a96261819f22a2fa3daa2a8fca652933ab59ac5247884525b386130a68841182ddae1849f2218287d67c7460b7c58f66201860aa9d823e3ecad0a5b38b9e1a5869a992994a7b79d1e718875a187cdce13b8162170461317e86126e7460b187860a7c8461f76b9f1617e9b9e58a9626b14994ab3f9e26184e4be7c6460b76b85fa6e7962a589ad0ab14994917ec5fa6a44603370815a0b545fb7c685fa7c586067c8ad6a18046074159f19180d05e7c745fb17e905a7c845fb6a4840e44990627c745f33ec8ba2984a9069eb926a49b8f5e3d8a6aa8ec902eb0c8d0237696fd179c83e231a765176e2fe1738b26aa045cf8bfa5b697f45b7aaba9b516acfb28e4a6850fdcbbe12483960fd45a73ab8da10bbc2ee02382e9168dc226239c066009c15167c81e16742cf0b3864d167cea2aa5459741787e507ac1ea95ca032181a555164e16a19e4567218856515ecbee2fd81bd15dc85e2188a2a043457321788620438a8aa6e456b37098dd159c85e14f810d157cea2043804d155cc428b84553296a3cd152cadab5b453f2a28a2d14cc036015836d148d0fe250451700a8522145a4e5148c02a930451717ea491144c5123bea492184a3e5144e47eae0a3c9090c602090450f205ac4d090c242143861e94e450f8fd860a90144db136a915142ca5278e44e7a5b9105136ea0e44144d75d09105130c04e38444bf3ac8f7ea0f44bb12e91ee92744bb12ea50614fa48d12ec546155a48112dc3560fc40833448082a4f44674c6911611643eb0e6abd90f8c6c23c243bf30b8bb29dd43af3408ddd0bdc2f66bf9ae6664836b0da9b0a4159b010dac41a30f8fbe3d9881203ea3daa9dad664ca8b222e78b929d9aa2a4919aee6be831625e851e6bc433f204aa750cdd1be601431f2619c790c0d12672742f73fb87ea17d83020bd9c4a970912a4cea69a727905672542f710391260bd840e44982fa715905671342fb0e2880e3829bf244891be60182fa463aa2a01d8fbe10387aa98a926a8ecacfe31ba6f69be8ffe26483363408de20c2ce324af90f10c0d9ca6769cf2679905667742f770e905670c42d72f19bf90b4e86e3ff42bfa0ca862b25840a0af42cb3ee8afa3ff42bf089a9410aec806a8f428b1df828aa73429f2feab590a2c3f20e584a90a1d26eb1e427f3f787cd090c602953a56e181a41508fc84247491de08ee6aa9dc9ce108ce30a20d420fa35a83107be4fa945873a92941eb80c860e187a53d078c772b54419310987faace418f2da8dfe9f641871248396b3c418331f893505cc02a8f9a4c2181a491059cbda2f79212268411f19381e1046c3021194117106a5fa9be40ff13284ce19f40db070ad0d034c1c2385864d033c032a9a40cb4159e0502eebd631940b74159a6d02aca4e9c340a74159ed1028cfce3f787e5007ccf2376801e362408b9d9aa1a601407fa0583f5019c18aac440333eb8bf2463a3b2113a8e23fe402f35888dd004d2ee00485d21d7802e00c9146019a7aa416807e5d8977a1fda8aa4ce91e220e90660f1407f00485d21d791460199066383950ab149cc5019d0666c940330ea849a12498ba451971500bc012174875eaf1802e00c8492665986267a4033416802e004abc6174875e00ca7aa6cb9862665403372b988900bc012af185d21d78802b178846474a96e5fd40134bb801241690666229b26103aa1d008c49aa7840131df905a4198396124a7aa9bc83167379d5aa2a932a463a766682400f207a5e5002c5b63e885ad000c07e002808a01e8022064802e00c84da44c917a45092be0048ada0008c7e00386a60a582827e5a0928268d0a37680ba81ca07e25d8065003c4760b284a9000c01200b807a008819200c84da44c917a000800e45092be02286a61338ade2b9829608c9fa284ca13a06b80ce342805e02e809a845407f000800e002865e01e8022064802e00c84da44c917a1a9829a0a0a081002c08a01e8022064802e00c84da45092624af80122b6800a8b3a2d60288d0a376a07225d89928ae807e98ea2c5002c0aa0298012022807a008819200b8032136913245e914249892be000800e9b280b62da8c0a412800a17980c9002c00a8a7a2a6376a0721a981d667287fe67940cb07086fe2da8c0a41284ce3038c062b88ade2b98b662db8bea1de8fa284d9be61228e5209c90fe09590661958c7e35f89ee33a8cee35088965f7a30698ea31102dcb6a302904a02d9c562049c2502dc77600240ab02980122da8c0a412808a01e8022064802e00c84da45092be17480aa02d811a002cada) (packedGroup 6 0x1e1905e08087e91d1c1d21a5a9ed165d26a49b91ba463a3b29d984523ffa6fa01d830b3408309080d056080430b1ea87a6378830ab30420317e806a16e82fa4178746417820220e841a165877a1e396ce1849f665dd9f42b23926a49b928246e918e8ec91e21e9a7669beadd21ac83163c3ada67244613106a6968f6ad664ce845247886111e3ce5a0e58aa28f88206123878d165c7861654747080883a17d841a7af9ec2a2a932a46fa3b260187aa41c8ffe1ad8de2340a3151b2c1620a242fb01a85ba1d187861b2aa867ae9bbe0be9f5d1b2d04e1b2478fa0687961e3474741586cb1d186ca417a2651b2c6ca1d147970bc82eaabfab751b2c5f6106878631788365b384aa2f2905e1e586ca441926a4c187e611387e29be877a0c5879a3c39cf6a09483b20487f67b0483717d841a1e18bca4178796165877a1b2910649a9306113a9069be83162e78f0e1e683da3709fcd1e6de7a0be9b8d1b2e62a9aa9bf2a2a86ca6e247977d9a8b26f04793337805d1e3e68a19347471d19bbd1e2d66659aac511d1e8b27d847070569fa516ec06a16e8706b3f9eb91d0e0261c6473ba2facfe7b0470716e806aa2facfe4159ec116ed96e648806a16e905665d45bb1fd841a17e8fcaa2ca8c29a5a3dab5998761d7932a4cea766114977646f91e201d995a1ea8842295830706292c5092c41aa0c42033f28fbe7d9407b1ac980501ac5fa01a807a691820266b84360e5a35a2079a6612296ce09c9aa22959aba4159ac241790ee6af420369982025b39aba20090566b0a96ea54926a6a887e22568a7e69f42036ae81f650a94324158aa228c9ac26a8a96e68a926a10e905ea059abe3ecaafa3d49a7e0898dc2a7dad46080830501ec07a793807a01a824a17e443f39f83ad092c24a4159e55092d58255f843e6d69dfe16e96ce09288069a6aa764cd8b9e9dc9e12b23a5ea78d45bb2a8a8a110fc40e449824b4179e5107dc1f6258843e092ac1901ec06a16e8c5e01e87066efa7aa8d6881eb7296ce08982721c09ebab2587d274f470701e9dcd1c0ca567cf46df05385ad01ecc5e415905e01e86ca10d83969eaa35a207adca5b3822609c810e1b7843a1c08c6ea418a567ba963e003834e054ad5d1c0c43a043a35a5b3839610d90562f29282478977e1c0966e7d0800e295834eb57ac76053869a72447034a091e249aa6aa8d696ce9a688061bfe8621b8c7d209b46df09ca35a5b3905676e8a5631b9dd649aa6aa9a69dd11b2cc5e6f09b3e6f1a69a1de88063eca6424ca9336a9d875e8eca7722e79afa31b9b8e3718a3e48081622e3407b2f28c5e57395d26de9ec231684360e5a7aa8d6881eb7296ce089826a09c9ea22958c6e49a9282285977e39d9d8210e800e0d3ad5e03b814e0ab82a6711807a074a2c228d80151b1d216463a93a1a8cbdaa0c46777cf8dce4da46472a48162b61406f349806d16ec5fa01a86761a885ba12f90563dca83e3aa8eba191877a0438bca103a5c2200912298a92f6463926ab1784521138c6e20f829a0c58a3ea91875e5b383da0568b82b61ad4624c94be348a6b916ec80216e84231089f6116ee5c2448918e1b2843a1de840e4bd87d21b1a86220f84525b3875e0708a3204386de3718156a13a9f616e84f609446df723ad6a72446cb1039dd64499dd11a8d05e1f59dcd19dc40e1b286a219d46cb4179eb91b1e9f209b469f3708ee919ddec24499ebd197ce7628d463728e810d18bca928bd442399d9f5d0cec76a8b6406b31785fa18b865e18d8ba201a9e526919dfe0dfa9121d8ad0a49b92724a09146b4a9e56463a3b29f791e26d687f20f0884a79380ee691833a6f9840a11481c20a596ce095a9f50cece9e560957e2e183a20e7904a1af8bf23eb8c123f68fd65b38ffe9fd8e162219e1101ac5fa01a84360df8ba2317a91249ca7de0ce881e6f98b622e1842219d87620f080ee1a786c67d88fde12f8bd29e5ad261dd810e3aaa72280f8dbe9cc46c710d881e1ab9be51afc256a7d81f69fc46af37186621dd86a71c385c11a7c436317881e6f9839e0e88b862e08b621a98fde2f4a7963a7ad2604380ee7228cd604496ce1a79ef91a9c0ee59b96727248cd604496ce7c0869f095a60d19ddec292f9eb9108c39e0e88b822d8a91249ca7de49ba3b249aa6aa9a684227119ebab0b86632e18b621dd8dc63ea442357495ce0df8ba21d98cd60f096ce03b8112095a60e79e433b01a9ebe4b39f6692f9f5d01ac37e2e88662509942e69999aea418762200a7c249aa88a0f0a7ee98a806a1078422ad3833a02f9325198e91249aa62a9aa866219d869ea44926a98aa5c27b086a34159eb91a7dbc64159bbd19dd06e9a69b79198dbc29709ebd18dcc5e65c990219884362079be62e186366488c5e2018fb29a6a642a9d932a1d68b9e8ec920264d4663612992231784a661da5c2200840e3e99146448a62a1d7918e49a98a2114a90631b81c22e78a3e0a699369f996cd197d8e218ba91249aa6aa)) (q (packedGroup 5 0xb378fa9019c062019836665e8b92413a9064a091e249ba3b2463926a46e92723dc8cce30f8ace4f493ca642995e66196d610687f69d48fbe0b898069be82caa0c8ffe1ad87261ca83ae23092050d9d97a3dc8cce20a84b2a9f822665796d663a8a56b25827f1f498c9018c0660188901082c37e1d88f06a849e59018cf1a0188fde082406320a904e12c8f723158aea412806224c832a7969e2a5eb87624b2406312c832a2ba8062082c8fe796414b23f9e5d018cf7220a904a333810ea9c904e10da5bea9fad262d8866643f827e018814a0d987ee3bfa45e915a45217d820a91b88328eea45a4a48fa21e09162919853613ca65a33da596913414b3aa8eb23dca7221f486c21ba86da9cca45636f83c5019d05a244827a2b3858224e8b92a41926a49b928246e918e8ec91e2052990a10687f69d9aa2a9d488420cb875e3dc904e33399866578fbe1ea8ffe54c860e019414b1608b92413998663a8f729e58e7620984364f593ca4f493cea41926e8ec918e49a921649c8c3e2b38cce6f9995e0dd87d2632879a653814a07d993e0408a4e22ea0160188a1a4818bda2f5894e2548f6a1138ffa49683222bc908a02fa6c5250c7f623c493b160997924cc43696f84822db81b1160cb9a0ca89321608f1a79649373c69e5d24cc32a2e68582413832a2e69f6a1d8a76a0b49dda43ea7de46391da116884a18687d2752492f096a9250b4c32a2e6a76a43e918e8ec82d106ccc3a06c4913416891224ad87e103997a248c8029bd491341689033599bca23fc37e9364583160a91123ec762adf48f713b88f3601978e9d948e31da8106212888a0a848c713b87721268022055812ea658342a6a48b310387faa7b48ab106a439229c82642048a31d89145052ca9610d9be607d8b622e0814a0404897b429f59221ed0a7d6acfe795487f2969ef916edbba16e9f5521ed3369dcac790cdc3364ca44d7135aa2921dca467d44853089a62aa4d484707582f920ec1d6436479b8ec918eb68478f106a8fd1c0df0299d9efd16ee6767d645974199f610bee186a8a40bb3ef80b9036ce1603642030a68c6d01ac2fa16e806a08085967ae878e90b96ce74f8bce1c08b391e3c79a20d9dcd165c20201a82fa16e83aa10685fa17d9eba1fd878e20e96ce4139f5e3ef8bce1c0859631b483b0bea42e16e48375979662b14478f1e3879b5b39f621fd87973f286111e3c396081848e48b82560ba847a0b78a7a10b810e840a815080c06a) (packedGroup 0 0x18d05a018806624a43673dc8bc2)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,14524141822477),(2,22726396040),(3,1792708578486483756164),(4,15485007856172),(6,4439649723683000487),(7,4440873402420264),(8,7929150826686609),(10,22859012653),(11,1102362877613788389780614),(12,7520850327876418074),(24,8988527980479005),(26,14581570246685),(27,16935783854245),(28,1201809906262152802814100),(30,11060210415728157),(31,523173590245163783388996234),(32,145115121196083014019288929286),(34,4402315050629652),(40,66975412),(41,34291644480),(42,6676411601433),(44,16039071025805),(45,66879516),(46,4405481256820795),(48,8672153878751913),(49,25146196012),(50,34274312250),(51,2318964994202813084697),(52,11911329536525),(54,11910509778445),(56,2309849960702234670221),(57,4440872849528330),(58,936820947927089672688772),(63,62487715),(67,105667),(69,8605519329804),(70,12404565781003802),(71,2180901626781025507372),(73,3257979341423171637782),(76,3844293517493483153),(82,1192105744066240861190681),(87,8494304110138001),(89,4405478972208652),(92,8315216177731629),(96,8178263236100744),(97,15486217433748),(99,2282486371669034747034),(100,6674528890911),(108,610481413135458117142787215),(110,27702433451),(118,1750180693628166670),(120,3897490083562465413),(121,12814616110336556),(122,4257883677061574701),(123,8386961192075374),(125,27563729547),(128,24202287784461),(130,4331349734871808537),(131,600638048732567581713),(133,7572182309449),(136,26746517739018),(140,1173121188926600204),(142,15122493848470078),(143,4477018226064432),(144,16240656586797),(146,19524262050321),(147,10947106513543),(155,33868019756),(157,1533514712232505878),(159,8457124176746520),(161,55860042257),(162,7892933513650312),(167,1750392826890819592),(172,3844293034712306822),(174,4476812073672769),(175,775055145856229677771012625),(177,1021962346333935389979281),(178,7453325250130387994),(179,4257496648974148233),(180,4405479640152601),(181,8177026274239112),(184,3418941756815889),(187,14315164081285),(189,7894103760632360),(190,17061132812),(192,2346777642204577938970),(193,1370821281263393284),(194,101976297638287720148691076494928388),(199,471104476096496683351322927117),(205,13484212781605917),(206,21998968525337),(207,8744176234555),(215,28642215576),(217,2356363770353541542050),(218,1552377181876330183709),(220,30252809873),(233,8670640299916440),(235,553570310213950513895458),(239,32805067460),(246,7084723748284561),(247,8354738748100776),(248,8813030826407605),(250,13837351069831),(253,15483263068296),(264,4584540204325420573),(271,157501813006573765789535983650),(272,17414667204255),(274,9998206727889413),(281,51144566796),(282,24275037994510),(296,4475987437854222),(301,7506939974070920),(302,8175441031544873),(303,66965179),(304,605607949588511994378015906),(309,8735300532748),(310,17053792788),(311,25543127697),(312,3417908137176081),(313,74776095),(321,23129574037),(322,2069752853249592161297),(323,4474264337791513),(324,16239850231853),(325,16240656597037),(328,3501489495608206468),(332,28501427861),(335,8493685769052814),(336,6485353951203369),(338,8918855859934362),(340,896255068865249950230),(341,14680278366460442),(342,17349448422060),(343,16662522611874),(345,32397664910),(346,8495469510561816),(347,15967658264617),(348,63276689),(349,62496963),(350,15209858668683),(356,8422144490937478),(357,17485001718868),(359,8493755156741774),(360,4583550912850590760),(361,2960719208271909),(362,17078474783),(365,4187095888103035525),(366,2347284021674611091485),(371,212109208294624868346790418848780),(374,211985375533634383664184807398412),(377,775055671770554898792871453),(380,1173623467159645078553),(382,28507678796),(384,16589229732497),(385,8740409729049),(386,19522378803217),(388,1173569422657908914705),(391,7084727512421017),(395,8495820638098089),(397,16382399448718),(399,600877019727417493431305),(401,8493548195893913),(407,13081844730991),(408,16799946330775),(413,2217435673513888622670),(423,16593399685321),(424,19526409533969),(425,8636138823963272),(427,16585731681928),(431,1139984614143264874107014),(433,1973037519944331799306766),(434,7895134685702288),(436,1750392833345876016),(439,6485560379126405),(440,17342454364204),(447,2956025272150383688721),(448,2347283598627573874205),(449,4331669437093847689),(462,8951412080801305),(464,199323773088992492385082152613402),(465,2291250840744977),(482,2328115185089731950676),(483,19526681647645),(484,8281678651395204),(485,2291245969899797009),(486,28672819223069),(488,7984500718105),(525,4330927188764598868),(526,3418181942387214),(529,8737723791889),(531,34157486177),(532,28400345168409),(539,7612489329551881),(540,302784979042825958668654626),(541,4331351521448205901),(542,51430857233),(543,4330928486095037005),(545,2346779194512741794329),(546,164625),(549,2346779190316961399321),(550,28667445787161),(552,8732293657),(553,8987433185910926),(554,4474697431564),(556,2291045085493772),(559,45801072667),(561,2078759881885706957457),(563,1140086415131029002601622),(565,60140237),(566,2226677025043123094682),(568,1172627573835045900),(571,75285072),(572,920269068741426692010571293),(573,471177763195610786000874796573),(574,6056054370836),(575,6677214804505),(577,471210861522741014986928458773),(584,6677214805530),(587,14252498304657),(588,312566483525354555562919805087),(589,1192105744066999461624345),(592,920269068741426692011357725),(628,14041632284717),(663,8458012545292864),(684,3681987592164810816),(703,23380213643801),(704,6056050700820),(707,1750498319348808218),(709,5439181568529),(711,11704364767277),(716,7444246647711504922),(717,59082304),(719,3897490083562465425),(720,6380282543944328),(732,4295746193206367394),(755,34279866009),(756,34279866010),(767,17281662946454),(773,25140739729),(778,11634166278289),(811,19253275406865),(818,5142034712976464396),(819,34290114207),(821,19254483366417),(857,5849887816217),(865,4401999622938372229),(868,4473710823355409),(898,4264775920660),(899,59082385),(911,4475983138158128),(912,4367980190405057186),(914,1021879155278530267390084),(916,4511354096107732634),(930,7614484749306516),(957,4124415236516356),(961,2994733600485910),(966,5849895156249),(994,14872049166469),(995,11839114910345),(1027,22076023144991),(1031,8329640468),(1038,19522379332113),(1056,7894381188948110),(1060,8736113980976),(1066,10033596720490504),(1072,4405478972209681),(1078,3418181939239948),(1095,5300132002321),(1109,16807654943),(1149,6676131623953),(1151,7982884862489),(1155,8174410239394457),(1173,2272956331818542517910),(1182,739295614444095414798),(1185,31186834083),(1190,9856644067895313),(1194,4477018229735953),(1195,7473476685623465),(1203,17071112729),(1211,30244100124),(1216,1053377639821183832098),(1218,1145809835511992583202),(1231,15418303258766),(1234,23376048437785),(1239,2291251243923982),(1254,1182624516678668299574857),(1288,32263436372),(1314,17415606728351),(1344,51067025979),(1348,421199966289590775269923764761),(1356,4299170210683418),(1374,2111703145736328714),(1394,6677214819871),(1416,26205005852),(1425,22724555409),(1426,9857682924386841),(1427,17480952641620),(1459,28491950096),(1465,28398218412575),(1480,2236278240399749106850),(1490,6677617474608),(1501,32400841375),(1513,4060078514257870489),(1521,15490927663776),(1537,11056491107476509),(1538,4477021053025305),(1570,30244141100),(1574,11016497345169),(1667,1792258148154464603268),(1722,30248091281),(1731,4403972907420982416),(1738,34002196508),(1785,7894377429545110),(1787,28642218677),(1794,23117977628),(1854,8735709744159),(1855,26213905947),(1860,47394339340),(1879,4584114269460921887),(1979,687956104534709437414512648),(2039,13389594532788748),(2047,12871922950798),(2050,30254918292),(2078,30253334161),(2127,4602095831371297930),(2140,11547633910583816),(2145,74776123),(2149,4475987439157791),(2196,4476538942946329),(2220,2347284797938710180009),(2253,11686650724760081),(2255,16796192172697),(2262,25140474513),(2263,28642208409),(2264,17209448298143),(2271,6676131620881),(2274,28639849113),(2275,34276720281),(2278,8494098489643693),(2283,59082268),(2294,17071120443),(2296,16588959996561),(2299,1317023412390209553),(2315,34267280017),(2316,6677213231641),(2320,4602484093718705294),(2334,7084724690170513),(2341,13837352645265),(2344,24271011459604),(2346,10252241353233),(2349,28667437920780),(2351,34288793247),(2354,47412214380),(2459,4439367835569164935),(2462,17548607042193),(2472,2201175560589974042),(2478,4223477350927264418),(2481,6676411615240),(2513,8743764377117),(2522,19253281698324),(2543,4477013928721949),(2557,9856648229432337),(2636,11016496290955),(2654,4474266358397465),(2657,8744176234561),(2704,13378667725228565),(2773,1792762621681474276484),(2818,4471511800099857),(2836,6838228195553937),(2843,8315973302561420),(2845,396799489662235640290693095950),(2853,1750215878000255502),(2855,3418181946581518),(2856,6677214019101),(2857,7508385767961233),(2858,984109663875323186975876),(2859,4472886189634068),(2860,42966742553),(2871,2356399801350524337314),(2875,17077666329),(2876,12459740310676),(2877,16937793180313),(2878,17062721049),(2879,13036189209),(2880,62473870),(2881,310071218169265385156247110810),(2882,17078452761),(2884,42966736921),(2887,8457052347465246),(2888,8455813517566509),(2889,17205419656858),(2890,6674529677337),(2891,32808217109),(2893,24335430291),(2895,8318177032639689),(2897,15970888682632),(2899,29583829657),(2902,25140474510),(2903,12458799999112),(2904,51064929917),(2905,19602128552510),(2906,4477018226048541),(2908,1154290462286006700283014),(2911,11757019067589134),(2912,17556268478633),(2914,38156909068),(2915,5124689035529304588),(2916,28642208404),(2917,4186954943790682822),(2918,28642208277),(2919,8601029220346516),(2922,4401999622267283507),(2923,4475089776818713),(2925,32261045791),(2926,11635106589832),(2927,11759150042456590),(2928,595841864647958121852769412),(2929,4902700979855825932),(2932,21998972981777)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x5a6ac5277a4beb53b9bce29fe8ba96a436329f83620048bea66180120d88a7e2fa8c0e106a8f21ff8fcaa5e8b76441910e21591ba9aa92321ea87a61ec8dee3bc8b9a40a8f625444c0f004836229f9e662facbbab42990a1068fb23118ace99da69a61f932a81e8496491995e2a7894a653493b46391be24e4a9779b8f1a6634a7f004800279a854f3c699890d8c0121538a7e052c36296a926a49ba6aa463814aa2a990d052e8f20524a7f0008a7d0c7c31e5d24a7f3ec8a7e2018a95153c002004820a662453b13284c616b411f5918bca1deac52925a9a63308cd213184ce337a0da3978dd2090811d004cb8e31080022fa9f763838f66201849aac28c0e103a96e975910639d968e7cc9de6a3f877a10e801217788c6728875e9e69cfa146853a1538682920a3660258251310cbea2e399863598c0f6ba9bd5301cb9a5924bff20182d26204beb2e38bea99d8bfeac29aea6d19ba29a6932a1e687d20044bff99d9aeab42987d2feed0a6194beb2e380022fa8bfa008ddea1de900a45183161d780227294bfb6ba9bd92fadaea0009bda35999892e3c00241a4b5b3f195112d3df722e4a5aa49a927298aa7de970964a6f7a35a6634b3b3d9ab892c9c40e2c9880a9bd91267774b272489de12c1c40e2488802b1399812bed87a621a9866204adf2b198f263b98e62b2c806ad44ac71d882d2a8488067784aa74ba998d0b4c32a2e688f9019c2d20198b9a65f40670b49f7265f880601942d33ec99820b48ff247f4a972e4aa769b687626624a7f7dbacee65e4a7b10d881e6f94a6f9808ffa4c6a77248ea5aa2bf9981222c88aa194a6b96a926e8ec920a27ba37e8cd8bdea904a2b1d79145287c842475a3b247491ba3efa12e1ea8ffe3c58de29914a0b13b8a03448870746391be1c149fb1a3a89527cc802103874527bca62075909d279c0ee0a749df2e49749273c75e21241e30d381e1270cd9a9cb49bfa14a3864d249bb20a89baa9c810e14849bb20a8cce09c8b8612149379e588262e1a969240c82610d87cd23dc0420e494f1183c75e9b6400341580010d8c93665f432f1d8875e62440571d798a500dc4d200d805613183621c6429b2e48b9a61e40670ca88f9000d05a00040633ae810e9cc400301888f618380660008929019c8f6018860e0008b92019829a0cba90649a928298a91e22108743970ad1d0cbc69a1a5904e1dea90649a926e98a91ba463a3b20c1e5c26f59b266d89b0213b89410a6d72657297ad019d04e1de8bca019400300097962e4904ea41928247887e620a8f72028904a315843642086661f3895a0a68906212429b1a69c19023c316070802f3858741000c08e1dea38e2e48bca0c18bce8e383962e48c3e2f28f722b3a90649a92824788002210884a1fd87361cc875e5649e3e70c924226e88ba3ac8eaa786a722b3d400349b918e49a921646e882a2f3877a8e383962f28f72315869a1a5832e106a766a8a87f60c5829a00082820ff8b8a99b890241280fe00b8fae3f6a7221ea81b6171867d240c8b639d8eb228688deaee9c7d0cbc82a1dea38e2f28f725649c322409cdd0c1c82a2f3839610d8fde420843ab49800e089834ea4183fe4a087d20538152478977eaf19ef2b1d408f2e4904e607a9064a091e249b918e49a91ba2b38bce5fe808e5eb841a9d9aa2a1fda7523ef832e210875e1eaa6a20c1408f20a9376413877a8e383962f28f7210d8fde9e5908210e84be0038eaa199834e9c887ce0ff8faa1f486e6023855a090977126ec82a3dc904a2ff88b621288421cd8732490460f23d80621839dd91c1e3b223c460f413877a2629bca1838705262d8122629e5a1fd882a413877a59d967a2f28f72263a57a1d787ea2409c95263c82a1de967659e8bca3dc869a1a59c967528903263904a3f68fd6240498f2f383961de8bca3dc8c563ac8eaa9c88902b3d8ae24958b8a2d08136237498b20a8396413877a59d967a2f28f7210d8fde9e5908210e84be0038eaa199a7220d387ce3eaad5e1f486e6156808e0909d49260c75e705495b19c83962f2877eb0a8b8a0378dce897493b8ec894100bcf724128bfe3028c563ea836600b49032de97223ea852a9c848f701888f6240a42e24acb92244e90649aa62a9709b45241c75e7064903018a42e240904e2e48c3e09ea90649a926e4a0918e8ec91e246ea62a2b3a5c26f59b623efaa2a10687f6210924a1ea8ffe0c7c5fe0c74903413877a2f2a67a019cb923dca83e12f8e763ae8eaaa41810e49a926e49ca62a485918e8eca8de97094966f59bae9c8a03e3eaa7323608dba6e48a4e80588ba2f6806523dc062776a42e6f2860e413877a90b9bca1c1df6a79687fa97091461d791221fa9c961b0d18e46fa3b223d460f3dca83e12f8eaa776967659e8bca3dc877a9c8a03e3ea91461d78b7a72544bb12396460e58bca1dea84ab3ca9a63308cd213284c60c5870612ea76652c4583b4d8156b6ea9960e6a9a90f1c2f66c14067241844d) (packedGroup 6 0x10d8c5a20182761678bfe04987fa15398ae183997d153cb862d8a6029f282db3c3ac39049cf663118b820dd8b622b3815e198993a3c3a60265f9962650812696a42772018f662db83762ba8a3e2ab8a8a2a88ed60b6993a30e868a1a1851a06e8c1e3eba696a31932e9f791aa30187521ab8055019c066207908209c822629e87d20dd854e09d876266096de65981da634454f0dd88fe1988f0e47f96de1a598d1019ca7a0e7881e10d8c5a2d382561ec859e1f48376153806618288fe09d40672e08b6205786623c38a6e22fabe601948ff18288b2a84ab1a63448b3754868e72747fb3b3abf5153c376153a58209d871e182a5761bb866109dc84a09d91de660a77296a460b1d8875e62c454f2e083762d88ace153876220c875e660996662ca2be2e4a906057866249c99461bb88ba961872a481454f1598376153868e1828dc619887764a18f423ca804e1c3868617085eaaa347b32db8aea2a28aa23b58c3a1a1840706e8405182d8b231a9c9d153d8d231a9d51096c25a7ff420b0c5acf107fc04a08440130049062004800207f820a77a854e1fe9dd9153c7da776a5aa4a091e2201a862731420b08287d6153a5aa49a92829aa91e2201a8aaa1887de737454f1f59e5a10687fe1d187de752420b1f59f6e79aa5aa49b918e09287de75641ff004800208281fe153892a776454f07f860a1ec854e1fee5aa49aa6aaa2a9d69153c54e60447b38d6979507fc60a1f581fe1ec8b9296a926a9aaa8aaaaa9b611ecdbca53b9e5907fc7b22e4a5aa49a926e9aa918e07fa8aa5eb47b3604967a59dac51082c00218287b208287fa63a832ab2b9b451feca7a0dd8ac663a47b3000801218287d6082c20a65e8a7e642460b7db9822182a5aa49aa62a77a8bca5a696a21dea84a9709bd9182df6e96a92729f78c0666245e76cbab36754454f2ba8396137848e09587f211e842e759854e1d6883e474a6aaa2a9de1153c48e0e58bca0b183fa00e836d12ed586562ac510e0d81a5a1968a7fc9bd107fc0062f2839612e84de095885e218810e07f87f228b8a3a3d68a3e39d89250b4c25e2f2815a8238a826fe8dba2598eb69ae422b0df87620b48f06a848806798414f2c19bd223f9885004c012053981e18280022e39e667dd87feb3e998608a9ca21a6909108ade667dd822a53b9bd508ad68e5a48c8e779414f000860a86d8b8e004854e1ec841a05387fe08a874608da69ab18a642aa9932a4cd869a1d6918e46fa3b247e830508dc7fe2ee8396124a69a08bd32a4ce918e47885e508ac7fe5e58b764de937632381865d483161d78b39053c7b260896965a7841a2b3893a0539bda31287fa4d7ac5a22c884208b823608a838207581ce47491d60098a228ec82ca255414f24e84920539ca61fdadd23259de924ec69a1a59ca6756877e5a696a277a84ee3239bda970893a44847b379a959a564a69a99d9d6a4ca9b62061918e0e584920c5834e0d086c311390fe1028479153c002182a1b60048ace326841a1538c461ff8c9e1d186c21a68e3e210a9ee84b91d247581d63c491ba9aa924a8ec87b203e8856379ac323d883ad1b0c002004860a326854e1ff8c9e106874686d87feb42a69a99098ea63298aa4ca875a1b04c9fb4296d5326de6ab429909325d1d6a368185323c396124a996b6ead3604d9a0d322e932017414f0e5877eb6ea6f205381360c58c8e322ad3675c4c8f9d9918e475a781322d5b256b9a0d182cb8e00480021828c8a779981e7dd975e3239bd5324c96e3844c8f103a8ca448918ea0c86e1322c60a2e380120008c8e322975eaa94c8b00080122e3860a3238c8a5d7a676b1886961f49b25323ddea322975e6f6a5c2448918e40e8afd322d8225d78b7799d9725182cb8e00480022dd9f76661981e0ca88063d98c060df8d661d890f643e9bd6469a6aa463ac7e182851aa1b903639d881e28d4b5b3118ace0df8b9a3d98c0643d92422018762469ac7e35691fe1d28ef243e8d9a9aa8b5a9a54c0f4748bde6f84bff20182d1182c60a6224b7700480022ddad0a09fc8069a696d663a933a478a86209f4b776089dea662832a30190fa463845a0748aff1f49d5922fcb7622f8afd160e5aa49b8d9a2e4a39e4c2a7b914cc272b5643630e5843a4dc936e990ad5a43f875e078974d0a6c8062ff840e359a6f665f4023b42a6760a68af9004c00200483622e380221268e0e14c882e84d85823039e661f9877a93f94ee310c75e6c14c0f1df81561f987ea14e88c5160e13620b9bde402831677ba9e61de9caa1d7a4fd14cc11e77942c70e58bca9bc85320b1a879047e07a126ab0a383ac5233484ca337811e3afad01008c02200080120d88b8e16087fe303849a383882e1f987ea1dea4fe99d875e52588c66c04583303849a383882e84d87e61fa877a93fa67651c875e1609ae5008c00200483622e38c0e0089bd9303ce0e5918c0e3eca69a990932a3108905320cfb25919c32318c75e9904c4346384b9303ce0e)) (q (packedGroup 6 0x839e5e5a0967eb1498161ff8fca1068746a2aa64209b932a1d7918e726a766a8aaa4e0c581c27ca8e5a022420f01e822a0a5a1861ff841a1d1a766a8a844a07183221ff841a3ec8c462b38f66a2aa6029f2932a4cb8f123c58aee1d791be8ec924653094ca1eaac3237b820d0a5c7fe1de8bca3718296441911a9aa931e23f42971de82831ffa8aa4ca823346fa3b21ab422b09e877a0e58bca56295863d98806980a69a9f2ac623c3932a4cb875e1a5918e8eca8de46a9c2e736ac3237181e213b8e163ea85c216c8f6e03b81621469e162e5822a1c6808a1ac86d60708756012845a2d182122bc890a5dd850908ac3960c583420f586c101ec07a1de8232a2aa7ca4ca875e46391be8ec974e08a894108ce18607e407b12e97a9007c0660d88012000801e01e9e6e10696a62f2877a5aaa84a60989ee7ce87f62e497767d38a56319909e49b81c2074918e09ba76639683160229caa1d7869a1b4408b1de83962f28dc607884ee9bf864e16c85e21958652a60407b2e4a90649b918e01980022b3808a07e807a2e4a9064a091e249ba3b2463926a46e927230f8ace2329c3a53794e6880841a092a766a8aa6fa9d487f66018ffe1ea82ca11283220718f123c5872a083e11a1d4916107ec396123825611ea856b3c408b2e480661de83962f280120008ace5918dc6078807a4a1808a089827204381fa43f408b01980122b380022e49646022807907ecb92a41926a46e839610b83420c4abba1ac81fa1fd980507ecb92a4192825df91e249ba3b2463926a4859e467888a560a5ac75022c3962f281e22e4a90649b918e07e87f656b808907ecdc62e4a9064a091e249b918e1de8396a18820e11381faa77420f2e4974a9b6a90649ba3b2482918e49a921646e877a0e58aea0c5ad5eaee80ee083aa2a9be894260182822bca68a1628722912420f788820e791977678c81d627b886a854420f0a5a6c60a08af27f741fb9d9a37e1169ce678c81c213b8e5a16c8117194864d022c3961fc87f6971848a56cab56102a81e9bf407ba41926e8ec918e49a91ba30f97b61068fbea8a87f61ea924a0c78ffd007c3620009f727988002019968a5a1ac52606841a1fd801e727875e1a6820e08c81d60718a1d007c002019968a5a1ac526068fbe0e58bca0048536078807a089827243f9f4a10b83420c4ad5eaee86b203b9f0602298062e588ba29491c247191baa37921e4c1890a243adbe2bc8d4a007900101ec3962f281e2371968a5a1ac52606841a1de874675484ee16c85c2149852a05892d67c1866e1948b9607e97767cb81d6a9397ee04591060c58f0e46e807a1c641fb106ac521de83962f28c5a1608f6e390864e3ba81c22ae845207e910601791ba10b834201e8311160cfaa4958f423ca8e422dc4363183806600480020d8892a2268aca5e68066b568532089a5aa4a091e249aa6aa48580660e58bca3d988069a5add240c954e77095462f58fc63f09c1e39fab061df8582768831636d489b5e49dde24e8806226493bb568532089877e3718bca2baa6029a6ac6254d9dbe54f8f0e3c4932a4cc86963eaa3b24878b7eb0c843e7668162191a5ba4abad4510fca5222ea93ab6fa2fe253843d24adde25e79dee2e4a9064a091e224a88ca708492b2f28dc61df8b92a4192825df91e249ba3b2463926a4858396b5685320899dc62958a6a0af9db67338e5a0879da6a4e82962f6a81eb1d421f058821e18b4297295a93a2f68bd6427844e3fe82960e0caf29b14363183806600480020e085320d84927201a9ee303884123fc0fa9fa90710d8c10e15187d20d8a5aa49a92829aa91e29a6826e201a86227e97550d8c81e1de83626059c9aaf1875e201a5790d8cbca3ec8362af1ac610e0c5320e041db08987d207648cb1d7a8410e0c10e10e8396316845eb56822609a82621f483822e48546076e9064a091e2076875e212869aaf241db5d685d20769c81151c43a1de84360e58bca37181e24a1800d0e0c226043877a2f283825a19f4a754805e0748696078834e727ad5e1d780ee0548096836a01a0a89f068fea2c24348b96294a402a378546631489b9f2ab52260460f8d68065052cfb23184067004906601941273708bc22f94067019905e00440670008066049889a1838149226d8f27788b92a41926e2269d711ecc1c2a2b412700080660494753009928e0e388ca4814127049814a2018fb2b42a69a990932a4cd875a46391be8eca77296a990601586af23c822b13b87e9049ca9608a9912660841a3ef87f62e4a9069b6974a49a926e1d6860a46e918e8ec87aaa8a88f217f84ee63440670198002049860e55395462d698ed183c1262018f66b428ade6398b2e9eb41272b7837e63c4067000801229e8066049860d19fcdc63b38db23678f9286380fe988867e0f8a681183c7d22018bfe18396da09b997e1a589dd183ec629f2854e1d78dc6af196b5049c12601942db1e882daa84427737187f9049c2563058a7a0e8881e) (packedGroup 6 0x1ca87c2077879a116a92e0c5884a2c6875a3488fa91f0c5d21da9d2ea7f82160c58586743472bb449d221a39c691c8e67a1b4cf4680f8f729e58fde10d8826b498bb21f480627c980c21bf997e01586d11bfc7627da86d37259d4a183c68e163c79aada45872238b1906ec0a2000858606ea42e65bacfe79345870009f5106ec60e30e81a73dca7963f7882699e843631682562f48eb229ea5c62d88b6e307a13e06e81a61fb89021b38efe19e8cba006864e16385863ea460f3dca79620984363f7ad2630ea36299e8c5a0958bd23ac8a7a3aa8b622db83a29c88c1e80f81ba01889021b68faa36fa18e19e40a30dc8002028905e25d905614286d228c860e8d787e5183c60e03fdde203f98f1183ed923d183169e1860e191991265999469d9a606abe460f18399811b4cbb21ab46c3370a7591abcc2e09581f62078566a5aa5c60e884f6017a6b61af44f713284ce19e40a300080a213da42e25d850a2f28fee593ac4a12397320d18316137989a1fc840a7db844e46391d649b883ea41875a2e786a75869ff113de42e41a40a300080a213d8976413850a5ccac4a66283161838647928a911183c3167989f062e985e71fd88f913dcc3625d904e1428f365cc82ff2ec87d6aa882fe29e42b3a44a9062e79945028c4f6028998a13d80a200089761429f6e2e8a91249ca7de9da8316b6480ffb3f9d71028c7ea18380a230684321f98f7220a904a235ac26043ad9217984ce9cc86ea3cc40a3b09810e20a8f720959be60e8864641280fe1a180a217882b1191c82a6f983a230b8ada316903e30789621f9ac26043ad9217984cea0a460f25d800212e45e72ec8ada20aac263dc8256b648f460d6a78619e858b0438c5a132810249544f700084f641a45830c5ad923e29556017450b01a9f5913dca7a2e0892e043839e0e8881e07d825610d89763f78936b49805e08b84bb01a9f5108bc89e9ce83bd004c86600440eb21b82a1008e3b2b58401f0c59009004c9462784003004906603a8002004801e008905e2c9822d0b2c15a2abad4508bc22e4179b4908bcaca6d040230049066008801e00082ca84d80ea004822e417840e2faa6f6797422f99d80e9008c01e0b280ea00480224178bea6d9402300782ca03a8fee13d8fee0b2801e000882e12ea13612a87ea17d802203a8bca004853637184ee944a48633f87c245092623658f669a6854e2e5a7ae08b9b5d12ec0ea3fb801e0b2802200484ba13dc14a0f144bb0a687e90b2c01241982c9122edd271b42cb03a801200780220b2905e122a6769e9981627c86e1122e6769e9836f103a5c240291220c5918e114905e5a0967e10e877a451875e7268dc6055829a170a6fe09b84f6077805e07d9f290a6c77a37182990b2c2c696a9282478926e463926a9aa905e0db88069b682ca3c3a6121bf97290dbc2c696a926e463926a9aa905e1de88069b682ca3c38f929848c4205586a50b2d05e9a6a696310a86e19883160b242c741788066f3a9d6980a7ca1d7932ab188f0e6bf918e8ec86620b2ac320c5845a18687d26c840eb007801200080ea419905e0b140eb004905e004906603a43135fcadd271c40eb000801200780220c480ea84daca203aa1361de9e627dc836b97091228ec91be463913623c875e1fa84ee0bd4313008877a000801200780ea6f79bd20009b6a3efa5aa49ba3b23ff918ea8a926a46e8b9284da6da5d288f21d7861a0da84ee6cb40eb41780ea1de90660b1cb266d340eb03a82c64198b250b1d06603a840e0b189227dc42c703a82c6acd83110c7c2260dda5dd0c4ca2a72742c7103a5c240291220c5918e8ec84520b286623c390060b1ac5d0b2cbca2cf84aab3c40eb6f79b4e41980e90a6c15630040eb6f48b922b3829a0c7974a1d79b0a371a9064a091e249ba3b2463843a2f282ca3c386623ea81e22df831252a94a6a18879a5cb80ea6ea431f1d79b0a6f4a90649b926a30f87321cd92420db831d0fecf763db8e410dbc8b61919b9a22ea32e6ed429b6f48b92a419282478884a0a69b0a0d8c68e0c4429b6f48b92a419282478884a49ba3b246382ca3c3829a0c7dbaa1e683131f49b2d0b2cffa4018bde11482c71f4861a179429b3719bd22e4a9064a091e210e94aa5298bca3ea86622df81e21f485e6844972e03ac1f609480e90a5ed0a6f34023004905e008428328a98ad08ac75e617414f1038802182a2e5008c002004801e0538012007906600080220a6414f419814d007c012417801d083c55e218a95e043414312383962f283faa6981420db805a0b1401f00490660d8801e1f941634caa699019d18e0a0401f00783620198012083a5aa49aa6aa08a8296a2a95a6567a5aa4a091e249ca8de49b920a49aa6aa019877a0048aea3d988069a59032b74a8622f58fc63f09c3609b8dc613b85c203b816278782ca79097765f89e2e075a5a10b2e17239f93029b142972b2820d08ac20e96a926a9aa877a2f28acaa2a97b256a95a2a12420f))) (q (q (packedGroup 6 0x201902205285a11bdd8ee201aa761538b9e37398dd0bfc0d23d18bb2408881e29e8b860e886e20bf875a1d78faa4e486f50bfc8063d98a7a0e8883e992a7ca4758bde4f693de46384520bf87d265481de09b463f18fa35a639463f40880d265fa7ca01586e229e41fb000800a07e8789181e91249ca7de49aa6aa4698ba23d988061d8837e1818646b1fa696894874a0f0831a18f478b4b387891e4cbf6102ab491e2c07e08c97321e0c3161cac8061c8c7620504233b42acfa79740fb40887761bf8f5a03e932a46382311bfc7763d18bb28ac41fb00292ce07e46f719f90691b8cf46198906907ec00200281fa1b3807d050eb4605044670778466a3d46cf3d988061d8ad0aae283165cc9ddd07ec00207e80090bfe78e07da82907ec07e3d988061d8ad0ab3b883eae28bde4758316463ad925cc84527ca81de1b84143992883e2d28b2aa1a407f0bf86ce1bd88063d981fa6388bca0e5848e626814248b842e1d6a8c2ae2957e560831601f41fb01a88061a9848e07e877a463ad6691e926e3f29e122e7a9051a9d9028f6a8c22968a461d786a51bdc6ce596965665aac5277246cf2018762b4a82feb3e9e490bfc6ce0bfa35a63846cf0bf8762201a76e77242ff1f582fe10d858e0d9857e65c43670529c1259198e10bfc58e0bf878a65c42ff201836617e90223ec82fe9a6814ab59aa764ca93362e7a3b29dc8ffe31b8992291845a0c586a60e5848eb3c46a765698a248d9935165c83665b458fb4292ce7d5457f12398990d9c97601a83667d585674179f510d9c97601a902277282ff595965ab1480a32259969002c00a02890626ba87e5028c0a2002905a0bf90661258c2235da07a0438bba3d180d29898baa33083160d6a90e1fc998a23e8ba67c242ff000800a02fd05a165400b000800a02f8fee59382fe0d98bb25cc831614f8346123989a137840a1fc844e46391d649b883ea41875a2e7a47a1a9425b0e5848e48b8c5a10d8fd2096824e307879225c453f5cc8316191905e66243673fb964e59b8366b149dd50d9d9760d9873a79543671f59dd50bfdf5a8e097320c599820889e629d9918e0b3d1d6b2c42235cc8f3630c82fd057ca5a9c340bf00280a200080be05787e6002800202880be057836608880d20ed8f460b3853e30f9912663841a3ef87f618285639d4aa3247591e22c8918e8ec8be299caa2914fcbb219183169e28bf614f9be61fc860ab4a453fa44928247883761d8acfe2129c3a1a3a91249ca7de2e88256159acfe1d895ae70e9ce6b4a83c21fc80ee044a9762ab9e210b3c0d23d18bb237187761988faa8b282b249b918e11183160b34447191a76664442cf095a78a2c68bf6ac8a6926f9847a34b85b217087ea19482cd088c0a200280be000815e0d980d20ed9f7279899821068fbeaa280021fd87629d491d247591ba463a3b21e987aaa8aa6fa3ff86b60628e223c782224b743b77cb9e32b3f99550d9df6659c966eb14888665d415f0d99dd68d6815d085d27631b415f7789db677b8bb2095881e29e856613d8b822e183a2111815e1e083b63c98f3e013868617787ed057c15e0ac994649b879a634a5ee39d8ea20859965111e91249b879a73385de1a1867a85a815e7339da697b8e763a8821677143b72ec87fa3ea43670d98f4603483b611180d23d18bb2095881e29e83762e08b860e886621f482763ea875a14f998e62c860e634453fa448ba24bf926e49c92820c5a7de478a78a2c683c22128bee999853e158879a1a39ca9158c5d274d857e1588112291a55a2ab9d15111d956a4487624a091e229e87d2212866274a868e71c43b77dc9f2e660876229e87d21989d5222c858d0d9c50a7d996727d6966eb149976a44926e1e681bb1f49d4502fd06a002d04e415800a02881ba02f87e5069ecfe75a40d30e5848e0d5acf102fcf72333810e20aa42e3d180be65e994e642998665793ce10687f63ef8a4654c8c6e2c8a2b649aaa322ad8b321d68e760d940bf3dc8cce20a8f462ec80d2a448ba249a926e49c9216482a7de06987620df8646b3f83c20c583260c6958e5659e6678fa78a2c6894a2918bf2219899e412899a072844639d8e1a388aa5a0ed8b3202f88c23eda93d069ecfe78a40d37c99e5a7da9f461d8841a1fd8fbe20faa8a47491d675291ba9b8918e8ec87aa8a0aa2a3ff85c61bd80d1002c1ba02887221b3a67a3dc88262ec8ada316825629e84be069800a006994e661ab6620b46cf1b3a91249b8f72209a67a2ec8ada316825629e84be069800a0069db2779879aad99cc51b3cada2ec9f263dc882699e8c5a0958a7a12f81a6002801aad986fd002cfde10d8826b498f729e58cce043a73a0e88256971800a19689021fb86ce07c8cba15e864e13c8101002c2569718bb219e85de17aaa8e040800a48aa5f51c8c7223d1a03e3dca79639d8fde10d8826b49a67a2ec87d23338062030872a653998620bd8ca62a879a1a391d6273472b2eca91249b928246391e2) (packedGroup 6 0x9b5ac79047c06a075ac7a49b918ea8a9e4d01fc0024159f5100cc00a000807e0478031066ed26979411f41782220e597320d18e9202b844241384365a6800d037cada2358c2e027e622b414033000800a01f809e00c80de0668a62075811e25da4be2ecac7a8df926e4a08316463920a8ec91e2a9388ca2f68bde268899e38588662c68f0e3c98f3e3fe96a672a85321578dc61b28aba3ba419b047839692f982606e926e1e6977ab56822692f839606e926a48593864e08bb22b68c5a207853201397fe291894a066a93a39d97e628d86ca06daad106ed3864e08bb2a418c6e2e78a3e29197e623397fd047e4be047818f0758bb2b1ea37e49b8316463920a8ecaa4e2f68bde96888662c68f0e3d18ffa77b411f12ca4be5b78ba206e979d037c03292f807e7dca4be037ad5a089839660696865a28bb214c9f4a0479f0601386ca727869a22288c9047c94a29281d622ea93a49e921a488869a463977e727845a0a9877e21b40df92f981a12ca09609c9f4a29290c23899d521f49de100cc07e037811e063803292f963a14c9f12b23928247888ca71c854676d404f0d1835243f403301f80de063811eb56a4be9ea853200c8a3e2998a5607640339ea822692f8c6eb25928247888ca00c84ca13194e2371920d00cc5320438262207822630b88d692f8bb22b68436316814200c9d367208e5a371877e16d821e013821500ccbb22b68c5a0e58b8a22d8c6e49a921614c881e30ba4be10d80322868a1272a826e39d8946371877e16da39a085c58a28d41dbac09ef60f586c1063e4be12c818e6559db62e881bb29ea09609c86e2076418f12ca4be8258a7a2ec8b820638c6e0ac8a3e370ad95063d26e06382620e783a20d78bb204093e21608645063e3b24638bb23e2889e0c583be191a86e2a9411f92f97f2047a35e5e7403331b926a00c926d037e4be01f9f2e037a4be8d79de1050cf769f6a62294740334858032284404f2ec8ece013818e3c98fa9037d33e235a4be7dc981a5a1968a2ec84b266087620df881e29e826209aaa72040858222783be3c38f269de855e47590fa232a1129fd9c9e7549f06396862d027c002002807e2ec80de0279f6e60881d6b1ea37e49b8316463920a8ecaa4e2f68bde96888662c68f0e3fe9f75027cbb22b6800a3168f722298fde9e5822639d814202783962e28a26199890206681ba0758a62436ac961a69d2e71f87d225641bb5fe819b2918216a97409f25d88a63dca796a99822612c819a0758a62436ab1620c809d066d6d6607a91249b97961e687d25dc41433dc800a22982269e58fde2ec8ada31681420e58b8a22d8a2619989026049f46292927a1a6898e2569c95050c9761b49dd9027cbb28f7a502aaf819a0848f960278b19037c07e037906900ccada2f6894600c8c1d047d81a5fc96de1918316b64979d037cbb22b684363168f7222988263f7a796089ad2639d814204783968e38b8a22d8a2635b80de06e9f267c3ac8e295aa05047c14220984363f7ad263dca79612ca5be0dd811e7c9824f12c8f722ec8cce26e810e9ce994e1d884e21919ee20c5822f2248b19047c82696f84363f7ad263dca7960d7811d050cf729e5882610d8fdeb4988a62ec8ada31681420e5a38e2e28d6e03797ea06ecc2e4c3414322984b220984363f7ad263dca79633389ba199810e08b89d25da87d25e2411f30b8e52258822e040407f01f904e4179f6101fc11e5b3807e92f850a7d699760758a628dfac7a0e5831649b928246391e25df88ca724881e0a280ee7bb407f5b3807e17e81d604784363169f527d8996e298a37eb1e8f722298fde9e583164a0aa6606c91e280b88caaae828a722411f5b3811e92f850a7d69f662989dd64308e2606e411f0ea84b201f9f623168f722098fde24ca79501fc97612e400b000800a01f9aea050811e418906609399860349de5093d0669a6932a83e8c82642411f000807e418800a0509066408824e65c811e774424f01f8002002814241985960d941436ba906205c876220187e605081fb3d1ad2d05ced0ab3e9e5101fc00a000807e07e8172093401b14b801905cc5fe5cc8e92216831605c8bb23d988061d2863e635951e0d19ff21d6ab891d2c5fe5cc88063d983166399646260ab891bdc7fe18f45ff05c832e5cc831620185fe18fcfcab59a76517fcf4e168d05e642432f3d3905e65e424f01f81721f9807e05c80d2015824e096990e62b82ff1d7a8c1096c8063118fb2b18a7ca980a69aa9dad660cb932a2c8a766a8a841a8f691be8ec924601d87aab0c897a17f8309093c0562018f461dd824e643841a3f2a8aab59932a9d991be0c587a6b6a87e9093d0221bf805620180faa9d8b9e63ea2ca6424057201990665fa7ca03e805505cc2fe16887d65cc8e9202b8c5a2b684363f48c3230784420e59646123824e0d1a6e648b825a01789b226d84ce05c87da3ce45a30bf8f362ec8c32095881e97187d6aa842ff0bf863e8d68a7a1bd98ee)) (q (packedGroup 6 0x8d9e4d015c002002803201e805605890664169f7605cacfa6614173643872a07e9d6d058c03201580020029066416807a05c998a642a0fa0584173416807ab429e6a83e82cd015c002002803201e805665c81724169f65015c0324198055028cf72333405700080a200c8002015407b5d7807902fc356061407b02f807a066906677990666618f461e08ba9066d06601e827eb42807902fd75e4199f5e01e80a3b42996d01ed75e02f807a419808b4169de901ed06601e905a6629f763d18baa0c5808a7cd81d61168cca1f4a215022cf462ea83169e19f0a2e98b021a58afd01fcbba2a388829e18f263e488d2037407b416906660840574169f6100cc00a000803201f805601e808a0288f4e5cc83161bd905e75a40a301e96ce01aac7a49aa6aaa0391f5022c07a02297320c586f619185a1022c07a5b3806a075ac7a49b918ea8a8606640407b01e905e776407b01e8f4e159407b201807a5cc832e0c5872101ede4ab3e9969015c07e00c800a00080561f980a22ec90223d1807a0e583568e2a35e0858f6e3e1906a022819a20181da06ea8aa78b9c36b1ea6d2b7441db2018fb209a814a1849c29066c80606697b20bf9755066cc463ecaa769a6814ab598b224ca973a5d1aa2a106a3da25e924501ec0a201e8f462ec88064b3819a1e5990d066d2ce2018fb209aaa7618498fe2e7a78663e407b20192ce5b096da03e8259015c07e000800a00c80a21f980560e590223d183568e2a35e0858f6e3e1906a01e808a06681d6249869a0be9c2d066df2a0529c65022c396b57809a216877a1b292869a494fa1c687ea1b581fe022407b01e981502bcbb23d1ad71015c0ae08c8055028d6ce019806ab1e91f649a841a9aaa69a79440677d59e4aa2aa7ca052932a1d69c860199dc901fc032002800201f80a20e58fd206684425cc83460d480fd066c0a25b387da1f5ad5a089856601a8a62b259cbd028c22220184b21e196ce028806ab1e9282478a86218198e21f798c1028c80620787da74e8696935407f00c800a000807e028819a076426bb1e828a8df926e21983168ecac2e2c641bb4cd933a9dc91e2b1e8489066c19a14cad5a06e979a089810e201954a770804e2958c6e49a9282485a6aa478a696b748bd6707a93a1b29da1066c8063d9a69a052a6029eb93363c38b9e9dc8532b56810e066826ab1eac8e76aa786765426b5cd93565e1804e1b2419b14c810e0e583568e2843aa0d819ab5741db002800200c80a207684b21e1a09609c822618196da6588a56b25826e1f498ed076c00200280320288806a9d8b9eb4284b2408881e29ea09609c826a2e1854e043906a19f8569028c07e07680a1093c09a00341db06e97927778532043ad5a2eca69ab18a7ca980932a1a589823c3953a730a3b201385deb0cac062c686ca385aabe9a4864d06ec3963d183568e2843aa0dad5e216819b2fc809a03fc4362078199028c07e02880af1b398e5028c4b2028902229ea0961b882261f4abc6b18997e09b9c9a07488e1028d816b4296d101fd6ce01f8396028806a298ac7a49b928246391e20af806ab1e926a9aaa69a09b87d277440a301f9f56596814a7219dca1519f5101fd6ce1e1902201f806ab1e926a9aaa69a181997101fc0a27d54033002800200c807e02b904e03f81ba3d38e9221997320c5979e0a281da9d9918e76d926eb1287e276941db4179e6906ec0ae413a38203fc0fe413853d03fd04e7989982606841a5cc8316179acb22e991d67c1918eb12aa4e7cb40af5b3904e076407f002803201f80ae09380fe0e581ba000800a0e587e60ea83568e2877a8d788660a29f3a78c8fbe10687f61d19d2a0d79c720c4869a47491d622aa12e46e918e8ec81ce9d9830a3ff435f13babba1c19ee649b87e10a2c1d69ffac7906ed8265ed93824e18fbe10687f65e78f461dea35ea0d82165fc8bee2fc8f763db982206eaa8a49b977a1c18e421408626130a7d903fc00a00c807e02b824e0a280fe3d1818e0edad929e183160aca606111428b5edacfe5b7424f00c807e02b800a093981a79887f67dc841a77887463d183561dea35e7549f2e075aa4e22a91061a691ba727adaa601424f00c807e02b800a6069982798841a778acb2475918ea93a766069ed9a7cb40af00280ae0698f720e582161f941a712c8f72415882a333828a06987f61f98f466c3a50e2988a567bca7867c341a7415828a09381a6642424f3dc8cce20a905612c8bb23d19b0e0d7ad929e28b1a2fc8bf64129be61208376aafa87255c824d0d7c3160d686464e789b90a2d0560a2acfe5b5428b41597ad087cf7a01840af415800a08780ad085cbb23d183568e2877a0854263ab88fa9087c98a77640af3dc8cce20a800a12c821e02b89762af9e5a7d187f6292a50d02bc00a12c87e63d19f2659dad920ef80ae26e421f002905660442178d7aae501fc03200280025b3807e076c50a7d69e560758a627448c6d01fc00200296ce01f905604741b7) (packedGroup 6 0x3ec06603e905605240676d18232019807b103a5c2448918e114a62a49a8202b174067200a8925af4033002805612a800200c811e02c96ce019902201e814e16e407b4089bc26ee807a21ea699019c06606e814f103818d047c11e40881a60538f4605cad6ab6b863a5b682ce298a78665441734088171069c11e40882960698f460c181a62ecad0a40882960d996b29e1826a61c41a71639875047c11e05381a64158236609900a4478316b649f3908dcf4610382b29e188a25b791f665541a74159982200981a44781a639c414f10396ce053818f47d8069053c8a265a411f01980fa415972e621818e09f864503ed0560a540674159bc500cc032408906900cc00a01584aa000806602c96ce00c911e12e40b31de8bca3d183568d7a38a0fc9cf609840335b39bc66ee80320474067000806641a80b20a6819902cc8a265b406700280026ef8066096823641a405702c82c600280fa05382fa01582d60c382fd0b5cb8630a8316202901d015c2c60be80b2002805603e814e1f982d60c0830fb5a83510c0c2d60bfc9829ef9ddd0bec2fe00280b241580fa0b1814e0be8b860078c290bfc00a01580b203e814e0b190561f982d60beca2a70842d72ec8ada055877e37185c214e85be0b58faa149852a3c9855e0bea62233a85ee1fb84f2390a1c63baaaee3848aae25b88f601742fb0438a8a15d42d72ec8f3eb0f42c700280fa01580b205390566d082c60cb9b490b1cbb21df9b4e2019b4a371a6123c38faa3d6a2ca9eb8b9e6cd414f415814d088ca42a4e414f05381ff0bf8221053c296052db4e2fe830503ec05600280b2415814e0d5877a8d781fe03e828205282c628a9caa0c39c5d0b1ed6a9708a2a44882f671c879aa74414b1de82820529bde3109b962018b9ea8c42830568dc2a7682c908ace26077aa8aa3d8bda269414b08aa69a3d9814a20193369eb9af29dc8b9e31b9aee291815a37082d66bd422b6c29baa1d7860e6cb822a0be87d26da422b1f4a13503ed05607f80fa08a9f720db94ee797422b1038a2a0c041ff0d58bb21b88b3d03edbce6f482c6201814a6d780fa6bf414f015800a02c905607f822a0b3835e0539c020a0414fb5a814d0d7e2ca1bf42cf0ac9c02663830e65042b3b5aa87e0ac422b415822a0b343074b3988108ac30641583620d7876208a43630c190560d88832b1886090d8d05684d830620198866c2a9124a091e20d888490c1d0561bfa2ca0d9a9124a083064789bdeb2c86050c1d0561bfa2ca0d983061d8835d0d9d86e2e78af90d7ed2a9f298850c1d0561bfa2ca84d87d220183061d898850c1c80662182b26cba9fe49b879a09fc316b649ba907fc00a02c90560a5817307f840e4518762449998102cc00a01580b209f83066d18bb2970891298a8b9e49a91464029d9e31b875a24183160568dce28f81710d4ca2a707432f6d3814a6b843130d48f890c2e676778430702c9dd90bfc2fe63badae77b42ffb5aaa3663c42cf62092ce6f7429761e82966f4427f02c800a08c9b46a8d98e908cdbca088c8a263940b3015800a08c827e41a8f46a0d8bf28e2a35e1de83562ec8f720858faa0e48d220b382fe08880b228a9ca10bfc2ce8e28bb21de8f463dc8faa34882160e4a8362fca35e0d5822202c8a2a0bd42cf6f5a35e8e28bb21de8f463dc8faa0858392a0d8bf20d582ce6d89ba21fd82fa1d780b20f142fb3ef841a30f85610b3cd223dc822109fc27e41a42bfb429bd909fc00a08c805609f829b3d1aa36970914698a875a1d7926a62aa906b608b9e64f427f08d825b096875a61fa912b4a926a98a8741096c27e61fa912096926a1daa62a1d0ad2909fd882b3f9b65096e91249a926e98a91ba463a3b2096879a0c1425b3d18bb2191acfe0c5a78e6d542373dc8f462eca83e39d8eba08d98826ec949ea448646058926a0c588d64858b1a6e988e62239b9508dcf72a0f8eba39d8bb23d182361dd987e525a912058926e2359ba21f4879a1f042373dc8bb23d18faa61f949619181620c5ad9d08cc0560028066066906a3d1a8362fca35e8e2877a0d58bb23dc82163ea8392348822202c823228a9c9908cde5a200836902ccf721deacf6a6480b29a48d861b786d61fa8cba1938652a5642232fd8bf2208ad2605841ff228997d076c0c2058419b2289979058e03e02fc062a0f40670029bc9015c00a00080560199dca6cf9dd2b5a905677540670009dce015c00a0008056066806601a905605880be1ce86a665d4067066805601981bb4159f59066c0567d79bbe20091461d6836a793405701590561e185ba02fc0be058c77a2f2806a058900a970831698a926aa418c6e2e78a3e1c0815a3708173a76893d058dbc26f1a69a052932a6be879a0a69b1d02fc0bea8d9976b5a997102fd8761819bc501ec06a142a6766ee405741a80333dca83e3ae9bbe7d49f3e970806a29188ed002c03241880320028002015816201e80be1f9416305890667d7416301e90664169f62)))) (q (q (q (packedGroup 6 0xad83f664a42b314285a20ac850a4199a6e0ed84e2142905a41884637b69b86a5985810edc50a13c850a4199b8213883aa127850a419840e0de83b61f4801640e910698a84622ee84d65f19ea90edc4e214290664169e060ed85467b545fb2e6832a42aa76513cd71e41684f1047d066416811d138d06214285fa5f484e264b45fb416850a419811f0479ed517bcbbea6945e71c7a42516fc81263d439f0e79ed916ec81a6e1439f0e79b8503ecc4e03e40131428012168d06669b401300482b1167dbf26e145976469bee645459304c8523a9c8521004c50a4198012163d0627b4458b0ca8e0107ec1fa7af45837af82d280244e3418850a4169eda0fd9b8613887d253b9e09138da7210384e115ecfb23119b520609b7913ce6765f54183106832a9d984f21928335004d0661429a6e4169ed6004811f99d9b81004c50a419905a7b58fb23119a6e06083720fd97ce64a801200581d20df85567ae9bee0479e8243ea7f5155c32aab2a851004cc261f49e0610685567ae832a113a762443911a0cd810a48c864a7a08a8e0044557b649bee0c5a3ee7a044f313ca839060c182142906669b84d714290664168bba7a59ed6155992a1de84d65f3849a02c83f27ae83160d39bea0d9932a2709e81135cfb210381d6aa284d615ac016159c7d278145577b58fb2103845eaa280161f49e060ed85470b1ac4e7ae4183142906669b9b82060835314290664169ed66ba801f3eca07a7aa9e963fb87ea781841aa2a932a1558352308a00a0da83160074183419850a69b8fee14290664169e965f39ed60758fb22119e061f4801639a821aaa28e2608aa7d2059a41e2198a5e3e8818114fdbee669450b1428002419905a151853e6b58fb2ac2800215444871f48486682456353b9a4d154ecee6144547416850a419853e151854f0009a31151cbba0009ad66a58fb215198520fd877a12699b602c83f26ae83160d3a6860d9932a2709a85151c002151453f14f905a14280024199ad605c854e61483f666d94eeb189a4e1a5a7c5153c50a41680024198547b429ad514fc0024199a3114bd20a8ec86f1142d06200090666b445070ca840e113910e44692324c7a23e00443f712483f513cd10e446923200444e736497d10d8c40e3ecaa8a0d844e3b028015136da767b687ea7838206ac988520b944c3a599b8512ed93264b848b99d9869121c696b1843f72ef83f61bea9a5120d43a00095d500fc03ea6341772e7855105cc1725c140d70358175119c00261444577b183ef0009ac50f4c3ee0f48b8905dcc5ab70416f05b81762f2a66d111d9fa29199fd108ca5a6a143e3200881a7b343cf0f387f62019a550f3da3e2049a750f1c5e215e42c30b096c50edc3c60ed9d5e7b543c76e09bda1ff9b610edc80a2059e050e7c8162029e090dbda0a6a58e266b4436b1c3870aae74367126815a2aaa0e90d8d1267a6435f21980ee1d98736715907e90488ea7a2401f106a8aa204932a46391be8ec801e11543530009eb9004cace4d280122f843372b39106443911a49292324c789464d28f2e3ff432fa2a88120cd4237a2a881208d43131199e910c3c3ce39a430b10384e6a3f43072c59ea10c0e67676342ff7b48e267a5417300097cd036c17203642fbabd84850b5c5e216486850b4c31613642cf206ac410b1d742ac942c30b0973e04497b90b0c10a0419c3d0afc00200542b70ac800276142b341982950a6d06664a42970009d8909fc39e10b9be509ac86204380627ef42630188685096c2c21a242371c1932903ac1d203a845908cc21a30baac107fca8a07f4223219934904fc13ead540870218ef5083c07aa2840c33d080c1080cfe625741ff09c859d06ec5063a2407b2178079069cfde240419b3f883e1063c2b63e341732ed8311053c53ab04414b3dcacdd04cc35a3e2411f463a3b2b62ac89036ca92b4f896214788822a48346b2a408b252822101eccbe338820d019c762a1140339e89049007c7aa0368ffd002c85e2188635000c03241980320008c22002801eb53806601e9062779407b970912a4ce8c22b53a69a0224067308ad4e6d1401f00c80660079062416807a22898ed03ec13201f407b99d88a263c401f019800200c8f460078ba9019c0324188032002905a6f582be61f400300c906200c800a0009bbe416842100cc032417800a00c8002019807a0479b4501eddce019c06601e80fa047c01e5cc40fb5cc83163d3864661f407b41380663fb806a03e9bbe10388024bd807a5089f62722965e53b863ab749e4e21d887e5b382d27cf40fb019904e01a9bbe200a89265b9f6218e8a3e21d867621f407ba24996d019d04e7d480663d38199019cf4e5cc83166f4872a61e405706396cd00cc056002800200c80fa0478066415807a5e7ad6a5e6411f0199dde4158309019c0666d09b3e5c69b4a4158bca6d3880609aa612a9d9b3a3c38b9e9e19b3503ec00a01580326d180fa01e979503ec032776406701980fa41581fd) (packedGroup 6 0x58c560768b522ec8f9e00d816213e814669b817240e9b81051c12e16c85c219681461458b1e172830d076cf7241580c25788161032c8223f78f7210d8a7ab498b6207640b7415992900bc02e02d408f2ec91e60ef402f02980ca10684ee3ef877602383b66488b9200ba9050edcfbe106a91200bd26a49b91ba463a3b29d9aa2a9be8ffe0c581c23c3802d023cf721dd84ee3d189f602340cb1f480c90ece5aa1c1926d023c41a3ef83b249a926e46e918e8ecaa2a9d9808e3ff43b3a44a9062e799150e7e79e1bea4950e0d8321f498390dcc3562eda33e9e388660a29df50dbc8562b482990dadeca0009ac90d9d1ba492894e1d4916217587ae1ea873eae69205098c4f61408626098435f99f913a46085d613a86aa87a8626855435b04283824a64353b1ea342b1e8a6249b920a985434b1a597490a1c79a0a143371c285c10c2c35a08bcbae08b430714f99a90bcc80e9bd42df1e6926d0b5e6061e342c72eb85850addbf277e420700082050a6cfbe1069249081c3065b341af035840e00084e5065c00213041871d99c51060cfb23f29a51056ed0a09b413b6ab80027ab411f7b480026b440d76e1800266e4093a2a9e9d00fcfca1ea401f1c38b55004d06600780024169ad64189ad23ec8552007800200490626b44013007800200481ae68c401300780026ae905a00f975e0e5849200780026b58fb23118ace3fb9452511944a51380121f987ea6938186b4d85f61ff8316024a69a98090fe4ca8f123c5847a46f8d9a8ec840a10c87aab0c92460178de206585d604e916245b9a864a392be9cb8c8500fc01e0009aba3fb80120479a9600f80d65c1815605699de6a1a92221a9a32000877a1f4836e39a8205035c01e000905a0359ad5047c01e000905a6b5ab0a05c803e035da32000848500fc01e00099b641685626b5401f0079066163401f16890660b1829a317905a0ad9ed61388fb200f9e960079eba308a00a7e4836a1be886608a823615a401f7a5801203b8b9a0ca801e1f480160df81de01f401f2b39e963ec8c460479e06007841a9d997ce441911a075924a4c792d225fac3100fd5e6578811e00483720359eba802803e1be870a08d9e05035c11e0dc97ce00480ee06087d20358015060c32a2b38c263ec8c463fb801203b87ea781841a06085fa9d983362a38a722d2910644481c27a09eaa9aa924a435adc628190250b1d06641682c631782b604795e25799ed67a5ac521de81865f397a60c581d61fc845a441a6aaa7542c704784922ef8c5e0ad8a9a1de81867b5870a08d975e781411f04785a10acd8426fb98450a3ed0a60a40d7074837e01fcb9a0ca90aa116403f3088bba9ad8ada10d8c4e235807e050803e0358169086c76671042071d7a58907ec4f60b5805d06bcc22b53414f6de800266b40fb5e880025bc40af5c780025b8409f6db8002669401314285a2418905a027821a1258c7631f814e004850a4198c5e0ad81fa1f4801602b80fa6e19eda0c29e9903ec50a41981ae6e040af31782b61189b8231782b6383875a103837a99d95f60819ec280280fa0c5870a7a2844e2e9910e9f783ba04481f6715812e02b42070de840e3128ace2e6832ab13844e443918e9f792320ee835e4d241fb31782b6419809e086849631d8c7a31f814e14282066e081ae07e42071fa8e0e31782b6081828e6e195ea7b69e0a14382b27af428f1fa82063838c5e0ad828e51e9b8a0ac85790a3e2ee1fa8e0e31782b631285060a384da7b0428f081828e5589dfe0ace00a04c834ab00428f0b19eb9086c14e0278012142906631790622ee82b62a7821a1f4801639a82fe87c86ea6ba8bba2a7801639a82fe87c83166e08e721c7a4f5086d06214290667b4809e053821a2ee8a9e31783520ad421b4188c5e41682b614290666e0821a07ededa782839e14381fa39c421b2ee8a9e06bcc5e13582b5053c09e004875a1429066053849617b9929053c09e4169062142814e12684b9053c50a41981ae64a809e31782b6004875a12d8bba2a783f20d383662d787123ea84020e68b6e1c2abb2418850a41987d20058e6a3838c4e053805e172aade31c8a86101851506bc09e418850a41987ea64a8bba2a790663838c5e0ad9062004875a0fc8b5e10084b6aec870a1c4834e0e68faa0d983f20d3814e23181f201782f20b781ae1938cc60f7414f3308cd214e8dd1027c50a4199a6e14290665f38c5e0ad90620ac801214290660ed87d200581d2127809e0868e6a0bfa3e68d18c7e0eca42a8ef828e1baa3b69068476179409f127850a31782b60ed87d200581d20ac84360fd8bba41880121d690663138c2657995e27b48766713814e13889f6027810a7a044e33c38f4622f9eb9053c4362da8f6e0508cb613e814d027d5e257980c23ea819a36b80de0279eba2b99f8e0caaa927e7449f1428c5e0ad82b20fd82990edd0620ac87ea317905a0ad9062004875a14290660ed9ed27819ed61d9823613b9c4d0edcc5e)) (q (packedGroup 6 0x77f8bde9bd417f2e4925d046c7f24128fae8d38b92aea814d006c01a35787ea00b80a63aaa7220519ed21de8d5e3aaa7220468041051c5021b98f7a33a411bb6d9b81006c02e00c87ea00687f21de8bca0298c563e490427b480421c285021b984fe18986423de811a3748d6a1a082522b98392358411b36a83da0fa8cea0e48c92017404301083160469a3e4079b51046db821098119010c71a1ac8041046c3160d5901e9bd9a65010de063ef9b8210987a6472a77247e8119006cf722f28c564128f923028c1a3f5801a01086e613f826283d8251006c34e0d0825207e801a1a240431de871a1b580420e4ad36863825ab57403300480323dc802e2f280c257580be00c801269a802e0299b7e7b2877205140f720380f500cd5e200c8f7200b8bca03080be1fa417b9bd95d1058cbca1c2801e0fc412f69c80d67af840e3a540bf3dc80be3ca816100cc566029878600c8f7200b8bca1dc853631580121fa84ee276812e12aabde02cad36a6581b2411817e3ea87129bc95e605e417faf795e636b8bca14d817ab6e8136166805e17886820998ac2237a1222e2417b17d83aa2e0839a017817e178a0a22b0a526940a4ba8c78e861db412f029878600c87ea13b87f23dc802e2f280c21dc8c56055812ea1385ae14e8dae19b865219a800a9e88f9205e81e230a83161ba83423de81f20178b7ab1b82e637d8e1628f81be31b840a49b918e8ec844ea929a7105ec772055853a13b87862db8392ae181f20f282e6193871a28f8e161b58cba25da35e27189aa05e8c1e6689a66102a6f500cc012029802e1dc87861fa84ee08784aa02c81b23dc8bca03081aa3ea85b23ca852a01895e600c41ab087802e1dc87861fa84ee276abde00480a612a80b206c8f722f280c236b95e69e881aa4128f929bc80621ba8f0906ac39a2db8dae1dc84ee276a996b4d80b23dc8bca0308536004a7a24128f920188f0a1ba83f216681a906cd5ea51e9416573880e0ec41ab22b85f63dc8c56017a7a2178904a3e4867a3ae81aa2b081b2922a51a918a52a25d8af2169421f3dc802e2f280c21e1877202981561fa84ee17085ae14e89da36b822e18a8c2a9e887121ba821e412422f2e0822e338826908bc39a0e48b6e3dc8c569e881f2412867219680623ae82e61938cbaae58e1627189aa25da35e307840a05e99a20bc9a6505ec06a31b8b9249a80ba98a859d03dca026fc40a720a802e2f28f721de817a3ea8f423ca80a603d80be781417b00ba38e02980f60e5877a2f2817a0ff834e0d0a5e610d9e0505ec02e02983963dc877a2f29e061f4a796a5a8016199855a007818e09040f713484ce0699561033cdce36b877ab57a6f29bfa17e23783d28aea1ca1cba291031cbca3ea8f0e85640a700480a67b140b790b8bce20aa38e3dc877a2f283960048ac202d8faa1c486eeb57a94e0fa8152ad540b73dc8c56245814a36e8ae201840a700ba38e0e58f7208580a61e187ea7b49a6e1068fbe2e4a38e1dea5aa856926a49b8f0e46e918e8ec84529d98ffe070831638583b620aa026a538f7a1c684fe43f8261029c0127ad9a66573841ab14805500bd056004802e7b140372f08ada3d1817a0c281f900bc0b6029802e69c80d6a44a89249b880e4639e0a00d80c500bd05669b80120298ba2a41926e8ec918e1298f7200b8c560339e060f787d23d18bb206e801680f83a61e480f63ff82fe57884be03740f70058bdea1b84520c581c2b648e6a14440cf2e8a90649aa62a6fc9b81029c0ce0fd90567b480ce0299e0669b8f721f4801600ba9120f7926e3d18bb21e68faaa3ead927a540cf02d87861fa80a63dc802e03d905603340f72e887861fa95ee57a81867149a7235e837e106a9120c5832a49b92727af918e9f78ada3d18bb29e2845233583c23ea81c25f481121b69e86a53822e05e805e09183c5033c5f63dc830e3d18bb23ea875aa3e86dab64a94e69b8aea3ef8c3ea44aa7a49a926e49c836e463a3b29f7a7669be8ffe0c9831a34080ce26481ca2619c4e5779ade0a680f62b5a6a5033cb1a2168ada2e895be71095ba335837e0f080f60449e7205e822e017817e7f840a702980ce0fdd8f692f9929033d0567b480a600b80ce69b83dfa44926e0f787d2005879a01a832a35e9c4d0f7dc264379dfd033da6e3dc8cce043882a2ec8f460298c56a44926e463879215980161fa879a3f7a03e12fad260379e95029d05664a8fa21e187ea00b80a641580ce0c3da6ea44926e463a8f27ae40cf69b8f72333810e20a8bb23d18012106a912033926e412918e35787929d98316b648b1a348aae2374891a08b830e0edc4d213187190c3e97612c8521076e9121e8926e7af879a01a4173a3c8069051de021fa9bf22038a0900bc02e41580cb0049ec500dc40ea45a83aa3f83167afad927a6402f02d802e3dc87ea00d8f0e3ca8f423d180be57387a2505403700b87ea00480ca1298ba24158f721dd89f6a0f8ebaae58c6649b918e0438fde) (packedGroup 6 0x12a80b26b040bb000877a66f95ca6b083568d782826a7a77e6a38a5a23b40b70298076027878600680126e2842602d84aa02c821d02dc01a0279a760299b8a01d877a1e1806e02d83568d78b0a0a09e9e0e281767a240b7029809e0069b8a109878608740a701d8bca1de809e081878601b801a0e587ea02980025179462a12970e1fd80b66b083568d7a38a3d18216b579a9e2198f5a3e180ee29881b6b1e875e49a927267991a6a3784ee27685b21c69a8e14686b22e7890a2d1875502dc0020e5877a2f29462517a84a5c387f63ef8ace2e4a5aa9b6926a49b92721d7a3b2a3799e63ff84ee37181e227685c204d85b238580c66a380ee2df8f5a29980b66ac8ea2828977609caa6204592d502dd21646e88ba631a8121c987a61e78bda10a80e628340a701d8bca1de809e0069a7657d95fe106a84a5f580a67b0a35e47d9e9d029c01a027806e01d820669d841a1de8bca57f95f6a1297d627b9e9e2e48ace57c95fa30f97767ac8a56319909e49a926e07181ce0a6918e253844e0c88b92319927249a8ace3ef8c3e85680ba3c58f120eb8f6a0d9409f029809e01d811e73c801212a80b602c8b92053411f02980761de809e73c800201ba8aa4cda77296a814e0d5a35e0a099aa8f68a5a66940f729682b9029c0760e5809e1ff80023ef878601b877a1faa8c207ca612b0c8f0e38580a602d8b2a2e48b9e40a93369dc80f631b83568d7821628f83b63db8f863ba811e0b1855d047d6fab1e9a7903dc77a0009a7e1d7861e67540b71ffaa75029c77a0e5806e09e848eb4dacf20d3870a2f2a9a60e58002591922e03d812a815856e3b38ee6095ad02083409f02780a673c99a1029c076027941a5058786006ac525bd83ce8f6aa762998a622e49a5a6979bee699409f0298f0201d801202784aa02c8a7e053409f01d877a0298f021e1806e0068b0a08daa761c28b9e0a0809d029c0760e5841a081801601b877a2f280a602d8dc229f80560d582168e28f460ff83b60b18f6e216891e0fe855e3ba40b71de80b68d7a38a9a4823502dc41a29f8055029c77a0e5848e0e780b29bc817e02d4077006811e06f811e00699322e89a7601d97d60b89e9e2e8a432029ad9a7b04077047801a01d81bf000acfe6164077006811e64ca26669d8ba209e82063ef8c3e90ca912a9e80a68569ec249a926e01d83168ecad923ff9e9e3408e1a07289860a68ad63c792de9c1835d047cfbe06f811eb3b87fe00096aea9da3da2e48b9e29882b261241bf0818fbe01b811e1ffa8c2b3b875a000aa761d78b9e60ba85a6108dc6afb411f06f8fbe1e1983e10685beb5981f2a9da3da114ac322e48b9e264811d087dec22c2a6f5081c5f689941fb2e496cd07cd30608e931906fcba20cf41b3a44802a93241ab0009acd069c0126df800266c419353b99b100bc01200b800200587d2780417b0049a6ab42984d05bdeda0009ad9052d2ce61541471199929047c596648411b1f49e0d03dc396591922e4fb40cb103a91249b918ea0e80caa4540cf1f49a3d032c316030ed9201a40b70c580a7a34a90501bc01a0049069018c81a9d140338d697d500bc01269287d2681401b415802e00680120fb402f415806200b801a01b80321fa40678d79a9900cc77a2f28f7200084bea0f8eba3aa810e019944a02fa72220080c23ea803236e974a2e79a8501bc01a018802e04787d20009a4e1f4877a00080120198192572a77e1d79aba98a82f68d7926a13b89da6a5842231b406700099b5018d056006802e0009852a8d99b5017c002667aa3660e402f3dc801a000802e2f2877a0e5905601787ea209a796a5a866606986ea1bb86e6b578faa063855a0909a09017c02e006905604787d20009a4e1fd8f720e58216000805e5d28b926ae405f20a8f72333a42e0e582161de8bca0008c565c1944a6aa9aba1a680b62958b92677a2ba94380c613b89da49580ce0f58b4100bc01a00b87ea3dc84363f78826b49a4be000801229e80be2d880c200c9852010cba2019a90500cc002682868e677402f1f4801a0009056693801a4158002b3f9851006d05603295e200687d23dc802e1de8bca029a83e02f8eba3d0806e3ea855a36eab966e09a6e31b926e46387d2005840e114844e07083161c687be090401b00b877a029801a13195ea51e956203d9415006ded200b80a6018801a1fa803200484aa0bd8f721de8bca0108faa1c3ac85010cf9200484aa02c8f72010903e3ae9b82017a62a49aa5aa699820601a405f0ad99c2afa404300484aab4d8f721de8bca315811a010870a13f862619083f283b8e4a99b8daaaef805e3248145010c77a010411b00484aab4d8f721de8bca31587f2052904a3028fd61b5811a1c284fe392411b00482f612a877a2f2871a0d3816e100839a8638541018c85a55a9cfe51fa38a2038179006c02e029801a7b48bca3dc877a3ea8f423ca80622f28f721de8faa3d18f0e0469b8206a8b924559dfd06acbca3ea8f0e031a34e))) (q (q (packedGroup 6 0x49b918e1e680a6032903a5ef40a75c79b72074845a0c5832a030408f007808e027d9a241b983d023c01e004804212987d20058fb201b848a2e8a91206ca34e49b84ce1f187ca15c8f0e8ec879ab0c8e1602383626dc408fa44926e4638d9a023806a1f48016b0183be027870a26d8511027caa203288da30b9bee6db939a6dd408faeb80a66dc40830338015010c01e01d9b5241b98f5007c01a007809e1f480420208002684a35a5c380020d49a9e517946210e839610d8bca8d79ac22e4a5aa0d292821fc91e2844a5e61d781e26794083010809e1f4801e0069a768d697d600581d20e582867a7a35e7b0a5aa49b9282463977e1168316b5780ee14c881e7ac8a567bb404302787d2007801a020808e000985a5c39a121a58041023c01a007993202097d602787d2005801a0079a76074a9120a1808e49ba4b601a408301b801e006809e02080021f49a126168ba2a419282478833a67992729f7801237187761d8837e0f080ee1708a7a1c38661020c01a00799320209ec2023cf462b6809e006801e69d8ba21f4801657f95f610d8c5a01ba91249b92721e6a8de7a788dab648c2e6fb88d67ac86fa050808e7a24083006801e027993269d87d2005806e0caa91249b918e366a3b21e6a86e7a780823ff409f01d801a007803601d801a78340370009a55007c01e00d80c6027843a10d87d20008532207810e02680e6201aa762e49a01026c77a0e58f460d5a38ab5783b6026a5e5039c806b18aa761a581f9031c0368d6809f00d87d20078fb201d806e004809629eacee000a602b188f0e1a3866260b4097000815a0e0403700d8396025801e000807600696f200083ceb18aa761a68b922e799ca691a012690409700d801e0008076504940eb14403701d8fb20078002b3b9839007c01e2ec8f4600d843602583961de843a0d5a38a0ff83b6216824d025c0360078f4601d806e004809612c809e5bd983e3d98ba2602a9061fc927296fa7de1988cae673409f00484b21f480163d18bb2316809ea4481b249b87ba1f2a3b296f8232b0c866238581ba144409f1f480165b193aa4ec8286646a5e2164409700d87d2005801e2ec806e025983e2e8a90649ba3b21abac323899a5d025c0361f480160078f462ec806e00480962e8a91249b92721e6a7de29e86ae0dd8b82198821a71083c203b811279c8aaead7408f29388ba02340971f480163ec81fe1ab991e64681de389aa8a291816500dc01e3d18bb201d806e0049a3e00d97a20dc98f62e8a91249b9272463a7de1e4aa7632b87f270986626f94037007806e01d87ea68f956a3d18bb23ec801203498f62e8a91249a926e9aa918e1e48f66a9d90261fc8e76095827e6f986861a28b860e88662178a05600d9c2604c9df20579df5020ce16029401f01b809e02080c61f4801600780e6699401f1f4801610e84362f283960048b9296a92825df80960079416506aa761fc908214c800e0899a620d381e2295ad5e67380ee1a482ad007c09696a926e8ecac3238592825df918e49aa6aa3ec8b928d38f0e1f480162f2877a0e581d21168316b5780ea1fc87b69eb871a3d6801d03ac3961f48016074845a0c5ad5e03b8bca1de80124209eee0898a3e29980ea1a48f664098e763ba8dc63709c3d025e5aa49ba3b2b0c8e163ec8b928d38f0e49a8ace1f4801610e84361de839600493624d98f66a9d87f2420853200397c20d3ad5e063815202597ba1c6a8121ef873207a40c701b809e3ec807677f9a3e1fa97a22e485f6a41a34e49a926e3c4a6aa8ecac323d990260319df68df8af20a240c7376955e55989765dd83ae39f9df9020c09e3ec807601b801212c80c6020983e69996f62e8a5aaa9da34e49c87f23c3a7de96f8cd619899cd020c7d20058082039d6ce0a18069020c7d20058fb20048ace2e4a5aa8d3926a49b92724a08f0e3c4918e45ca3b29f7977eb0c8e1e00a85c61ee87be96faa7e0dd8b8619882261958666020832aa84845a0ee875a07492020b040833eca34e30f96c64e993ae62581d2a0c86923d981ee116862210484160a8924235480f202040c700484b263d95665579dfe68f87ea5e887a20caa91217d8f128df926a49b927277d92164638d9a8eca7de396a83a116934ab0c840a070886627a8a762a49dfa77c835aaad843d027c07602780b78d6956255aac51027cfb201d8c3e01b80120279a3e60f941650680ce6998ba20058ace3d9837e96aa34ea9d926a49b8f0e1fca6aa490a3b229e827e07f9026b0c83a21989a6238999ce27f9a5e6b780ee1af409f01b807602787d200580b6648806a0b7a91102dc7d20058fb20048b9296aa34e49b8f0e1e680c60cc80b5031d91a0ca8d7a71080bb1988a7902de5aa49ba3b2b0c8e1649aa6aa3ec80122a88f664098e7629e82560e882763ba40a70ca934a11688661ec409f63d9dfe1fa832aa44926e4638d9a8ec845a4d2ac3226588668f89df501dc09e01d806e006801202980b600099be02e95ca) (packedGroup 6 0x7a697d28d78a320a0800e04b403f0019a7200d9e0aa2c9b8500dc02a00180361f484368d6843a14cad5a207826e69c97d204e82260748a5657b839657aa5e60d3809ab5789e67af40370019a7200f97d2782803600a403f0019e0a3f295ea00a806e137839e034820e1fc817e28faa3d00dc41a00791f62e49e9a8d79ebd00ac02a0008006052402b001992e0df9a722e8806e00a85ba6e18196103a5a63829ebe98a83163d18bb249aad929e29e9a2fb81ae867896a04e402b0019a7264b806e004802a78287d22078a7a09b803e71480365f490825d98272295813900dc01229e81fe00d813900fc6623c38f4607640372e0992e0df8ba2714818602a9e863708aaeb5180ee00bd096a44402b001a8be64b401f847a8a9003de862938139001c01a004800600381aa003801a00480067b3400f0068006004802a00381a60f8802e3eca6864ce91e2007a67669aa8625c0401f004800600a800e0698fb29a1933a478801a0f8802e007877a01b8036000a6023c389fa02599d900dc01299d9a69003c01e001802a00b85f61fa877a2f280121208022a12800e000ac621a59701003c77a2f280121208022a12839610d843a69a97ca074ad5a14c800e0899ea60d381e20ff9c4a03b81521a49e7e0a88a5243286c6433402b004800600a87860078bca1de8fb2001806e006801231683961fa802212085f6a128f66204803600f943650f970269aa69a4ca932e4ce91be8eca8de46a91e2b7499da37181e213b89da16c85261709a82146866e19a865203b804211c83d60178b6a3e08f6e0fe871a1b58eea19386b20128a3e08489ca26b87a61d589768d797763078bda2d1ab2e6ad9aa601ca6023ffa8063528dd621c405f2f2877a5408fa9010c396b4d8c8900fc00600787861fa801200884821de8bcaa1285f600097ca10688123eca8aa4ca918e46fa3b2a93aa2a00f90723ff81c6a8b4037004802212088123d9877a2f2a84a0e58fb200d804208da8aa5c09a6a4ca933299291be487875e6768dc607889da16c8526170ab564b59a820f5842e83d822609c86b26a987a62f6ad7d010c3961c286e613f86260ffa94ead590fe8a640370e582faa33402b0648012000841a4499b7d008d44200095d9007c01e0018179007c01e001802200b841a204a8aa0cb932a1ad918e46fa3b2a8a803e41cac320629579008c006007802e1068012000858a649401f0008fb2001806e00485f664987ea00797ca00a81d2004800257695d60df80367ad8f460084037000801222f832a01f85563c3845a03b8106042875a4439c4a79f92320889311007c5f61fa80063ec806e007802b01881a5007c01200099260078f0e3d188be7ad401f004800257695d63ec801e7ad80232ec802a7a4ac061be802100ac1dea3d822a4c68866445ad8d008cbb22b684363168c2e23581420668faa36780dd007c01200099263ec832a0c4801200099260df801e1d980ba712401f15589bea1481c221990fa008a8ad001c05e000801a007800600d8042004802a1f49a12200807612a970e02c834a2e49ac101dc0060178002006802a1f49a12010877a01b80766b083568d7a38a0a09a9e2199a8e3898b9e296a90614b926d01dc01a017801e00180360008042200877a01b8b929bda6da2f7875e8d399e63c38095017c01a01d801e00180360469e0e69d8016010806e004805e5f584aa40e80b2463a3aa7b0405f2f2877a103843a0179ec20d5a35e0a09e9e7a28e26077a8fe296a109017c40e57f95f62e4a5aa49b918e1e6a9161149e9e0c581c20204043001801e00680360108002a8d9859010c01a00a8006007803669d99321f48016a44926e1e680ca7a7403766f80026e2402b001801a01d80367834007007806e00180421f4802a0058002665880a403a63220f8f0e9a7aaaa1d79a022e785d20d5805e67d402b0018fb2007806e00a808e202900e08f81f2a18868ea3da6323c38002004809e02ca35e12a99d2055866249f409f027a69e5b3409f202900e20f875a98c8f0e000a69e67580970558dc6198833630a408f001802a99da69e16a9a66389a35e69740832a881f6a0583fe0c782e500ac01e00a80023ec880607caa76a3d8b922e7830666b402b0108006007806e66887d23ec80121de808e0538b9296aa34e49b8f0e463a3b2020ac3212a971e00a81d21ef845a0c59cf60588719023e35e8e29b722198229020d9a251f947a3eca5aa49a926e9aaa3b21e6ac326dc8e162a88f664098e760808eea3678db23e1819a33a4043001801e01d806e0108002667880a403a63220f8f0e9a7aa761d79a462e799ca0d59a42017c662aee40430078076aa19b5299d8081001c01e01d804201787d2025801212987d20018fb2023880a808a63208f81f2102841eb0ca8f6185861a00a87ba1f287be843a3d6921a4f21c281a23bc86ba917919e0f9809e9cfa509027c9d6038408f000828d017c076007805e010c01e02780421f48016023801e122a912)) (q (packedGroup 6 0x417ad2200a8dce018877ea73922a1c5923d01dc002295905e7aa405f408800201d8025015c036006853200c800209e8056017905e00c827a00080560178c6e49b918e49a921600d801a1f6ad5a00582267aa9e821a8ab05017cc6e49a8036408801a000802613295c6b56881e0898a16197805d00cc07e417803101fc036408801a00080268d69361013c00240895e200940334088002578803100dc00e000956240880264179e0500cc026000803200da35a006403701f8026003801a00080b600cd05e5f3402700180027648032001884e01f80260068042b56804e08985322f2800275f8a5631b84a249a926e4a08e76485918e5df8036370851e75e81d60a980ee176403700685320009d7e2b6ad5a089881e10d80422f283963169d76ac1808a2f69d7aa0c8c2e235801600d925628d40270009d8e006ad5a08985322078bca0e580020099ea201a8a56b1e81d649a926e4a09216463920a5df808a7bb9e7a03b8dc200f40273ec801ab56822614c800296a926a54a952275f8a562858e7e39e8f66009800296a926e8ec952254a8b923eca34eb0c8f163c4928e4ad808e8df80860a2408f38c808317d805d009e5aa49ba3b2366918e49a92162e48aceac1808aa048bda254838e0e1844aa0c802642292b64968ff60798af501fc00e0009d6100cc006213800e006800201f8032783407f006800201fa35a5e0407f003801a0009e0a03e8fb21238256137820ea2087f228f8f6677c8b9ea314057af89e75003c00e1e1905e012400f015800d01ec51e7a540574138786012400f003841a000800621380820159732b12831601e844d015c41a00080562e4807d020c002af78c6e49b918e020ab0e5cc4083000817e01fc01e764407b441918e9aa926e01eac7a024407ba2a97d501dc006549400f00680020039d8901bd04e012401b0199056001806e20780060008c5e00684b25e098daa44926a764806e76292729f78cd67018dc610d8f660df926e8eca6aa469952654baa7211f8b622e182da760905e7638fb2148902639d80762fcaaa23e585b501dc43611f8b862d88f6601790721778a363c387ce1468faa1ac875a1d340733c3a34d006c00600690560a5401b006905e019401b001806e0198c5e000952e6369d925499d8e2e8a9123ec8f66a9d926a49b87f20958a7a09fa6aa8ec83a24098e761a185de17a8016040a8f63ff9d7a3858aa2a5f801901bc0026369d92a2f9d61019c0060a540631df89d9017c0061fb404b00187e5010cce601e403f29285cd00dcb6a050401b01e86bd001c00641780121158006417800600680021f59a4e00d80064138f4e006800200f8a7e6ae4037018803500fc0026b54037006800200187d600d983a4b39a5500dc01a00080061f583ce00d91d29aaa8aa6b5403720f8762119402b0e5abba0d0834e43f813d006c006006905e69b401b00187de00587d600d802a6d4840e00680fa0748452441918e98a926e00f98f63d3a5aa77f403f1f89df2103a59e86fa93677da5f277e401b001804a414802a00187d60068f4e77f8b9200d9b5210387de005803e77d8f4aa3f403f00187d600a806e783401b001802a1f598f62e8803600484a66d4840e01287de005803e77d8b0e0069df900fc06600ac04a0019052001803e3d3802a10680361f78016015a5aa49b918e09280aea2c97d500ac03600187de005807200a8f4e010a8b24139ec20179e9d010db72017814d00ac07200d80061f78016010a8b200a905601240436dc804261a4073106804a00d800630f897600f8f4e01a8ace96a926a49ba62a4638452070a802251924a3f290526fc9b89012c0061f5804a781406f00d9b520198f4e9e99dfd019c97600d80061f59b5203298f5012c04a001803e3d387de0059e967ae805fa85878d012c03e001904e3d3897601a803696a804a49aa5926e2404b0018f4e25d8a7e01a40430b5a91100fc00600d87de005803e61aa8b2413993100fe912981804100dc00600d87d600f9e0500dc04a10680360018f4e1f78016015a5aa49b918e092805e018d04e001405f2e4801e5f5404b00180363d3839e05f848e1068396a41926e463820a1134043106878e113a8a605c403f417800500dc00641780061f5904e00f80061f58036781403f00a9e0d00de8be051402b1069932a44926e463a8f2113a8a67b0401b3148a324ac8a8a25a825e2d98bee30482ea0bb819d003d5e6578ac51001c012001836a0038006006816d003c02a001806e003800200d87d209b803e035880a40388421a38696678970a055877a371a84e1c3870a198ad5d00fc00600d87d209b800e000945a515802ab14970a201869621091de9dca5aab1e80666af403700380020018182694803603584260b3403700387ea000800669487fe060945a515802a1deac525c28f669a5a64a4cd875e9dc99e21f884ee2769a89003c02a001806e00d803e1f4826e69c9b86103877a16e838a9698e0a44883164638452a3f81d2) (packedGroup 5 0x5df803e014801e010810e218885e8a88226317803a011816a21684ae520810a29980366fd82a68da94863b889968dc4027015803e014804e0438862217961e4e195fe0428a66abc926a4a0a62a5dfa2a2089abb601094aa0098832afe4057415803d014c10e2168125002cba2202ac0e18c933640b8e7615d800a28f822611a8c65013c01e4ec80024e2403f5148002579401f007810e216885e00f9366506952e57ba38a5748b360088b92003947e9a795fe01395c23a695e5013cce632f82e2013403f0078002516940a8eb805a000804600e8052216a38a0488ce632f802296a803e49a93eaa5b95ca51880be504401f418885a3a48022007805e000947e574904e015405f418801e0088fee4fa9622a4694624149451007d0620088fee043a38e00394625888b920078532504403f00e8052011805a003a38e5188806216aa762e4803e8e28121015e91a57f404f02f956900fd542003940900dc10e29d8ea215d4033403a885005c2be00c8016850801600c87f201788061fd9a1267b8fde095843600fa44100cc0324bb9a0500cc0566ca826e0139a12018aa762e48ba200c803660c40630139a126ca826e682aa760178ba22e7983218099f5015c0560139a11015c056005405f4bb9a0601796ea01899960139a12a5b926ab1e87e267e99f64429a09018c05e01880a2684406301782724bb806249aa6aaa2a933e67b40634bb9a0601796eab1e87e267eaa0a67d405f4bb801667f96ea6818a560139a12015cc6e49aa6aa9a69c09013d056682403f3a79a0900dd9fe4fd8a5629384465baaca667d40330058002680402f5498002500402b68e800e77840272e8837a00b401b2e88071003c01a000800e019a4be57d905e009400f006800e0009e0e415800e0009e05006c01a417805d006c02a00680562f1803610d8c5a00c804e3f4854a251803e30cac7a29881d649b920a267886692a8b1100fc01a015802a0138c329f580361108fd20e5800203f834601e402b006803614c805e00c801a0158bc600d800200a9ea201a8a56b1e81d61f6ad5a49a926e4a080160899216482977e20e82a67ae869203b9c46372803d00ac05e417803296a926e482926a485805e00a827a00680562f1803600087dab56801608981d27a58a62b27829eb489eaa03b8dce00f402b00d801a14c897601a803296a805e00d8c365228fd24a0977e09e805610d801a00080761f6ad5a2078016089ad2607482aa0a780ee0058396))))) (q (q (packedGroup 4 0x801697a9a25005c006000804268d801200c804a92f802a00f92aa5bb400b00080060109a360048032012a4be00a8fb2117803610d808200b8016009804e002a7860069835013c0060009a260109a363ec9a1e2e78a4e0ae4043001905e0084033001802200080324179a3500cc00600880020119a3a00e880a3ec81f23ff8e1600c8e76a0ba90631b8b9e28f869e687403300080060119a3a00ea6323c38fb200880321d6900e20288424ff94065b9a19640b926a17c9336a418c6e60d91fa2cb8b9e11b9a1e0a4a85e37096ee2df82c900fc436000800615f92ce60d403700e8036001801200f806e00a403f001800e6858a7e68a403700e800e00180120108b9200f80366869a36011a98600a40470019056008403f003804200f8b9200380060048082413802a4b3880660d834a8d696ed010c00e0019a2900fc006686403b0019b320009999005ce5a00540371f68015002c00a036402700288d9008c54e762401f761800268b400b007800a0009451007d5e6002c5720028022419803d002c03e0138026007936600280424d3401f00f804200f805200d95b6299804e0428c5e007803a011816a04384ae8db8a762ac40370138ba2009a9060029282) (packedGroup 2 0x200480060074003011800a003803a0008006764801600682d25cc401b00080067609d920028b92003aaaa00e40170018002764800a003830200e400b0019a1a000c006008800600080320109a36012801292f802a3ec800a68880166878b9e03d401700c8006)) (packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s9922 : Store4 := (N (N (N (N (L 3589 111257 11288797267980 3589) (L 7400970914441363 25579378755668 7400970914441363 7400970914441363) (L 14107824649 200053 14107824649 14107824649) (L 42966744112 32267872284 42966744112 42966744112)) (N (L 43324037 15491735330976 12667242704938 43324037) (L 40185491 66451131 40185491 40185491) (L 14641550885 15421659725908 14641550885 14641550885) (L 102985 7470929203451944 102985 102985)) (N (L 22722974343 62245541 16239836553252 22722974343) (L 49100435 34157486304 49100435 49100435) (L 47539861 15413589063704 47539861 47539861) (L 8389164117101710 32271067232 8389164117101710 8389164117101710)) (N (L 14041896524420 61182633 14041896524420 14041896524420) (L 84643 209815 84643 84643) (L 66418357 8881875362824216 66418357 66418357) (L 61017 8952251086848076 61017 61017))) (N (N (L 99973 17209720673434 16236615327756 99973) (L 28628560531 32947153589 28628560531 28628560531) (L 24874666633 215971 24874666633 24874666633) (L 104131 17484844941340 104131 104131)) (N (L 43330181 117411 16240655521834 43330181) (L 41758343 129661 41758343 41758343) (L 14642600461 32271058528 14642600461 14642600461) (L 28104297097 14042976524328 28104297097 28104297097)) (N (L 27022140041 62770887 27022140041 27022140041) (L 7824008820896918 206089 7824008820896918 7824008820896918) (L 32930876053 16513920678936 32930876053 32930876053) (L 30253879953 34154309758 30253879953 30253879953)) (N (L 41755279 121453 41755279 41755279) (L 24338846373 222127 24338846373 24338846373) (L 66155692 11842310131740 66155692 66155692) (L 126663 8952252160589908 126663 126663))) (N (N (L 99979 64085 21513658388 99979) (L 28635902613 64334517 28635902613 28635902613) (L 15967659052196 211867 15967659052196 15967659052196) (L 5840189336935760900 6063278089326622 5840189336935760900 5840189336935760900)) (N (L 10231303 28627557 25543343152 10231303) (L 6484940155332744 66975471 6484940155332744 6484940155332744) (L 25546017934 34154301054 25546017934 25546017934) (L 8247326714725514 16522783277096 8247326714725514 8247326714725514)) (N (L 7118946179815563 24753131276328 7118946179815563 7118946179815563) (L 21650813585 208149 21650813585 21650813585) (L 17068569 7892864646271000 17068569 17068569) (L 108179 17347405463616 108179 108179)) (N (L 41754247 66970351 41754247 41754247) (L 8034428933981316 209221 8034428933981316 8034428933981316) (L 33325631 24981304348 33325631 33325631) (L 23368217 8954177916565600 23368217 23368217))) (N (N (L 18092549 115423 11704633152550 18092549) (L 14592727393412 130807 14592727393412 14592727393412) (L 6588487205 28505319452 6588487205 6588487205) (L 8036082504795268 16522780655646 8036082504795268 8036082504795268)) (N (L 4758337233296296964 28625477 31717382192 4758337233296296964) (L 7612490269927560 130785 7612490269927560 7612490269927560) (L 8737018385 16521166366736 8737018385 8737018385) (L 27567950477 8952246791880748 27567950477 27567950477)) (N (L 27552717445 24753130737704 27552717445 27552717445) (L 30107054224 220447 30107054224 30107054224) (L 48583321 32259518488 48583321 48583321) (L 16796599297220 8952250549977160 16796599297220 16796599297220)) (N (L 28089588361 32409246441 28089588361 28089588361) (L 15828072088710 201065 15828072088710 15828072088710) (L 66944699 33855406108 66944699 66944699) (L 56994457 11703822603276 56994457 56994457)))) (N (N (N (L 69253 128715 8314800625960972 69253) (L 76309 13097123365570644 76309 76309) (L 24874667685 205173 24874667685 24874667685) (L 35395 17345794844700 35395 35395)) (N (L 51712645 52837 13491876431914 51712645) (L 41759383 66975475 41759383 41759383) (L 14641550861 15421668114516 14641550861 14641550861) (L 14114132549 7893141671663656 14114132549 14114132549)) (N (L 20573393541 64342693 16240641859626 20573393541) (L 49100427 205711 49100427 49100427) (L 48589477 32252114968 48589477 48589477) (L 28105874065 17347420158048 28105874065 28105874065)) (N (L 21378702987 62773995 21378702987 21378702987) (L 85667 211265 85667 85667) (L 66418349 8952244107526168 66418349 66418349) (L 60951 17349573933132 60951 60951))) (N (N (L 71303 49749 11703823127566 71303) (L 28635900563 66448085 28635900563 28635900563) (L 31321313957 199555 31321313957 31321313957) (L 100933 33885845532 100933 100933)) (N (L 51718789 124651 16790411339818 51718789) (L 7656974857 66448109 7656974857 7656974857) (L 14641547789 32271074912 14641547789 14641547789) (L 8177644761352328 14592732342312 8177644761352328 8177644761352328)) (N (L 27022144137 64868007 27022144137 27022144137) (L 7824008820896910 208137 7824008820896910 7824008820896910) (L 14968359 6063277284020248 14968359 14968359) (L 109267 16522787995706 109267 109267)) (N (L 27824824975 16805829165 27824824975 27824824975) (L 6345029317903492 200005 6345029317903492 6345029317903492) (L 97855 30112006172 97855 97855) (L 102039 17349576030292 102039 102039))) (N (N (L 99987 43549 11704364717092 99987) (L 28635900549 34021419701 28635900549 28635900549) (L 45438603 219519 45438603 45438603) (L 28642218693 15417363447838 28642218693 28642218693)) (N (L 52240007 30724709 26348652592 52240007) (L 7612490269928596 8989227831901374 7612490269928596 7612490269928596) (L 31993713830 7891764060893200 31993713830 31993713830) (L 105037 32257376300 105037 105037)) (N (L 6047408653 12673603213496360 6047408653 6047408653) (L 30241275545 214297 30241275545 30241275545) (L 24877814425 16515799734296 24877814425 24877814425) (L 109141 17484844941376 109141 109141)) (N (L 54345359 66969323 54345359 54345359) (L 8034429470852228 207763 8034429470852228 8034429470852228) (L 33324603 17479744648220 33324603 33324603) (L 59093717 17488632937596 59093717 59093717))) (N (N (L 18098693 114383 22322110502 18098693) (L 14592728181380 66973415 14592728181380 14592728181380) (L 6588487181 30115938332 6588487181 6588487181) (L 8036632260609156 8952244912832542 8036632260609156 8036632260609156)) (N (L 4758337233298133510 30722629 32791128112 4758337233298133510) (L 41760403 129777 41760403 41760403) (L 10774259677545490 8881049655355408 10774259677545490 10774259677545490) (L 28105345677 30112006208 28105345677 28105345677)) (N (L 11839114384516 61197993 11839114384516 11839114384516) (L 20003 197927 20003 20003) (L 95803 7895888303269912 95803 95803) (L 14872050501780 17487011839048 14872050501780 14872050501780)) (N (L 14313150027912 30729779 14313150027912 14313150027912) (L 86569 207209 86569 86569) (L 34275686047 34124365852 34275686047 34275686047) (L 115417 21511561228 115417 115417)))) (N (N (N (L 71301 104091 11701114131468 71301) (L 9716662359303172 64349909 9716662359303172 9716662359303172) (L 22726658697 207221 22726658697 22726658697) (L 101059 32271024156 101059 101059)) (N (L 39131781 58983 14316510158890 39131781) (L 40185479 66975467 40185479 40185479) (L 6588484109 32267912788 6588484109 6588484109) (L 14112033289 16515803928616 14112033289 14112033289)) (N (L 22722974341 60132005 13081412923440 22722974341) (L 38402539030 207763 38402539030 38402539030) (L 47532693 17337741752344 47532693 47532693) (L 30253882001 17484859112544 30253882001 30253882001)) (N (L 38084235 65920747 38084235 38084235) (L 87715 215361 87715 87715) (L 48851116 17349560301592 48851116 48851116) (L 111255 16522794811476 111255 111255))) (N (N (L 99975 64097 21512085518 99975) (L 24333593221 64342741 24333593221 24333593221) (L 31317117577 201607 31317117577 31317117577) (L 5840188786643076100 34154282012 5840188786643076100 5840188786643076100)) (N (L 51726981 120483 23932724272 51726981) (L 9857679021583380 130687 9857679021583380 9857679021583380) (L 45435533 17347424090208 45435533 45435533) (L 54368971 15417366069288 54368971 54368971)) (N (L 7047339141565572 60657319 7047339141565572 7047339141565572) (L 7824008820894862 205077 7824008820894862 7824008820894862) (L 94777 12392094257176 94777 94777) (L 108227 8952248670928954 108227 108227)) (N (L 54338191 8882986311862444 54338191 54338191) (L 8034429471640226 204101 8034429471640226 8034429471640226) (L 17071675 63006748 17071675 17071675) (L 126615 17487014984788 126615 126615))) (N (N (L 6836920372497540 39453 22053675044 6836920372497540) (L 12389946041476 8883330578753716 12389946041476 12389946041476) (L 49108619 221567 49108619 49108619) (L 30791801541 32259521566 30791801541 30791801541)) (N (L 52252295 27576901 27959271472 52252295) (L 7612489329617032 130813 7612489329617032 7612489329617032) (L 31993713806 16513113272336 31993713806 31993713806) (L 14649952781 7895890987624492 14649952781 14649952781)) (N (L 10346570253 12673603213496360 10346570253 10346570253) (L 30241275537 210207 30241275537 30241275537) (L 48589481 14592728147992 48589481 48589481) (L 15725791765 33885845568 15725791765 15725791765)) (N (L 74257 66969319 74257 74257) (L 10351220159693830 220075 10351220159693830 10351220159693830) (L 33324575 30089969692 33324575 33324575) (L 56994505 11703821554696 56994505 56994505))) (N (N (L 37032581 130783 22858981418 37032581) (L 12823 16937801330872 12823 12823) (L 14642600491 63014428 14642600491 14642600491) (L 8036632797480068 17487000828958 8036632797480068 8036632797480068)) (N (L 4758337233298133508 62247653 11704335356964 4758337233298133508) (L 41760395 129761 41760395 41760395) (L 25146254995 16522776985616 25146254995 25146254995) (L 32132402831 63006784 32132402831 32132402831)) (N (L 14041896524426 61196969 14041896524426 14041896524426) (L 22051 208167 22051 22051) (L 8809174868251802 16521168463896 8809174868251802 8809174868251802) (L 16796599297172 16522792714316 16796599297172 16796599297172)) (N (L 13380115 8813030826419378 13380115 13380115) (L 14103629321 209257 14103629321 14103629321) (L 66944671 14595931543580 66944671 66944671) (L 111305 16239308101644 111305 111305)))) (N (N (N (L 75397 128667 8315212942824460 75397) (L 24333593235 64349877 24333593235 24333593235) (L 31317118629 209269 31317118629 31317118629) (L 102083 17347405463580 102083 102083)) (N (L 43326085 118501 15965777612842 43326085) (L 41758355 66975419 41758355 41758355) (L 14642600485 32267929172 14642600485 14642600485) (L 14114132489 8948672842192936 14114132489 14114132489)) (N (L 22722978441 27577895 22722978441 22722978441) (L 7821947101064334 209815 7821947101064334 7821947101064334) (L 64318117 7892177451498520 64318117 64318117) (L 32401365649 33885874300 32401365649 32401365649)) (N (L 21378702983 62772939 21378702983 21378702983) (L 91811 220481 91811 91811) (L 66155700 17486999256088 66155700 66155700) (L 108183 8881883415887956 108183 108183))) (N (N (L 75403 49693 11703824700436 75403) (L 28628560517 64342709 28628560517 28628560517) (L 12667110115464 210303 12667110115464 12667110115464) (L 5840189336398889988 17488603052060 5840189336398889988 5840189336398889988)) (N (L 3936775 8530729332999330 24738033712 3936775) (L 29165431433 51304524862 29165431433 29165431433) (L 62740111 33885881980 62740111 62740111) (L 53843595 7895890450753576 53843595 53843595)) (N (L 37558923 24753131276360 37558923 37558923) (L 7824008685366414 206101 7824008685366414 7824008685366414) (L 17068585 7048439709847576 17068585 17068585) (L 124627 32271024192 124627 124627)) (N (L 41754251 8882779749193900 41754251 41754251) (L 8033879178167428 206149 8033879178167428 8033879178167428) (L 17071647 33870116892 17071647 17071647) (L 8670640303869078 17487018130528 8670640303869078 8670640303869078))) (N (N (L 5509637 64029 16239850215460 5509637) (L 14592728181394 65143 14592728181394 14592728181394) (L 88621 28496930844 88621 88621) (L 28642216581 16521170036766 28642216581 28642216581)) (N (L 4758337232222555140 30726757 31180509232 4758337232222555140) (L 7612490269928584 130801 7612490269928584 7612490269928584) (L 8737020433 14587878455312 8737020433 8737020433) (L 31863445189 16522784325676 31863445189 31863445189)) (N (L 27552717451 24753131261992 27552717451 27552717451) (L 30107057296 218399 30107057296 30107057296) (L 48589465 15417361874968 48589465 48589465) (L 32940337861 17488603052096 32940337861 32940337861)) (N (L 19499129481 66969295 19499129481 19499129481) (L 60641959 199017 60641959 60641959) (L 50165407 62947356 50165407 50165407) (L 111317 21510512648 111317 111317))) (N (N (L 39129733 114335 12254925841450 39129733) (L 15895 66976507 15895 15895) (L 6051088909 33874049052 6051088909 6051088909) (L 8106588688450694 11842315376680 8106588688450694 8106588688450694)) (N (L 20573393543 61196965 8315216164049956 20573393543) (L 49102491 123617 49102491 49102491) (L 47539877 12802238986264 47539877 47539877) (L 8389164252632206 15421664182356 8389164252632206 8389164252632206)) (N (L 14041895736452 63296169 14041895736452 14041895736452) (L 26147 197939 26147 26147) (L 49113773 16522779082776 49113773 49113773) (L 8599858840176788 8881882342146124 8599858840176788 8599858840176788)) (N (L 39660179 25580319073380 39660179 39660179) (L 14105727497 205711 14105727497 14105727497) (L 42966744120 15421642156060 42966744120 42966744120) (L 56988313 5992632050796556 56988313 56988313)))))
set_option maxRecDepth 524288 in
private def p9922 : Prog := (q (q (packedGroup 6 0x21280f21194143093824220e407303e81bd017c072000805e03a809e20540a708b8486179840605b400b0028466029883902ac18211140a71fd823e20a848208b80a6155817611584dd029c22e12085ea20880a6050827e21680aa0ce831a16740ab21d882221983be11a40a721d82b201688660ea83f202980aa1be417717a828e04b852a05d83ae12c446b0ea847616d83f202a8435002c22e002446708b8406002816d04bc28e04b440710182520918839101c85208d887105bc7f61fe823a1fc408f023816d04ec2fe17285a604e42b3016860106bc1b206b8146102416f10082b205b40c314880c105ac4020ab81690ffc14606883fd01fc40201f408b022816905cc52205c43d7034830d059c46a05943830be80e6159840610383820f5819d073c1ce07282b9117c24621e443300b84660d283aa0c7818212a43f319c85760fc86750fec2aa074821a08843f310b866d0f9c2b20fe439b0ab889d096c1921a5819d063c3aa161860d052c58e140413b0a88139033c14a06880ce06341df09681dd0e1c0fa0ea84f6042858a141433704283360c8437f10a842e1ef41730fc817105dc3b614a40bf02f85e1059c34a0c140870b88086225407f0ab816605d807d09dc51a0fb827507ac1ea0c9435b14583250bcc2f212e432b04b832a07940db13b80d908ac2a213240a308a80a10c4c39a0c440db03683860d6837d0cdc43217642cb09b82720b2418317085f1043c48a0cd407b043818201e432b0ca83bd0e8c5120e8430309b83010e4c39212543b31f484c21e2427b0f983b1050c482079410312285e501ec27a050810101dc62e18c8029000c07600080790c3c2ee17f429310e830d04dc29204d43ff05f818d01fc1a2051816e16c807d0c3c39a0c3840214c83dd0d5c3560ff43b70fb83b5086c4b611741df11f804e07741bf13d81bd06dc47e0868042077406f017806d018c06206d459b129859a16e43530d4859d12bc3ee12b460301483bd12cc05201683b5066c8a60ec805604a40c717e80c6065c5fa066819605484b117fc17e06543570f283d60d545fb05d814e06443eb05483e90e3c0d20664137014812f12181e5003c136003812d03dc38e03d43130c48411179c04e07945e30cf83dd027c09e02d44bb1538565038c19e037c0de0388029117c4ba117450b122833912bc516229440b05f819d0fac14e00a433310283810c6c3ea0ec404722983b2049833100fc03e01183b509dc32a22941eb14284ad06fc1be09d41b706d81e90c1c3060c6431f0c1831d0c8c3060c845d71868601170c61a175459b17085f9164c5c217844fb179859110cc5fe16643270fa83250e2c4320e2443700d8605079c1c207943370c283350e8c39e13e41030e88101076c1c207641df07081dd075c1c207541f307181f10edc3960ed43630c483610ccc30a0cc433f0c3833d0dfc4360df438310d8381159c43a159419b10f8199063c43e06345d310f888d064c43e064419710f8195173c43e224419f10f819d16cc43e22640c703180ce00a44e313888a9157c56a16c82ca0a7841e157857a1dc455f18785b1149c2e614b855d130c3f213040b302c80290eec3ee0ee44c31498171126c4320698499056c15a16985c90eec3960ee43270e583250eec5160ee4167051843e068818e05b816603184c116cc5761d944c3043807d05cc39605c4117049811600a4087130830101fc08601f8029154c5d217342eb0ba813d05cc1220ee413f05c813d0b2c6d2154874e1cf82ca16c872218940c30e580c116cc5521d385b21cf4723069841e1d1469703481b10b2c73e154874e0b286271a586130a8861d0b2c73e154874e0b285b31c885ab05c81890b2c6d222b85aa0b2444317485b10e2c38a11045a718485a505cc1721d2461f0b8862622544c3130861d22cc43e0bb888d22bc43e126c2ee12643bf0e583bd22ac43a15382f615943b30e583b90c9c3260ec48a70e583b104ec13a05648a3142851a147c4e613a845d143c50e147845d227c402059489b05e80c60634623188861d225c52e0b8855d1d2c52e0ba855d1d0c55e189c61e18885c60bf44af0e5851a12b845d16ac2ae100814605981221098741154c56e1d244cb0b7818a0bf85aa130c622171449b051888d125c43213240c30fb83b902fc49a12583dd012c04a02f40bb15482d1002c0ba00280c10fec3fa1308539177c5e6177460f0c183aa0c7458f163860d185c60218685f1181c30611d83aa0c845eb07080520a281e50dbc36e10445bf18585bd162c58a182433b0c2833901ac06a0f745b713d85871768586181850116bc1c2013825a075437b18585b5078c1c2016848a07840670c380660de84920cf459f0c2805a12283310efc3ee0ef458b162859d133c1c2016848a07744cb0f9844106ec1ba01881e912cc17a00a44af13384ca10443ff0ff816d111c4b211184ad05cc5ae17a8625058c1720f28161224c14e05d819d223c17e064418b0b7813f04f8189) (packedGroup 6 0x15388aa009807a026806e139825e143811a0ae853a05a82be09f800600e806a1db40ef0a7875903ac21a0fe853a07b850d039c2be1a940df0a88139032c2f600940bf18487d102ec57e1f640b7192864e01f40af1168029027c41e1c0857602740a302b835e06180ca02840b30ba87d902ac0d203d80ae02c40a70f683ca0aa84be14e409f1068705024c0de065406b01a80920278256117409f2008242202409b13a85360bc40970fb88a5024c06a220888608f8811022c2a6022408f06981460e6400300087fa214823e20b407707181ca099407314f854e0b3406f0bb80e101ac06a092825208d887d01ac06a2018232203406b08e824e1ff40071318005018c41e0df405f10f84120f38191016c4ee05182fa039838206783d20cc404b07482a608740330fd8031009c1ae0c340130c2801200983ee229804a0ed405314c84e1013c1a205182fa0e3403306a8389006c01a00c865618d857610b865900cc03215f863900cc57a15f842e19740230688031006c41a10784160c280120098022006807612b863d012c52204a40371508035010c1460a4403710f817e0c44033051808d00bc1aa0f5401f04580c1005c14606888b1003c1c60708221002c06a02f400711e84f21364003050800608e882a003800608e88660058006091823a08b848a01684ce17a81e604b827e1fd885e21d8822216846e13d800221a800a21b820e007400b11b81f600287ee082801f0a58835002c4f60d3844617b85f216f85d601c84fe0ad80b9000c05a08b84ce07d8376167850a0d4800a0d083a61fb80ea140815600084fa18240170038006091823a050822e20a828621981021fd400f001824608e814208b800e005882a0a187f6060886d005c00608e814220a800e001823a21b8016001824608e84d205b822e11f85ea00c847201385e604b827e217882221d885a05583aa03e83861358335005c00e001823a00587ee08b81b621b4017050800608e8829003c316001824608e814208b800e0d0834a0d1802e20a805204d828a1fd87ee21a80f202d8016007809a04c815e229402f001823a208800608e814220a800e0d1834a11c8006091823a134802e02988761fd87ee21a85ae03c81f6082846620d8366123843617785f6128402f001823a0a3887609f83aa00d800e0d1834a11c8006091823a13487f61fb886a21680f216d84660d98321003c006091823a050822e003882a1fd804e16b812e0a2887600b8821003c006050800e00c81f611c824608e882a1fb820a0108836123859a06e400f001824608e814208b804a112848e20a87f620d804e081820a04b885e1fb800e21d404b07d8472001824608e814208b804a20a87f6010804e1fb812e21d843212a882217c828a043404b07d804a11c800606e805e17c85f617084fa0c1836607d800608e814220a8836002820a03a806e1fb405f07d847212a404b11c8599010c22e20a87f62068042027402f00d8472042818e177844a17d849d003c47200c820202a830613584fe1858445001c00e210802e2118472018814220984d208b8286029800608482161fa840621380ee05b804a05d4007215828607585ae076800601480421fc844e11f881e1fa836a21383aa01781fa07c8831017c7520c98755003c02e21184720188342050882608b829a003805e07581da014804211f881e1fa835621382020558699012c5f2207804e043400f050882600b884611c80620d0805e07d84d208b840605b804e04b8856179847e213844617c85c2042881e01287ea02480961198326003410b00d860d017c10a0a28036207402f050882608b848a01684ce079805e210802e1fa820a052883100bc05e00b8841017c142209805a08b848a0a181e500bc142209805a08b848a13381f60188342134816220c820e101884e05b844617a85f620784fa00b815601741630508826016822e12281e6052c29609f883d043c5c2012410b0a2828e2078856183828e21583aa09f85b620f406301887ea0508826134822e101883a05b804e04281de13381d621388460a282860d281fe207884205881561a7410b08b814220984d2101816e013812e215846e01887ea07d810a17a828a11f848a21388460d280aa012c0320d2831e05983a60d981320078049042c22e0508826134840605b804e04b885611b80621fa881e00b80ee211859e04383a60ca827e0a1883e21080fa13d8156042814a16840ef00b81f608b814220984d2101816e013812e215846e0ea80ee177859217d859605d884205585b6017883e0d2827e213818311f85e505dc1f6081821620c884e123834a12940ef00b822e0508826134840605b804e04b885611b860e10d834a135884e11f8216079884209f81560e1883d018c14220984d208b804206d884e118840605b817607d820a20c848e12885ee0de8062205809f03b809d05dc22e010812e215840605b81b621384ce075884609f828a20f881e13d80360ea85b606384360d18366)) (q (packedGroup 6 0xa88011008c00a10785761bb401f15a800b006802e008801e00b800a00a401f00b8026000801e10581721c1401f009800200b801d009c02600bc00a006841a00b803200b800a006841a1e9402f00b841a006842e05c84221bf402f10b841a00b4033000871100bc01a1ba86121a0402b1eb80021c7401f1848689002c56e007802a0068009007c56e106801d00ac02a15b801a1e7402b106802710786f1008c7a2000870d007c7aa0008715006c57e007800215c871a006801e000802215e8715008c01e000802205c86d9008c01e00084221c0401f007857e15e87a9007c57e10b86ed006c6121a1401700086d9004c0021a1400f1e7800b0008709001c0060b682e21b940071b882e61bd4003001857e001800a000800e005818a110862a05c8896004401705c8729003c00e001857215e82de10b813e1f9400f001800215c80161a4400b0018002109872e15c80b1001c00615d80020018426002841e1c9856a16a8789002c41e15a87ca00284c2003400b13083ba0418736028868d001c0061078019001c00605c841e000800a15b801e13282a20ba86c5002c41e0028781007c68e1848735005c6121ce400b10780060028172003c22a1af400b0008731001c4260034003001857a0018002109801e008800a00582cd008c42e15f87d5007c00610b857e15c87e618486c9002c49a0024017048808d002c57e002808a1848009004c5721e4400b15f857210b87e5001c426001800a107801215d8781004c0121308031004c2e200483ba009810601c401318486b5002c41e0028426001800e0b381721848015003c09e10b87cd002c0060008426002800e051854200780360ee81120478011007c09e00c400f00e81b20fc809e0b882ee0b1876a09b8861002c0021098006107800a0038172006c42e1e1401305f82ee008400f002800e18486ad003c00e156806a02482be016400f1848665002c09e0028646020875e1df800e1f2400b156809e0064007109800a001841e004856a0ec841e15a879a1b183ba04180760f887b20d6803d004c56a0354007107800a004807a107856e000801e0018781007c00206c82ce148865203080960158049004c4260358426027842615b87c9002c426002801e004402307380e1007c57600e81460ee811212b805600d856a05f866201b4013004841e0148079004c426000842a00285820fb839605f843e14c80ca0bd854e22a81ce004814601083de124806607a87ba10687c5004c1b2004841e1ee40130bd85d205f854e073853222a8012017835e02183e9002c09a01480d5000c00a0008612008857a15f842e1b2801e1e340230008426002861215f80460134003002842600b807e000841e00a82e214b86ae00880ee1d0402b107802713085761af400300b80020b3802e007841e005c42e1b0400300580260b083ba12b805610f839605f85421048036051802206880ce04481e216c806200a836e0dc81ca00082c6157402700585160fb80d20bb85ce0b08199005c41e00980161ab4027156801e18780260248069028c2e201cc2a201c409314880a6160407f184800901cc7420bf83c60f0815900bc41e00b404f020875600886a9011c0b61ae403315d87c900bc55a1df8642191807e006c0be1ad400b00c800a15e802e0b3400b002803215c804e15f81aa0e4801a0fd8522007804609e8452041812603182d61b380de0f887b5013c42600c857202e40330028032013406305181a216c843e05f854202480ce10480ae0d8404f107803f10a87c100cc56a0028061007c14606881220e6400b00c8426002857615b80d6007803e05c82cd00fc03e107878900fc0c2148832610780da1b1401f0fb80d202882ee006840a1738152007802a00f80a9007c1c60728261002c00a013801d002c426002807215a80d60ee835a1b3841e036c1061e687b20f880770b680dd01cc56a035803b14583ba0fb82c206680fe01a400b00e800a007c41e1f7400b0b480da007840e05e82ce14c82fa159827600680c200281ca14782820e8401f00682fa14c80d20968152039856601d826a01c822600740e70be825a054839610f8562104835e0b3801a030800a0728115036c426026400b0fb83960be80da14c80d203085220498326098801a10f81c60fa800900ec42600e8581035c09e1f4403b01a801a05381520bb80a2034817e153803a073802a021809b02787c9021c32e228809501ec42e1f8405b0b28085003c07a0ab817e051840212f805a003806d024c0d60ff408b0b8889619a86b218a85520c080e5020c29e187406b05f82ee096405b0468089012c2fa17e801a024403b22a82f60f68409009c29e1a8400719e80061e582da0be856a0ab8652195840214c803a222829e0b480261d8403b0be82ae1948656100853209c826e1d8876e009c026159854a15180e9009c05a05182ae100853210e84ea139850e03a83e60e7800a0f7804a020833d001c2fa051856a0ab8652195840214c817e) (packedGroup 2 0x2801a0018001002c41e001800a10686dd002c00615d80161de40031dd80021b540070028576006800e0028576001800a130802200084161c040070078022000800a0b0800619f86121b94007008800200282c2001801217186221498719004c2fe)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9922 : (runProg 5 (evenMask 217) (s9922,get4 s9922 0) p9922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h26 h27 h30 h56 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xab:=zu 21 0 [20,17,53] (by decide)
  have Xac:=zs 35 (by decide)
  have Xad:=zu 25 1 [24,29,9] (by decide)
  have Xae:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xaf:=zu 29 1 [28,25,61] (by decide)
  have Xah:=zu 19 1 [17,27,3] (by decide)
  have Xaj:=zu 21 0 [23,5,53] (by decide)
  have Xak:=zu 35 1 [33,39,3] (by decide)
  have Xal:=zu 25 1 [17,9,57] (by decide)
  have Xam:=zu 39 1 [35,47,7] (by decide)
  have Xan:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xap:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xaq:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xar:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xas:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xat:=zu 27 0 [26,31,11] (by decide)
  have Xav:=zu 30 0 [31,26,62] (by decide)
  have Xax:=zu 21 0 [20,23,17] (by decide)
  have Xay:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xaz:=zu 23 0 [19,31,7] (by decide)
  have XaA:=zu 37 1 [36,33,5] (by decide)
  have XaB:=zu 27 1 [19,11,59] (by decide)
  have XaC:=zl 41 1 [40,43,45,33,57] (by decide)
  have XaD:=zu 30 1 [28,22,62] (by decide)
  have XaG:=zu 21 0 [20,5,53] (by decide)
  have XaH:=zu 35 0 [33,39,51] (by decide)
  have XaI:=zu 25 1 [27,29,17] (by decide)
  have XaJ:=zu 39 1 [38,37,7] (by decide)
  have XaK:=zu 29 1 [28,21,61] (by decide)
  have XaM:=zu 19 1 [17,27,51] (by decide)
  have XaN:=zs 33 (by decide)
  have XaO:=zu 21 0 [17,5,53] (by decide)
  have XaP:=zl 35 1 [34,33,43,51,3] (by decide)
  have XaQ:=zu 26 0 [27,24,18] (by decide)
  have XaS:=zs 30 (by decide)
  have XaU:=zu 20 1 [21,22,4] (by decide)
  have XaV:=zu 33 1 [35,37,41] (by decide)
  have XaW:=zl 22 1 [23,20,18,30,54] (by decide)
  have XaX:=zs 37 (by decide)
  have XaY:=zu 27 1 [25,19,11] (by decide)
  have XaZ:=zs 41 (by decide)
  have Xba:=zu 30 0 [28,26,62] (by decide)
  have Xbc:=zu 21 0 [20,23,5] (by decide)
  have Xbd:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xbe:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xbf:=zu 37 1 [39,33,5] (by decide)
  have Xbg:=zs 28 (by decide)
  have Xbh:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xbi:=zu 30 1 [28,14,62] (by decide)
  have Xbl:=zu 21 0 [23,17,5] (by decide)
  have Xbm:=zu 35 0 [33,51,3] (by decide)
  have Xbn:=zu 25 1 [29,17,9] (by decide)
  have Xbo:=zu 39 1 [37,47,7] (by decide)
  have Xbp:=zl 29 1 [28,31,25,21,13] (by decide)
  have Xbr:=zu 19 1 [17,3,51] (by decide)
  have Xbs:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xbt:=zu 21 1 [17,29,5] (by decide)
  have Xbv:=zs 27 (by decide)
  have Xbx:=zu 30 0 [31,28,26] (by decide)
  have Xbz:=zu 20 1 [22,28,4] (by decide)
  have XbA:=zu 33 1 [37,41,49] (by decide)
  have XbB:=zl 22 1 [23,20,30,6,54] (by decide)
  have XbC:=zu 37 0 [33,53,5] (by decide)
  have XbD:=zu 27 1 [25,19,59] (by decide)
  have XbE:=zu 41 0 [33,57,9] (by decide)
  have XbF:=zu 30 0 [26,14,62] (by decide)
  have XbH:=zu 21 0 [20,23,53] (by decide)
  have XbI:=zl 33 1 [32,37,41,49,1] (by decide)
  have XbJ:=zu 24 1 [25,28,8] (by decide)
  have XbK:=zu 38 1 [34,54,6] (by decide)
  have XbL:=zl 28 1 [30,24,20,12,60] (by decide)
  have XbM:=zl 41 1 [40,43,45,57,9] (by decide)
  have XbN:=zu 30 1 [22,14,62] (by decide)
  have XbQ:=zu 21 0 [23,17,53] (by decide)
  have XbR:=zu 35 0 [39,51,3] (by decide)
  have XbS:=zu 25 1 [29,17,57] (by decide)
  have XbT:=zu 39 1 [37,55,7] (by decide)
  have XbU:=zl 29 1 [28,31,25,13,61] (by decide)
  have XbW:=zl 19 1 [18,17,23,27,3] (by decide)
  have XbX:=zl 33 0 [32,35,41,49,1] (by decide)
  have XbY:=zu 22 1 [20,6,54] (by decide)
  have Xca:=zu 27 0 [26,31,19] (by decide)
  have Xcc:=zu 30 0 [31,26,14] (by decide)
  have Xcd:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xce:=zs 21 (by decide)
  have Xcf:=zu 33 1 [37,41,1] (by decide)
  have Xcg:=zu 23 0 [21,31,7] (by decide)
  have Xch:=zu 37 1 [36,33,53] (by decide)
  have Xci:=zu 27 1 [25,11,59] (by decide)
  have Xcj:=zu 41 1 [43,33,57] (by decide)
  have Xck:=zu 30 1 [28,22,14] (by decide)
  have Xcm:=zu 21 0 [20,17,5] (by decide)
  have Xcn:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xco:=zu 25 1 [24,29,17] (by decide)
  have Xcp:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xcq:=zu 29 1 [28,25,21] (by decide)
  have Xcr:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xcs:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xcu:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xcv:=zu 19 0 [27,3,51] (by decide)
  have Xcy:=zl 5 1 [7,1,13,21,37] (by decide)
  have XcA:=zu 9 1 [8,11,41] (by decide)
  have XcC:=zu 3 1 [7,19,35] (by decide)
  have XcD:=zl 14 1 [15,12,10,30,46] (by decide)
  have XcE:=zu 6 1 [7,14,22] (by decide)
  have XcF:=zu 17 1 [19,21,25] (by decide)
  have XcG:=zu 9 1 [11,25,41] (by decide)
  have XcH:=zl 11 1 [10,9,15,3,27] (by decide)
  have XcI:=zl 4 1 [5,6,12,20,36] (by decide)
  have XcJ:=zu 15 1 [14,11,7] (by decide)
  have XcK:=zu 6 1 [2,14,22] (by decide)
  have XcL:=zl 17 1 [16,19,25,1,49] (by decide)
  have XcM:=zl 9 1 [8,13,1,25,41] (by decide)
  have XcN:=zl 11 1 [9,15,3,27,43] (by decide)
  have XcO:=zu 5 1 [7,1,37] (by decide)
  have XcP:=zl 15 1 [13,11,7,31,47] (by decide)
  have XcQ:=zu 7 1 [5,3,39] (by decide)
  have XcR:=zl 18 1 [19,16,26,2,50] (by decide)
  have XcS:=zs 9 (by decide)
  have XcT:=zu 19 1 [18,17,27] (by decide)
  have XcW:=zu 6 1 [7,4,14] (by decide)
  have XcY:=zu 9 1 [8,25,41] (by decide)
  have XcZ:=zu 11 0 [9,3,27] (by decide)
  have Xda:=zu 3 1 [11,19,35] (by decide)
  have Xdb:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xdc:=zu 6 1 [7,14,38] (by decide)
  have Xdd:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xde:=zu 9 1 [1,25,41] (by decide)
  have Xdf:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xdg:=zu 5 0 [7,13,21] (by decide)
  have Xdh:=zu 15 1 [14,11,47] (by decide)
  have Xdi:=zu 6 1 [14,22,38] (by decide)
  have Xdj:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xdk:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xdm:=zl 5 1 [4,7,1,13,21] (by decide)
  have Xdo:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xdp:=zs 19 (by decide)
  have Xdq:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xdr:=zu 19 1 [18,17,3] (by decide)
  have Xdt:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xdu:=zu 6 1 [7,4,22] (by decide)
  have Xdw:=zu 9 1 [11,1,25] (by decide)
  have Xdx:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xdy:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xdz:=zl 14 1 [15,10,6,30,46] (by decide)
  have XdA:=zu 6 1 [7,22,38] (by decide)
  have XdB:=zl 17 1 [16,19,21,25,49] (by decide)
  have XdC:=zl 9 1 [8,11,13,1,25] (by decide)
  have XdD:=zl 11 1 [10,9,3,27,43] (by decide)
  have XdE:=zu 5 0 [7,21,37] (by decide)
  have XdF:=zu 15 1 [14,7,47] (by decide)
  have XdG:=zs 7 (by decide)
  have XdH:=zl 18 0 [19,16,22,2,50] (by decide)
  have XdI:=zu 10 0 [11,26,42] (by decide)
  have XdK:=zl 5 1 [4,7,13,21,37] (by decide)
  have XdN:=zu 19 0 [18,3,51] (by decide)
  have XdO:=zu 9 1 [8,11,25] (by decide)
  have XdP:=zu 19 1 [18,17,51] (by decide)
  have XdR:=zu 3 1 [7,11,19] (by decide)
  have XdS:=zl 14 1 [15,12,10,6,46] (by decide)
  have XdT:=zu 6 1 [7,2,14] (by decide)
  have XdV:=zu 9 1 [11,1,41] (by decide)
  have XdW:=zu 11 1 [9,3,43] (by decide)
  have XdY:=zl 14 1 [12,10,6,30,46] (by decide)
  have XdZ:=zu 6 1 [4,14,22] (by decide)
  have Xea:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xeb:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xec:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xed:=zu 5 1 [4,7,37] (by decide)
  have Xee:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xef:=zu 7 1 [6,5,3] (by decide)
  have Xeg:=zu 18 1 [19,22,50] (by decide)
  have Xeh:=zu 10 0 [14,26,42] (by decide)
  have Xej:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xem:=zu 19 0 [23,3,51] (by decide)
  have Xep:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xer:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xet:=zu 3 1 [2,11,19] (by decide)
  have Xev:=zu 51 1 [59,35,19] (by decide)
  have Xew:=zc 5 (by decide)
  have Xey:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xez:=zu 57 1 [56,41,25] (by decide)
  have XeC:=zs 61 (by decide)
  have XeE:=zs 53 (by decide)
  have XeG:=zu 57 1 [59,41,25] (by decide)
  have XeJ:=zl 51 0 [50,49,55,59,19] (by decide)
  have XeK:=zu 54 1 [55,62,22] (by decide)
  have XeO:=zl 3 0 [2,1,11,19,35] (by decide)
  have XeQ:=zl 51 0 [49,55,59,35,19] (by decide)
  have XeR:=zu 55 1 [54,53,51] (by decide)
  have XeU:=zl 57 0 [56,61,49,41,25] (by decide)
  have XeY:=zu 3 1 [1,7,11] (by decide)
  have Xfa:=zc 3 (by decide)
  have Xfd:=zu 57 1 [59,61,41] (by decide)
  have Xfh:=zu 53 0 [61,37,21] (by decide)
  have Xfj:=zu 57 1 [61,41,25] (by decide)
  have Xfm:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xfn:=zu 54 1 [52,62,22] (by decide)
  have Xfo:=zc 4 (by decide)
  have Xfs:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xfu:=zu 51 1 [50,59,19] (by decide)
  have Xfy:=zu 57 1 [56,59,41] (by decide)
  have XfC:=zu 3 1 [1,11,19] (by decide)
  have XfG:=zu 57 1 [59,49,41] (by decide)
  have XfK:=zl 53 1 [52,55,49,61,21] (by decide)
  have XfL:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XfM:=zl 57 1 [56,61,49,41,25] (by decide)
  have XfP:=zl 51 0 [50,49,59,35,19] (by decide)
  have XfQ:=zu 54 1 [50,62,22] (by decide)
  have XfT:=zl 59 1 [58,57,51,43,27] (by decide)
  have XfU:=zl 3 0 [1,7,11,19,35] (by decide)
  have XfW:=zu 51 1 [49,59,19] (by decide)
  have XfX:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xga:=zu 57 1 [56,59,25] (by decide)
  have Xgh:=zu 57 1 [59,49,25] (by decide)
  have Xgj:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xgk:=zl 51 0 [50,49,55,59,35] (by decide)
  have Xgl:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xgn:=zu 58 0 [62,42,26] (by decide)
  have Xgo:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xgq:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xgr:=zu 54 1 [62,38,22] (by decide)
  have Xgv:=zu 3 1 [2,7,11] (by decide)
  have Xgx:=zu 51 1 [55,59,19] (by decide)
  have Xgy:=zl 57 0 [56,59,61,49,25] (by decide)
  have Xgz:=zc 11 (by decide)
  have XgA:=zc 0 (by decide)
  have XgB:=zc 1 (by decide)
  have XgD:=zu 38 0 [39,54,6] (by decide)
  have XgE:=zu 25 1 [27,17,9] (by decide)
  have XgH:=zl 35 1 [33,39,43,51,3] (by decide)
  have XgI:=zl 49 1 [51,53,57,33,17] (by decide)
  have XgJ:=zu 21 1 [17,29,53] (by decide)
  have XgK:=zu 39 0 [38,37,35] (by decide)
  have XgL:=zu 53 1 [52,55,21] (by decide)
  have XgM:=zu 26 0 [24,30,58] (by decide)
  have XgO:=zu 37 0 [36,33,5] (by decide)
  have XgP:=zs 51 (by decide)
  have XgQ:=zl 22 1 [23,20,18,6,54] (by decide)
  have XgR:=zu 39 1 [38,35,7] (by decide)
  have XgS:=zl 54 0 [55,52,50,62,22] (by decide)
  have XgT:=zl 27 1 [26,25,31,19,11] (by decide)
  have XgU:=zu 59 1 [58,57,63] (by decide)
  have XgW:=zl 19 1 [17,23,27,3,51] (by decide)
  have XgX:=zu 51 1 [55,59,35] (by decide)
  have XgY:=zu 24 1 [25,28,56] (by decide)
  have XgZ:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xha:=zu 28 1 [29,24,12] (by decide)
  have Xhc:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xhe:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xhf:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xhg:=zu 25 1 [29,9,57] (by decide)
  have Xhh:=zu 57 0 [56,61,41] (by decide)
  have Xhk:=zu 22 1 [20,18,30] (by decide)
  have Xhl:=zu 39 0 [38,35,7] (by decide)
  have Xhm:=zu 53 1 [55,49,21] (by decide)
  have Xhn:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xhp:=zu 57 1 [49,41,25] (by decide)
  have Xhq:=zu 33 1 [35,41,1] (by decide)
  have Xhs:=zu 37 0 [39,53,5] (by decide)
  have Xht:=zu 23 0 [21,19,7] (by decide)
  have Xhu:=zu 39 1 [37,35,55] (by decide)
  have Xhv:=zu 54 1 [55,50,38] (by decide)
  have Xhw:=zu 28 0 [30,24,60] (by decide)
  have Xhy:=zu 59 1 [57,63,51] (by decide)
  have XhB:=zl 20 0 [21,22,16,28,52] (by decide)
  have XhC:=zu 37 1 [33,45,53] (by decide)
  have XhD:=zl 51 1 [50,49,55,35,19] (by decide)
  have XhE:=zl 24 1 [25,28,16,8,56] (by decide)
  have XhG:=zu 55 1 [54,51,39] (by decide)
  have XhJ:=zu 35 1 [33,51,3] (by decide)
  have XhL:=zl 21 0 [20,23,17,29,5] (by decide)
  have XhM:=zu 38 1 [36,54,6] (by decide)
  have XhN:=zu 53 0 [49,61,37] (by decide)
  have XhP:=zl 47 0 [46,45,43,39,63] (by decide)
  have XhR:=zu 22 1 [20,30,54] (by decide)
  have XhS:=zu 39 0 [37,47,7] (by decide)
  have XhU:=zl 33 1 [32,35,37,41,49] (by decide)
  have XhW:=zl 37 0 [36,39,45,53,5] (by decide)
  have XhX:=zu 51 1 [50,55,35] (by decide)
  have XhY:=zl 23 0 [22,21,19,31,55] (by decide)
  have XhZ:=zu 54 1 [55,38,22] (by decide)
  have Xia:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xic:=zu 59 1 [63,51,27] (by decide)
  have Xie:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xig:=zu 25 1 [24,27,57] (by decide)
  have Xih:=zu 55 1 [53,63,39] (by decide)
  have Xii:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xik:=zu 31 0 [30,27,23] (by decide)
  have Xim:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xin:=zu 21 1 [20,29,5] (by decide)
  have Xio:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xip:=zu 26 0 [27,30,10] (by decide)
  have Xir:=zu 33 0 [35,41,1] (by decide)
  have Xis:=zu 47 1 [45,39,63] (by decide)
  have Xiu:=zu 22 1 [18,6,54] (by decide)
  have Xiv:=zu 39 1 [38,37,47] (by decide)
  have Xiw:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xiy:=zu 51 1 [49,55,59] (by decide)
  have Xiz:=zs 24 (by decide)
  have XiA:=zu 39 1 [47,55,7] (by decide)
  have XiB:=zl 28 0 [30,24,20,12,60] (by decide)
  have XiD:=zl 20 1 [21,16,28,4,52] (by decide)
  have XiE:=zl 37 1 [36,33,45,53,5] (by decide)
  have XiF:=zu 25 1 [24,17,9] (by decide)
  have XiH:=zu 61 0 [60,57,53] (by decide)
  have XiJ:=zl 35 0 [34,33,39,43,51] (by decide)
  have XiK:=zu 38 0 [36,54,6] (by decide)
  have XiM:=zu 25 1 [27,17,57] (by decide)
  have XiN:=zu 41 1 [45,33,9] (by decide)
  have XiP:=zl 31 0 [30,27,23,15,63] (by decide)
  have XiR:=zs 36 (by decide)
  have XiS:=zs 50 (by decide)
  have XiT:=zu 21 1 [17,5,53] (by decide)
  have XiU:=zu 39 0 [38,37,47] (by decide)
  have XiV:=zu 53 1 [52,37,21] (by decide)
  have XiW:=zu 26 0 [24,18,10] (by decide)
  have XiY:=zu 33 1 [35,37,49] (by decide)
  have XiZ:=zu 37 0 [36,53,5] (by decide)
  have Xja:=zu 39 1 [38,47,7] (by decide)
  have Xjb:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xjc:=zu 59 1 [58,63,51] (by decide)
  have Xjf:=zs 20 (by decide)
  have Xjg:=zu 37 1 [39,45,53] (by decide)
  have Xjh:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xji:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xjj:=zu 55 1 [54,53,63] (by decide)
  have Xjk:=zu 28 1 [29,20,12] (by decide)
  have Xjm:=zu 30 0 [28,14,62] (by decide)
  have Xjn:=zu 35 1 [34,39,51] (by decide)
  have Xjp:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xjq:=zu 57 0 [61,49,41] (by decide)
  have Xjs:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xju:=zu 22 1 [20,18,6] (by decide)
  have Xjv:=zu 39 0 [38,47,7] (by decide)
  have Xjw:=zu 53 1 [55,61,37] (by decide)
  have Xjx:=zl 26 0 [24,30,18,10,58] (by decide)
  have Xjz:=zu 33 1 [35,49,1] (by decide)
  have XjB:=zu 19 1 [18,27,51] (by decide)
  have XjC:=zu 39 1 [37,35,7] (by decide)
  have XjD:=zu 54 1 [55,50,22] (by decide)
  have XjE:=zu 28 0 [24,20,12] (by decide)
  have XjG:=zu 59 1 [57,63,27] (by decide)
  have XjI:=zl 20 0 [21,22,16,4,52] (by decide)
  have XjJ:=zu 37 1 [33,45,5] (by decide)
  have XjK:=zs 52 (by decide)
  have XjL:=zl 24 1 [26,28,16,8,56] (by decide)
  have XjN:=zu 55 1 [54,63,39] (by decide)
  have XjQ:=zu 35 1 [39,43,51] (by decide)
  have XjR:=zu 21 1 [20,17,29] (by decide)
  have XjS:=zu 26 0 [27,24,10] (by decide)
  have XjU:=zl 47 0 [46,45,43,39,15] (by decide)
  have XjX:=zu 39 0 [35,47,7] (by decide)
  have XjY:=zl 53 1 [52,55,49,37,21] (by decide)
  have XjZ:=zu 27 0 [26,19,11] (by decide)
  have Xkb:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xkd:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xke:=zu 51 1 [50,55,19] (by decide)
  have Xkf:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xkg:=zu 39 1 [35,47,55] (by decide)
  have Xkh:=zu 54 1 [52,62,38] (by decide)
  have Xki:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xkj:=zu 59 1 [51,43,27] (by decide)
  have Xkk:=zu 35 0 [34,33,51] (by decide)
  have Xkm:=zu 20 1 [21,22,52] (by decide)
  have Xkn:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xkp:=zu 55 1 [51,63,39] (by decide)
  have Xks:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xku:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xkw:=zu 21 1 [20,29,53] (by decide)
  have Xkx:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xky:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xkz:=zu 26 0 [27,30,58] (by decide)
  have XkB:=zu 47 1 [45,63,15] (by decide)
  have XkC:=zu 22 1 [30,6,54] (by decide)
  have XkD:=zu 39 1 [38,37,55] (by decide)
  have XkE:=zs 54 (by decide)
  have XkH:=zs 34 (by decide)
  have XkJ:=zl 19 1 [18,17,23,3,51] (by decide)
  have XkK:=zu 51 1 [49,55,35] (by decide)
  have XkL:=zu 24 0 [26,28,56] (by decide)
  have XkM:=zl 39 1 [38,37,35,47,55] (by decide)
  have XkN:=zu 54 1 [50,38,22] (by decide)
  have XkO:=zu 28 1 [29,30,24] (by decide)
  have XkQ:=zu 35 0 [33,39,3] (by decide)
  have XkR:=zl 37 1 [39,33,45,53,5] (by decide)
  have XkT:=zl 41 0 [40,43,45,33,57] (by decide)
  have XkU:=zl 56 0 [57,58,60,40,24] (by decide)
  have XkW:=zl 61 0 [60,63,57,53,45] (by decide)
  have XkX:=zu 30 0 [31,14,62] (by decide)
  have XkZ:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xlb:=zu 38 0 [34,54,6] (by decide)
  have Xld:=zu 41 1 [33,57,9] (by decide)
  have Xle:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xli:=zu 21 1 [29,5,53] (by decide)
  have Xlj:=zu 39 0 [38,37,7] (by decide)
  have Xlk:=zu 53 1 [55,49,61] (by decide)
  have Xll:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xlm:=zu 57 1 [61,49,41] (by decide)
  have Xln:=zu 33 1 [35,37,1] (by decide)
  have Xlp:=zu 37 0 [39,33,53] (by decide)
  have Xlq:=zl 22 1 [23,18,30,6,54] (by decide)
  have Xlr:=zu 39 1 [38,55,7] (by decide)
  have Xls:=zu 54 1 [55,52,38] (by decide)
  have Xlt:=zu 28 0 [30,24,20] (by decide)
  have Xlu:=zu 59 1 [58,63,27] (by decide)
  have Xlx:=zu 20 0 [28,4,52] (by decide)
  have Xly:=zu 37 1 [39,45,5] (by decide)
  have Xlz:=zu 51 1 [55,35,19] (by decide)
  have XlA:=zl 24 1 [25,26,28,16,56] (by decide)
  have XlB:=zs 40 (by decide)
  have XlC:=zu 55 1 [54,53,39] (by decide)
  have XlD:=zu 28 1 [29,20,60] (by decide)
  have XlF:=zu 35 1 [33,39,51] (by decide)
  have XlG:=zl 38 0 [39,34,46,54,6] (by decide)
  have XlH:=zu 53 0 [52,61,37] (by decide)
  have XlI:=zl 25 1 [24,27,17,9,57] (by decide)
  have XlK:=zu 22 1 [20,18,54] (by decide)
  have XlL:=zu 39 0 [37,35,47] (by decide)
  have XlM:=zu 53 1 [55,37,21] (by decide)
  have XlO:=zs 58 (by decide)
  have XlP:=zu 19 1 [18,3,51] (by decide)
  have XlQ:=zl 37 0 [36,39,33,45,53] (by decide)
  have XlR:=zu 39 1 [37,47,55] (by decide)
  have XlS:=zu 54 1 [55,62,38] (by decide)
  have XlT:=zu 28 0 [24,20,60] (by decide)
  have XlV:=zu 59 1 [57,51,27] (by decide)
  have XlY:=zl 20 0 [21,16,28,4,52] (by decide)
  have XlZ:=zu 37 1 [33,53,5] (by decide)
  have Xmb:=zu 25 1 [24,27,29] (by decide)
  have Xmc:=zu 55 1 [53,51,63] (by decide)
  have Xmf:=zu 35 1 [39,51,3] (by decide)
  have Xmh:=zu 21 1 [20,17,5] (by decide)
  have Xmi:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xmj:=zl 53 0 [52,55,49,61,37] (by decide)
  have Xmk:=zu 26 0 [27,24,58] (by decide)
  have Xml:=zu 33 0 [35,37,41] (by decide)
  have Xmm:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xmp:=zu 22 1 [18,30,6] (by decide)
  have Xmq:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xmr:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xms:=zu 27 0 [31,19,11] (by decide)
  have Xmu:=zu 58 0 [50,42,26] (by decide)
  have Xmw:=zu 19 1 [27,3,51] (by decide)
  have Xmx:=zu 37 1 [36,39,53] (by decide)
  have Xmy:=zu 51 1 [50,59,35] (by decide)
  have Xmz:=zl 23 0 [22,21,31,7,55] (by decide)
  have XmA:=zl 28 0 [29,30,20,12,60] (by decide)
  have XmB:=zu 35 0 [34,33,3] (by decide)
  have XmC:=zl 37 1 [36,39,33,53,5] (by decide)
  have XmE:=zl 55 1 [54,53,51,39,23] (by decide)
  have XmG:=zl 60 1 [61,62,56,52,28] (by decide)
  have XmH:=zl 31 0 [30,29,27,23,63] (by decide)
  have XmI:=zl 45 1 [47,41,37,61,13] (by decide)
  have XmJ:=zu 21 1 [20,5,53] (by decide)
  have XmK:=zu 53 1 [52,55,61] (by decide)
  have XmL:=zu 26 0 [24,30,18] (by decide)
  have XmN:=zu 57 1 [59,61,25] (by decide)
  have XmO:=zu 47 1 [43,63,15] (by decide)
  have XmP:=zu 37 0 [36,39,5] (by decide)
  have XmQ:=zu 54 0 [52,62,38] (by decide)
  have XmV:=zl 19 1 [18,17,27,3,51] (by decide)
  have XmW:=zu 37 1 [36,53,5] (by decide)
  have XmX:=zu 51 1 [49,59,35] (by decide)
  have XmY:=zl 39 1 [38,37,35,47,7] (by decide)
  have XmZ:=zu 28 1 [29,30,20] (by decide)
  have Xnb:=zu 35 0 [33,43,3] (by decide)
  have Xnc:=zs 38 (by decide)
  have Xne:=zu 25 1 [27,29,9] (by decide)
  have Xnf:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xnh:=zu 30 0 [31,28,14] (by decide)
  have Xnj:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xnk:=zu 30 0 [28,26,14] (by decide)
  have Xnm:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xnn:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xnp:=zs 57 (by decide)
  have Xnq:=zs 32 (by decide)
  have Xns:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xnt:=zu 39 0 [38,35,47] (by decide)
  have Xnu:=zu 53 1 [55,49,37] (by decide)
  have Xnv:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xnw:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xnx:=zu 33 1 [35,41,49] (by decide)
  have Xnz:=zu 37 0 [39,33,5] (by decide)
  have XnA:=zu 23 0 [21,19,31] (by decide)
  have XnB:=zu 39 1 [37,35,47] (by decide)
  have XnC:=zu 54 1 [55,52,22] (by decide)
  have XnD:=zu 28 0 [30,24,12] (by decide)
  have XnE:=zs 43 (by decide)
  have XnF:=zu 59 1 [58,51,27] (by decide)
  have XnI:=zl 20 0 [21,22,16,28,4] (by decide)
  have XnJ:=zu 37 1 [39,53,5] (by decide)
  have XnK:=zl 24 1 [25,26,16,8,56] (by decide)
  have XnM:=zu 55 1 [54,51,63] (by decide)
  have XnP:=zu 38 1 [39,54,6] (by decide)
  have XnQ:=zu 53 0 [52,61,21] (by decide)
  have XnR:=zu 26 0 [27,24,30] (by decide)
  have XnS:=zl 41 1 [40,45,33,57,9] (by decide)
  have XnT:=zs 47 (by decide)
  have XnW:=zu 22 1 [20,30,6] (by decide)
  have XnX:=zu 39 0 [37,35,7] (by decide)
  have XnY:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xoc:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xod:=zu 51 1 [50,55,59] (by decide)
  have Xoe:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xof:=zl 28 0 [29,30,24,20,12] (by decide)
  have Xoh:=zu 59 1 [63,51,43] (by decide)
  have Xoi:=zu 20 1 [21,22,28] (by decide)
  have Xoj:=zu 37 1 [45,53,5] (by decide)
  have Xol:=zu 25 1 [24,27,17] (by decide)
  have Xom:=zu 55 1 [53,51,39] (by decide)
  have Xon:=zu 29 1 [25,21,61] (by decide)
  have Xop:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xor:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xot:=zu 21 1 [20,17,53] (by decide)
  have Xou:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xov:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xow:=zu 26 0 [27,30,18] (by decide)
  have Xoy:=zu 57 1 [56,61,41] (by decide)
  have Xoz:=zu 33 0 [35,41,49] (by decide)
  have XoA:=zl 47 0 [46,45,39,63,15] (by decide)
  have XoC:=zu 22 1 [18,30,54] (by decide)
  have XoD:=zu 39 1 [38,37,35] (by decide)
  have XoE:=zl 27 0 [25,31,19,11,59] (by decide)
  have XoG:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XoH:=zu 37 1 [36,39,5] (by decide)
  have XoI:=zl 23 0 [21,19,31,7,55] (by decide)
  have XoJ:=zu 39 1 [35,55,7] (by decide)
  have XoK:=zu 54 1 [50,62,38] (by decide)
  have XoL:=zl 28 0 [29,24,20,12,60] (by decide)
  have XoM:=zs 60 (by decide)
  have XoN:=zu 35 0 [34,51,3] (by decide)
  have XoO:=zs 49 (by decide)
  have XoP:=zu 20 1 [22,28,52] (by decide)
  have XoQ:=zl 37 1 [36,39,45,53,5] (by decide)
  have XoS:=zu 25 1 [24,29,57] (by decide)
  have XoT:=zu 41 0 [43,57,9] (by decide)
  have XoU:=zs 56 (by decide)
  have XoV:=zl 29 1 [31,25,21,13,61] (by decide)
  have XoY:=zl 35 1 [34,39,43,51,3] (by decide)
  have XoZ:=zs 39 (by decide)
  have Xpa:=zu 53 1 [52,55,37] (by decide)
  have Xpb:=zu 26 0 [24,30,10] (by decide)
  have Xpd:=zu 47 1 [39,63,15] (by decide)
  have Xpe:=zu 37 0 [36,33,53] (by decide)
  have Xpf:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xpg:=zu 39 1 [38,35,55] (by decide)
  have Xph:=zu 54 0 [50,62,38] (by decide)
  have Xpk:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xpl:=zu 37 1 [39,33,53] (by decide)
  have Xpm:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xpn:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xpo:=zu 28 1 [29,24,20] (by decide)
  have Xps:=zu 38 0 [39,34,54] (by decide)
  have Xpt:=zu 25 1 [27,29,57] (by decide)
  have Xpu:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xpw:=zu 30 0 [31,28,62] (by decide)
  have Xpy:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xpz:=zp false [5,17,23] [] 0 0 (by decide)
  have XpA:=zb 57 1 (by decide)
  have XpB:=zp true [13,41,55] [] 0 0 (by decide)
  have XpC:=zp false [15,20,27] [] 0 0 (by decide)
  have XpD:=zp true [41,47] [16] 1 0 (by decide)
  have XpE:=zp true [19,21,41] [] 0 0 (by decide)
  have XpF:=zp false [17,23,53] [] 0 0 (by decide)
  have XpG:=zl 63 1 [62,61,55,47,31] (by decide)
  have XpH:=zp true [11,13,47] [] 0 0 (by decide)
  have XpI:=zp true [25,47,55] [] 0 0 (by decide)
  have XpJ:=zp true [11,47,61] [] 0 0 (by decide)
  have XpK:=zp true [37,47,62] [] 0 0 (by decide)
  have XpL:=zp false [5,23,53] [] 0 0 (by decide)
  have XpM:=zc 8 (by decide)
  have XpN:=zp true [13,47,62] [] 0 0 (by decide)
  have XpO:=zp false [15,20,53] [] 0 0 (by decide)
  have XpP:=zp true [47,55] [16] 1 0 (by decide)
  have XpQ:=zp true [19,25,37] [] 0 0 (by decide)
  have XpR:=zb 3 4 (by decide)
  have XpS:=zp true [11,14,55] [] 0 0 (by decide)
  have XpT:=zp true [25,55,62] [] 0 0 (by decide)
  have XpU:=zp true [13,19,21] [] 0 0 (by decide)
  have XpV:=zp true [41,47,62] [] 0 0 (by decide)
  have XpW:=zp false [9,15,23] [] 0 0 (by decide)
  have XpX:=zc 6 (by decide)
  have XpY:=zp true [14,19,21] [] 0 0 (by decide)
  have XpZ:=zp false [15,23,30] [] 0 0 (by decide)
  have Xqa:=zu 62 1 [63,60,54] (by decide)
  have Xqb:=zp true [55,62] [16] 1 0 (by decide)
  have Xqc:=zp true [19,47,55] [] 0 0 (by decide)
  have Xqd:=zb 9 5 (by decide)
  have Xqe:=zp true [11,19,47] [] 0 0 (by decide)
  have Xqf:=zp true [31,47,61] [] 0 0 (by decide)
  have Xqg:=zb 33 5 (by decide)
  have Xqh:=zp true [13,28,31] [] 0 0 (by decide)
  have Xqi:=zp true [47,61,62] [] 0 0 (by decide)
  have Xqj:=zp false [15,18,20] [] 0 0 (by decide)
  have Xqk:=zp true [13,41] [32] 0 1 (by decide)
  have Xql:=zp true [14,47,55] [] 0 0 (by decide)
  have Xqm:=zp false [15,23,53] [] 0 0 (by decide)
  have Xqn:=zu 63 1 [62,59,47] (by decide)
  have Xqo:=zp true [7,41,55] [] 0 0 (by decide)
  have Xqp:=zp true [21,47,62] [] 0 0 (by decide)
  have Xqq:=zb 14 5 (by decide)
  have Xqr:=zp true [11,25,55] [] 0 0 (by decide)
  have Xqs:=zp true [35,47,62] [] 0 0 (by decide)
  have Xqt:=zb 51 1 (by decide)
  have Xqu:=zp true [13,31,61] [] 0 0 (by decide)
  have Xqv:=zp false [5,15,20] [] 0 0 (by decide)
  have Xqw:=zp false [5,17,53] [] 0 0 (by decide)
  have Xqx:=zb 57 3 (by decide)
  have Xqy:=zp true [13,41,61] [] 0 0 (by decide)
  have Xqz:=zp false [15,20,33] [] 0 0 (by decide)
  have XqA:=zp true [41,47] [32] 0 1 (by decide)
  have XqB:=zp true [19,21,47] [] 0 0 (by decide)
  have XqC:=zp false [20,23,53] [] 0 0 (by decide)
  have XqD:=zp true [11,13,55] [] 0 0 (by decide)
  have XqE:=zp true [25,47,61] [] 0 0 (by decide)
  have XqF:=zb 31 0 (by decide)
  have XqG:=zp true [11,47,62] [] 0 0 (by decide)
  have XqH:=zp true [37,55,61] [] 0 0 (by decide)
  have XqI:=zp false [6,15,20] [] 0 0 (by decide)
  have XqJ:=zp true [13,55,61] [] 0 0 (by decide)
  have XqK:=zp false [15,20,57] [] 0 0 (by decide)
  have XqL:=zu 61 1 [57,53,29] (by decide)
  have XqM:=zp true [47,55] [32] 0 1 (by decide)
  have XqN:=zp true [19,25,41] [] 0 0 (by decide)
  have XqO:=zb 3 5 (by decide)
  have XqP:=zp true [11,19,21] [] 0 0 (by decide)
  have XqQ:=zp true [28,47,55] [] 0 0 (by decide)
  have XqR:=zb 33 1 (by decide)
  have XqS:=zp true [13,25,47] [] 0 0 (by decide)
  have XqT:=zp true [41,55,61] [] 0 0 (by decide)
  have XqU:=zp false [15,17,20] [] 0 0 (by decide)
  have XqV:=zb 62 4 (by decide)
  have XqW:=zp true [14,25,47] [] 0 0 (by decide)
  have XqX:=zp false [15,23,33] [] 0 0 (by decide)
  have XqY:=zl 62 1 [60,58,54,46,30] (by decide)
  have XqZ:=zp true [7,11,47] [] 0 0 (by decide)
  have Xra:=zp true [21,31,55] [] 0 0 (by decide)
  have Xrb:=zb 11 2 (by decide)
  have Xrc:=zp true [11,21,55] [] 0 0 (by decide)
  have Xrd:=zp true [31,47,62] [] 0 0 (by decide)
  have Xre:=zp true [13,28,62] [] 0 0 (by decide)
  have Xrf:=zp true [55,61,62] [] 0 0 (by decide)
  have Xrg:=zp false [15,18,23] [] 0 0 (by decide)
  have Xrh:=zp true [13,47] [32] 0 1 (by decide)
  have Xri:=zp true [14,47,62] [] 0 0 (by decide)
  have Xrj:=zp false [15,23,57] [] 0 0 (by decide)
  have Xrk:=zu 63 1 [61,59,55] (by decide)
  have Xrl:=zp true [7,41,61] [] 0 0 (by decide)
  have Xrm:=zp true [25,31,47] [] 0 0 (by decide)
  have Xrn:=zb 18 0 (by decide)
  have Xro:=zp true [11,41,47] [] 0 0 (by decide)
  have Xrp:=zp true [35,55,62] [] 0 0 (by decide)
  have Xrq:=zb 51 4 (by decide)
  have Xrr:=zp true [13,31,62] [] 0 0 (by decide)
  have Xrs:=zp false [5,15,23] [] 0 0 (by decide)
  have Xrt:=zp false [5,20,23] [] 0 0 (by decide)
  have Xru:=zb 57 4 (by decide)
  have Xrv:=zp true [13,47,55] [] 0 0 (by decide)
  have Xrw:=zp false [15,20,39] [] 0 0 (by decide)
  have Xrx:=zp true [41,55] [16] 1 0 (by decide)
  have Xry:=zp true [19,21,55] [] 0 0 (by decide)
  have Xrz:=zp false [23,27,30] [] 0 0 (by decide)
  have XrA:=zp true [11,13,61] [] 0 0 (by decide)
  have XrB:=zp true [25,47,62] [] 0 0 (by decide)
  have XrC:=zb 31 2 (by decide)
  have XrD:=zp true [11,55,61] [] 0 0 (by decide)
  have XrE:=zp true [41,47,55] [] 0 0 (by decide)
  have XrF:=zp false [6,15,23] [] 0 0 (by decide)
  have XrG:=zp true [13,55,62] [] 0 0 (by decide)
  have XrH:=zp false [15,23,24] [] 0 0 (by decide)
  have XrI:=zs 62 (by decide)
  have XrJ:=zp true [47,61] [32] 0 1 (by decide)
  have XrK:=zp true [19,25,47] [] 0 0 (by decide)
  have XrL:=zb 9 3 (by decide)
  have XrM:=zp true [11,19,25] [] 0 0 (by decide)
  have XrN:=zp true [28,47,62] [] 0 0 (by decide)
  have XrO:=zb 33 3 (by decide)
  have XrP:=zp true [13,25,55] [] 0 0 (by decide)
  have XrQ:=zp true [41,55,62] [] 0 0 (by decide)
  have XrR:=zp false [15,17,23] [] 0 0 (by decide)
  have XrS:=zb 62 5 (by decide)
  have XrT:=zp true [14,25,55] [] 0 0 (by decide)
  have XrU:=zp false [15,23,39] [] 0 0 (by decide)
  have XrV:=zu 63 1 [62,61,59] (by decide)
  have XrW:=zp true [7,11,55] [] 0 0 (by decide)
  have XrX:=zp true [21,41,47] [] 0 0 (by decide)
  have XrY:=zb 14 0 (by decide)
  have XrZ:=zp true [11,25,41] [] 0 0 (by decide)
  have Xsa:=zp true [31,55,61] [] 0 0 (by decide)
  have Xsb:=zc 10 (by decide)
  have Xsc:=zp true [13,31,47] [] 0 0 (by decide)
  have Xsd:=zp false [3,15,20] [] 0 0 (by decide)
  have Xse:=zp false [15,20,23] [] 0 0 (by decide)
  have Xsf:=zp true [13,55] [32] 0 1 (by decide)
  have Xsg:=zp true [14,55,62] [] 0 0 (by decide)
  have Xsh:=zp false [17,20,23] [] 0 0 (by decide)
  have Xsi:=zu 63 1 [61,59,47] (by decide)
  have Xsj:=zp true [7,47,55] [] 0 0 (by decide)
  have Xsk:=zp true [25,31,55] [] 0 0 (by decide)
  have Xsl:=zb 18 5 (by decide)
  have Xsm:=zp true [11,41,55] [] 0 0 (by decide)
  have Xsn:=zp true [37,47,55] [] 0 0 (by decide)
  have Xso:=zb 51 5 (by decide)
  have Xsp:=zp true [13,37,41] [] 0 0 (by decide)
  have Xsq:=zp false [5,15,53] [] 0 0 (by decide)
  have Xsr:=zp false [5,20,53] [] 0 0 (by decide)
  have Xss:=zb 57 5 (by decide)
  have Xst:=zp true [13,47,61] [] 0 0 (by decide)
  have Xsu:=zp false [15,20,51] [] 0 0 (by decide)
  have Xsv:=zp true [41,55] [32] 0 1 (by decide)
  have Xsw:=zp true [19,21,62] [] 0 0 (by decide)
  have Xsx:=zp true [11,14,47] [] 0 0 (by decide)
  have Xsy:=zp true [25,55,61] [] 0 0 (by decide)
  have Xsz:=zb 31 5 (by decide)
  have XsA:=zp true [11,55,62] [] 0 0 (by decide)
  have XsB:=zp true [41,47,61] [] 0 0 (by decide)
  have XsC:=zp false [9,15,20] [] 0 0 (by decide)
  have XsD:=zb 62 0 (by decide)
  have XsE:=zp true [13,61,62] [] 0 0 (by decide)
  have XsF:=zp false [15,23,27] [] 0 0 (by decide)
  have XsG:=zl 62 0 [63,60,58,46,30] (by decide)
  have XsH:=zp true [55,61] [32] 0 1 (by decide)
  have XsI:=zp true [19,41,47] [] 0 0 (by decide)
  have XsJ:=zb 9 4 (by decide)
  have XsK:=zp true [11,19,35] [] 0 0 (by decide)
  have XsL:=zp true [31,47,55] [] 0 0 (by decide)
  have XsM:=zb 33 4 (by decide)
  have XsN:=zp true [13,25,61] [] 0 0 (by decide)
  have XsO:=zp true [47,55,62] [] 0 0 (by decide)
  have XsP:=zp false [15,17,53] [] 0 0 (by decide)
  have XsQ:=zp true [13,41] [16] 1 0 (by decide)
  have XsR:=zp true [14,41,55] [] 0 0 (by decide)
  have XsS:=zp false [15,23,51] [] 0 0 (by decide)
  have XsT:=zu 63 1 [62,59,55] (by decide)
  have XsU:=zp true [7,13,41] [] 0 0 (by decide)
  have XsV:=zp true [21,47,55] [] 0 0 (by decide)
  have XsW:=zb 14 4 (by decide)
  have XsX:=zp true [11,25,47] [] 0 0 (by decide)
  have XsY:=zp true [31,61,62] [] 0 0 (by decide)
  have XsZ:=zb 51 0 (by decide)
  have Xta:=zp true [13,31,55] [] 0 0 (by decide)
  have Xtb:=zp false [3,15,23] [] 0 0 (by decide)
  have Xtc:=zp false [15,20,24] [] 0 0 (by decide)
  have Xtd:=zp true [13,61] [32] 0 1 (by decide)
  have Xte:=zp true [19,21,31] [] 0 0 (by decide)
  have Xtf:=zp false [17,20,53] [] 0 0 (by decide)
  have Xtg:=zu 63 1 [59,55,47] (by decide)
  have Xth:=zp true [11,13,28] [] 0 0 (by decide)
  have Xti:=zp true [25,41,47] [] 0 0 (by decide)
  have Xtj:=zb 24 0 (by decide)
  have Xtk:=zp true [11,47,55] [] 0 0 (by decide)
  have Xtl:=zp true [37,47,61] [] 0 0 (by decide)
  have Xtm:=zp true [13,41,47] [] 0 0 (by decide)
  have Xtn:=zp false [5,17,20] [] 0 0 (by decide)
  have Xto:=zu 3 0 [1,11,35] (by decide)
  have Xtp:=zu 17 1 [21,25,49] (by decide)
  have Xts:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xtt:=zu 19 0 [18,17,3] (by decide)
  have Xtu:=zl 6 0 [7,4,14,22,38] (by decide)
  have Xtw:=zc 2 (by decide)
  have Xty:=zu 7 0 [6,5,23] (by decide)
  have XtB:=zs 5 (by decide)
  have XtC:=zu 7 1 [6,3,15] (by decide)
  have XtD:=zl 11 0 [10,15,3,27,43] (by decide)
  have XtG:=zu 3 0 [11,19,35] (by decide)
  have XtH:=zl 5 1 [4,7,1,13,37] (by decide)
  have XtI:=zl 13 0 [12,15,5,29,45] (by decide)
  have XtJ:=zu 3 1 [1,11,35] (by decide)
  have XtK:=zu 19 0 [18,23,51] (by decide)
  have XtL:=zu 6 1 [7,2,22] (by decide)
  have XtN:=zu 19 1 [18,27,3] (by decide)
  have XtO:=zu 7 0 [6,23,39] (by decide)
  have XtQ:=zu 11 1 [10,15,3] (by decide)
  have XtT:=zu 9 0 [8,13,41] (by decide)
  have XtU:=zs 1 (by decide)
  have XtV:=zl 14 0 [15,12,10,6,46] (by decide)
  have XtW:=zu 19 0 [17,23,3] (by decide)
  have XtX:=zl 9 1 [8,11,13,1,41] (by decide)
  have XtY:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xua:=zl 7 0 [6,5,3,15,23] (by decide)
  have Xuc:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xud:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xue:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xuf:=zu 3 1 [2,7,35] (by decide)
  have Xug:=zu 6 0 [7,2,38] (by decide)
  have Xuh:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xui:=zu 14 1 [15,12,30] (by decide)
  have Xuj:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xuk:=zu 19 0 [17,3,51] (by decide)
  have Xum:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xun:=zu 3 0 [2,7,19] (by decide)
  have Xuo:=zu 17 1 [19,21,1] (by decide)
  have Xup:=zu 5 1 [4,7,21] (by decide)
  have Xuq:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xus:=zu 3 0 [7,11,19] (by decide)
  have Xut:=zu 5 1 [7,21,37] (by decide)
  have Xuv:=zu 13 0 [12,9,5] (by decide)
  have Xuw:=zu 3 1 [1,7,19] (by decide)
  have Xux:=zu 19 0 [18,17,51] (by decide)
  have Xuz:=zu 7 0 [6,5,39] (by decide)
  have XuA:=zu 10 0 [8,26,42] (by decide)
  have XuC:=zu 5 0 [4,7,13] (by decide)
  have XuD:=zu 7 1 [6,3,39] (by decide)
  have XuE:=zl 11 0 [9,15,3,27,43] (by decide)
  have XuH:=zl 3 0 [2,1,7,11,19] (by decide)
  have XuI:=zl 5 1 [4,7,1,21,37] (by decide)
  have XuK:=zl 13 0 [12,9,5,29,45] (by decide)
  have XuL:=zu 19 0 [18,27,51] (by decide)
  have XuN:=zu 7 0 [5,3,23] (by decide)
  have XuP:=zs 17 (by decide)
  have XuQ:=zu 5 0 [7,13,37] (by decide)
  have XuR:=zu 7 1 [5,15,39] (by decide)
  have XuS:=zu 11 1 [9,15,3] (by decide)
  have XuT:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XuV:=zu 18 1 [19,22,2] (by decide)
  have XuW:=zs 6 (by decide)
  have XuX:=zu 9 0 [11,13,1] (by decide)
  have XuZ:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xva:=zu 19 0 [17,23,51] (by decide)
  have Xvb:=zu 6 1 [4,22,38] (by decide)
  have Xvd:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xvf:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xvg:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xvh:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xvi:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xvj:=zu 11 1 [9,27,43] (by decide)
  have Xvl:=zu 6 0 [7,14,38] (by decide)
  have Xvn:=zu 14 1 [15,6,30] (by decide)
  have Xvo:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xvp:=zu 19 0 [23,27,3] (by decide)
  have Xvq:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xvr:=zs 10 (by decide)
  have Xvs:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xvv:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xvw:=zu 3 0 [2,11,19] (by decide)
  have Xvx:=zu 17 1 [19,25,1] (by decide)
  have Xvy:=zs 8 (by decide)
  have Xvz:=zl 11 1 [10,9,15,3,43] (by decide)
  have XvB:=zs 12 (by decide)
  have XvC:=zu 3 0 [7,11,35] (by decide)
  have XvD:=zu 5 1 [1,21,37] (by decide)
  have XvF:=zl 13 0 [12,15,9,5,45] (by decide)
  have XvG:=zu 3 1 [1,7,35] (by decide)
  have XvH:=zu 19 0 [18,23,27] (by decide)
  have XvK:=zu 7 0 [6,3,23] (by decide)
  have XvL:=zu 5 0 [4,13,37] (by decide)
  have XvM:=zu 7 1 [6,15,39] (by decide)
  have XvN:=zu 11 1 [10,9,15] (by decide)
  have XvQ:=zs 18 (by decide)
  have XvR:=zu 9 0 [8,11,13] (by decide)
  have XvS:=zl 13 0 [15,9,5,29,45] (by decide)
  have XvT:=zu 3 1 [7,11,35] (by decide)
  have XvU:=zu 15 1 [11,7,47] (by decide)
  have XvV:=zu 7 0 [5,23,39] (by decide)
  have XvX:=zl 17 0 [16,19,21,25,1] (by decide)
  have XvY:=zu 7 1 [3,15,39] (by decide)
  have XvZ:=zu 11 1 [9,15,27] (by decide)
  have Xwb:=zu 6 0 [7,4,14] (by decide)
  have Xwc:=zu 9 0 [11,13,41] (by decide)
  have Xwd:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xwe:=zu 19 0 [17,27,3] (by decide)
  have Xwf:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xwh:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xwi:=zs 11 (by decide)
  have Xwj:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xwk:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xwl:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xwm:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xwn:=zu 11 1 [15,3,27] (by decide)
  have Xwo:=zu 3 1 [2,11,35] (by decide)
  have Xwp:=zu 19 0 [18,17,23] (by decide)
  have Xwq:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xwr:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xwt:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xwu:=zu 19 0 [23,27,51] (by decide)
  have Xww:=zs 2 (by decide)
  have Xwy:=zu 7 1 [6,5,15] (by decide)
  have Xwz:=zl 11 0 [10,9,15,3,43] (by decide)
  have XwA:=zu 3 0 [2,11,35] (by decide)
  have XwB:=zu 17 1 [19,25,49] (by decide)
  have XwC:=zu 5 1 [4,21,37] (by decide)
  have XwF:=zu 3 0 [7,19,35] (by decide)
  have XwI:=zl 13 0 [12,15,9,29,45] (by decide)
  have XwJ:=zu 19 0 [18,23,3] (by decide)
  have XwL:=zu 7 0 [6,3,39] (by decide)
  have XwM:=zu 10 0 [2,26,42] (by decide)
  have XwO:=zu 5 0 [7,1,13] (by decide)
  have XwP:=zu 7 1 [5,3,15] (by decide)
  have XwQ:=zu 11 1 [10,9,27] (by decide)
  have XwT:=zu 18 0 [26,2,50] (by decide)
  have XwU:=zu 9 0 [8,11,41] (by decide)
  have XwV:=zs 14 (by decide)
  have XwW:=zu 19 0 [17,23,27] (by decide)
  have XwX:=zl 15 1 [14,13,11,7,31] (by decide)
  have XwZ:=zu 7 0 [3,23,39] (by decide)
  have Xxa:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xxb:=zu 5 0 [13,21,37] (by decide)
  have Xxc:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xxd:=zu 11 1 [9,3,27] (by decide)
  have Xxe:=zu 3 1 [2,7,19] (by decide)
  have Xxf:=zu 18 1 [22,2,50] (by decide)
  have Xxg:=zu 6 0 [7,2,14] (by decide)
  have Xxh:=zu 9 0 [13,1,41] (by decide)
  have Xxj:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xxk:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xxl:=zu 19 0 [17,27,51] (by decide)
  have Xxm:=zu 6 1 [2,22,38] (by decide)
  have Xxn:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xxp:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xxq:=zu 11 0 [10,3,27] (by decide)
  have Xxr:=zs 3 (by decide)
  have Xxs:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xxt:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xxu:=zu 11 1 [15,3,43] (by decide)
  have Xxv:=zu 3 1 [2,19,35] (by decide)
  have Xxw:=zu 19 0 [18,17,27] (by decide)
  have Xxx:=zl 6 0 [7,4,2,22,38] (by decide)
  have Xxy:=zl 9 0 [11,13,1,25,41] (by decide)
  have XxA:=zs 4 (by decide)
  have XxB:=zu 7 0 [6,5,3] (by decide)
  have XxC:=zu 7 1 [6,5,39] (by decide)
  have XxD:=zu 3 0 [2,19,35] (by decide)
  have XxE:=zu 17 1 [21,25,1] (by decide)
  have XxF:=zu 5 1 [7,1,21] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u60 := (R u124 (zs 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xag:=bk43.2.1.1.1.1
  have Xai:=bk65.2.1.2.2.2.1
  have Xao:=bk107.1.2.1.2.2.2
  have Xau:=bk107.1.2.1.2.1.2
  have Xaw:=bk43.2.1.1.2.2.1
  have XaE:=bk107.2.1.2.1.1
  have XaF:=bk1.2.1.2.2.1.1
  have XaL:=bk43.2.1.1.2.1.2
  have XaR:=bk107.1.2.1.1.2.1
  have XaT:=bk107.1.2.1.2.2.1
  have Xbb:=bk107.2.1.2.1.2.2
  have Xbj:=bk107.2.1.2.2.2.2
  have Xbk:=bk65.2.1.2.2.1.1
  have Xbq:=bk107.1.2.2.2.1.1
  have Xbu:=bk109.1.1.2.1.1
  have Xbw:=bk107.1.2.1.1.2.2
  have Xby:=bk107.2.1.1.2.1.2
  have XbG:=bk107.2.1.2.1.2.1
  have XbO:=bk107.2.1.1.2.2.2
  have XbP:=bk65.2.1.2.2.1.2
  have XbV:=bk107.1.2.2.1.1
  have XbZ:=bk109.1.1.2.1.2
  have Xcb:=bk107.1.2.1.2.1.1
  have Xcl:=bk107.2.1.2.2.1.1
  have Xct:=bk107.2.1.1.2.2.1
  have Xcw:=bk107.1.1.1.2.1.1
  have Xcx:=bk109.1.1.1.2.2.2
  have Xcz:=bk65.1.2.2.2.1.2
  have XcB:=bk107.1.1.1.2.1.2
  have XcU:=bk107.1.1.1.1.1
  have XcV:=bk109.1.1.1.2.2.1
  have XcX:=bk65.1.2.2.2.2.1
  have Xdl:=bk109.1.1.1.2.1
  have Xdn:=bk1.1.2.2.2.2.1
  have Xds:=bk107.1.1.1.1.2.1
  have Xdv:=bk65.1.2.2.2.2.2
  have XdJ:=bk109.1.1.1.1.2
  have XdL:=bk1.1.2.2.2.2.2
  have XdM:=bk1.2.2.2.2.1.2
  have XdQ:=bk107.1.1.2.1.1
  have XdU:=bk65.2.1.1.1.1
  have XdX:=bk65.2.2.1.2.1.2
  have Xei:=bk109.1.1.1.1.1
  have Xek:=bk1.2.1.1.1.1
  have Xel:=bk65.2.2.2.2.2.1
  have Xen:=bk1.1.1.1.1.2.1
  have Xeo:=bk107.2.2.1.1.1
  have Xeq:=bk65.1.2.1.1.2.2
  have Xes:=bk109.2.2.1.2.2.2
  have Xeu:=bk113.1.2.2.1.2.2
  have Xex:=bk65.1.1.1.1.2.2
  have XeA:=bk65.1.2.2.1.2.2
  have XeB:=bk113.1.1.1.1.2.1
  have XeD:=bk113.2.1.1.2.1
  have XeF:=bk65.1.1.2.2.1.2
  have XeH:=bk1.2.1.1.2.1.2
  have XeI:=bk49.1.2.1.2.2.2
  have XeL:=bk1.1.2.1.2.1.1
  have XeM:=bk107.2.2.1.2.1.2
  have XeN:=bk107.2.2.2.2.1.2
  have XeP:=bk49.1.2.2.1.2.2
  have XeS:=bk65.1.1.1.1.2.1
  have XeT:=bk109.1.2.1.2.1
  have XeV:=bk65.1.2.1.2.1.1
  have XeW:=bk49.1.1.1.1.2.2
  have XeX:=bk109.2.2.2.2.2.2
  have XeZ:=bk113.1.2.2.2.2.2
  have Xfb:=bk113.2.2.1.2.1
  have Xfc:=bk65.1.1.2.1.2.1
  have Xfe:=bk65.1.2.2.2.1.1
  have Xff:=bk113.1.2.1.1.1
  have Xfg:=bk113.2.1.1.2.2.2
  have Xfi:=bk65.1.2.1.1.1
  have Xfk:=bk65.2.1.1.2.2.1
  have Xfl:=bk49.1.2.2.1.1
  have Xfp:=bk1.1.2.2.2.1.1
  have Xfq:=bk107.2.2.1.1.2.2
  have Xfr:=bk107.2.2.2.2.2.2
  have Xft:=bk49.1.2.2.2.2.2
  have Xfv:=bk49.2.2.2.1.1
  have Xfw:=bk65.1.1.1.2.1
  have Xfx:=bk109.1.2.1.1.2
  have Xfz:=bk65.1.2.2.1.2.1
  have XfA:=bk49.1.1.2.1.2.2
  have XfB:=bk109.2.2.2.2.2.1
  have XfD:=bk113.1.2.1.2.1
  have XfE:=bk113.2.2.2.1.1
  have XfF:=bk65.1.1.2.1.1
  have XfH:=bk65.1.2.1.1.2.1
  have XfI:=bk113.1.1.2.2.2.1
  have XfJ:=bk113.2.1.1.1.2.1
  have XfN:=bk65.2.1.1.1.2.2
  have XfO:=bk49.1.2.1.2.2.1
  have XfR:=bk65.1.2.1.2.1.2
  have XfS:=bk107.2.2.1.2.1.1
  have XfV:=bk113.1.2.2.1.1
  have XfY:=bk65.1.1.1.2.2.1
  have XfZ:=bk109.2.1.2.1.1
  have Xgb:=bk65.1.2.1.2.2.2
  have Xgc:=bk113.1.1.1.2.1
  have Xgd:=bk109.2.2.2.2.1
  have Xge:=bk49.2.1.1.2.2.2
  have Xgf:=bk113.2.2.1.2.2.2
  have Xgg:=bk65.1.1.2.2.2.1
  have Xgi:=bk1.2.1.2.1.2.2
  have Xgm:=bk1.1.2.1.2.2.1
  have Xgp:=bk49.1.2.2.2.1
  have Xgs:=bk65.1.2.1.2.2.1
  have Xgt:=bk107.2.2.1.1.2.1
  have Xgu:=bk109.2.2.2.1.2.2
  have Xgw:=bk113.1.2.1.2.2.1
  have XgC:=bk109.2.1.1.1.2
  have XgF:=bk113.2.2.2.2.1.2
  have XgG:=bk43.2.2.1.1.2.2
  have XgN:=bk43.1.2.1.2.2.2
  have XgV:=bk43.1.1.2.2.2.2
  have Xhb:=bk45.2.2.2.2.2.2
  have Xhd:=bk49.1.2.2.2.2.1
  have Xhi:=bk45.1.2.1.1.1
  have Xhj:=bk49.2.1.1.1.2.2
  have Xho:=bk107.1.2.2.2.2.1
  have Xhr:=bk49.1.1.1.1.2.1
  have Xhx:=bk43.2.1.2.1.2.2
  have Xhz:=bk107.1.1.2.2.1.2
  have XhA:=bk113.1.1.2.1.1
  have XhF:=bk43.1.2.1.1.2.2
  have XhH:=bk45.1.2.1.2.2.2
  have XhI:=bk109.2.2.1.1.1
  have XhK:=bk113.1.2.1.2.2.2
  have XhO:=bk43.1.2.2.2.2.1
  have XhQ:=bk113.2.1.2.2.1
  have XhT:=bk43.2.2.2.2.2.2
  have XhV:=bk49.1.1.2.2.2.2
  have Xib:=bk43.2.1.2.2.1.2
  have Xid:=bk113.1.2.1.1.2.2
  have Xif:=bk49.2.1.2.2.2.2
  have Xij:=bk109.2.2.1.2.2.1
  have Xil:=bk109.2.1.2.2.2.1
  have Xiq:=bk43.1.2.2.1.2.1
  have Xit:=bk113.2.1.1.1.2.2
  have Xix:=bk107.2.1.1.1.2.2
  have XiC:=bk45.2.2.2.2.1.1
  have XiG:=bk109.2.1.1.1.1
  have XiI:=bk109.1.2.1.2.2.2
  have XiL:=bk113.2.2.1.2.2.1
  have XiO:=bk113.2.2.2.2.2.2
  have XiQ:=bk43.2.2.1.2.1.1
  have XiX:=bk43.1.2.1.2.2.1
  have Xjd:=bk43.1.1.2.2.2.1
  have Xje:=bk113.1.1.2.1.2.2
  have Xjl:=bk45.2.2.2.2.2.1
  have Xjo:=bk49.1.2.1.1.2.2
  have Xjr:=bk1.2.1.2.2.2.1
  have Xjt:=bk49.2.1.1.1.2.1
  have Xjy:=bk107.1.2.2.2.2.2
  have XjA:=bk49.1.1.2.1.2.1
  have XjF:=bk43.2.1.2.1.2.1
  have XjH:=bk107.1.1.2.2.1.1
  have XjM:=bk43.1.2.1.2.1.1
  have XjO:=bk45.1.2.1.2.2.1
  have XjP:=bk109.2.1.2.2.2.2
  have XjT:=bk43.1.2.2.2.1.2
  have XjV:=bk109.1.1.2.2.2.2
  have XjW:=bk113.2.1.2.1.2.1
  have Xka:=bk107.1.2.2.1.2.1
  have Xkc:=bk49.1.1.2.2.2.1
  have Xkl:=bk113.1.1.1.1.1
  have Xko:=bk49.2.2.1.2.2.1
  have Xkq:=bk109.1.2.2.2.2.2
  have Xkr:=bk109.2.2.1.2.1
  have Xkt:=bk109.2.1.2.1.2
  have Xkv:=bk113.2.1.1.1.1
  have XkA:=bk43.1.2.2.1.2.2
  have XkF:=bk107.2.1.1.2.1.1
  have XkG:=bk107.2.2.2.1.2.2
  have XkI:=bk113.1.1.1.2.2.1
  have XkP:=bk45.2.2.2.1.2.2
  have XkS:=bk113.2.2.1.1.2.1
  have XkV:=bk109.1.2.2.1.2
  have XkY:=bk109.1.2.2.1.1
  have Xla:=bk49.1.2.2.1.2.1
  have Xlc:=bk113.2.1.2.2.2.2
  have Xlf:=bk43.2.2.1.1.2.1
  have Xlg:=bk45.1.1.2.2.1
  have Xlh:=bk49.2.1.2.1.2.1
  have Xlo:=bk49.1.1.1.2.1
  have Xlv:=bk43.1.2.1.1.1
  have Xlw:=bk113.1.1.2.2.1
  have XlE:=bk45.2.2.2.2.1.2
  have XlJ:=bk49.2.1.1.1.1
  have XlN:=bk107.1.2.2.2.1.2
  have XlU:=bk43.2.1.2.1.1
  have XlW:=bk107.1.1.2.2.2.2
  have XlX:=bk113.1.1.2.2.2.2
  have Xma:=bk49.2.2.1.1.2.2
  have Xmd:=bk45.1.2.1.2.1
  have Xme:=bk109.2.2.1.1.2
  have Xmg:=bk113.1.2.2.2.2.1
  have Xmn:=bk109.1.1.2.2.2.1
  have Xmo:=bk113.2.1.2.1.1
  have Xmt:=bk107.1.2.2.1.2.2
  have Xmv:=bk49.1.2.1.1.2.1
  have XmD:=bk49.2.2.1.2.1
  have XmF:=bk109.1.2.2.2.2.1
  have XmM:=bk43.1.2.2.1.1
  have XmR:=bk107.2.1.1.1.2.1
  have XmS:=bk107.2.2.2.1.1
  have XmT:=bk43.1.1.2.1.2.2
  have XmU:=bk113.1.1.1.2.2.2
  have Xna:=bk45.2.2.2.1.2.1
  have Xnd:=bk113.2.2.1.1.1
  have Xng:=bk113.2.2.2.2.1.1
  have Xni:=bk109.2.1.1.2.1
  have Xnl:=bk109.1.2.1.2.2.1
  have Xno:=bk113.2.1.2.2.2.1
  have Xnr:=bk45.1.2.1.1.2.1
  have Xny:=bk49.1.1.1.2.2.1
  have XnG:=bk107.1.1.2.1.2.2
  have XnH:=bk113.1.1.2.1.2.1
  have XnL:=bk43.1.2.1.1.2.1
  have XnN:=bk45.1.2.2.1.2.1
  have XnO:=bk113.1.2.2.1.2.1
  have XnU:=bk109.1.1.2.2.1
  have XnV:=bk113.2.1.2.1.2.2
  have XnZ:=bk107.2.1.1.1.1
  have Xoa:=bk43.2.2.2.1.1
  have Xob:=bk49.1.1.2.1.1
  have Xog:=bk43.2.1.2.2.2.1
  have Xok:=bk49.2.2.1.1.1
  have Xoo:=bk45.2.1.1.2.2.2
  have Xoq:=bk109.2.1.2.2.1
  have Xos:=bk113.1.2.2.2.1
  have Xox:=bk43.1.2.2.2.1.1
  have XoB:=bk109.1.2.1.1.1
  have XoF:=bk107.2.2.2.2.1.1
  have XoR:=bk49.2.1.2.2.1
  have XoW:=bk109.1.2.2.2.1
  have XoX:=bk43.2.2.1.2.1.2
  have Xpc:=bk43.2.1.1.1.2.1
  have Xpi:=bk43.1.1.2.2.1.2
  have Xpj:=bk113.1.1.1.1.2.2
  have Xpp:=bk107.2.1.2.2.1.2
  have Xpq:=bk45.2.2.2.1.1
  have Xpr:=bk49.1.2.1.2.1
  have Xpv:=bk113.2.2.2.1.2.1
  have Xpx:=bk109.2.1.1.2.2.2
  by_cases h46 : (∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
    have u47 := (R u46 (R u45 (zu 44 0 [45,46] (by decide)) 45) 46)
    have u61 := (R u46 (R u45 (zu 44 0 [45,60] (by decide)) 45) 46)
    have u13 := (R u46 (R u45 (zu 44 0 [45,12] (by decide)) 45) 46)
    have u110 := (R u46 (zs 45 (by decide)) 46)
    have good : Claims4 f s9922 := ⟨⟨⟨⟨⟨Xen,(R u124 Xeo 124),(R Xpz u88 88),Xen⟩,⟨Xcu,(R (R Xep u26 26) u60 60),Xcu,Xcu⟩,⟨Xcv,XpA,Xcv,Xcv⟩,⟨(R (R (R Xaa u16 16) u30 30) u64 64),(R (R XpB u56 56) u78 78),(R (R (R Xaa u16 16) u30 30) u64 64),(R (R (R Xaa u16 16) u30 30) u64 64)⟩⟩,⟨⟨Xeq,(R Xer u110 110),(R XpC u16 16),Xeq⟩,⟨Xcw,Xes,Xcw,Xcw⟩,⟨Xab,XpD,Xab,Xab⟩,⟨Xac,XpE,Xac,Xac⟩⟩,⟨⟨Xet,Xeu,(R XpF u88 88),Xet⟩,⟨Xcx,(R u128 (R XpG u96 96) 128),Xcx,Xcx⟩,⟨(R u94 Xad 94),(R XpH u78 78),(R u94 Xad 94),(R u94 Xad 94)⟩,⟨Xae,(R (R XpI u26 26) u56 56),Xae,Xae⟩⟩,⟨⟨(R Xcy u78 78),(R u124 Xev 124),(R Xcy u78 78),(R Xcy u78 78)⟩,⟨(R u113 Xcz 113),Xew,(R u113 Xcz 113),(R u113 Xcz 113)⟩,⟨(R u94 Xaf 94),XpJ,(R u94 Xaf 94),(R u94 Xaf 94)⟩,⟨Xag,XpK,Xag,Xag⟩⟩⟩,⟨⟨⟨Xex,(R (R u109 Xey 109) u110 110),(R XpL u88 88),Xex⟩,⟨XcA,Xez,XcA,XcA⟩,⟨Xah,XpM,Xah,Xah⟩,⟨(R u113 Xai 113),(R XpN u78 78),(R u113 Xai 113),(R u113 Xai 113)⟩⟩,⟨⟨XeA,XeB,(R XpO u16 16),XeA⟩,⟨XcB,XeC,XcB,XcB⟩,⟨Xaj,(R XpP u56 56),Xaj,Xaj⟩,⟨Xak,(R XpQ u26 26),Xak,Xak⟩⟩,⟨⟨XcC,XeD,XcC,XcC⟩,⟨XcD,XpR,XcD,XcD⟩,⟨Xal,(R XpS u56 56),Xal,Xal⟩,⟨Xam,(R (R XpT u26 26) u56 56),Xam,Xam⟩⟩,⟨⟨(R u87 XcE 87),XeE,(R u87 XcE 87),(R u87 XcE 87)⟩,⟨XcF,Xgz,XcF,XcF⟩,⟨(R (R u94 (R Xan u78 78) 94) u96 96),(R XpU u78 78),(R (R u94 (R Xan u78 78) 94) u96 96),(R (R u94 (R Xan u78 78) 94) u96 96)⟩,⟨Xao,XpV,Xao,Xao⟩⟩⟩,⟨⟨⟨XeF,(R u46 bk45.2.1.2.2.2.1 46),(R (R XpW u16 16) u88 88),XeF⟩,⟨XcG,(R u124 XeG 124),XcG,XcG⟩,⟨(R Xap u88 88),XpX,(R Xap u88 88),(R Xap u88 88)⟩,⟨Xaq,XpY,Xaq,Xaq⟩⟩,⟨⟨XeH,XeI,(R (R XpZ u16 16) u88 88),XeH⟩,⟨XcH,(R u128 Xqa 128),XcH,XcH⟩,⟨(R (R u87 Xar 87) u88 88),(R Xqb u56 56),(R (R u87 Xar 87) u88 88),(R (R u87 Xar 87) u88 88)⟩,⟨Xas,(R Xqc u56 56),Xas,Xas⟩⟩,⟨⟨XcI,(R (R XeJ u56 56) u60 60),XcI,XcI⟩,⟨XcJ,Xqd,XcJ,XcJ⟩,⟨(R u27 Xat 27),Xqe,(R u27 Xat 27),(R u27 Xat 27)⟩,⟨(R u109 Xau 109),(R Xqf u96 96),(R u109 Xau 109),(R u109 Xau 109)⟩⟩,⟨⟨(R u87 XcK 87),(R u87 XeK 87),(R u87 XcK 87),(R u87 XcK 87)⟩,⟨XcL,Xqg,XcL,XcL⟩,⟨(R u27 Xav 27),(R (R Xqh u78 78) u96 96),(R u27 Xav 27),(R u27 Xav 27)⟩,⟨Xaw,Xqi,Xaw,Xaw⟩⟩⟩,⟨⟨⟨XeL,(R u109 XeM 109),(R Xqj u16 16),XeL⟩,⟨(R XcM u78 78),(R u124 XeN 124),(R XcM u78 78),(R XcM u78 78)⟩,⟨Xax,(R Xqk u78 78),Xax,Xax⟩,⟨Xay,(R Xql u56 56),Xay,Xay⟩⟩,⟨⟨XeO,XeP,(R (R Xqm u16 16) u88 88),XeO⟩,⟨XcN,(R u128 (R u124 Xqn 124) 128),XcN,XcN⟩,⟨Xaz,(R Xqo u56 56),Xaz,Xaz⟩,⟨XaA,Xqp,XaA,XaA⟩⟩,⟨⟨XcO,(R (R XeQ u56 56) u60 60),XcO,XcO⟩,⟨(R (R XcP u78 78) u96 96),Xqq,(R (R XcP u78 78) u96 96),(R (R XcP u78 78) u96 96)⟩,⟨(R u124 XaB 124),(R (R Xqr u26 26) u56 56),(R u124 XaB 124),(R u124 XaB 124)⟩,⟨(R XaC u110 110),Xqs,(R XaC u110 110),(R XaC u110 110)⟩⟩,⟨⟨XcQ,XeR,XcQ,XcQ⟩,⟨(R XcR u91 91),Xqt,(R XcR u91 91),(R XcR u91 91)⟩,⟨(R u87 XaD 87),(R (R Xqu u78 78) u96 96),(R u87 XaD 87),(R u87 XaD 87)⟩,⟨XaE,(R Xqv u16 16),XaE,XaE⟩⟩⟩⟩,⟨⟨⟨⟨XeS,XeT,Xqw,XeS⟩,⟨XcS,(R XeU u26 26),XcS,XcS⟩,⟨XcT,Xqx,XcT,XcT⟩,⟨(R u49 XaF 49),(R Xqy u78 78),(R u49 XaF 49),(R u49 XaF 49)⟩⟩,⟨⟨XeV,XeW,(R Xqz u16 16),XeV⟩,⟨XcU,XeX,XcU,XcU⟩,⟨XaG,XqA,XaG,XaG⟩,⟨XaH,XqB,XaH,XaH⟩⟩,⟨⟨XeY,XeZ,(R XqC u88 88),XeY⟩,⟨XcV,Xfa,XcV,XcV⟩,⟨(R u94 XaI 94),(R (R XqD u56 56) u78 78),(R u94 XaI 94),(R u94 XaI 94)⟩,⟨XaJ,(R XqE u26 26),XaJ,XaJ⟩⟩,⟨⟨XcW,Xfb,XcW,XcW⟩,⟨(R u113 XcX 113),XqF,(R u113 XcX 113),(R u113 XcX 113)⟩,⟨(R u94 XaK 94),XqG,(R u94 XaK 94),(R u94 XaK 94)⟩,⟨XaL,(R XqH u56 56),XaL,XaL⟩⟩⟩,⟨⟨⟨Xfc,(R u46 bk45.2.2.1.1.2.1 46),(R XqI u16 16),Xfc⟩,⟨XcY,(R u124 Xfd 124),XcY,XcY⟩,⟨XaM,XgA,XaM,XaM⟩,⟨XaN,(R (R XqJ u56 56) u78 78),XaN,XaN⟩⟩,⟨⟨Xfe,Xff,(R XqK u16 16),Xfe⟩,⟨XcZ,(R u94 XqL 94),XcZ,XcZ⟩,⟨XaO,(R XqM u56 56),XaO,XaO⟩,⟨XaP,(R XqN u26 26),XaP,XaP⟩⟩,⟨⟨Xda,Xfg,Xda,Xda⟩,⟨Xdb,XqO,Xdb,Xdb⟩,⟨(R u27 XaQ 27),XqP,(R u27 XaQ 27),(R u27 XaQ 27)⟩,⟨(R u109 XaR 109),(R XqQ u56 56),(R u109 XaR 109),(R u109 XaR 109)⟩⟩,⟨⟨Xdc,Xfh,Xdc,Xdc⟩,⟨Xdd,XqR,Xdd,Xdd⟩,⟨XaS,(R (R XqS u26 26) u78 78),XaS,XaS⟩,⟨XaT,(R XqT u56 56),XaT,XaT⟩⟩⟩,⟨⟨⟨Xfi,(R u46 bk45.2.1.2.1.2.2 46),(R XqU u16 16),Xfi⟩,⟨Xde,Xfj,Xde,Xde⟩,⟨(R u87 XaU 87),XqV,(R u87 XaU 87),(R u87 XaU 87)⟩,⟨XaV,(R XqW u26 26),XaV,XaV⟩⟩,⟨⟨Xfk,Xfl,(R (R XqX u16 16) u88 88),Xfk⟩,⟨Xdf,XqY,Xdf,Xdf⟩,⟨(R (R u87 XaW 87) u88 88),XqZ,(R (R u87 XaW 87) u88 88),(R (R u87 XaW 87) u88 88)⟩,⟨XaX,(R (R Xra u56 56) u96 96),XaX,XaX⟩⟩,⟨⟨Xdg,(R Xfm u56 56),Xdg,Xdg⟩,⟨Xdh,Xrb,Xdh,Xdh⟩,⟨XaY,(R Xrc u56 56),XaY,XaY⟩,⟨XaZ,(R Xrd u96 96),XaZ,XaZ⟩⟩,⟨⟨(R u87 Xdi 87),(R u87 Xfn 87),(R u87 Xdi 87),(R u87 Xdi 87)⟩,⟨Xdj,Xfo,Xdj,Xdj⟩,⟨(R u27 Xba 27),(R Xre u78 78),(R u27 Xba 27),(R u27 Xba 27)⟩,⟨Xbb,(R Xrf u56 56),Xbb,Xbb⟩⟩⟩,⟨⟨⟨Xfp,(R u109 Xfq 109),(R (R Xrg u16 16) u88 88),Xfp⟩,⟨(R Xdk u78 78),Xfr,(R Xdk u78 78),(R Xdk u78 78)⟩,⟨Xbc,(R Xrh u78 78),Xbc,Xbc⟩,⟨Xbd,Xri,Xbd,Xbd⟩⟩,⟨⟨Xfs,Xft,(R (R Xrj u16 16) u88 88),Xfs⟩,⟨Xdl,(R u128 (R u124 Xrk 124) 128),Xdl,Xdl⟩,⟨(R Xbe u26 26),Xrl,(R Xbe u26 26),(R Xbe u26 26)⟩,⟨Xbf,(R (R Xrm u26 26) u96 96),Xbf,Xbf⟩⟩,⟨⟨(R Xdm u78 78),(R u124 Xfu 124),(R Xdm u78 78),(R Xdm u78 78)⟩,⟨(R u49 Xdn 49),Xrn,(R u49 Xdn 49),(R u49 Xdn 49)⟩,⟨Xbg,Xro,Xbg,Xbg⟩,⟨(R Xbh u110 110),(R Xrp u56 56),(R Xbh u110 110),(R Xbh u110 110)⟩⟩,⟨⟨(R Xdo u88 88),Xfv,(R Xdo u88 88),(R Xdo u88 88)⟩,⟨Xdp,Xrq,Xdp,Xdp⟩,⟨Xbi,(R (R Xrr u78 78) u96 96),Xbi,Xbi⟩,⟨(R u124 Xbj 124),(R (R Xrs u16 16) u88 88),(R u124 Xbj 124),(R u124 Xbj 124)⟩⟩⟩⟩,⟨⟨⟨⟨Xfw,Xfx,(R Xrt u88 88),Xfw⟩,⟨(R Xdq u26 26),(R u124 Xfy 124),(R Xdq u26 26),(R Xdq u26 26)⟩,⟨Xdr,Xru,Xdr,Xdr⟩,⟨(R u113 Xbk 113),(R (R Xrv u56 56) u78 78),(R u113 Xbk 113),(R u113 Xbk 113)⟩⟩,⟨⟨Xfz,XfA,(R Xrw u16 16),Xfz⟩,⟨Xds,XfB,Xds,Xds⟩,⟨Xbl,(R Xrx u56 56),Xbl,Xbl⟩,⟨Xbm,(R Xry u56 56),Xbm,Xbm⟩⟩,⟨⟨XfC,XfD,(R Xrz u88 88),XfC⟩,⟨(R (R (R Xdt u13 13) u16 16) u47 47),Xfo,(R (R (R Xdt u13 13) u16 16) u47 47),(R (R (R Xdt u13 13) u16 16) u47 47)⟩,⟨(R u94 Xbn 94),(R XrA u78 78),(R u94 Xbn 94),(R u94 Xbn 94)⟩,⟨Xbo,(R XrB u26 26),Xbo,Xbo⟩⟩,⟨⟨(R u87 Xdu 87),XfE,(R u87 Xdu 87),(R u87 Xdu 87)⟩,⟨(R u113 Xdv 113),XrC,(R u113 Xdv 113),(R u113 Xdv 113)⟩,⟨(R (R u94 (R Xbp u78 78) 94) u96 96),(R XrD u56 56),(R (R u94 (R Xbp u78 78) 94) u96 96),(R (R u94 (R Xbp u78 78) 94) u96 96)⟩,⟨Xbq,(R XrE u56 56),Xbq,Xbq⟩⟩⟩,⟨⟨⟨XfF,(R u46 bk45.2.2.1.1.2.2 46),(R (R XrF u16 16) u88 88),XfF⟩,⟨Xdw,(R u124 XfG 124),Xdw,Xdw⟩,⟨Xbr,XgB,Xbr,Xbr⟩,⟨Xbs,(R (R XrG u56 56) u78 78),Xbs,Xbs⟩⟩,⟨⟨XfH,XfI,(R (R XrH u16 16) u88 88),XfH⟩,⟨(R Xdx u16 16),XrI,(R Xdx u16 16),(R Xdx u16 16)⟩,⟨(R u94 Xbt 94),XrJ,(R u94 Xbt 94),(R u94 Xbt 94)⟩,⟨Xbu,(R XrK u26 26),Xbu,Xbu⟩⟩,⟨⟨Xdy,XfJ,Xdy,Xdy⟩,⟨Xdz,XrL,Xdz,Xdz⟩,⟨Xbv,(R XrM u26 26),Xbv,Xbv⟩,⟨(R u109 Xbw 109),XrN,(R u109 Xbw 109),(R u109 Xbw 109)⟩⟩,⟨⟨(R u87 XdA 87),XfK,(R u87 XdA 87),(R u87 XdA 87)⟩,⟨XdB,XrO,XdB,XdB⟩,⟨(R u27 Xbx 27),(R (R (R XrP u26 26) u56 56) u78 78),(R u27 Xbx 27),(R u27 Xbx 27)⟩,⟨Xby,(R XrQ u56 56),Xby,Xby⟩⟩⟩,⟨⟨⟨(R u65 XfL 65),(R u46 bk45.2.1.2.1.1 46),(R (R XrR u16 16) u88 88),(R u65 XfL 65)⟩,⟨(R XdC u78 78),XfM,(R XdC u78 78),(R XdC u78 78)⟩,⟨(R u87 Xbz 87),XrS,(R u87 Xbz 87),(R u87 Xbz 87)⟩,⟨XbA,(R (R XrT u26 26) u56 56),XbA,XbA⟩⟩,⟨⟨XfN,XfO,(R (R XrU u16 16) u88 88),XfN⟩,⟨XdD,(R u128 (R u124 XrV 124) 128),XdD,XdD⟩,⟨(R (R u87 XbB 87) u88 88),(R XrW u56 56),(R (R u87 XbB 87) u88 88),(R (R u87 XbB 87) u88 88)⟩,⟨XbC,XrX,XbC,XbC⟩⟩,⟨⟨XdE,(R XfP u60 60),XdE,XdE⟩,⟨XdF,XrY,XdF,XdF⟩,⟨(R u124 XbD 124),(R XrZ u26 26),(R u124 XbD 124),(R u124 XbD 124)⟩,⟨XbE,(R (R Xsa u56 56) u96 96),XbE,XbE⟩⟩,⟨⟨XdG,(R u87 XfQ 87),XdG,XdG⟩,⟨(R XdH u23 23),Xsb,(R XdH u23 23),(R XdH u23 23)⟩,⟨(R u27 XbF 27),(R (R Xsc u78 78) u96 96),(R u27 XbF 27),(R u27 XbF 27)⟩,⟨XbG,(R Xsd u16 16),XbG,XbG⟩⟩⟩,⟨⟨⟨XfR,(R u109 XfS 109),(R (R Xse u16 16) u88 88),XfR⟩,⟨(R u43 (R u27 XdI 27) 43),(R u124 XfT 124),(R u43 (R u27 XdI 27) 43),(R u43 (R u27 XdI 27) 43)⟩,⟨XbH,(R (R Xsf u56 56) u78 78),XbH,XbH⟩,⟨XbI,(R Xsg u56 56),XbI,XbI⟩⟩,⟨⟨XfU,XfV,(R Xsh u88 88),XfU⟩,⟨XdJ,(R u128 (R u124 Xsi 124) 128),XdJ,XdJ⟩,⟨XbJ,(R Xsj u56 56),XbJ,XbJ⟩,⟨XbK,(R (R (R Xsk u26 26) u56 56) u96 96),XbK,XbK⟩⟩,⟨⟨(R XdK u78 78),(R u124 XfW 124),(R XdK u78 78),(R XdK u78 78)⟩,⟨(R u49 XdL 49),Xsl,(R u49 XdL 49),(R u49 XdL 49)⟩,⟨XbL,(R Xsm u56 56),XbL,XbL⟩,⟨(R XbM u110 110),(R Xsn u56 56),(R XbM u110 110),(R XbM u110 110)⟩⟩,⟨⟨XdM,XfX,XdM,XdM⟩,⟨XdN,Xso,XdN,XdN⟩,⟨(R u87 XbN 87),(R Xsp u78 78),(R u87 XbN 87),(R u87 XbN 87)⟩,⟨(R u124 XbO 124),(R Xsq u16 16),(R u124 XbO 124),(R u124 XbO 124)⟩⟩⟩⟩,⟨⟨⟨⟨XfY,XfZ,Xsr,XfY⟩,⟨XdO,(R u124 Xga 124),XdO,XdO⟩,⟨XdP,Xss,XdP,XdP⟩,⟨(R u113 XbP 113),(R Xst u78 78),(R u113 XbP 113),(R u113 XbP 113)⟩⟩,⟨⟨Xgb,Xgc,(R Xsu u16 16),Xgb⟩,⟨XdQ,Xgd,XdQ,XdQ⟩,⟨XbQ,(R Xsv u56 56),XbQ,XbQ⟩,⟨XbR,Xsw,XbR,XbR⟩⟩,⟨⟨XdR,Xge,XdR,XdR⟩,⟨XdS,Xew,XdS,XdS⟩,⟨(R u94 XbS 94),Xsx,(R u94 XbS 94),(R u94 XbS 94)⟩,⟨XbT,(R (R Xsy u26 26) u56 56),XbT,XbT⟩⟩,⟨⟨XdT,Xgf,XdT,XdT⟩,⟨(R u113 XdU 113),Xsz,(R u113 XdU 113),(R u113 XdU 113)⟩,⟨(R (R u94 (R XbU u78 78) 94) u96 96),(R XsA u56 56),(R (R u94 (R XbU u78 78) 94) u96 96),(R (R u94 (R XbU u78 78) 94) u96 96)⟩,⟨XbV,XsB,XbV,XbV⟩⟩⟩,⟨⟨⟨Xgg,(R u46 bk45.2.1.2.2.2.2 46),(R XsC u16 16),Xgg⟩,⟨XdV,(R u124 Xgh 124),XdV,XdV⟩,⟨(R XbW u88 88),XsD,(R XbW u88 88),(R XbW u88 88)⟩,⟨XbX,(R XsE u78 78),XbX,XbX⟩⟩,⟨⟨Xgi,(R u113 Xgj 113),(R (R XsF u16 16) u88 88),Xgi⟩,⟨XdW,(R (R (R XsG u47 47) u61 61) u64 64),XdW,XdW⟩,⟨(R u87 XbY 87),(R XsH u56 56),(R u87 XbY 87),(R u87 XbY 87)⟩,⟨XbZ,XsI,XbZ,XbZ⟩⟩,⟨⟨XdX,(R (R Xgk u56 56) u60 60),XdX,XdX⟩,⟨XdY,XsJ,XdY,XdY⟩,⟨(R u27 Xca 27),XsK,(R u27 Xca 27),(R u27 Xca 27)⟩,⟨(R u109 Xcb 109),(R (R XsL u56 56) u96 96),(R u109 Xcb 109),(R u109 Xcb 109)⟩⟩,⟨⟨(R u87 XdZ 87),Xgl,(R u87 XdZ 87),(R u87 XdZ 87)⟩,⟨Xea,XsM,Xea,Xea⟩,⟨(R u27 Xcc 27),(R (R XsN u26 26) u78 78),(R u27 Xcc 27),(R u27 Xcc 27)⟩,⟨(R u107 Xcd 107),(R XsO u56 56),(R u107 Xcd 107),(R u107 Xcd 107)⟩⟩⟩,⟨⟨⟨Xgm,(R u46 bk45.2.2.1.2.1 46),(R XsP u16 16),Xgm⟩,⟨(R Xeb u78 78),(R u43 (R u27 Xgn 27) 43),(R Xeb u78 78),(R Xeb u78 78)⟩,⟨Xce,(R XsQ u78 78),Xce,Xce⟩,⟨Xcf,(R XsR u56 56),Xcf,Xcf⟩⟩,⟨⟨Xgo,Xgp,(R (R XsS u16 16) u88 88),Xgo⟩,⟨Xec,(R u128 (R u124 XsT 124) 128),Xec,Xec⟩,⟨Xcg,(R XsU u78 78),Xcg,Xcg⟩,⟨Xch,(R XsV u56 56),Xch,Xch⟩⟩,⟨⟨Xed,(R (R Xgq u56 56) u60 60),Xed,Xed⟩,⟨(R (R Xee u78 78) u96 96),XsW,(R (R Xee u78 78) u96 96),(R (R Xee u78 78) u96 96)⟩,⟨(R u124 Xci 124),(R XsX u26 26),(R u124 Xci 124),(R u124 Xci 124)⟩,⟨Xcj,(R XsY u96 96),Xcj,Xcj⟩⟩,⟨⟨Xef,(R u87 Xgr 87),Xef,Xef⟩,⟨(R u87 Xeg 87),XsZ,(R u87 Xeg 87),(R u87 Xeg 87)⟩,⟨(R u87 Xck 87),(R (R (R Xta u56 56) u78 78) u96 96),(R u87 Xck 87),(R u87 Xck 87)⟩,⟨(R u124 Xcl 124),(R (R Xtb u16 16) u88 88),(R u124 Xcl 124),(R u124 Xcl 124)⟩⟩⟩,⟨⟨⟨Xgs,(R u109 Xgt 109),(R Xtc u16 16),Xgs⟩,⟨(R u43 (R u27 Xeh 27) 43),Xgu,(R u43 (R u27 Xeh 27) 43),(R u43 (R u27 Xeh 27) 43)⟩,⟨Xcm,(R Xtd u78 78),Xcm,Xcm⟩,⟨Xcn,(R Xte u96 96),Xcn,Xcn⟩⟩,⟨⟨Xgv,Xgw,Xtf,Xgv⟩,⟨Xei,(R u128 (R u124 Xtg 124) 128),Xei,Xei⟩,⟨(R u94 Xco 94),(R Xth u78 78),(R u94 Xco 94),(R u94 Xco 94)⟩,⟨Xcp,(R Xti u26 26),Xcp,Xcp⟩⟩,⟨⟨(R Xej u78 78),(R u124 Xgx 124),(R Xej u78 78),(R Xej u78 78)⟩,⟨(R u49 Xek 49),Xtj,(R u49 Xek 49),(R u49 Xek 49)⟩,⟨(R u94 Xcq 94),(R Xtk u56 56),(R u94 Xcq 94),(R u94 Xcq 94)⟩,⟨Xcr,Xtl,Xcr,Xcr⟩⟩,⟨⟨Xel,(R (R Xgy u26 26) u60 60),Xel,Xel⟩,⟨Xem,Xfa,Xem,Xem⟩,⟨(R (R (R Xcs u16 16) u30 30) u64 64),(R Xtm u78 78),(R (R (R Xcs u16 16) u30 30) u64 64),(R (R (R Xcs u16 16) u30 30) u64 64)⟩,⟨Xct,Xtn,Xct,Xct⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p9922 ok9922)
  · have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s41355 := ⟨⟨⟨⟨⟨⟨Xen,(R (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) u46 46),(zp false [5,9] [46] 0 1 (by decide)),Xen⟩,⟨Xec,(R (R (zp true [13,25] [16] 1 0 (by decide)) u26 26) u78 78),(zp false [5,18,27] [] 0 0 (by decide)),Xec⟩,⟨(R u27 Xcc 27),(zp true [7,41,47] [] 0 0 (by decide)),(R u27 Xcc 27),(R u27 Xcc 27)⟩,⟨XgC,Xsw,XgC,XgC⟩⟩,⟨⟨Xto,(zb 11 5 (by decide)),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Xto⟩,⟨Xtp,(zp true [21,38] [32] 0 1 (by decide)),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Xtp⟩,⟨XbR,(zp true [11,28,41] [] 0 0 (by decide)),XbR,XbR⟩,⟨Xgp,(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),Xgp,Xgp⟩⟩,⟨⟨XcO,(zb 35 2 (by decide)),(zp false [20,30] [46] 0 1 (by decide)),XcO⟩,⟨XbH,(zp true [35,37] [32] 0 1 (by decide)),XbH,XbH⟩,⟨XgD,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),XgD,XgD⟩,⟨Xgf,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Xgf,Xgf⟩⟩,⟨⟨bk65.2.2.2.2.2.2,XgB,(zp false [33,57] [46] 0 1 (by decide)),bk65.2.2.2.2.2.2⟩,⟨XgE,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),XgE,XgE⟩,⟨Xcj,(R (zp true [14,19,55] [] 0 0 (by decide)) u56 56),Xcj,Xcj⟩,⟨XgF,(zp true [35,41,62] [] 0 0 (by decide)),XgF,XgF⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(R u128 (zu 62 1 [63,60,30] (by decide)) 128),(zp false [6,9] [40] 1 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Xts u78 78),(R Xrh u78 78),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Xts u78 78)⟩,⟨(R (R (R Xaa u16 16) u30 30) u64 64),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R (R (R Xaa u16 16) u30 30) u64 64),(R (R (R Xaa u16 16) u30 30) u64 64)⟩,⟨(R u45 XgG 45),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u45 XgG 45),(R u45 XgG 45)⟩⟩,⟨⟨XeY,(zb 17 5 (by decide)),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),XeY⟩,⟨Xtt,(R (zp true [25,47] [32] 0 1 (by decide)) u26 26),Xtf,Xtt⟩,⟨XgH,(zp true [11,35,61] [] 0 0 (by decide)),XgH,XgH⟩,⟨XgI,(zp true [21,41,61] [] 0 0 (by decide)),XgI,XgI⟩⟩,⟨⟨(R Xtu u23 23),(zb 42 0 (by decide)),(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),(R Xtu u23 23)⟩,⟨(R u94 XgJ 94),(zp true [38,41] [32] 0 1 (by decide)),(R u94 XgJ 94),(R u94 XgJ 94)⟩,⟨XgK,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),XgK,XgK⟩,⟨XgL,(zp true [28,38,61] [] 0 0 (by decide)),XgL,XgL⟩⟩,⟨⟨XdO,(zp true [61] [16,32] 0 1 (by decide)),(zp false [3,5,39] [] 0 0 (by decide)),XdO⟩,⟨(R u27 XgM 27),(zp true [7,19,35] [] 0 0 (by decide)),(R u27 XgM 27),(R u27 XgM 27)⟩,⟨XgN,(R XqW u26 26),XgN,XgN⟩,⟨(R u124 Xgh 124),(zp true [38,41,62] [] 0 0 (by decide)),(R u124 Xgh 124),(R u124 Xgh 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,Xtw,(zp false [6,39] [40] 1 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Xdb,(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Xdb⟩,⟨XaV,(zp true [11,14,61] [] 0 0 (by decide)),XaV,XaV⟩,⟨Xer,(zp true [19,38,62] [] 0 0 (by decide)),Xer,Xer⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 23 3 (by decide)),(zp false [17,51] [40] 1 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Xcv,(zp true [28,41] [32] 0 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Xcv⟩,⟨XgO,XqG,XgO,XgO⟩,⟨XgP,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u96 96),XgP,XgP⟩⟩,⟨⟨Xty,(zb 47 5 (by decide)),(zp false [27,30] [40] 0 0 (by decide)),Xty⟩,⟨(R (R u87 XgQ 87) u88 88),XrJ,(R (R u87 XgQ 87) u88 88),(R (R u87 XgQ 87) u88 88)⟩,⟨XgR,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),XgR,XgR⟩,⟨(R (R XgS u23 23) u56 56),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96),(R (R XgS u23 23) u56 56),(R (R XgS u23 23) u56 56)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [7,62] [16] 1 0 (by decide)),(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.1.2.1.1⟩,⟨(R (R XgT u91 91) u96 96),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u26 26) u96 96),(R (R XgT u91 91) u96 96),(R (R XgT u91 91) u96 96)⟩,⟨XaT,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96),XaT,XaT⟩,⟨(R u128 (R u124 XgU 124) 128),(zp false [20] [40,46] 1 0 (by decide)),(R u128 (R u124 XgU 124) 128),(R u128 (R u124 XgU 124) 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 6 2 (by decide)),(zp false [9,27] [40] 1 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u49 Xek 49),(zp true [19,47] [16] 0 0 (by decide)),(R XpO u16 16),(R u49 Xek 49)⟩,⟨XgV,(zp true [11,21,41] [] 0 0 (by decide)),XgV,XgV⟩,⟨XeB,(R (zp true [21,25,47] [] 0 0 (by decide)) u26 26),XeB,XeB⟩⟩,⟨⟨XtB,(zb 28 2 (by decide)),(zp false [18,33] [40] 1 0 (by decide)),XtB⟩,⟨(R XgW u88 88),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R XgW u88 88),(R XgW u88 88)⟩,⟨Xbf,(R XpU u78 78),Xbf,Xbf⟩,⟨(R u124 XgX 124),(R (zp true [25,38,61] [] 0 0 (by decide)) u26 26),(R u124 XgX 124),(R u124 XgX 124)⟩⟩,⟨⟨XtC,(zb 54 0 (by decide)),(zp false [30,39] [46] 0 1 (by decide)),XtC⟩,⟨XgY,(zp true [7,11,28] [] 0 0 (by decide)),XgY,XgY⟩,⟨XgZ,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),XgZ,XgZ⟩,⟨XeR,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),XeR,XeR⟩⟩,⟨⟨(R XtD u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R XtD u16 16)⟩,⟨(R u94 Xha 94),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u94 Xha 94),(R u94 Xha 94)⟩,⟨(R u124 XbO 124),(zp true [14,41,61] [] 0 0 (by decide)),(R u124 XbO 124),(R u124 XbO 124)⟩,⟨Xhb,(zp false [3,24] [40] 1 0 (by decide)),Xhb,Xhb⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u128 (R u94 (zu 61 1 [63,57,29] (by decide)) 94) 128),(zp false [5,20] [46] 0 1 (by decide)),bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk45.1.1.1.2.1⟩,⟨(R u27 Xba 27),(R Xsj u56 56),(R u27 Xba 27),(R u27 Xba 27)⟩,⟨XeT,(R XqN u26 26),XeT,XeT⟩⟩,⟨⟨XtG,(zb 13 3 (by decide)),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),XtG⟩,⟨XcL,(zp true [21,61] [16] 1 0 (by decide)),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),XcL⟩,⟨Xhc,(zp true [11,28,62] [] 0 0 (by decide)),Xhc,Xhc⟩,⟨Xhd,(zp true [21,35,61] [] 0 0 (by decide)),Xhd,Xhd⟩⟩,⟨⟨(R XtH u78 78),(zb 37 4 (by decide)),(zp false [20,53] [40] 1 0 (by decide)),(R XtH u78 78)⟩,⟨Xbl,(R (zp true [35,55] [32] 0 1 (by decide)) u56 56),Xbl,Xbl⟩,⟨Xhe,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Xhe,Xhe⟩,⟨Xhf,(zp true [28,35,41] [] 0 0 (by decide)),Xhf,Xhf⟩⟩,⟨⟨Xcu,(zb 61 2 (by decide)),(zp false [39,54] [40] 1 0 (by decide)),Xcu⟩,⟨(R u94 Xhg 94),(zp true [7,14,19] [] 0 0 (by decide)),(R u94 Xhg 94),(R u94 Xhg 94)⟩,⟨Xbh,(zp true [14,21,28] [] 0 0 (by decide)),Xbh,Xbh⟩,⟨Xhh,(zp true [37,38,62] [] 0 0 (by decide)),Xhh,Xhh⟩⟩⟩,⟨⟨⟨XeF,(R u128 (zu 63 1 [62,61,55] (by decide)) 128),(zp false [6,17] [40] 1 0 (by decide)),XeF⟩,⟨(R (R (R XtI u16 16) u30 30) u46 46),(R (R Xsf u56 56) u78 78),(R XsC u16 16),(R (R (R XtI u16 16) u30 30) u46 46)⟩,⟨(R u49 XaF 49),(R (R XqD u56 56) u78 78),(R u49 XaF 49),(R u49 XaF 49)⟩,⟨(R u109 Xfq 109),(R (zp true [19,31,61] [] 0 0 (by decide)) u96 96),(R u109 Xfq 109),(R u109 Xfq 109)⟩⟩,⟨⟨XtJ,(zb 18 4 (by decide)),(zp false [17,20] [46] 0 1 (by decide)),XtJ⟩,⟨XtK,(R (zp true [25,61] [32] 0 1 (by decide)) u26 26),(zp false [17,27,51] [] 0 0 (by decide)),XtK⟩,⟨Xhi,(zp true [11,37,61] [] 0 0 (by decide)),Xhi,Xhi⟩,⟨Xhj,Xqp,Xhj,Xhj⟩⟩,⟨⟨(R u87 XtL 87),(zb 44 0 (by decide)),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u87 XtL 87)⟩,⟨(R u87 Xhk 87),(zp true [38,62] [32] 0 1 (by decide)),(R u87 Xhk 87),(R u87 Xhk 87)⟩,⟨Xhl,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Xhl,Xhl⟩,⟨Xhm,(zp true [28,41,61] [] 0 0 (by decide)),Xhm,Xhm⟩⟩,⟨⟨XdV,(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),XdV⟩,⟨(R u27 Xhn 27),(R (zp true [7,19,55] [] 0 0 (by decide)) u56 56),(R u27 Xhn 27),(R u27 Xhn 27)⟩,⟨Xho,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Xho,Xho⟩,⟨Xhp,(R XrE u56 56),Xhp,Xhp⟩⟩⟩,⟨⟨⟨Xgs,Xew,(zp false [6,53] [40] 1 0 (by decide)),Xgs⟩,⟨Xdh,(zp true [14,47] [32] 0 1 (by decide)),(R XsP u16 16),Xdh⟩,⟨Xhq,(zp true [11,19,28] [] 0 0 (by decide)),Xhq,Xhq⟩,⟨Xhr,(zp true [19,41,62] [] 0 0 (by decide)),Xhr,Xhr⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 24 1 (by decide)),(zp false [17,54] [40] 1 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨XtN,(R (zp true [28,55] [16] 1 0 (by decide)) u56 56),(zp false [33,39,51] [] 0 0 (by decide)),XtN⟩,⟨Xhs,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Xhs,Xhs⟩,⟨(R XfP u60 60),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u96 96),(R XfP u60 60),(R XfP u60 60)⟩⟩,⟨⟨XtO,(zb 48 4 (by decide)),(zp false [27,39] [40] 1 0 (by decide)),XtO⟩,⟨Xht,(R XsH u56 56),Xht,Xht⟩,⟨Xhu,(R Xsp u78 78),Xhu,Xhu⟩,⟨Xhv,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Xhv,Xhv⟩⟩,⟨⟨Xcw,(zp true [11,19] [32] 0 1 (by decide)),(zp false [3,24,39] [] 0 0 (by decide)),Xcw⟩,⟨Xhw,(R (zp true [7,25,47] [] 0 0 (by decide)) u26 26),Xhw,Xhw⟩,⟨Xhx,(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),Xhx,Xhx⟩,⟨(R u128 (R u124 Xhy 124) 128),(zp false [3,5] [46] 0 1 (by decide)),(R u128 (R u124 Xhy 124) 128),(R u128 (R u124 Xhy 124) 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 7 2 (by decide)),(zp false [9,51] [40] 1 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u113 XdU 113),(R (zp true [19,55] [32] 0 1 (by decide)) u56 56),(R (R XsF u16 16) u88 88),(R u113 XdU 113)⟩,⟨Xhz,(zp true [11,21,62] [] 0 0 (by decide)),Xhz,Xhz⟩,⟨XhA,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),XhA,XhA⟩⟩,⟨⟨Xdg,XqF,(zp false [18,51] [40] 1 0 (by decide)),Xdg⟩,⟨(R XhB u23 23),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R XhB u23 23),(R XhB u23 23)⟩,⟨XhC,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),XhC,XhC⟩,⟨XhD,(R (zp true [25,41,61] [] 0 0 (by decide)) u26 26),XhD,XhD⟩⟩,⟨⟨XcQ,(zb 54 5 (by decide)),(zp false [30,53] [46] 0 1 (by decide)),XcQ⟩,⟨XhE,XqZ,XhE,XhE⟩,⟨(R u45 XhF 45),(R (R XqJ u56 56) u78 78),(R u45 XhF 45),(R u45 XhF 45)⟩,⟨XhG,(R (R Xsa u56 56) u96 96),XhG,XhG⟩⟩,⟨⟨XtQ,(R (zp true [11,55] [32] 0 0 (by decide)) u56 56),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),XtQ⟩,⟨(R u94 Xcq 94),(R (zp true [7,31,61] [] 0 0 (by decide)) u96 96),(R u94 Xcq 94),(R u94 Xcq 94)⟩,⟨XhH,Xri,XhH,XhH⟩,⟨Xes,(zp false [3,30] [40] 1 0 (by decide)),Xes,Xes⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,XrI,(zp false [5,30] [40] 1 0 (by decide)),bk1.1.2.1.1.1⟩,⟨bk45.1.1.1.2.2.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [5,30,39] [] 0 0 (by decide)),bk45.1.1.1.2.2.2⟩,⟨(R u87 XaD 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u56 56),(R u87 XaD 87),(R u87 XaD 87)⟩,⟨XhI,(R (zp true [19,25,62] [] 0 0 (by decide)) u26 26),XhI,XhI⟩⟩,⟨⟨Xfs,(zb 14 1 (by decide)),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Xfs⟩,⟨(R XdH u23 23),(R (R (zp true [25,31] [16] 0 0 (by decide)) u26 26) u96 96),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R XdH u23 23)⟩,⟨XhJ,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),XhJ,XhJ⟩,⟨XhK,(R (zp true [21,37,55] [] 0 0 (by decide)) u56 56),XhK,XhK⟩⟩,⟨⟨(R Xcy u78 78),(zb 38 5 (by decide)),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R Xcy u78 78)⟩,⟨(R XhL u30 30),(zp true [37,38] [32] 0 1 (by decide)),(R XhL u30 30),(R XhL u30 30)⟩,⟨XhM,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u26 26) u78 78),XhM,XhM⟩,⟨XhN,(zp true [28,35,62] [] 0 0 (by decide)),XhN,XhN⟩⟩,⟨⟨XtT,XsD,(zp false [51,54] [40] 1 0 (by decide)),XtT⟩,⟨(R u27 XaQ 27),(zp true [7,14,41] [] 0 0 (by decide)),(R u27 XaQ 27),(R u27 XaQ 27)⟩,⟨XhO,(zp true [14,21,47] [] 0 0 (by decide)),XhO,XhO⟩,⟨(R XeU u26 26),(zp true [37,41,62] [] 0 0 (by decide)),(R XeU u26 26),(R XeU u26 26)⟩⟩⟩,⟨⟨⟨XtU,(R u128 (R u124 Xsi 124) 128),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),XtU⟩,⟨(R XtV u16 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R XtV u16 16)⟩,⟨(R u113 Xai 113),(zp true [11,14,21] [] 0 0 (by decide)),(R u113 Xai 113),(R u113 Xai 113)⟩,⟨(R (R XhP u46 46) u64 64),(zp true [19,37,41] [] 0 0 (by decide)),(R (R XhP u46 46) u64 64),(R (R XhP u46 46) u64 64)⟩⟩,⟨⟨Xda,(zb 20 2 (by decide)),(zp false [17,24] [46] 0 1 (by decide)),Xda⟩,⟨XtW,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),XtW⟩,⟨XbZ,(zp true [11,38,61] [] 0 0 (by decide)),XbZ,XbZ⟩,⟨XhQ,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u96 96),XhQ,XhQ⟩⟩,⟨⟨(R u87 XdZ 87),(zb 44 5 (by decide)),(zp false [24,33] [40] 1 0 (by decide)),(R u87 XdZ 87)⟩,⟨(R u87 XhR 87),(R Xsv u56 56),(R u87 XhR 87),(R u87 XhR 87)⟩,⟨XhS,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),XhS,XhS⟩,⟨XfK,XrN,XfK,XfK⟩⟩,⟨⟨(R XtX u78 78),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R (R Xtb u16 16) u88 88),(R XtX u78 78)⟩,⟨(R u27 Xat 27),(zp true [7,21,28] [] 0 0 (by decide)),(R u27 Xat 27),(R u27 Xat 27)⟩,⟨Xbq,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),Xbq,Xbq⟩,⟨XhT,(R XrQ u56 56),XhT,XhT⟩⟩⟩,⟨⟨⟨Xgb,(zb 3 2 (by decide)),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Xgb⟩,⟨(R XtY u78 78),(zp true [14,61] [32] 0 1 (by decide)),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R XtY u78 78)⟩,⟨XhU,(zp true [11,19,41] [] 0 0 (by decide)),XhU,XhU⟩,⟨XhV,(R (zp true [19,55,61] [] 0 0 (by decide)) u56 56),XhV,XhV⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 24 5 (by decide)),(zp false [18,20] [40] 1 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨XaM,(zp true [28,61] [16] 1 0 (by decide)),XaM,XaM⟩,⟨(R XhW u46 46),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R XhW u46 46),(R XhW u46 46)⟩,⟨XhX,(R (zp true [25,35,61] [] 0 0 (by decide)) u26 26),XhX,XhX⟩⟩,⟨⟨(R Xua u16 16),(zb 51 2 (by decide)),(zp false [27,53] [46] 0 1 (by decide)),(R Xua u16 16)⟩,⟨(R (R XhY u23 23) u56 56),(R (zp true [55,62] [32] 0 1 (by decide)) u56 56),(R (R XhY u23 23) u56 56),(R (R XhY u23 23) u56 56)⟩,⟨XbT,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),XbT,XbT⟩,⟨(R u87 XhZ 87),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u87 XhZ 87),(R u87 XhZ 87)⟩⟩,⟨⟨XcB,(zp true [11,28] [32] 0 1 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),XcB⟩,⟨(R Xia u30 30),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R Xia u30 30),(R Xia u30 30)⟩,⟨Xib,(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),Xib,Xib⟩,⟨(R u128 (R u124 Xic 124) 128),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u128 (R u124 Xic 124) 128),(R u128 (R u124 Xic 124) 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 9 0 (by decide)),(zp false [9,57] [40] 1 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Xuc,(zp true [19,62] [16] 1 0 (by decide)),(R (R XsS u16 16) u88 88),Xuc⟩,⟨Xac,(R XrZ u26 26),Xac,Xac⟩,⟨Xid,(zp true [21,28,61] [] 0 0 (by decide)),Xid,Xid⟩⟩,⟨⟨Xud,Xsz,(zp false [18,54] [40] 1 0 (by decide)),Xud⟩,⟨(R u87 XaU 87),(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96),(R u87 XaU 87),(R u87 XaU 87)⟩,⟨Xie,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Xie,Xie⟩,⟨Xif,(R XrB u26 26),Xif,Xif⟩⟩,⟨⟨Xue,XpA,(zp false [30,57] [46] 0 1 (by decide)),Xue⟩,⟨Xig,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xig,Xig⟩,⟨(R u109 Xcb 109),(R (zp true [14,19,25] [] 0 0 (by decide)) u26 26),(R u109 Xcb 109),(R u109 Xcb 109)⟩,⟨(R u128 Xih 128),(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),(R u128 Xih 128),(R u128 Xih 128)⟩⟩,⟨⟨XdW,(zp true [11,62] [16] 1 0 (by decide)),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),XdW⟩,⟨(R (R u94 (R Xbp u78 78) 94) u96 96),(zp true [7,35,61] [] 0 0 (by decide)),(R (R u94 (R Xbp u78 78) 94) u96 96),(R (R u94 (R Xbp u78 78) 94) u96 96)⟩,⟨(R (R u45 Xii 45) u46 46),(R (zp true [19,21,25] [] 0 0 (by decide)) u26 26),(R (R u45 Xii 45) u46 46),(R (R u45 Xii 45) u46 46)⟩,⟨Xij,(zp false [3,39] [46] 0 1 (by decide)),Xij,Xij⟩⟩⟩⟩,⟨⟨⟨⟨XfY,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(zp false [5,39] [46] 0 1 (by decide)),XfY⟩,⟨XdJ,(R Xqk u78 78),(R (R XrF u16 16) u88 88),XdJ⟩,⟨Xik,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Xik,Xik⟩,⟨Xil,(R (zp true [19,28,55] [] 0 0 (by decide)) u56 56),Xil,Xil⟩⟩,⟨⟨Xuf,(zb 17 1 (by decide)),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Xuf⟩,⟨(R XcR u91 91),(R (zp true [25,38] [32] 0 1 (by decide)) u26 26),(zp false [17,18,27] [] 0 0 (by decide)),(R XcR u91 91)⟩,⟨Xim,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Xim,Xim⟩,⟨Xeu,(zp true [21,38,61] [] 0 0 (by decide)),Xeu,Xeu⟩⟩,⟨⟨Xug,(zb 41 2 (by decide)),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Xug⟩,⟨(R u94 Xin 94),(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),(R u94 Xin 94),(R u94 Xin 94)⟩,⟨Xcp,(R (R (R XrP u26 26) u56 56) u78 78),Xcp,Xcp⟩,⟨(R Xio u56 56),(zp true [28,37,62] [] 0 0 (by decide)),(R Xio u56 56),(R Xio u56 56)⟩⟩,⟨⟨(R Xuh u26 26),(zb 62 3 (by decide)),(zp false [53,57] [40] 1 0 (by decide)),(R Xuh u26 26)⟩,⟨(R u27 Xip 27),(zp true [7,19,21] [] 0 0 (by decide)),(R u27 Xip 27),(R u27 Xip 27)⟩,⟨Xiq,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u96 96),Xiq,Xiq⟩,⟨Xez,(R XqH u56 56),Xez,Xez⟩⟩⟩,⟨⟨⟨XeL,XgA,(zp false [6,27] [46] 0 1 (by decide)),XeL⟩,⟨Xui,(zp true [14,28] [16] 1 0 (by decide)),(zp false [9,30,39] [] 0 0 (by decide)),Xui⟩,⟨Xir,(zp true [11,14,37] [] 0 0 (by decide)),Xir,Xir⟩,⟨(R u128 Xis 128),(zp true [19,37,62] [] 0 0 (by decide)),(R u128 Xis 128),(R u128 Xis 128)⟩⟩,⟨⟨Xuj,(zb 21 1 (by decide)),(zp false [17,30] [46] 0 1 (by decide)),Xuj⟩,⟨Xuk,(zp true [28,37] [16] 1 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Xuk⟩,⟨Xas,(zp true [11,41,61] [] 0 0 (by decide)),Xas,Xas⟩,⟨Xit,(R (zp true [25,28,62] [] 0 0 (by decide)) u26 26),Xit,Xit⟩⟩,⟨⟨(R u87 Xdi 87),(zb 47 2 (by decide)),(zp false [24,53] [40] 1 0 (by decide)),(R u87 Xdi 87)⟩,⟨(R u87 Xiu 87),(zp true [41,62] [32] 0 1 (by decide)),(R u87 Xiu 87),(R u87 Xiu 87)⟩,⟨Xiv,(R (R Xqu u78 78) u96 96),Xiv,Xiv⟩,⟨Xiw,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Xiw,Xiw⟩⟩,⟨⟨(R Xdk u78 78),(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Xdk u78 78)⟩,⟨XaY,(R (zp true [7,21,55] [] 0 0 (by decide)) u56 56),XaY,XaY⟩,⟨Xix,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Xix,Xix⟩,⟨(R u124 XeN 124),Xqi,(R u124 XeN 124),(R u124 XeN 124)⟩⟩⟩,⟨⟨⟨XfH,(zb 5 1 (by decide)),(zp false [9,20] [40] 1 0 (by decide)),XfH⟩,⟨(R (R XcP u78 78) u96 96),(zp true [19,28] [16] 1 0 (by decide)),(R XpC u16 16),(R (R XcP u78 78) u96 96)⟩,⟨XbI,(zp true [11,19,62] [] 0 0 (by decide)),XbI,XbI⟩,⟨Xgc,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u96 96),Xgc,Xgc⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 27 0 (by decide)),(zp false [18,27] [40] 1 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Xap u88 88),(zp true [28,62] [32] 0 1 (by decide)),(R Xap u88 88),(R Xap u88 88)⟩,⟨Xch,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Xch,Xch⟩,⟨(R u124 Xiy 124),(R (R (zp true [25,37,55] [] 0 0 (by decide)) u26 26) u56 56),(R u124 Xiy 124),(R u124 Xiy 124)⟩⟩,⟨⟨(R Xum u16 16),(zb 53 1 (by decide)),(zp false [30,33] [46] 0 1 (by decide)),(R Xum u16 16)⟩,⟨Xiz,(zp true [7,11,14] [] 0 0 (by decide)),Xiz,Xiz⟩,⟨XiA,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),XiA,XiA⟩,⟨(R u87 XfQ 87),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u87 XfQ 87),(R u87 XfQ 87)⟩⟩,⟨⟨XcZ,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [3,39,57] [] 0 0 (by decide)),XcZ⟩,⟨XiB,(zp true [7,28,61] [] 0 0 (by decide)),XiB,XiB⟩,⟨(R u124 Xcl 124),(zp true [14,38,61] [] 0 0 (by decide)),(R u124 Xcl 124),(R u124 Xcl 124)⟩,⟨XiC,(zp false [3,18] [40] 1 0 (by decide)),XiC,XiC⟩⟩⟩,⟨⟨⟨Xun,Xqd,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Xun⟩,⟨Xuo,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Xuo⟩,⟨XaH,(R (zp true [11,25,62] [] 0 0 (by decide)) u26 26),XaH,XaH⟩,⟨XeI,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),XeI,XeI⟩⟩,⟨⟨Xup,(zb 33 2 (by decide)),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Xup⟩,⟨XiD,(R (zp true [31,62] [16] 0 0 (by decide)) u96 96),XiD,XiD⟩,⟨XiE,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),XiE,XiE⟩,⟨Xfb,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Xfb,Xfb⟩⟩,⟨⟨(R Xuq u88 88),Xss,(zp false [33,53] [40] 1 0 (by decide)),(R Xuq u88 88)⟩,⟨XiF,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),XiF,XiF⟩,⟨XbE,(zp true [14,19,37] [] 0 0 (by decide)),XbE,XbE⟩,⟨Xfv,(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),Xfv,Xfv⟩⟩,⟨⟨XcH,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Xtn,XcH⟩,⟨XaS,(zp true [7,37,62] [] 0 0 (by decide)),XaS,XaS⟩,⟨XiG,XpE,XiG,XiG⟩,⟨XiH,(zp false [3,53] [46] 0 1 (by decide)),XiH,XiH⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (R (zl 61 0 [63,57,53,45,29] (by decide)) u30 30) u46 46) u64 64),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨XcN,(R (R (zp true [13,25] [32] 0 0 (by decide)) u26 26) u78 78),(R Xrt u88 88),XcN⟩,⟨(R u27 Xav 27),(R Xqo u56 56),(R u27 Xav 27),(R u27 Xav 27)⟩,⟨XiI,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u96 96),XiI,XiI⟩⟩,⟨⟨Xus,(zb 13 0 (by decide)),(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Xus⟩,⟨Xdd,(zp true [21,47] [32] 0 1 (by decide)),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Xdd⟩,⟨XiJ,(zp true [11,28,47] [] 0 0 (by decide)),XiJ,XiJ⟩,⟨XeP,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),XeP,XeP⟩⟩,⟨⟨Xut,(zb 36 2 (by decide)),(zp false [20,33] [40] 1 0 (by decide)),Xut⟩,⟨Xcm,(zp true [35,38] [32] 0 1 (by decide)),Xcm,Xcm⟩,⟨XiK,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),XiK,XiK⟩,⟨XiL,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96),XiL,XiL⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 0 (by decide)),(zp false [39,51] [40] 1 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨XiM,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78),XiM,XiM⟩,⟨XiN,(zp true [14,19,61] [] 0 0 (by decide)),XiN,XiN⟩,⟨XiO,Xqs,XiO,XiO⟩⟩⟩,⟨⟨⟨XfF,(R u128 (zu 62 1 [63,54,30] (by decide)) 128),(R (zp false [6,15] [40] 0 0 (by decide)) u16 16),XfF⟩,⟨Xuv,(R (R (zp true [13,55] [16] 0 0 (by decide)) u56 56) u78 78),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Xuv⟩,⟨(R (R XiP u16 16) u64 64),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R (R XiP u16 16) u64 64),(R (R XiP u16 16) u64 64)⟩,⟨(R u45 XiQ 45),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u45 XiQ 45),(R u45 XiQ 45)⟩⟩,⟨⟨Xuw,Xrn,(zp false [17,18] [40] 1 0 (by decide)),Xuw⟩,⟨Xux,(R (zp true [25,61] [16] 0 0 (by decide)) u26 26),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),Xux⟩,⟨XiR,(zp true [11,35,62] [] 0 0 (by decide)),XiR,XiR⟩,⟨XiS,(zp true [21,41,62] [] 0 0 (by decide)),XiS,XiS⟩⟩,⟨⟨XcW,(zb 42 1 (by decide)),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),XcW⟩,⟨XiT,(zp true [38,47] [32] 0 1 (by decide)),XiT,XiT⟩,⟨XiU,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),XiU,XiU⟩,⟨XiV,(zp true [28,38,62] [] 0 0 (by decide)),XiV,XiV⟩⟩,⟨⟨XcA,(zp true [7,11] [32] 0 1 (by decide)),(zp false [3,5,53] [] 0 0 (by decide)),XcA⟩,⟨(R u27 XiW 27),(zp true [7,19,37] [] 0 0 (by decide)),(R u27 XiW 27),(R u27 XiW 27)⟩,⟨XiX,(R (R XrT u26 26) u56 56),XiX,XiX⟩,⟨(R u124 XeG 124),(R (zp true [38,47,55] [] 0 0 (by decide)) u56 56),(R u124 XeG 124),(R u124 XeG 124)⟩⟩⟩,⟨⟨⟨Xfp,Xfa,(zp false [6,39] [46] 0 1 (by decide)),Xfp⟩,⟨Xdz,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Xdz⟩,⟨XiY,(zp true [11,14,62] [] 0 0 (by decide)),XiY,XiY⟩,⟨XeW,XsI,XeW,XeW⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 23 4 (by decide)),(zp false [17,51] [46] 0 1 (by decide)),bk1.2.2.1.1.2.1⟩,⟨XcT,(zp true [28,47] [16] 1 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),XcT⟩,⟨XiZ,(R XrD u56 56),XiZ,XiZ⟩,⟨(R (R Xgk u56 56) u60 60),(R (R Xrm u26 26) u96 96),(R (R Xgk u56 56) u60 60),(R (R Xgk u56 56) u60 60)⟩⟩,⟨⟨Xuz,(zb 48 0 (by decide)),(zp false [27,30] [40] 1 0 (by decide)),Xuz⟩,⟨(R (R u87 XbB 87) u88 88),(zp true [47,62] [16] 1 0 (by decide)),(R (R u87 XbB 87) u88 88),(R (R u87 XbB 87) u88 88)⟩,⟨Xja,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78),Xja,Xja⟩,⟨(R (R Xjb u23 23) u56 56),(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),(R (R Xjb u23 23) u56 56),(R (R Xjb u23 23) u56 56)⟩⟩,⟨⟨(R u43 (R u27 XuA 27) 43),(zp true [7,62] [32] 0 1 (by decide)),(zp false [3,20,39] [] 0 0 (by decide)),(R u43 (R u27 XuA 27) 43)⟩,⟨Xbg,(R (zp true [7,25,35] [] 0 0 (by decide)) u26 26),Xbg,Xbg⟩,⟨Xby,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Xby,Xby⟩,⟨(R u128 (R u124 Xjc 124) 128),(zp false [30] [40,46] 1 0 (by decide)),(R u128 (R u124 Xjc 124) 128),(R u128 (R u124 Xjc 124) 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 6 4 (by decide)),(zp false [9,30] [40] 1 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨(R u113 Xcz 113),(zp true [19,47] [16] 1 0 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u113 Xcz 113)⟩,⟨Xjd,(zp true [11,21,47] [] 0 0 (by decide)),Xjd,Xjd⟩,⟨Xje,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u26 26) u56 56),Xje,Xje⟩⟩,⟨⟨XuC,(zb 28 3 (by decide)),(zp false [18,33] [46] 0 1 (by decide)),XuC⟩,⟨Xjf,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Xjf,Xjf⟩,⟨Xjg,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u26 26) u78 78),Xjg,Xjg⟩,⟨(R u124 Xgx 124),(R (zp true [25,38,62] [] 0 0 (by decide)) u26 26),(R u124 Xgx 124),(R u124 Xgx 124)⟩⟩,⟨⟨XuD,(zb 54 1 (by decide)),(zp false [30,51] [40] 1 0 (by decide)),XuD⟩,⟨(R Xjh u91 91),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Xjh u91 91),(R Xjh u91 91)⟩,⟨Xji,(R (R Xrv u56 56) u78 78),Xji,Xji⟩,⟨(R u128 Xjj 128),(R (R XsL u56 56) u96 96),(R u128 Xjj 128),(R u128 Xjj 128)⟩⟩,⟨⟨(R XuE u16 16),(zp true [11,47] [32] 0 1 (by decide)),(R Xqv u16 16),(R XuE u16 16)⟩,⟨(R u94 Xjk 94),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u94 Xjk 94),(R u94 Xjk 94)⟩,⟨Xct,(zp true [14,41,62] [] 0 0 (by decide)),Xct,Xct⟩,⟨Xjl,(zp false [3,24] [46] 0 1 (by decide)),Xjl,Xjl⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(R u128 (R u94 (zu 61 1 [63,53,29] (by decide)) 94) 128),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk1.1.1.2.1.1⟩,⟨bk45.1.1.1.1.2.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(R XpL u88 88),bk45.1.1.1.1.2.2⟩,⟨Xjm,(zp true [7,47,61] [] 0 0 (by decide)),Xjm,Xjm⟩,⟨Xfx,(R XrK u26 26),Xfx,Xfx⟩⟩,⟨⟨XuH,(zb 13 4 (by decide)),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),XuH⟩,⟨Xdj,(zp true [21,61] [32] 0 1 (by decide)),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Xdj⟩,⟨Xjn,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Xjn,Xjn⟩,⟨Xjo,(zp true [21,35,62] [] 0 0 (by decide)),Xjo,Xjo⟩⟩,⟨⟨XuI,(zb 38 0 (by decide)),(zp false [20,53] [46] 0 1 (by decide)),XuI⟩,⟨XbQ,(zp true [35,61] [32] 0 1 (by decide)),XbQ,XbQ⟩,⟨Xjp,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u26 26) u78 78),Xjp,Xjp⟩,⟨XeE,(zp true [28,35,47] [] 0 0 (by decide)),XeE,XeE⟩⟩,⟨⟨XcS,(zb 61 3 (by decide)),(zp false [39,54] [46] 0 1 (by decide)),XcS⟩,⟨Xal,(zp true [7,14,21] [] 0 0 (by decide)),Xal,Xal⟩,⟨XbM,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),XbM,XbM⟩,⟨Xjq,(zp true [37,41,47] [] 0 0 (by decide)),Xjq,Xjq⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u128 (R u124 XsT 124) 128),(zp false [6,17] [46] 0 1 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R (R XuK u30 30) u46 46),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R (R XpW u16 16) u88 88),(R (R XuK u30 30) u46 46)⟩,⟨(R u49 Xjr 49),(R XrA u78 78),(R u49 Xjr 49),(R u49 Xjr 49)⟩,⟨(R u109 XfS 109),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R u109 XfS 109),(R u109 XfS 109)⟩⟩,⟨⟨XdR,Xsl,(R (zp false [17,23] [40] 0 0 (by decide)) u88 88),XdR⟩,⟨XuL,(R (zp true [25,62] [16] 1 0 (by decide)) u26 26),(zp false [17,27,53] [] 0 0 (by decide)),XuL⟩,⟨Xjs,(zp true [11,37,62] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨Xjt,(R (zp true [21,55,61] [] 0 0 (by decide)) u56 56),Xjt,Xjt⟩⟩,⟨⟨(R u87 XcE 87),(zb 44 1 (by decide)),(zp false [24,27] [40] 1 0 (by decide)),(R u87 XcE 87)⟩,⟨(R u87 Xju 87),XpD,(R u87 Xju 87),(R u87 Xju 87)⟩,⟨Xjv,(R Xre u78 78),Xjv,Xjv⟩,⟨Xjw,(zp true [28,41,62] [] 0 0 (by decide)),Xjw,Xjw⟩⟩,⟨⟨XcG,(R (zp true [7,25] [16] 1 0 (by decide)) u26 26),(zp false [3,9,39] [] 0 0 (by decide)),XcG⟩,⟨(R u27 Xjx 27),(zp true [7,19,61] [] 0 0 (by decide)),(R u27 Xjx 27),(R u27 Xjx 27)⟩,⟨Xjy,(zp true [14,28,37] [] 0 0 (by decide)),Xjy,Xjy⟩,⟨XfM,XsB,XfM,XfM⟩⟩⟩,⟨⟨⟨Xeq,Xgz,(zp false [6,53] [46] 0 1 (by decide)),Xeq⟩,⟨XdF,(R (zp true [14,55] [16] 1 0 (by decide)) u56 56),(R Xqj u16 16),XdF⟩,⟨Xjz,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Xjz,Xjz⟩,⟨XjA,(R Xqc u56 56),XjA,XjA⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 24 2 (by decide)),(zp false [17,54] [46] 0 1 (by decide)),bk1.2.2.1.1.1⟩,⟨XjB,(R (zp true [28,55] [32] 0 0 (by decide)) u56 56),XjB,XjB⟩,⟨XbC,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),XbC,XbC⟩,⟨(R (R Xgq u56 56) u60 60),(R (zp true [25,35,38] [] 0 0 (by decide)) u26 26),(R (R Xgq u56 56) u60 60),(R (R Xgq u56 56) u60 60)⟩⟩,⟨⟨XuN,(zb 48 5 (by decide)),(zp false [27,51] [40] 1 0 (by decide)),XuN⟩,⟨Xcg,(R (zp true [55,62] [16] 0 0 (by decide)) u56 56),Xcg,Xcg⟩,⟨XjC,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78),XjC,XjC⟩,⟨(R u87 XjD 87),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96),(R u87 XjD 87),(R u87 XjD 87)⟩⟩,⟨⟨XcU,(zp true [11,21] [32] 0 1 (by decide)),(zp false [3,27,30] [] 0 0 (by decide)),XcU⟩,⟨XjE,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u26 26) u56 56),XjE,XjE⟩,⟨XjF,(zp true [14,35,61] [] 0 0 (by decide)),XjF,XjF⟩,⟨(R u128 (R u124 XjG 124) 128),(zp false [3,6] [40] 1 0 (by decide)),(R u128 (R u124 XjG 124) 128),(R u128 (R u124 XjG 124) 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 7 3 (by decide)),(zp false [9,53] [40] 1 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨XuP,(zp true [19,61] [16] 1 0 (by decide)),(R (R XpZ u16 16) u88 88),XuP⟩,⟨XjH,(R (zp true [11,25,28] [] 0 0 (by decide)) u26 26),XjH,XjH⟩,⟨Xff,(zp true [21,28,37] [] 0 0 (by decide)),Xff,Xff⟩⟩,⟨⟨XuQ,(zb 31 1 (by decide)),(zp false [18,51] [46] 0 1 (by decide)),XuQ⟩,⟨(R XjI u23 23),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R XjI u23 23),(R XjI u23 23)⟩,⟨XjJ,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),XjJ,XjJ⟩,⟨XjK,(R (zp true [25,41,62] [] 0 0 (by decide)) u26 26),XjK,XjK⟩⟩,⟨⟨XuR,(zc 9 (by decide)),(zp false [30,54] [40] 1 0 (by decide)),XuR⟩,⟨(R XjL u91 91),(R XrW u56 56),(R XjL u91 91),(R XjL u91 91)⟩,⟨(R u45 XjM 45),(R (R XrG u56 56) u78 78),(R u45 XjM 45),(R u45 XjM 45)⟩,⟨(R u128 XjN 128),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96),(R u128 XjN 128),(R u128 XjN 128)⟩⟩,⟨⟨XuS,(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),XuS⟩,⟨(R u94 Xaf 94),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u94 Xaf 94),(R u94 Xaf 94)⟩,⟨XjO,(R (zp true [14,55,61] [] 0 0 (by decide)) u56 56),XjO,XjO⟩,⟨XeX,(zp false [3,30] [46] 0 1 (by decide)),XeX,XeX⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XuT 1),(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(zp false [5,30] [46] 0 1 (by decide)),(R u1 XuT 1)⟩,⟨bk45.1.1.1.2.2.1,(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),(zp false [5,30,53] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Xbi,(zp true [7,61,62] [] 0 0 (by decide)),Xbi,Xbi⟩,⟨XjP,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),XjP,XjP⟩⟩,⟨⟨XfU,XsW,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),XfU⟩,⟨(R u87 XuV 87),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u96 96),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R u87 XuV 87)⟩,⟨XjQ,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),XjQ,XjQ⟩,⟨Xgw,(zp true [21,37,61] [] 0 0 (by decide)),Xgw,Xgw⟩⟩,⟨⟨XuW,(zb 39 4 (by decide)),(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),XuW⟩,⟨(R u94 XjR 94),(zp true [37,41] [16] 1 0 (by decide)),(R u94 XjR 94),(R u94 XjR 94)⟩,⟨XbK,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u26 26) u78 78),XbK,XbK⟩,⟨Xfh,(zp true [28,37,41] [] 0 0 (by decide)),Xfh,Xfh⟩⟩,⟨⟨XuX,XpX,(zp false [51,57] [40] 1 0 (by decide)),XuX⟩,⟨(R u27 XjS 27),(R (zp true [7,14,55] [] 0 0 (by decide)) u56 56),(R u27 XjS 27),(R u27 XjS 27)⟩,⟨XjT,(R (zp true [14,21,55] [] 0 0 (by decide)) u56 56),XjT,XjT⟩,⟨(R u124 Xfy 124),(R Xsn u56 56),(R u124 Xfy 124),(R u124 Xfy 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u128 (R u124 Xtg 124) 128),(zp false [6,24] [40] 1 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Xdt u16 16),(zp true [14,19] [16] 1 0 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Xdt u16 16)⟩,⟨XaN,(R (zp true [11,14,25] [] 0 0 (by decide)) u26 26),XaN,XaN⟩,⟨(R (R XjU u16 16) u46 46),(zp true [19,37,47] [] 0 0 (by decide)),(R (R XjU u16 16) u46 46),(R (R XjU u16 16) u46 46)⟩⟩,⟨⟨XuZ,(zb 20 3 (by decide)),(zp false [17,27] [40] 1 0 (by decide)),XuZ⟩,⟨Xva,(R (zp true [28,31] [32] 0 0 (by decide)) u96 96),(zp false [18,27,30] [] 0 0 (by decide)),Xva⟩,⟨XjV,(zp true [11,38,62] [] 0 0 (by decide)),XjV,XjV⟩,⟨XjW,(R (zp true [25,28,47] [] 0 0 (by decide)) u26 26),XjW,XjW⟩⟩,⟨⟨(R u87 Xvb 87),Xfo,(zp false [24,39] [40] 0 0 (by decide)),(R u87 Xvb 87)⟩,⟨(R u87 XbY 87),(zp true [41,61] [16] 1 0 (by decide)),(R u87 XbY 87),(R u87 XbY 87)⟩,⟨XjX,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),XjX,XjX⟩,⟨XjY,(R (zp true [28,55,61] [] 0 0 (by decide)) u56 56),XjY,XjY⟩⟩,⟨⟨(R Xeb u78 78),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R Xeb u78 78)⟩,⟨(R u27 XjZ 27),(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),(R u27 XjZ 27),(R u27 XjZ 27)⟩,⟨Xka,(zp true [14,28,61] [] 0 0 (by decide)),Xka,Xka⟩,⟨(R u43 (R u27 Xgn 27) 43),(zp true [41,61,62] [] 0 0 (by decide)),(R u43 (R u27 Xgn 27) 43),(R u43 (R u27 Xgn 27) 43)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,XpR,(zp false [9,17] [40] 1 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R (R Xvd u78 78) u96 96),(zp true [14,62] [16] 1 0 (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R (R Xvd u78 78) u96 96)⟩,⟨Xkb,Xqe,Xkb,Xkb⟩,⟨Xkc,(R (zp true [19,55,62] [] 0 0 (by decide)) u56 56),Xkc,Xkc⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 26 0 (by decide)),(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Xbr,(zp true [28,61] [32] 0 0 (by decide)),Xbr,Xbr⟩,⟨(R Xkd u46 46),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Xkd u46 46),(R Xkd u46 46)⟩,⟨Xke,(R (zp true [25,35,62] [] 0 0 (by decide)) u26 26),Xke,Xke⟩⟩,⟨⟨(R Xvf u16 16),Xrq,(zp false [27,54] [40] 1 0 (by decide)),(R Xvf u16 16)⟩,⟨(R (R Xkf u23 23) u56 56),(zp true [61,62] [16] 1 0 (by decide)),(R (R Xkf u23 23) u56 56),(R (R Xkf u23 23) u56 56)⟩,⟨Xkg,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Xkg,Xkg⟩,⟨Xkh,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Xkh,Xkh⟩⟩,⟨⟨(R Xvg u91 91),(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(zp false [3,39,51] [] 0 0 (by decide)),(R Xvg u91 91)⟩,⟨(R Xki u30 30),(zp true [7,28,41] [] 0 0 (by decide)),(R Xki u30 30),(R Xki u30 30)⟩,⟨Xaw,(zp true [14,37,61] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨(R u124 Xkj 124),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u124 Xkj 124),(R u124 Xkj 124)⟩⟩⟩,⟨⟨⟨XfN,(zb 9 2 (by decide)),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),XfN⟩,⟨(R Xvh u26 26),(zp true [19,62] [32] 0 0 (by decide)),(R (R Xqm u16 16) u88 88),(R Xvh u26 26)⟩,⟨Xkk,(R XsX u26 26),Xkk,Xkk⟩,⟨Xkl,(zp true [21,28,62] [] 0 0 (by decide)),Xkl,Xkl⟩⟩,⟨⟨Xvi,Xgz,(zp false [18,57] [40] 1 0 (by decide)),Xvi⟩,⟨(R u87 Xkm 87),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96),(R u87 Xkm 87),(R u87 Xkm 87)⟩,⟨Xkn,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Xkn,Xkn⟩,⟨Xko,(R (R Xsy u26 26) u56 56),Xko,Xko⟩⟩,⟨⟨(R Xdo u88 88),(zb 57 2 (by decide)),(zp false [33,39] [46] 0 1 (by decide)),(R Xdo u88 88)⟩,⟨(R u94 Xco 94),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u94 Xco 94),(R u94 Xco 94)⟩,⟨(R u109 Xau 109),(zp true [14,19,28] [] 0 0 (by decide)),(R u109 Xau 109),(R u109 Xau 109)⟩,⟨(R u128 Xkp 128),(zp true [35,37,62] [] 0 0 (by decide)),(R u128 Xkp 128),(R u128 Xkp 128)⟩⟩,⟨⟨Xvj,(zp true [11,62] [32] 0 1 (by decide)),(R Xsq u16 16),Xvj⟩,⟨(R (R u94 (R XbU u78 78) 94) u96 96),(zp true [7,35,62] [] 0 0 (by decide)),(R (R u94 (R XbU u78 78) 94) u96 96),(R (R u94 (R XbU u78 78) 94) u96 96)⟩,⟨Xkq,(zp true [19,21,28] [] 0 0 (by decide)),Xkq,Xkq⟩,⟨Xkr,(zp false [3,51] [40] 1 0 (by decide)),Xkr,Xkr⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [5,51] [46] 0 1 (by decide)),bk65.1.1.1.1.1⟩,⟨Xei,(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Xei⟩,⟨(R (R Xks u16 16) u30 30),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u26 26) u78 78),(R (R Xks u16 16) u30 30),(R (R Xks u16 16) u30 30)⟩,⟨Xkt,(zp true [19,28,61] [] 0 0 (by decide)),Xkt,Xkt⟩⟩,⟨⟨Xet,(zb 17 2 (by decide)),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Xet⟩,⟨Xdp,(R (zp true [25,47] [16] 0 0 (by decide)) u26 26),(zp false [17,18,51] [] 0 0 (by decide)),Xdp⟩,⟨Xku,(zp true [11,35,41] [] 0 0 (by decide)),Xku,Xku⟩,⟨Xkv,(zp true [21,38,62] [] 0 0 (by decide)),Xkv,Xkv⟩⟩,⟨⟨Xvl,(zb 41 3 (by decide)),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Xvl⟩,⟨(R u94 Xkw 94),(zp true [37,61] [32] 0 1 (by decide)),(R u94 Xkw 94),(R u94 Xkw 94)⟩,⟨Xkx,(R (R XsN u26 26) u78 78),Xkx,Xkx⟩,⟨(R Xky u56 56),(zp true [28,38,41] [] 0 0 (by decide)),(R Xky u56 56),(R Xky u56 56)⟩⟩,⟨⟨(R Xdq u26 26),XqV,(zp false [53,57] [46] 0 1 (by decide)),(R Xdq u26 26)⟩,⟨(R u27 Xkz 27),(R (zp true [7,19,25] [] 0 0 (by decide)) u26 26),(R u27 Xkz 27),(R u27 Xkz 27)⟩,⟨XkA,(R (zp true [14,25,35] [] 0 0 (by decide)) u26 26),XkA,XkA⟩,⟨(R u124 Xfd 124),(R (zp true [37,55,62] [] 0 0 (by decide)) u56 56),(R u124 Xfd 124),(R u124 Xfd 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 0 1 (by decide)),(zp false [6,30] [40] 1 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Xvn,(zp true [14,28] [32] 0 1 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Xvn⟩,⟨Xbs,(zp true [11,14,41] [] 0 0 (by decide)),Xbs,Xbs⟩,⟨(R u128 XkB 128),(zp true [19,38,41] [] 0 0 (by decide)),(R u128 XkB 128),(R u128 XkB 128)⟩⟩,⟨⟨Xvo,(zb 23 0 (by decide)),(zp false [17,33] [40] 1 0 (by decide)),Xvo⟩,⟨Xvp,(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Xvp⟩,⟨XaX,(zp true [11,41,62] [] 0 0 (by decide)),XaX,XaX⟩,⟨Xfg,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u96 96),Xfg,Xfg⟩⟩,⟨⟨Xvq,(zb 47 3 (by decide)),(zp false [24,53] [46] 0 1 (by decide)),Xvq⟩,⟨(R u87 XkC 87),(R XpP u56 56),(R u87 XkC 87),(R u87 XkC 87)⟩,⟨XkD,(R (R Xrr u78 78) u96 96),XkD,XkD⟩,⟨XkE,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),XkE,XkE⟩⟩,⟨⟨Xvr,(R (zp true [7,55] [16] 1 0 (by decide)) u56 56),(zp false [3,17,27] [] 0 0 (by decide)),Xvr⟩,⟨(R u124 XbD 124),(zp true [7,21,61] [] 0 0 (by decide)),(R u124 XbD 124),(R u124 XbD 124)⟩,⟨XkF,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),XkF,XkF⟩,⟨(R u124 XkG 124),(R Xrf u56 56),(R u124 XkG 124),(R u124 XkG 124)⟩⟩⟩,⟨⟨⟨Xvs,(zb 5 2 (by decide)),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Xvs⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Xqz u16 16),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨XkH,(R (zp true [11,21,25] [] 0 0 (by decide)) u26 26),XkH,XkH⟩,⟨XkI,(R (zp true [21,25,37] [] 0 0 (by decide)) u26 26),XkI,XkI⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 27 3 (by decide)),(zp false [18,27] [46] 0 1 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R XkJ u88 88),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R XkJ u88 88),(R XkJ u88 88)⟩,⟨XaA,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78),XaA,XaA⟩,⟨XkK,(R (zp true [25,37,62] [] 0 0 (by decide)) u26 26),XkK,XkK⟩⟩,⟨⟨Xef,(zb 53 2 (by decide)),(zp false [30,39] [40] 0 0 (by decide)),Xef⟩,⟨(R u27 XkL 27),(zp true [7,11,19] [] 0 0 (by decide)),(R u27 XkL 27),(R u27 XkL 27)⟩,⟨XkM,(R Xtm u78 78),XkM,XkM⟩,⟨(R u87 XkN 87),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u87 XkN 87),(R u87 XkN 87)⟩⟩,⟨⟨(R Xvv u16 16),(zp true [11,35] [32] 0 1 (by decide)),(zp false [5,6,53] [] 0 0 (by decide)),(R Xvv u16 16)⟩,⟨(R u94 XkO 94),(zp true [7,28,62] [] 0 0 (by decide)),(R u94 XkO 94),(R u94 XkO 94)⟩,⟨XaE,(zp true [14,38,62] [] 0 0 (by decide)),XaE,XaE⟩,⟨XkP,(zp false [3,20] [40] 1 0 (by decide)),XkP,XkP⟩⟩⟩,⟨⟨⟨Xvw,(zb 11 0 (by decide)),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Xvw⟩,⟨Xvx,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Xvx⟩,⟨XkQ,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),XkQ,XkQ⟩,⟨Xfl,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Xfl,Xfl⟩⟩,⟨⟨Xed,XrO,(zp false [20,24] [40] 1 0 (by decide)),Xed⟩,⟨Xce,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Xce,Xce⟩,⟨XkR,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),XkR,XkR⟩,⟨XkS,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),XkS,XkS⟩⟩,⟨⟨Xvy,Xtw,(zp false [33,53] [46] 0 1 (by decide)),Xvy⟩,⟨(R u94 XaI 94),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u94 XaI 94),(R u94 XaI 94)⟩,⟨(R XkT u46 46),(zp true [14,19,38] [] 0 0 (by decide)),(R XkT u46 46),(R XkT u46 46)⟩,⟨XkU,(zp true [35,38,62] [] 0 0 (by decide)),XkU,XkU⟩⟩,⟨⟨Xvz,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R Xpz u88 88),Xvz⟩,⟨(R u27 Xbx 27),(zp true [7,38,47] [] 0 0 (by decide)),(R u27 Xbx 27),(R u27 Xbx 27)⟩,⟨XkV,XqB,XkV,XkV⟩,⟨(R (R XkW u46 46) u64 64),(zp false [3,54] [40] 1 0 (by decide)),(R (R XkW u46 46) u64 64),(R (R XkW u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u94 (zu 61 1 [60,53,29] (by decide)) 94),(zp false [5,17] [46] 0 1 (by decide)),bk1.1.1.1.2.2.1⟩,⟨XvB,(R (R (zp true [13,25] [32] 0 1 (by decide)) u26 26) u78 78),(zp false [5,20,27] [] 0 0 (by decide)),XvB⟩,⟨XkX,Xrl,XkX,XkX⟩,⟨XkY,(R XpQ u26 26),XkY,XkY⟩⟩,⟨⟨XvC,(zb 13 1 (by decide)),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),XvC⟩,⟨XdB,(R (zp true [21,55] [16] 1 0 (by decide)) u56 56),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),XdB⟩,⟨XkZ,(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),XkZ,XkZ⟩,⟨Xla,(zp true [21,35,37] [] 0 0 (by decide)),Xla,Xla⟩⟩,⟨⟨XvD,(zb 37 1 (by decide)),(zp false [20,39] [40] 1 0 (by decide)),XvD⟩,⟨Xab,(zp true [35,41] [32] 0 1 (by decide)),Xab,Xab⟩,⟨Xlb,(R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78),Xlb,Xlb⟩,⟨Xlc,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),Xlc,Xlc⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 61 1 (by decide)),(zp false [39,51] [46] 0 1 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u94 Xbn 94),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u94 Xbn 94),(R u94 Xbn 94)⟩,⟨Xld,(zp true [14,19,62] [] 0 0 (by decide)),Xld,Xld⟩,⟨XfX,(R Xrp u56 56),XfX,XfX⟩⟩⟩,⟨⟨⟨Xgg,XqY,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Xgg⟩,⟨(R (R XvF u16 16) u46 46),(R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78),(zp false [6,18,33] [] 0 0 (by decide)),(R (R XvF u16 16) u46 46)⟩,⟨(R (R (R Xle u16 16) u30 30) u64 64),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R (R Xle u16 16) u30 30) u64 64),(R (R (R Xle u16 16) u30 30) u64 64)⟩,⟨(R u45 Xlf 45),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R u45 Xlf 45),(R u45 Xlf 45)⟩⟩,⟨⟨XvG,(zb 18 1 (by decide)),(zp false [17,18] [46] 0 1 (by decide)),XvG⟩,⟨XvH,(R (zp true [25,61] [16] 1 0 (by decide)) u26 26),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),XvH⟩,⟨Xlg,(zp true [11,37,41] [] 0 0 (by decide)),Xlg,Xlg⟩,⟨Xlh,(R XsV u56 56),Xlh,Xlh⟩⟩,⟨⟨(R u87 Xdu 87),(zb 42 2 (by decide)),(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),(R u87 Xdu 87)⟩,⟨(R u94 Xli 94),(R (zp true [38,55] [32] 0 1 (by decide)) u56 56),(R u94 Xli 94),(R u94 Xli 94)⟩,⟨Xlj,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Xlj,Xlj⟩,⟨Xlk,(zp true [28,41,47] [] 0 0 (by decide)),Xlk,Xlk⟩⟩,⟨⟨XcY,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XcY⟩,⟨(R u27 Xll 27),(zp true [7,19,41] [] 0 0 (by decide)),(R u27 Xll 27),(R u27 Xll 27)⟩,⟨XaL,(R (zp true [14,25,61] [] 0 0 (by decide)) u26 26),XaL,XaL⟩,⟨Xlm,(zp true [38,47,62] [] 0 0 (by decide)),Xlm,Xlm⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 0 4 (by decide)),(zp false [6,51] [40] 1 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨XdY,(zp true [14,38] [32] 0 1 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),XdY⟩,⟨Xln,XqP,Xln,Xln⟩,⟨Xlo,(R (zp true [19,41,55] [] 0 0 (by decide)) u56 56),Xlo,Xlo⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 23 5 (by decide)),(zp false [17,53] [40] 1 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Xdr,(zp true [28,47] [32] 0 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),Xdr⟩,⟨Xlp,(R XsA u56 56),Xlp,Xlp⟩,⟨(R (R XeJ u56 56) u60 60),(R (R (R Xsk u26 26) u56 56) u96 96),(R (R XeJ u56 56) u60 60),(R (R XeJ u56 56) u60 60)⟩⟩,⟨⟨XvK,(zb 48 1 (by decide)),(zp false [27,30] [46] 0 1 (by decide)),XvK⟩,⟨(R (R u87 Xlq 87) u88 88),(zp true [47,62] [32] 0 1 (by decide)),(R (R u87 Xlq 87) u88 88),(R (R u87 Xlq 87) u88 88)⟩,⟨Xlr,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Xlr,Xlr⟩,⟨Xls,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Xls,Xls⟩⟩,⟨⟨(R u43 (R u27 Xeh 27) 43),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u43 (R u27 Xeh 27) 43)⟩,⟨Xlt,(R (zp true [7,25,37] [] 0 0 (by decide)) u26 26),Xlt,Xlt⟩,⟨(R u107 Xcd 107),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u107 Xcd 107),(R u107 Xcd 107)⟩,⟨(R u128 (R u124 Xlu 124) 128),(zp false [54] [40,46] 1 0 (by decide)),(R u128 (R u124 Xlu 124) 128),(R u128 (R u124 Xlu 124) 128)⟩⟩⟩,⟨⟨⟨XeH,(zb 7 0 (by decide)),(zp false [9,30] [46] 0 1 (by decide)),XeH⟩,⟨(R u113 XcX 113),(zp true [19,47] [32] 0 0 (by decide)),(R XqK u16 16),(R u113 XcX 113)⟩,⟨Xlv,(R Xrc u56 56),Xlv,Xlv⟩,⟨Xlw,(R (zp true [21,25,61] [] 0 0 (by decide)) u26 26),Xlw,Xlw⟩⟩,⟨⟨XvL,(zb 28 4 (by decide)),(zp false [18,39] [40] 1 0 (by decide)),XvL⟩,⟨Xlx,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Xlx,Xlx⟩,⟨Xly,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Xly,Xly⟩,⟨Xlz,(R Xti u26 26),Xlz,Xlz⟩⟩,⟨⟨XvM,(zb 54 2 (by decide)),(zp false [30,51] [46] 0 1 (by decide)),XvM⟩,⟨(R XlA u91 91),(zp true [7,11,37] [] 0 0 (by decide)),(R XlA u91 91),(R XlA u91 91)⟩,⟨XlB,(R Xst u78 78),XlB,XlB⟩,⟨XlC,(R Xqf u96 96),XlC,XlC⟩⟩,⟨⟨XvN,(R (zp true [11,55] [16] 0 0 (by decide)) u56 56),(R (R Xrs u16 16) u88 88),XvN⟩,⟨(R u94 XlD 94),(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),(R u94 XlD 94),(R u94 XlD 94)⟩,⟨(R u124 Xeo 124),(R Xql u56 56),(R u124 Xeo 124),(R u124 Xeo 124)⟩,⟨XlE,(zp false [3,27] [40] 1 0 (by decide)),XlE,XlE⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u94 XqL 94),(zp false [5,27] [40] 1 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨bk45.1.1.1.1.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(zp false [5,24,53] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨(R u27 XbF 27),(zp true [7,47,62] [] 0 0 (by decide)),(R u27 XbF 27),(R u27 XbF 27)⟩,⟨XfZ,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u26 26) u56 56),XfZ,XfZ⟩⟩,⟨⟨Xgo,(zb 13 5 (by decide)),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Xgo⟩,⟨XvQ,(zp true [21,62] [32] 0 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),XvQ⟩,⟨XlF,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),XlF,XlF⟩,⟨XfV,(zp true [21,37,38] [] 0 0 (by decide)),XfV,XfV⟩⟩,⟨⟨(R XdK u78 78),(zb 38 1 (by decide)),(zp false [20,54] [40] 1 0 (by decide)),(R XdK u78 78)⟩,⟨Xaj,(zp true [35,62] [16] 1 0 (by decide)),Xaj,Xaj⟩,⟨XlG,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u26 26) u78 78) u96 96),XlG,XlG⟩,⟨XlH,(R (zp true [28,35,55] [] 0 0 (by decide)) u56 56),XlH,XlH⟩⟩,⟨⟨XvR,(zb 61 4 (by decide)),(zp false [51,53] [40] 1 0 (by decide)),XvR⟩,⟨XlI,(R (zp true [7,14,25] [] 0 0 (by decide)) u26 26),XlI,XlI⟩,⟨Xcr,(zp true [14,21,37] [] 0 0 (by decide)),Xcr,Xcr⟩,⟨(R (R Xgy u26 26) u60 60),(R (zp true [37,41,55] [] 0 0 (by decide)) u56 56),(R (R Xgy u26 26) u60 60),(R (R Xgy u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Xfi,(R u128 (R u124 Xqn 124) 128),(zp false [6,18] [40] 1 0 (by decide)),Xfi⟩,⟨(R (R (R XvS u16 16) u30 30) u46 46),(R Xtd u78 78),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),(R (R (R XvS u16 16) u30 30) u46 46)⟩,⟨(R u113 Xbk 113),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u113 Xbk 113),(R u113 Xbk 113)⟩,⟨(R u109 Xgt 109),(zp true [19,35,41] [] 0 0 (by decide)),(R u109 Xgt 109),(R u109 Xgt 109)⟩⟩,⟨⟨XvT,(zb 20 0 (by decide)),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),XvT⟩,⟨XdN,(R (zp true [25,62] [32] 0 1 (by decide)) u26 26),(zp false [17,39,51] [] 0 0 (by decide)),XdN⟩,⟨Xbu,(zp true [11,38,41] [] 0 0 (by decide)),Xbu,Xbu⟩,⟨XlJ,(R (zp true [21,55,62] [] 0 0 (by decide)) u56 56),XlJ,XlJ⟩⟩,⟨⟨Xdc,(zb 44 2 (by decide)),(zp false [24,30] [40] 1 0 (by decide)),Xdc⟩,⟨(R u87 XlK 87),XqA,(R u87 XlK 87),(R u87 XlK 87)⟩,⟨XlL,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),XlL,XlL⟩,⟨XlM,(R XqQ u56 56),XlM,XlM⟩⟩,⟨⟨Xde,(R (zp true [7,25] [32] 0 1 (by decide)) u26 26),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Xde⟩,⟨Xbv,(zp true [7,19,62] [] 0 0 (by decide)),Xbv,Xbv⟩,⟨XlN,(zp true [14,28,41] [] 0 0 (by decide)),XlN,XlN⟩,⟨XlO,XpV,XlO,XlO⟩⟩⟩,⟨⟨⟨XeV,(zb 3 0 (by decide)),(zp false [6,54] [40] 1 0 (by decide)),XeV⟩,⟨XvU,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),(R (R Xrg u16 16) u88 88),XvU⟩,⟨XbA,XsK,XbA,XbA⟩,⟨XfA,(zp true [19,47,61] [] 0 0 (by decide)),XfA,XfA⟩⟩,⟨⟨XdX,(zb 24 3 (by decide)),(zp false [17,57] [40] 1 0 (by decide)),XdX⟩,⟨XlP,(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),XlP,XlP⟩,⟨(R XlQ u46 46),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u26 26) u78 78),(R XlQ u46 46),(R XlQ u46 46)⟩,⟨(R (R XeQ u56 56) u60 60),(R (zp true [25,35,47] [] 0 0 (by decide)) u26 26),(R (R XeQ u56 56) u60 60),(R (R XeQ u56 56) u60 60)⟩⟩,⟨⟨XvV,XsZ,(zp false [27,51] [46] 0 1 (by decide)),XvV⟩,⟨Xaz,(R Xqb u56 56),Xaz,Xaz⟩,⟨XlR,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),XlR,XlR⟩,⟨XlS,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),XlS,XlS⟩⟩,⟨⟨Xds,(R (zp true [11,25] [32] 0 1 (by decide)) u26 26),(zp false [3,27,39] [] 0 0 (by decide)),Xds⟩,⟨XlT,(R (zp true [7,25,61] [] 0 0 (by decide)) u26 26),XlT,XlT⟩,⟨XlU,(zp true [14,35,62] [] 0 0 (by decide)),XlU,XlU⟩,⟨(R u124 XlV 124),(zp false [3,6] [46] 0 1 (by decide)),(R u124 XlV 124),(R u124 XlV 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 7 4 (by decide)),(zp false [9,53] [46] 0 1 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R XvX u26 26),(zp true [19,61] [32] 0 1 (by decide)),(R (R XqX u16 16) u88 88),(R XvX u26 26)⟩,⟨XlW,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u96 96),XlW,XlW⟩,⟨XlX,(zp true [21,28,47] [] 0 0 (by decide)),XlX,XlX⟩⟩,⟨⟨XdE,XrC,(zp false [18,53] [40] 1 0 (by decide)),XdE⟩,⟨XlY,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),XlY,XlY⟩,⟨XlZ,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),XlZ,XlZ⟩,⟨Xma,(R (R XpI u26 26) u56 56),Xma,Xma⟩⟩,⟨⟨XvY,(zb 56 2 (by decide)),(zp false [30,54] [46] 0 1 (by decide)),XvY⟩,⟨(R u94 Xmb 94),(zp true [7,11,61] [] 0 0 (by decide)),(R u94 Xmb 94),(R u94 Xmb 94)⟩,⟨(R u109 XaR 109),(R XsE u78 78),(R u109 XaR 109),(R u109 XaR 109)⟩,⟨(R u128 Xmc 128),(R XsY u96 96),(R u128 Xmc 128),(R u128 Xmc 128)⟩⟩,⟨⟨XvZ,(zp true [11,61] [16] 1 0 (by decide)),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),XvZ⟩,⟨(R u94 XaK 94),(zp true [7,35,41] [] 0 0 (by decide)),(R u94 XaK 94),(R u94 XaK 94)⟩,⟨Xmd,(R Xsg u56 56),Xmd,Xmd⟩,⟨XfB,(zp false [3,33] [40] 1 0 (by decide)),XfB,XfB⟩⟩⟩⟩,⟨⟨⟨⟨XeS,(R XsG u64 64),(zp false [5,33] [46] 0 1 (by decide)),XeS⟩,⟨bk45.1.1.2.1.2.1,(R XsQ u78 78),(zp false [5,39,53] [] 0 0 (by decide)),bk45.1.1.2.1.2.1⟩,⟨(R u87 XbN 87),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u87 XbN 87),(R u87 XbN 87)⟩,⟨Xme,(zp true [19,28,37] [] 0 0 (by decide)),Xme,Xme⟩⟩,⟨⟨Xgv,Xqq,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Xgv⟩,⟨(R u87 Xeg 87),(R (R (zp true [25,31] [32] 0 0 (by decide)) u26 26) u96 96),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u87 Xeg 87)⟩,⟨Xmf,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96),Xmf,Xmf⟩,⟨Xmg,(zp true [21,37,62] [] 0 0 (by decide)),Xmg,Xmg⟩⟩,⟨⟨Xwb,(zb 41 0 (by decide)),(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Xwb⟩,⟨Xmh,(zp true [37,41] [32] 0 1 (by decide)),Xmh,Xmh⟩,⟨Xmi,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u26 26) u78 78),Xmi,Xmi⟩,⟨(R Xmj u56 56),(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),(R Xmj u56 56),(R Xmj u56 56)⟩⟩,⟨⟨Xwc,(zb 62 1 (by decide)),(zp false [53,54] [40] 1 0 (by decide)),Xwc⟩,⟨(R u27 Xmk 27),(zp true [7,14,61] [] 0 0 (by decide)),(R u27 Xmk 27),(R u27 Xmk 27)⟩,⟨Xag,(zp true [14,21,61] [] 0 0 (by decide)),Xag,Xag⟩,⟨(R u124 Xga 124),Xtl,(R u124 Xga 124),(R u124 Xga 124)⟩⟩⟩,⟨⟨⟨Xgm,(R u128 (R XpG u96 96) 128),(zp false [6,24] [46] 0 1 (by decide)),Xgm⟩,⟨(R Xwd u16 16),(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Xwd u16 16)⟩,⟨Xml,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Xml,Xml⟩,⟨(R (R (R Xmm u16 16) u46 46) u64 64),(R (zp true [19,37,55] [] 0 0 (by decide)) u56 56),(R (R (R Xmm u16 16) u46 46) u64 64),(R (R (R Xmm u16 16) u46 46) u64 64)⟩⟩,⟨⟨Xdy,(zb 20 4 (by decide)),(zp false [17,27] [46] 0 1 (by decide)),Xdy⟩,⟨Xwe,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(zp false [18,27,51] [] 0 0 (by decide)),Xwe⟩,⟨Xmn,Xro,Xmn,Xmn⟩,⟨Xmo,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u26 26) u56 56),Xmo,Xmo⟩⟩,⟨⟨(R u87 XcK 87),(zb 47 0 (by decide)),(zp false [24,39] [40] 1 0 (by decide)),(R u87 XcK 87)⟩,⟨(R u87 Xmp 87),(zp true [41,61] [32] 0 1 (by decide)),(R u87 Xmp 87),(R u87 Xmp 87)⟩,⟨(R Xmq u56 56),(R (R Xsc u78 78) u96 96),(R Xmq u56 56),(R Xmq u56 56)⟩,⟨Xmr,(R (zp true [28,55,62] [] 0 0 (by decide)) u56 56),Xmr,Xmr⟩⟩,⟨⟨Xwf,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Xwf⟩,⟨Xms,(zp true [7,21,37] [] 0 0 (by decide)),Xms,Xms⟩,⟨Xmt,(zp true [14,28,62] [] 0 0 (by decide)),Xmt,Xmt⟩,⟨(R u43 (R u27 Xmu 27) 43),(R (zp true [47,55,61] [] 0 0 (by decide)) u56 56),(R u43 (R u27 Xmu 27) 43),(R u43 (R u27 Xmu 27) 43)⟩⟩⟩,⟨⟨⟨XeA,XqO,(zp false [9,17] [46] 0 1 (by decide)),XeA⟩,⟨(R (R Xee u78 78) u96 96),(zp true [14,62] [32] 0 1 (by decide)),(R (R Xse u16 16) u88 88),(R (R Xee u78 78) u96 96)⟩,⟨Xay,(R (zp true [11,19,55] [] 0 0 (by decide)) u56 56),Xay,Xay⟩,⟨Xmv,(zp true [19,61,62] [] 0 0 (by decide)),Xmv,Xmv⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 26 2 (by decide)),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk65.2.2.1.2.2.1⟩,⟨Xmw,(zp true [28,61] [32] 0 1 (by decide)),Xmw,Xmw⟩,⟨Xmx,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Xmx,Xmx⟩,⟨(R u124 Xmy 124),(R (zp true [25,37,38] [] 0 0 (by decide)) u26 26),(R u124 Xmy 124),(R u124 Xmy 124)⟩⟩,⟨⟨(R Xwh u16 16),Xso,(zp false [27,57] [40] 1 0 (by decide)),(R Xwh u16 16)⟩,⟨(R (R Xmz u23 23) u56 56),(zp true [61,62] [32] 0 1 (by decide)),(R (R Xmz u23 23) u56 56),(R (R Xmz u23 23) u56 56)⟩,⟨Xam,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78),Xam,Xam⟩,⟨(R u87 Xfn 87),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96),(R u87 Xfn 87),(R u87 Xfn 87)⟩⟩,⟨⟨Xwi,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [3,39,53] [] 0 0 (by decide)),Xwi⟩,⟨(R XmA u30 30),(zp true [7,28,47] [] 0 0 (by decide)),(R XmA u30 30),(R XmA u30 30)⟩,⟨Xbb,(zp true [14,37,62] [] 0 0 (by decide)),Xbb,Xbb⟩,⟨(R u124 XfT 124),(zp false [3,17] [40] 1 0 (by decide)),(R u124 XfT 124),(R u124 XfT 124)⟩⟩⟩,⟨⟨⟨Xwj,XrL,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xwj⟩,⟨(R Xwk u26 26),(zp true [19,62] [32] 0 1 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),(R Xwk u26 26)⟩,⟨XmB,(R (R Xqr u26 26) u56 56),XmB,XmB⟩,⟨(R u113 Xgj 113),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u113 Xgj 113),(R u113 Xgj 113)⟩⟩,⟨⟨Xwl,(zb 33 0 (by decide)),(R (zp false [20,23] [40] 0 0 (by decide)) u88 88),Xwl⟩,⟨(R u87 Xbz 87),(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),(R u87 Xbz 87),(R u87 Xbz 87)⟩,⟨XmC,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u26 26) u78 78),XmC,XmC⟩,⟨XmD,(R (R XpT u26 26) u56 56),XmD,XmD⟩⟩,⟨⟨(R Xwm u88 88),Xqx,(zp false [33,51] [40] 1 0 (by decide)),(R Xwm u88 88)⟩,⟨(R u94 Xad 94),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u94 Xad 94),(R u94 Xad 94)⟩,⟨XaZ,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),XaZ,XaZ⟩,⟨(R XmE u88 88),(zp true [35,38,41] [] 0 0 (by decide)),(R XmE u88 88),(R XmE u88 88)⟩⟩,⟨⟨Xwn,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Xwn⟩,⟨(R (R u94 (R Xan u78 78) 94) u96 96),(R (zp true [7,37,55] [] 0 0 (by decide)) u56 56),(R (R u94 (R Xan u78 78) 94) u96 96),(R (R u94 (R Xan u78 78) 94) u96 96)⟩,⟨XmF,(R Xte u96 96),XmF,XmF⟩,⟨XmG,(zp false [3,51] [46] 0 1 (by decide)),XmG,XmG⟩⟩⟩⟩,⟨⟨⟨⟨Xex,(R u128 (zu 62 1 [63,60,58] (by decide)) 128),(zp false [5,53] [46] 0 1 (by decide)),Xex⟩,⟨Xcx,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Xcx⟩,⟨(R (R XmH u30 30) u64 64),(R Xth u78 78),(R (R XmH u30 30) u64 64),(R (R XmH u30 30) u64 64)⟩,⟨(R XmI u78 78),(zp true [19,28,62] [] 0 0 (by decide)),(R XmI u78 78),(R XmI u78 78)⟩⟩,⟨⟨Xwo,(zb 17 3 (by decide)),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Xwo⟩,⟨Xwp,(R (zp true [25,47] [16] 1 0 (by decide)) u26 26),(R Xsh u88 88),Xwp⟩,⟨XaP,(zp true [11,35,47] [] 0 0 (by decide)),XaP,XaP⟩,⟨XeZ,XrX,XeZ,XeZ⟩⟩,⟨⟨(R Xwq u23 23),(zb 41 4 (by decide)),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R Xwq u23 23)⟩,⟨XmJ,(zp true [37,62] [32] 0 1 (by decide)),XmJ,XmJ⟩,⟨Xae,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u26 26) u78 78),Xae,Xae⟩,⟨XmK,(zp true [28,38,47] [] 0 0 (by decide)),XmK,XmK⟩⟩,⟨⟨(R Xwr u26 26),XrS,(zp false [54,57] [40] 1 0 (by decide)),(R Xwr u26 26)⟩,⟨(R u27 XmL 27),(zp true [7,19,28] [] 0 0 (by decide)),(R u27 XmL 27),(R u27 XmL 27)⟩,⟨XmM,(R (zp true [14,25,37] [] 0 0 (by decide)) u26 26),XmM,XmM⟩,⟨(R u124 XmN 124),(zp true [37,61,62] [] 0 0 (by decide)),(R u124 XmN 124),(R u124 XmN 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,XgB,(zp false [6,30] [46] 0 1 (by decide)),bk1.1.2.1.2.2.2⟩,⟨XdS,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R XqU u16 16),XdS⟩,⟨XbX,Xsx,XbX,XbX⟩,⟨(R u128 XmO 128),(zp true [19,38,47] [] 0 0 (by decide)),(R u128 XmO 128),(R u128 XmO 128)⟩⟩,⟨⟨Xwt,(zb 23 1 (by decide)),(zp false [17,39] [40] 1 0 (by decide)),Xwt⟩,⟨Xwu,(zp true [28,38] [32] 0 1 (by decide)),(R Xrz u88 88),Xwu⟩,⟨XmP,(R Xtk u56 56),XmP,XmP⟩,⟨XfJ,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u96 96),XfJ,XfJ⟩⟩,⟨⟨XdG,(zb 47 4 (by decide)),(zp false [24,54] [40] 1 0 (by decide)),XdG⟩,⟨(R (R u87 Xar 87) u88 88),(R XqM u56 56),(R (R u87 Xar 87) u88 88),(R (R u87 Xar 87) u88 88)⟩,⟨XaJ,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),XaJ,XaJ⟩,⟨XmQ,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),XmQ,XmQ⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,55] [32] 0 1 (by decide)) u56 56),(zp false [3,17,39] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u124 Xci 124),(zp true [7,21,62] [] 0 0 (by decide)),(R u124 Xci 124),(R u124 Xci 124)⟩,⟨XmR,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),XmR,XmR⟩,⟨XmS,(zp false [17] [40,46] 1 0 (by decide)),XmS,XmS⟩⟩⟩,⟨⟨⟨Xww,(zb 5 4 (by decide)),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Xww⟩,⟨(R u49 Xdn 49),(zp true [19,37] [32] 0 1 (by decide)),(R Xrw u16 16),(R u49 Xdn 49)⟩,⟨XmT,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),XmT,XmT⟩,⟨XmU,(R (zp true [21,25,38] [] 0 0 (by decide)) u26 26),XmU,XmU⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 28 0 (by decide)),(zp false [18,30] [40] 1 0 (by decide)),bk65.2.2.1.1.1⟩,⟨XmV,(R (zp true [31,37] [16] 0 0 (by decide)) u96 96),XmV,XmV⟩,⟨XmW,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),XmW,XmW⟩,⟨(R u124 XmX 124),(R (zp true [25,38,41] [] 0 0 (by decide)) u26 26),(R u124 XmX 124),(R u124 XmX 124)⟩⟩,⟨⟨Xwy,(zb 53 4 (by decide)),(zp false [30,39] [40] 1 0 (by decide)),Xwy⟩,⟨(R Xbe u26 26),(zp true [7,11,21] [] 0 0 (by decide)),(R Xbe u26 26),(R Xbe u26 26)⟩,⟨XmY,(R (R XpB u56 56) u78 78),XmY,XmY⟩,⟨(R u87 Xgr 87),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96),(R u87 Xgr 87),(R u87 Xgr 87)⟩⟩,⟨⟨(R Xwz u16 16),(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Xwz u16 16)⟩,⟨(R u94 XmZ 94),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u94 XmZ 94),(R u94 XmZ 94)⟩,⟨(R u124 Xbj 124),(zp true [14,41,47] [] 0 0 (by decide)),(R u124 Xbj 124),(R u124 Xbj 124)⟩,⟨Xna,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Xna,Xna⟩⟩⟩,⟨⟨⟨XwA,(zb 11 1 (by decide)),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),XwA⟩,⟨XwB,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),XwB⟩,⟨Xnb,(zp true [11,28,35] [] 0 0 (by decide)),Xnb,Xnb⟩,⟨XfO,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),XfO,XfO⟩⟩,⟨⟨XwC,XsM,(zp false [20,27] [40] 1 0 (by decide)),XwC⟩,⟨Xax,(R (zp true [31,62] [32] 0 0 (by decide)) u96 96),Xax,Xax⟩,⟨Xnc,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Xnc,Xnc⟩,⟨Xnd,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Xnd,Xnd⟩⟩,⟨⟨XdM,XpM,(zp false [33,54] [40] 1 0 (by decide)),XdM⟩,⟨(R u94 Xne 94),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u94 Xne 94),(R u94 Xne 94)⟩,⟨(R Xnf u46 46),(zp true [14,19,41] [] 0 0 (by decide)),(R Xnf u46 46),(R Xnf u46 46)⟩,⟨Xng,(R (zp true [35,41,55] [] 0 0 (by decide)) u56 56),Xng,Xng⟩⟩,⟨⟨Xdf,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [5,17,27] [] 0 0 (by decide)),Xdf⟩,⟨Xnh,(R (zp true [7,38,55] [] 0 0 (by decide)) u56 56),Xnh,Xnh⟩,⟨Xni,(R Xry u56 56),Xni,Xni⟩,⟨(R (R (R Xnj u30 30) u46 46) u64 64),(zp false [3,57] [40] 1 0 (by decide)),(R (R (R Xnj u30 30) u46 46) u64 64),(R (R (R Xnj u30 30) u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u128 (zu 61 1 [63,57,53] (by decide)) 128),(zp false [5,20] [40] 1 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨bk45.1.1.1.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Xsr,bk45.1.1.1.1.1⟩,⟨(R u27 Xnk 27),(zp true [7,41,62] [] 0 0 (by decide)),(R u27 Xnk 27),(R u27 Xnk 27)⟩,⟨Xnl,(R (zp true [19,25,38] [] 0 0 (by decide)) u26 26),Xnl,Xnl⟩⟩,⟨⟨XwF,(zb 13 2 (by decide)),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),XwF⟩,⟨Xea,(R (zp true [21,55] [32] 0 1 (by decide)) u56 56),(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Xea⟩,⟨Xnm,(zp true [11,28,61] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨Xft,(R (zp true [21,35,55] [] 0 0 (by decide)) u56 56),Xft,Xft⟩⟩,⟨⟨(R Xdm u78 78),(zb 37 3 (by decide)),(zp false [20,51] [40] 1 0 (by decide)),(R Xdm u78 78)⟩,⟨XaG,(zp true [35,47] [32] 0 1 (by decide)),XaG,XaG⟩,⟨Xnn,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Xnn,Xnn⟩,⟨Xno,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Xno,Xno⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zc 7 (by decide)),(zp false [39,53] [40] 1 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u94 XbS 94),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u94 XbS 94),(R u94 XbS 94)⟩,⟨XaC,(R (zp true [14,21,25] [] 0 0 (by decide)) u26 26),XaC,XaC⟩,⟨Xnp,(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),Xnp,Xnp⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u128 (R u124 XrV 124) 128),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨(R (R (R XwI u16 16) u30 30) u46 46),(R (R (zp true [13,55] [32] 0 0 (by decide)) u56 56) u78 78),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R (R XwI u16 16) u30 30) u46 46)⟩,⟨Xnq,(R XpH u78 78),Xnq,Xnq⟩,⟨(R u109 XeM 109),(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u96 96),(R u109 XeM 109),(R u109 XeM 109)⟩⟩,⟨⟨XfC,(zb 18 2 (by decide)),(zp false [17,20] [40] 1 0 (by decide)),XfC⟩,⟨XwJ,(R (zp true [25,61] [32] 0 0 (by decide)) u26 26),(R XpF u88 88),XwJ⟩,⟨Xnr,(R (zp true [11,37,55] [] 0 0 (by decide)) u56 56),Xnr,Xnr⟩,⟨Xge,(zp true [21,47,61] [] 0 0 (by decide)),Xge,Xge⟩⟩,⟨⟨XdT,(zb 42 5 (by decide)),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),XdT⟩,⟨(R Xns u88 88),(zp true [38,61] [32] 0 1 (by decide)),(R Xns u88 88),(R Xns u88 88)⟩,⟨Xnt,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78),Xnt,Xnt⟩,⟨Xnu,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),Xnu,Xnu⟩⟩,⟨⟨Xdw,(zp true [7,14] [32] 0 1 (by decide)),(zp false [3,6,39] [] 0 0 (by decide)),Xdw⟩,⟨(R u27 Xnv 27),(zp true [7,19,47] [] 0 0 (by decide)),(R u27 Xnv 27),(R u27 Xnv 27)⟩,⟨(R u43 Xnw 43),(R (zp true [14,25,62] [] 0 0 (by decide)) u26 26),(R u43 Xnw 43),(R u43 Xnw 43)⟩,⟨Xfj,(zp true [38,61,62] [] 0 0 (by decide)),Xfj,Xfj⟩⟩⟩,⟨⟨⟨XfR,Xfo,(zp false [6,51] [46] 0 1 (by decide)),XfR⟩,⟨XcJ,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),XcJ⟩,⟨Xnx,(R XrM u26 26),Xnx,Xnx⟩,⟨Xny,(zp true [19,41,61] [] 0 0 (by decide)),Xny,Xny⟩⟩,⟨⟨bk1.2.2.1.2.1.1,Xtj,(zp false [17,53] [46] 0 1 (by decide)),bk1.2.2.1.2.1.1⟩,⟨XdP,(R (zp true [28,55] [16] 0 0 (by decide)) u56 56),(zp false [30,39,51] [] 0 0 (by decide)),XdP⟩,⟨Xnz,(zp true [11,61,62] [] 0 0 (by decide)),Xnz,Xnz⟩,⟨(R Xfm u56 56),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u26 26) u96 96),(R Xfm u56 56),(R Xfm u56 56)⟩⟩,⟨⟨XwL,(zb 48 2 (by decide)),(zp false [27,33] [40] 1 0 (by decide)),XwL⟩,⟨XnA,(R (zp true [55,61] [16] 1 0 (by decide)) u56 56),XnA,XnA⟩,⟨XnB,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),XnB,XnB⟩,⟨(R u87 XnC 87),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u87 XnC 87),(R u87 XnC 87)⟩⟩,⟨⟨(R u43 (R u27 XwM 27) 43),(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u43 (R u27 XwM 27) 43)⟩,⟨XnD,(R (zp true [7,25,41] [] 0 0 (by decide)) u26 26),XnD,XnD⟩,⟨XnE,(zp true [14,35,41] [] 0 0 (by decide)),XnE,XnE⟩,⟨(R u124 XnF 124),(zp false [3,5] [40] 1 0 (by decide)),(R u124 XnF 124),(R u124 XnF 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 7 1 (by decide)),(zp false [9,33] [40] 1 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u113 Xdv 113),(zp true [19,47] [32] 0 1 (by decide)),(R (R XrH u16 16) u88 88),(R u113 Xdv 113)⟩,⟨XnG,(zp true [11,21,61] [] 0 0 (by decide)),XnG,XnG⟩,⟨XnH,(R (zp true [21,25,62] [] 0 0 (by decide)) u26 26),XnH,XnH⟩⟩,⟨⟨XwO,Xew,(zp false [18,39] [46] 0 1 (by decide)),XwO⟩,⟨(R XnI u23 23),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R XnI u23 23),(R XnI u23 23)⟩,⟨XnJ,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),XnJ,XnJ⟩,⟨(R u124 Xev 124),(R (R (zp true [25,41,55] [] 0 0 (by decide)) u26 26) u56 56),(R u124 Xev 124),(R u124 Xev 124)⟩⟩,⟨⟨XwP,Xfa,(zp false [30,53] [40] 1 0 (by decide)),XwP⟩,⟨(R XnK u91 91),(zp true [7,11,41] [] 0 0 (by decide)),(R XnK u91 91),(R XnK u91 91)⟩,⟨(R u45 XnL 45),(R XpN u78 78),(R u45 XnL 45),(R u45 XnL 45)⟩,⟨(R u128 XnM 128),(R Xrd u96 96),(R u128 XnM 128),(R u128 XnM 128)⟩⟩,⟨⟨XwQ,(R (zp true [11,55] [16] 1 0 (by decide)) u56 56),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),XwQ⟩,⟨XbL,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96),XbL,XbL⟩,⟨XnN,(zp true [14,47,61] [] 0 0 (by decide)),XnN,XnN⟩,⟨Xgu,(zp false [3,27] [46] 0 1 (by decide)),Xgu,Xgu⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u94 (zu 61 1 [53,45,29] (by decide)) 94),(zp false [5,27] [46] 0 1 (by decide)),bk1.1.1.2.2.1.2⟩,⟨bk45.1.1.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [5,27,53] [] 0 0 (by decide)),bk45.1.1.2.1.1⟩,⟨(R u87 Xck 87),(R (zp true [7,55,61] [] 0 0 (by decide)) u56 56),(R u87 Xck 87),(R u87 Xck 87)⟩,⟨(R u109 Xey 109),(R (zp true [19,25,61] [] 0 0 (by decide)) u26 26),(R u109 Xey 109),(R u109 Xey 109)⟩⟩,⟨⟨XeO,XrY,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),XeO⟩,⟨(R u27 XwT 27),(R (zp true [25,28] [16] 1 0 (by decide)) u26 26),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u27 XwT 27)⟩,⟨Xak,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Xak,Xak⟩,⟨XnO,(zp true [21,37,41] [] 0 0 (by decide)),XnO,XnO⟩⟩,⟨⟨(R Xej u78 78),(zb 38 3 (by decide)),(zp false [20,57] [40] 1 0 (by decide)),(R Xej u78 78)⟩,⟨XaO,(zp true [35,62] [32] 0 1 (by decide)),XaO,XaO⟩,⟨XnP,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u26 26) u78 78),XnP,XnP⟩,⟨XnQ,(zp true [28,35,61] [] 0 0 (by decide)),XnQ,XnQ⟩⟩,⟨⟨XwU,(zb 61 5 (by decide)),(zp false [51,53] [46] 0 1 (by decide)),XwU⟩,⟨(R u27 XnR 27),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u27 XnR 27),(R u27 XnR 27)⟩,⟨XnS,(zp true [14,21,41] [] 0 0 (by decide)),XnS,XnS⟩,⟨(R (R Xep u26 26) u60 60),(zp true [37,41,61] [] 0 0 (by decide)),(R (R Xep u26 26) u60 60),(R (R Xep u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 XfL 65),(R u128 (R u124 Xrk 124) 128),(zp false [6,20] [40] 1 0 (by decide)),(R u65 XfL 65)⟩,⟨XwV,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),XwV⟩,⟨(R u113 XbP 113),(zp true [11,14,19] [] 0 0 (by decide)),(R u113 XbP 113),(R u113 XbP 113)⟩,⟨XnT,(zp true [19,35,61] [] 0 0 (by decide)),XnT,XnT⟩⟩,⟨⟨XcC,(zb 20 1 (by decide)),(zp false [17,24] [40] 1 0 (by decide)),XcC⟩,⟨XwW,(R (zp true [28,31] [16] 0 0 (by decide)) u96 96),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),XwW⟩,⟨XnU,(R (zp true [11,38,55] [] 0 0 (by decide)) u56 56),XnU,XnU⟩,⟨XnV,(zp true [21,61,62] [] 0 0 (by decide)),XnV,XnV⟩⟩,⟨⟨(R u87 XdA 87),(zb 44 4 (by decide)),(zp false [24,30] [46] 0 1 (by decide)),(R u87 XdA 87)⟩,⟨(R u87 XnW 87),(R Xrx u56 56),(R u87 XnW 87),(R u87 XnW 87)⟩,⟨XnX,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),XnX,XnX⟩,⟨XnY,(zp true [28,47,61] [] 0 0 (by decide)),XnY,XnY⟩⟩,⟨⟨(R XdC u78 78),(zp true [7,28] [32] 0 1 (by decide)),(R Xsd u16 16),(R XdC u78 78)⟩,⟨(R u27 Xca 27),(R (zp true [7,21,25] [] 0 0 (by decide)) u26 26),(R u27 Xca 27),(R u27 Xca 27)⟩,⟨XnZ,(zp true [14,28,47] [] 0 0 (by decide)),XnZ,XnZ⟩,⟨Xoa,(R XqT u56 56),Xoa,Xoa⟩⟩⟩,⟨⟨⟨Xfz,(zb 3 1 (by decide)),(zp false [6,57] [40] 1 0 (by decide)),Xfz⟩,⟨(R (R XwX u78 78) u96 96),(zp true [14,61] [16] 1 0 (by decide)),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R (R XwX u78 78) u96 96)⟩,⟨Xcf,(zp true [11,19,37] [] 0 0 (by decide)),Xcf,Xcf⟩,⟨Xob,(zp true [19,47,62] [] 0 0 (by decide)),Xob,Xob⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 24 4 (by decide)),(zp false [17,57] [46] 0 1 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Xah,(zp true [28,61] [16] 0 0 (by decide)),Xah,Xah⟩,⟨(R Xoc u46 46),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R Xoc u46 46),(R Xoc u46 46)⟩,⟨(R u124 Xod 124),(R (R (zp true [25,35,55] [] 0 0 (by decide)) u26 26) u56 56),(R u124 Xod 124),(R u124 Xod 124)⟩⟩,⟨⟨XwZ,Xqt,(zp false [27,53] [40] 1 0 (by decide)),XwZ⟩,⟨(R Xoe u23 23),(R (zp true [55,62] [32] 0 0 (by decide)) u56 56),(R Xoe u23 23),(R Xoe u23 23)⟩,⟨Xbo,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Xbo,Xbo⟩,⟨(R u87 XeK 87),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u87 XeK 87),(R u87 XeK 87)⟩⟩,⟨⟨XdQ,(zp true [11,28] [16] 1 0 (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),XdQ⟩,⟨(R Xof u30 30),(R (zp true [7,25,62] [] 0 0 (by decide)) u26 26),(R Xof u30 30),(R Xof u30 30)⟩,⟨Xog,(zp true [14,37,41] [] 0 0 (by decide)),Xog,Xog⟩,⟨(R u128 (R u124 Xoh 124) 128),(zp false [3,9] [40] 1 0 (by decide)),(R u128 (R u124 Xoh 124) 128),(R u128 (R u124 Xoh 124) 128)⟩⟩⟩,⟨⟨⟨Xfk,(zb 7 5 (by decide)),(zp false [9,54] [40] 1 0 (by decide)),Xfk⟩,⟨(R Xxa u26 26),(zp true [19,62] [16] 0 0 (by decide)),(R (R XrU u16 16) u88 88),(R Xxa u26 26)⟩,⟨Xcn,(R (zp true [11,25,35] [] 0 0 (by decide)) u26 26),Xcn,Xcn⟩,⟨XfI,(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),XfI,XfI⟩⟩,⟨⟨Xxb,(zb 31 4 (by decide)),(zp false [18,53] [46] 0 1 (by decide)),Xxb⟩,⟨(R u87 Xoi 87),(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u96 96),(R u87 Xoi 87),(R u87 Xoi 87)⟩,⟨Xoj,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78),Xoj,Xoj⟩,⟨Xok,(R XqE u26 26),Xok,Xok⟩⟩,⟨⟨(R Xxc u88 88),(zb 57 0 (by decide)),(zp false [30,57] [40] 1 0 (by decide)),(R Xxc u88 88)⟩,⟨Xol,(zp true [7,11,62] [] 0 0 (by decide)),Xol,Xol⟩,⟨(R u109 Xbw 109),XpY,(R u109 Xbw 109),(R u109 Xbw 109)⟩,⟨Xom,(zp true [35,37,41] [] 0 0 (by decide)),Xom,Xom⟩⟩,⟨⟨Xxd,(zp true [11,61] [32] 0 1 (by decide)),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Xxd⟩,⟨(R u94 Xon 94),(R (zp true [7,35,55] [] 0 0 (by decide)) u56 56),(R u94 Xon 94),(R u94 Xon 94)⟩,⟨Xoo,(zp true [14,61,62] [] 0 0 (by decide)),Xoo,Xoo⟩,⟨Xgd,(zp false [3,39] [40] 1 0 (by decide)),Xgd,Xgd⟩⟩⟩⟩,⟨⟨⟨⟨Xfw,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),(zp false [5,39] [40] 1 0 (by decide)),Xfw⟩,⟨Xdl,(R (zp true [13,41] [32] 0 0 (by decide)) u78 78),(R XqI u16 16),Xdl⟩,⟨(R (R Xop u91 91) u96 96),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R (R Xop u91 91) u96 96),(R (R Xop u91 91) u96 96)⟩,⟨Xoq,(zp true [19,28,47] [] 0 0 (by decide)),Xoq,Xoq⟩⟩,⟨⟨Xxe,(zb 17 0 (by decide)),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Xxe⟩,⟨(R u87 Xxf 87),(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u96 96),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u87 Xxf 87)⟩,⟨Xor,(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),Xor,Xor⟩,⟨Xos,(R (zp true [21,38,55] [] 0 0 (by decide)) u56 56),Xos,Xos⟩⟩,⟨⟨Xxg,(zb 41 1 (by decide)),(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),Xxg⟩,⟨Xot,(zp true [37,47] [32] 0 1 (by decide)),Xot,Xot⟩,⟨Xou,(R (R XqS u26 26) u78 78),Xou,Xou⟩,⟨(R Xov u56 56),(zp true [28,37,61] [] 0 0 (by decide)),(R Xov u56 56),(R Xov u56 56)⟩⟩,⟨⟨Xxh,(zb 62 2 (by decide)),(zp false [53,54] [46] 0 1 (by decide)),Xxh⟩,⟨(R u27 Xow 27),(zp true [7,14,62] [] 0 0 (by decide)),(R u27 Xow 27),(R u27 Xow 27)⟩,⟨Xox,(zp true [14,21,62] [] 0 0 (by decide)),Xox,Xox⟩,⟨Xoy,XpK,Xoy,Xoy⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 0 (by decide)),(zp false [6,27] [40] 1 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Xxj u16 16),(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R Xxj u16 16)⟩,⟨Xoz,(zp true [11,14,35] [] 0 0 (by decide)),Xoz,Xoz⟩,⟨(R (R (R XoA u16 16) u46 46) u64 64),(zp true [19,37,61] [] 0 0 (by decide)),(R (R (R XoA u16 16) u46 46) u64 64),(R (R (R XoA u16 16) u46 46) u64 64)⟩⟩,⟨⟨Xxk,(zb 20 5 (by decide)),(zp false [17,30] [40] 1 0 (by decide)),Xxk⟩,⟨Xxl,(zp true [28,35] [32] 0 1 (by decide)),(R XqC u88 88),Xxl⟩,⟨XoB,(R Xsm u56 56),XoB,XoB⟩,⟨XeD,(R (zp true [25,28,61] [] 0 0 (by decide)) u26 26),XeD,XeD⟩⟩,⟨⟨(R u87 Xxm 87),(zb 47 1 (by decide)),(zp false [24,51] [40] 1 0 (by decide)),(R u87 Xxm 87)⟩,⟨(R u87 XoC 87),(zp true [41,62] [16] 1 0 (by decide)),(R u87 XoC 87),(R u87 XoC 87)⟩,⟨XoD,(R (R (R Xta u56 56) u78 78) u96 96),XoD,XoD⟩,⟨Xgl,(zp true [28,61,62] [] 0 0 (by decide)),Xgl,Xgl⟩⟩,⟨⟨(R XcM u78 78),(zp true [7,47] [16] 1 0 (by decide)),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R XcM u78 78)⟩,⟨(R (R XoE u26 26) u60 60),(zp true [7,21,47] [] 0 0 (by decide)),(R (R XoE u26 26) u60 60),(R (R XoE u26 26) u60 60)⟩,⟨XbV,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),XbV,XbV⟩,⟨(R u124 XoF 124),(R XsO u56 56),(R u124 XoF 124),(R u124 XoF 124)⟩⟩⟩,⟨⟨⟨Xfe,(zb 5 0 (by decide)),(zp false [9,18] [40] 1 0 (by decide)),Xfe⟩,⟨(R Xxn u96 96),(R (zp true [19,25] [32] 0 0 (by decide)) u26 26),(R Xtc u16 16),(R Xxn u96 96)⟩,⟨Xbd,(zp true [11,19,61] [] 0 0 (by decide)),Xbd,Xbd⟩,⟨(R u49 XoG 49),(R (zp true [21,25,28] [] 0 0 (by decide)) u26 26),(R u49 XoG 49),(R u49 XoG 49)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 26 4 (by decide)),(zp false [18,24] [40] 1 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R XbW u88 88),(zp true [28,62] [16] 1 0 (by decide)),(R XbW u88 88),(R XbW u88 88)⟩,⟨XoH,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XoH,XoH⟩,⟨(R u124 Xfu 124),(R (zp true [25,37,41] [] 0 0 (by decide)) u26 26),(R u124 Xfu 124),(R u124 Xfu 124)⟩⟩,⟨⟨(R Xxp u16 16),(zb 53 0 (by decide)),(zp false [30,33] [40] 1 0 (by decide)),(R Xxp u16 16)⟩,⟨(R XoI u56 56),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R XoI u56 56),(R XoI u56 56)⟩,⟨XoJ,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),XoJ,XoJ⟩,⟨XoK,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),XoK,XoK⟩⟩,⟨⟨Xxq,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(zp false [3,39,54] [] 0 0 (by decide)),Xxq⟩,⟨(R XoL u30 30),(R (zp true [7,28,55] [] 0 0 (by decide)) u56 56),(R XoL u30 30),(R XoL u30 30)⟩,⟨XbG,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),XbG,XbG⟩,⟨XoM,(zp false [3,17] [46] 0 1 (by decide)),XoM,XoM⟩⟩⟩,⟨⟨⟨Xxr,XsJ,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Xxr⟩,⟨XcF,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R (R Xrj u16 16) u88 88),XcF⟩,⟨XoN,(R (zp true [11,25,61] [] 0 0 (by decide)) u26 26),XoN,XoN⟩,⟨XoO,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),XoO,XoO⟩⟩,⟨⟨Xxs,XqR,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Xxs⟩,⟨(R u87 XoP 87),(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),(R u87 XoP 87),(R u87 XoP 87)⟩,⟨XoQ,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),XoQ,XoQ⟩,⟨XoR,(R (zp true [25,61,62] [] 0 0 (by decide)) u26 26),XoR,XoR⟩⟩,⟨⟨(R Xxt u88 88),Xru,(zp false [33,51] [46] 0 1 (by decide)),(R Xxt u88 88)⟩,⟨(R u94 XoS 94),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u26 26) u78 78),(R u94 XoS 94),(R u94 XoS 94)⟩,⟨XoT,(zp true [14,19,35] [] 0 0 (by decide)),XoT,XoT⟩,⟨XoU,(zp true [35,38,47] [] 0 0 (by decide)),XoU,XoU⟩⟩,⟨⟨Xxu,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Xxu⟩,⟨(R (R u94 (R XoV u78 78) 94) u96 96),(zp true [7,37,61] [] 0 0 (by decide)),(R (R u94 (R XoV u78 78) 94) u96 96),(R (R u94 (R XoV u78 78) 94) u96 96)⟩,⟨XoW,(zp true [19,21,37] [] 0 0 (by decide)),XoW,XoW⟩,⟨XeC,(zp false [3,53] [40] 1 0 (by decide)),XeC,XeC⟩⟩⟩⟩,⟨⟨⟨⟨Xfc,(R u128 Xqa 128),(zp false [5,57] [46] 0 1 (by decide)),Xfc⟩,⟨XcV,(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),XcV⟩,⟨(R (R (R Xcs u16 16) u30 30) u64 64),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R (R Xcs u16 16) u30 30) u64 64),(R (R (R Xcs u16 16) u30 30) u64 64)⟩,⟨(R u45 XoX 45),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u45 XoX 45),(R u45 XoX 45)⟩⟩,⟨⟨Xxv,(zb 17 4 (by decide)),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Xxv⟩,⟨Xxw,(R (zp true [25,47] [32] 0 0 (by decide)) u26 26),(zp false [17,20,27] [] 0 0 (by decide)),Xxw⟩,⟨XoY,(R (zp true [11,35,55] [] 0 0 (by decide)) u56 56),XoY,XoY⟩,⟨XfD,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),XfD,XfD⟩⟩,⟨⟨(R Xxx u23 23),(zb 41 5 (by decide)),(R (zp false [23,39] [40] 0 0 (by decide)) u88 88),(R Xxx u23 23)⟩,⟨(R u94 Xbt 94),(zp true [38,41] [16] 1 0 (by decide)),(R u94 Xbt 94),(R u94 Xbt 94)⟩,⟨XoZ,(R (R Xqh u78 78) u96 96),XoZ,XoZ⟩,⟨Xpa,(R (zp true [28,38,55] [] 0 0 (by decide)) u56 56),Xpa,Xpa⟩⟩,⟨⟨(R Xxy u26 26),(R (zp true [31] [16,32] 0 1 (by decide)) u96 96),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Xxy u26 26)⟩,⟨(R u27 Xpb 27),(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),(R u27 Xpb 27),(R u27 Xpb 27)⟩,⟨Xpc,(R (zp true [14,25,41] [] 0 0 (by decide)) u26 26),Xpc,Xpc⟩,⟨(R u124 XfG 124),(R (zp true [38,41,55] [] 0 0 (by decide)) u56 56),(R u124 XfG 124),(R u124 XfG 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 0 2 (by decide)),(zp false [6,33] [40] 1 0 (by decide)),bk1.1.2.2.1.1⟩,⟨XcD,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R (R XrR u16 16) u88 88),XcD⟩,⟨Xaq,(R XpS u56 56),Xaq,Xaq⟩,⟨(R u128 Xpd 128),(R (zp true [19,38,55] [] 0 0 (by decide)) u56 56),(R u128 Xpd 128),(R u128 Xpd 128)⟩⟩,⟨⟨XxA,(zb 23 2 (by decide)),(zp false [17,39] [46] 0 1 (by decide)),XxA⟩,⟨Xem,(zp true [28,41] [16] 1 0 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),Xem⟩,⟨Xpe,XpJ,Xpe,Xpe⟩,⟨Xpf,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u96 96),Xpf,Xpf⟩⟩,⟨⟨XxB,Xsb,(zp false [24,57] [40] 1 0 (by decide)),XxB⟩,⟨(R (R u87 XaW 87) u88 88),(zp true [47,61] [16] 1 0 (by decide)),(R (R u87 XaW 87) u88 88),(R (R u87 XaW 87) u88 88)⟩,⟨Xpg,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Xpg,Xpg⟩,⟨Xph,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Xph,Xph⟩⟩,⟨⟨(R u43 (R u27 XdI 27) 43),(zp true [7,61] [32] 0 1 (by decide)),(zp false [3,18,27] [] 0 0 (by decide)),(R u43 (R u27 XdI 27) 43)⟩,⟨(R u124 XaB 124),(R (zp true [7,25,28] [] 0 0 (by decide)) u26 26),(R u124 XaB 124),(R u124 XaB 124)⟩,⟨Xao,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Xao,Xao⟩,⟨Xfr,(zp false [18] [40,46] 1 0 (by decide)),Xfr,Xfr⟩⟩⟩,⟨⟨⟨Xgi,(zb 6 0 (by decide)),(zp false [9,24] [40] 1 0 (by decide)),Xgi⟩,⟨(R u49 XdL 49),(zp true [19,41] [16] 1 0 (by decide)),(R Xsu u16 16),(R u49 XdL 49)⟩,⟨Xpi,(zp true [11,21,37] [] 0 0 (by decide)),Xpi,Xpi⟩,⟨Xpj,(R (zp true [21,25,41] [] 0 0 (by decide)) u26 26),Xpj,Xpj⟩⟩,⟨⟨XcI,(zb 28 1 (by decide)),(zp false [18,30] [46] 0 1 (by decide)),XcI⟩,⟨(R Xpk u88 88),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R Xpk u88 88),(R Xpk u88 88)⟩,⟨Xpl,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Xpl,Xpl⟩,⟨(R u124 XfW 124),(R (zp true [25,38,47] [] 0 0 (by decide)) u26 26),(R u124 XfW 124),(R u124 XfW 124)⟩⟩,⟨⟨XxC,(zb 53 5 (by decide)),(zp false [30,39] [46] 0 0 (by decide)),XxC⟩,⟨XbJ,(R (zp true [7,11,25] [] 0 0 (by decide)) u26 26),XbJ,XbJ⟩,⟨Xpm,(R Xqy u78 78),Xpm,Xpm⟩,⟨Xpn,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),Xpn,Xpn⟩⟩,⟨⟨(R Xdx u16 16),(zp true [11,38] [32] 0 1 (by decide)),(zp false [5,9,53] [] 0 0 (by decide)),(R Xdx u16 16)⟩,⟨(R u94 Xpo 94),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u94 Xpo 94),(R u94 Xpo 94)⟩,⟨Xpp,(R XsR u56 56),Xpp,Xpp⟩,⟨Xpq,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Xpq,Xpq⟩⟩⟩,⟨⟨⟨XxD,Xrb,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),XxD⟩,⟨XxE,(zp true [21,37] [16] 1 0 (by decide)),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),XxE⟩,⟨Xbm,(zp true [11,28,37] [] 0 0 (by decide)),Xbm,Xbm⟩,⟨Xpr,(R (R Xra u56 56) u96 96),Xpr,Xpr⟩⟩,⟨⟨XxF,Xqg,(zp false [20,30] [40] 1 0 (by decide)),XxF⟩,⟨Xbc,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Xbc,Xbc⟩,⟨Xps,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Xps,Xps⟩,⟨XfE,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),XfE,XfE⟩⟩,⟨⟨Xel,XgA,(zp false [33,54] [46] 0 1 (by decide)),Xel⟩,⟨(R u94 Xpt 94),(R XsU u78 78),(R u94 Xpt 94),(R u94 Xpt 94)⟩,⟨(R Xpu u46 46),(zp true [14,19,47] [] 0 0 (by decide)),(R Xpu u46 46),(R Xpu u46 46)⟩,⟨Xpv,(zp true [35,41,61] [] 0 0 (by decide)),Xpv,Xpv⟩⟩,⟨⟨XdD,(R (R (zp true [13,25] [16] 0 0 (by decide)) u26 26) u78 78),Xqw,XdD⟩,⟨Xpw,(zp true [7,38,62] [] 0 0 (by decide)),Xpw,Xpw⟩,⟨Xpx,(zp true [19,21,61] [] 0 0 (by decide)),Xpx,Xpx⟩,⟨(R (R (R Xpy u30 30) u46 46) u64 64),(zp false [5,6] [46] 0 1 (by decide)),(R (R (R Xpy u30 30) u46 46) u64 64),(R (R (R Xpy u30 30) u46 46) u64 64)⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
