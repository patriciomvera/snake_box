import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s20519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (node (lf 12416508041) (lf 1044925284241702948) (lf 12416508041) (lf 12416508041)) (lf 53331750363153) (lf 16846332147)) (node (node (lf 110511187435657) (lf 116560715481146) (lf 110511187435657) (lf 110511187435657)) (node (lf 3557187605) (lf 140748494602276) (lf 3557187605) (lf 3557187605)) (lf 1826967) (lf 9445881521099197104318)) (node (node (lf 114909770817679) (lf 130856044576816) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362592305) (lf 140749434617906) (lf 4362592305) (lf 4362592305)) (lf 1826975) (lf 3195197)) (node (node (lf 7969822190145161576596) (lf 87970325856268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7969930299079227113608) (lf 1908841) (lf 3473785))) (node (node (node (lf 4630585349) (lf 112163071557696) (lf 4630585349) (lf 4630585349)) (node (lf 1532075) (lf 1044928582776586282) (lf 1532075) (lf 1532075)) (lf 123709085556881) (lf 1103514964915290292)) (node (node (lf 1206973497100812292) (lf 936823495659749384) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702322458773) (lf 140748897255466) (lf 134702322458773) (lf 134702322458773)) (lf 15101272277) (lf 3383707)) (node (node (lf 12013723795) (lf 5239505895649074839560) (lf 12013723795) (lf 12013723795)) (node (lf 11953940561512800755716) (lf 8560226106682844512324) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 843877) (lf 3457353)) (node (node (lf 10551960982613777399822) (lf 801728704132038670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100344827939109294114947140) (lf 15772246187) (lf 1179664))) (node (node (node (lf 1105927) (lf 116562057658446) (lf 1105927) (lf 1105927)) (node (lf 12819193999) (lf 140749435043890) (lf 12819193999) (lf 12819193999)) (lf 64327135043605) (lf 2056315)) (node (node (lf 9731956875) (lf 122605479493652) (lf 9731956875) (lf 9731956875)) (node (lf 4228341811) (lf 1098979471933243440) (lf 4228341811) (lf 4228341811)) (lf 1007643) (lf 3490073)) (node (node (lf 7822230218758660702340) (lf 1044923083607834632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 15503794375) (lf 7852597349) (lf 3375457)) (node (node (lf 123708011454623) (lf 936836693356052500) (lf 123708011454623) (lf 123708011454623)) (lf 100949364644900102929465414) (lf 16175194319) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 139648580960286) (lf 40133852274697) (lf 40133852274697)) (node (lf 1369155863667154960) (lf 140750643003460) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 974937) (lf 17181917404)) (node (node (lf 26939175854093) (lf 1004407181514620964) (lf 26939175854093) (lf 26939175854093)) (node (lf 21206925364) (lf 1071984262045827120) (lf 21206925364) (lf 21206925364)) (lf 6510321749) (lf 3227943)) (node (node (lf 10330573028832560988168) (lf 7674701293364533772296) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 99135754527527676485877768) (lf 1892455) (lf 3342701)) (node (node (lf 1482917) (lf 7010564470111323176980) (lf 1482917) (lf 1482917)) (lf 44535523156041) (lf 62129454063665) (lf 8265042148516679974936)))) (node (node (node (node (lf 1161938600137375748) (lf 1671244) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637880997) (lf 140748495519780) (lf 15637880997) (lf 15637880997)) (lf 123709085573325) (lf 16846315699)) (node (node (lf 1006739467) (lf 123158187999296) (lf 1006739467) (lf 1006739467)) (node (lf 7852204085) (lf 9002812838871671652388) (lf 7852204085) (lf 7852204085)) (lf 9076798002143725928598) (lf 17249067233)) (node (node (lf 114909770817673) (lf 122608700719172) (lf 114909770817673) (lf 114909770817673)) (node (lf 106115691389089) (lf 8560226100085774745656) (lf 106115691389089) (lf 106115691389089)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 1269787) (lf 1044923083876270092) (lf 1269787) (lf 1269787)) (lf 8560262142083443753096) (lf 16175145191) (lf 3219847))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (node (lf 15772115115) (lf 107762877497392) (lf 15772115115) (lf 15772115115)) (lf 132505178546321) (lf 17114783987)) (node (node (lf 13758472331) (lf 122604942131212) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 8560226092389193351210) (lf 1515577) (lf 1515577)) (lf 15101272217) (lf 3293449)) (node (node (lf 46730922074131) (lf 720654014831771656) (lf 46730922074131) (lf 46730922074131)) (node (lf 125908377215173) (lf 8781695128555888640080) (lf 125908377215173) (lf 125908377215173)) (lf 942183) (lf 3359055)) (node (node (lf 105014166282395) (lf 140748226936846) (lf 105014166282395) (lf 105014166282395)) (lf 114912724082829) (lf 1639371844329750604) (lf 113259361976336))) (node (node (node (lf 4764852231) (lf 139652204838996) (lf 4764852231) (lf 4764852231)) (node (lf 16040583335) (lf 1044936279357980728) (lf 16040583335) (lf 16040583335)) (lf 102762974708232082422267924) (lf 2056427)) (node (node (lf 10671497359) (lf 122607895838776) (lf 10671497359) (lf 10671497359)) (node (lf 105015911276715) (lf 140750239547440) (lf 105015911276715) (lf 105015911276715)) (lf 2056413) (lf 3440927)) (node (node (lf 2080579607) (lf 140748226887688) (lf 2080579607) (lf 2080579607)) (lf 15503777927) (lf 7315693637) (lf 3490145)) (node (node (lf 123708011454609) (lf 6567779561946705330196) (lf 123708011454609) (lf 123708011454609)) (lf 114912858300615) (lf 17114718415) (lf 116558433779736))) (node (node (node (lf 9740205143287027277830) (lf 139650057355316) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11289920815357093109778) (lf 1098992669026058320) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 581655) (lf 14093884496544902529118)) (node (node (lf 44533509398543) (lf 122606553235492) (lf 44533509398543) (lf 44533509398543)) (node (lf 69823350956063) (lf 134148204101680) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037) (lf 3195179)) (node (node (lf 101715631349911) (lf 1153025967338799112) (lf 101715631349911) (lf 101715631349911)) (lf 110514274869385) (lf 7986798631) (lf 3342703)) (node (node (lf 12148056197) (lf 8560117993903508357140) (lf 12148056197) (lf 12148056197)) (lf 53331750412361) (lf 132507192074449) (lf 109961766567966)))) (node (node (node (node (lf 1138823) (lf 1966192) (lf 1138823) (lf 1138823)) (node (lf 127555698213028) (lf 936839992696242214) (lf 127555698213028) (lf 127555698213028)) (lf 114912858284177) (lf 7852433461)) (node (node (lf 11476770955) (lf 139653010145376) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 9002866882067200196644) (lf 64324987297813) (lf 64324987297813)) (lf 729173) (lf 17248821441)) (node (node (lf 936836693155233928) (lf 127558314983528) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115624272032) (lf 1044936275868319800) (lf 106115624272032) (lf 106115624272032)) (lf 123709622460577) (lf 3195205)) (node (node (lf 10671579275) (lf 828739301008605196) (lf 10671579275) (lf 10671579275)) (lf 15772262603) (lf 16175145161) (lf 3408255))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (node (lf 11409850508) (lf 130852622024752) (lf 11409850508) (lf 11409850508)) (lf 8855446076609906966672) (lf 7986815033)) (node (node (lf 918813498284261508) (lf 1044957718626762766) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362543129) (lf 1044932977064558640) (lf 4362543129) (lf 4362543129)) (lf 761931) (lf 3293453)) (node (node (lf 117110136283283) (lf 747685508200841224) (lf 117110136283283) (lf 117110136283283)) (node (lf 954875284611965060) (lf 1098992666073202768) (lf 954875284611965060) (lf 954875284611965060)) (lf 1925349) (lf 3391829)) (node (node (lf 8191210140627843104910) (lf 7674674275065304383502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 121509793800333) (lf 69826572574799) (lf 8855247882485865283600))) (node (node (node (lf 13355786375) (lf 7379508364282998194206) (lf 13355786375) (lf 13355786375)) (node (lf 130854635782310) (lf 140749837697080) (lf 130854635782310) (lf 130854635782310)) (lf 134705007206549) (lf 17114816699)) (node (node (lf 113810124955787) (lf 116012436684880) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126004372998078634) (lf 1071964470836232240) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1826971) (lf 3178789)) (node (node (lf 10671546515) (lf 7674611221371986198536) (lf 10671546515) (lf 10671546515)) (lf 40136939708425) (lf 6778560549) (lf 3228003)) (node (node (lf 1008911880453079184) (lf 9002749779680795328532) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 131405532717255) (lf 62129856946257) (lf 86871619387416))) (node (node (node (lf 110510650499207) (lf 7822257255745224917044) (lf 110510650499207) (lf 110510650499207)) (node (lf 133053390684339) (lf 1099005863165591656) (lf 133053390684339) (lf 133053390684339)) (lf 1827033) (lf 141304358985975)) (node (node (lf 44533509398537) (lf 1044957720237375526) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114341567) (lf 8560118010396182773810) (lf 17114341567) (lf 17114341567)) (lf 1810637) (lf 3211569)) (node (node (lf 101715094446217) (lf 8781587002582412951560) (lf 101715094446217) (lf 101715094446217)) (lf 128107132035269) (lf 15638257863) (lf 3482023)) (node (node (lf 161635054706694) (lf 8781695095570539806740) (lf 161635054706694) (lf 161635054706694)) (lf 53331750412305) (lf 132507124957392) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (node (lf 58827831861259) (lf 93469226172458) (lf 58827831861259) (lf 58827831861259)) (lf 123709085556937) (lf 134706483601589)) (node (node (lf 13624270987) (lf 1004392885984198664) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 8781587017975575740452) (lf 134702322573477) (lf 134702322573477)) (lf 6510288921) (lf 3219847)) (node (node (lf 10134659219) (lf 130856849883244) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 140749837271096) (lf 1613893) (lf 1613893)) (lf 8302034753247350751392) (lf 3342661)) (node (node (lf 837756402512576650) (lf 1153022669072302092) (lf 837756402512576650) (lf 837756402512576650)) (lf 1053955576194228362) (lf 7449960491) (lf 83572547584016))) (node (node (node (lf 11074183301) (lf 116561923440716) (lf 11074183301) (lf 11074183301)) (node (lf 1343628) (lf 855781796473192498) (lf 1343628) (lf 1343628)) (lf 1745107) (lf 1693418338862694456)) (node (node (lf 43432789794823) (lf 122606285127700) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416622745) (lf 936849882931986480) (lf 12416622745) (lf 12416622745)) (lf 1007699) (lf 3522833)) (node (node (lf 117110136283269) (lf 828750301493657608) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630279) (lf 140753058496616) (lf 1630279) (lf 1630279)) (lf 1990891) (lf 3359063)) (node (node (lf 106113677910169) (lf 747685509006147604) (lf 106113677910169) (lf 106113677910169)) (lf 990906280989720716) (lf 16175194347) (lf 8265006115321614434320))) (node (node (node (lf 11208417415) (lf 112160789856286) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 936856485370658884) (lf 62126769446929) (lf 62126769446929)) (lf 9003002018649834406036) (lf 17248985309)) (node (node (lf 13892837519) (lf 17181179987) (lf 13892837519) (lf 13892837519)) (node (lf 4362559541) (lf 1071971067906097200) (lf 4362559541) (lf 4362559541)) (lf 1663131) (lf 3309861)) (node (node (lf 31337759285257) (lf 1044909887320358920) (lf 31337759285257) (lf 31337759285257)) (lf 57729259970569) (lf 16443547845) (lf 3195245)) (node (node (lf 160532187619332) (lf 1044916484390125588) (lf 160532187619332) (lf 160532187619332)) (lf 8781650092566125297806) (lf 62129856716849) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482805) (lf 140753461575790) (lf 1482805) (lf 1482805)) (lf 1728711) (lf 141304358887615)) (node (node (lf 88520417992845) (lf 122609505796144) (lf 88520417992845) (lf 88520417992845)) (node (lf 17114325151) (lf 1044932977333436466) (lf 17114325151) (lf 17114325151)) (lf 778271) (lf 3195187)) (node (node (lf 119307817394313) (lf 639588116121894924) (lf 119307817394313) (lf 119307817394313)) (lf 128107668971721) (lf 16040911015) (lf 3375481)) (node (node (lf 15503515783) (lf 801730904363253796) (lf 15503515783) (lf 15503515783)) (lf 62128917192781) (lf 1990771) (lf 112162266251316))))) (node (node (node (node (node (lf 90119) (lf 1523770) (lf 90119) (lf 90119)) (node (lf 15637880999) (lf 90170691780644) (lf 15637880999) (lf 15637880999)) (lf 62127843385361) (lf 16443662515)) (node (node (lf 13490069641) (lf 123157785346106) (lf 13490069641) (lf 13490069641)) (node (lf 7852171315) (lf 6789203550022498926628) (lf 7852171315) (lf 7852171315)) (lf 2023623) (lf 9445881518900173848766)) (node (node (lf 88520417976457) (lf 130856849883184) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738356228145) (lf 9002866893062316474424) (lf 35738356228145) (lf 35738356228145)) (lf 1843297) (lf 3244349)) (node (node (lf 7969822186296669536392) (lf 828750301762093068) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8560226109437932765320) (lf 7584161893) (lf 3506553))) (node (node (node (lf 2483134469) (lf 113262583201856) (lf 2483134469) (lf 2483134469)) (node (lf 1400971) (lf 97867272699952) (lf 1400971) (lf 1400971)) (lf 132505178579089) (lf 2023543)) (node (node (lf 9887797105876965343236) (lf 122604674187272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828761849185206420) (lf 1153022671085568042) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564368585) (lf 3178761)) (node (node (lf 12013756563) (lf 720652915320127496) (lf 12013756563) (lf 12013756563)) (node (lf 11953940565911115702276) (lf 936856481880997956) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 876645) (lf 3375437)) (node (node (lf 10551960982613777367054) (lf 855771899660582926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 100344237589254090412032012) (lf 1126030764498567338) (lf 102264245534736))) (node (node (node (lf 1006706695) (lf 123159127523406) (lf 1006706695) (lf 1006706695)) (node (lf 16040583339) (lf 855785095008075832) (lf 16040583339) (lf 16040583339)) (lf 102762974726248130400632900) (lf 8523833403)) (node (node (lf 87420906365063) (lf 122606553661476) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228341803) (lf 140749836845104) (lf 4228341803) (lf 4228341803)) (lf 104576584825608356753915930) (lf 3522841)) (node (node (lf 954862087049461892) (lf 87970057912328) (lf 954862087049461892) (lf 954862087049461892)) (lf 13490512007) (lf 7047258181) (lf 3408225)) (node (node (lf 106113677861009) (lf 1044923084413141012) (lf 106113677861009) (lf 106113677861009)) (lf 100948774286038799349235726) (lf 17114718443) (lf 109961363914776))) (node (node (node (lf 9739988966106397196292) (lf 9371783745845017919518) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1378133375302656018) (lf 1044949473497514064) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 729111) (lf 16779215068)) (node (node (lf 44531361898509) (lf 1004417077119418404) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 1099005860212703280) (lf 1564735) (lf 1564735)) (lf 6510321741) (lf 3309863)) (node (node (lf 88520954929301) (lf 8560145008904202862600) (lf 88520954929301) (lf 88520954929301)) (lf 99135754527527676485861384) (lf 7449944167) (lf 3162479)) (node (node (lf 1351813) (lf 7674647256766074994708) (lf 1351813) (lf 1351813)) (lf 53331750412365) (lf 13577312605488242360368) (lf 8265096191712208519192)))) (node (node (node (node (lf 1106053) (lf 1687630) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 91270202916902) (lf 15637717129) (lf 15637717129)) (lf 132505178595533) (lf 9224480056519836713138)) (node (node (lf 2885804043) (lf 139650862661696) (lf 2885804043) (lf 2885804043)) (node (lf 3557072917) (lf 1153019372147982372) (lf 3557072917) (lf 3557072917)) (lf 1777753) (lf 17249067201)) (node (node (lf 720655664502898824) (lf 122609506025552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 141300197744825) (lf 936849884811231288) (lf 141300197744825) (lf 141300197744825)) (lf 1585320401457348688) (lf 3440961)) (node (node (lf 2080595979) (lf 87970326347788) (lf 2080595979) (lf 2080595979)) (lf 1663051) (lf 15638257865) (lf 3416479))) (node (node (node (lf 9463472261) (lf 112163608428616) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 114359947362352) (lf 15771984011) (lf 15771984011)) (lf 132506252353681) (lf 17114783975)) (node (node (lf 9731940485) (lf 1004392886386851854) (lf 9731940485) (lf 9731940485)) (node (lf 35737953542169) (lf 1153049059365027882) (lf 35737953542169) (lf 35737953542169)) (lf 14564270233) (lf 3326217)) (node (node (lf 46732801155093) (lf 639585917098639368) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111478853765) (lf 9003056057440805912656) (lf 117111478853765) (lf 117111478853765)) (lf 942187) (lf 3440975)) (node (node (lf 105014166282383) (lf 828740400520232974) (lf 105014166282383) (lf 105014166282383)) (lf 112713566560397) (lf 1639370194860933196) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 139653010145376) (lf 2617434119) (lf 2617434119)) (node (lf 16040386703) (lf 101165808058424) (lf 16040386703) (lf 16040386703)) (lf 134704738771141) (lf 2056379)) (node (node (lf 113810124972175) (lf 116011228725310) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816351084699) (lf 936856480001851440) (lf 102816351084699) (lf 102816351084699)) (lf 1810587) (lf 3473695)) (node (node (lf 10268893331) (lf 7674584199774221926408) (lf 10268893331) (lf 10268893331)) (lf 1035941177416278150) (lf 7315693605) (lf 3514795)) (node (node (lf 864779649745617040) (lf 6789140490831622602772) (lf 864779649745617040) (lf 864779649745617040)) (lf 131405666967751) (lf 9372026984762366017742) (lf 123155503644696))) (node (node (node (lf 9740205143287027277828) (lf 7379535397975390371892) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816485367955) (lf 140751448309840) (lf 102816485367955) (lf 102816485367955)) (lf 974871) (lf 14093884496544902398014)) (node (node (lf 26939175837705) (lf 1071979317867429924) (lf 26939175837705) (lf 26939175837705)) (node (lf 69823216705567) (lf 17180753968) (lf 69823216705567) (lf 69823216705567)) (lf 1843421) (lf 3244331)) (node (node (lf 88520954912905) (lf 7674728314962298044424) (lf 88520954912905) (lf 88520954912905)) (lf 128107132035271) (lf 6912794663) (lf 3375473)) (node (node (lf 15369412773) (lf 9002839851673342902292) (lf 15369412773) (lf 15369412773)) (lf 62127843434569) (lf 141303419363537) (lf 112160789856286)))) (node (node (node (node (lf 1204359) (lf 2080894) (lf 1204359) (lf 1204359)) (node (lf 127554490237064) (lf 1044926383753330726) (lf 127554490237064) (lf 127554490237064)) (lf 132506252353743) (lf 13724904574675183108148)) (node (node (lf 13624254603) (lf 8265069188806141919290) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 7674728330355460833316) (lf 101716973740197) (lf 101716973740197)) (lf 5973385241) (lf 1157564758318907584)) (node (node (lf 936836693155217544) (lf 1071984268823871592) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 140750441922744) (lf 8781695115361749106744) (lf 140750441922744) (lf 140750441922744)) (lf 141302345441441) (lf 3227973)) (node (node (lf 12550660251) (lf 936825693676109836) (lf 12550660251) (lf 12550660251)) (lf 13758980235) (lf 1080992019110461640) (lf 3441023))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (node (lf 1392804) (lf 134151156957232) (lf 1392804) (lf 1392804)) (lf 8855446076609906933904) (lf 7852597305)) (node (node (lf 1171471) (lf 122605076840462) (lf 1171471) (lf 1171471)) (node (lf 1405158271937314840) (lf 97863783039024) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1007709) (lf 3162383)) (node (node (lf 99516071190661) (lf 765699906710355976) (lf 99516071190661) (lf 99516071190661)) (node (lf 1026932878649892996) (lf 140751447883856) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1990885) (lf 3424597)) (node (node (lf 8191210140627843072142) (lf 1153022669206519822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 990906280989769924) (lf 13503584177088541573222) (lf 102264245534736))) (node (node (node (lf 10134610055) (lf 7822230222052832739358) (lf 10134610055) (lf 10134610055)) (node (lf 130853293572238) (lf 936853186835775550) (lf 130853293572238) (lf 130853293572238)) (lf 134704470204565) (lf 16846315707)) (node (node (lf 13892706443) (lf 122609506451536) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078618) (lf 140750642249776) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1728715) (lf 3195173)) (node (node (lf 10671546503) (lf 8560054936911655288840) (lf 10671546503) (lf 10671546503)) (lf 57729259986953) (lf 16443580645) (lf 3211625)) (node (node (lf 8265006124671624741008) (lf 1153011674492731412) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 113813078204559) (lf 62129856946225) (lf 98966247473176))) (node (node (node (lf 10268778631) (lf 8855274923874838855732) (lf 10268778631) (lf 10268778631)) (node (lf 133052988022930) (lf 140753058922600) (lf 133052988022930) (lf 133052988022930)) (lf 1777863) (lf 141304358985919)) (node (node (lf 10035389073414974177288) (lf 122606687453222) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 140200686117023) (lf 9002839868166017318962) (lf 140200686117023) (lf 140200686117023)) (lf 794719) (lf 3244337)) (node (node (lf 119307280490633) (lf 9002947931467330224136) (lf 119307280490633) (lf 119307280490633)) (lf 114912455598217) (lf 15638257831) (lf 3506545)) (node (node (lf 161635054706694) (lf 1071938082557493268) (lf 161635054706694) (lf 161635054706694)) (lf 62127843434513) (lf 140753663541456) (lf 131951999451166)))) (node (node (node (node (lf 872488965) (lf 123157785346106) (lf 872488965) (lf 872488965)) (node (lf 163831125205002) (lf 801734202898137130) (lf 163831125205002) (lf 163831125205002)) (lf 132505178579145) (lf 16443547861)) (node (node (lf 11476885643) (lf 122604673695752) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 1153035864822644772) (lf 134702322573461) (lf 134702322573461)) (lf 729161) (lf 3252619)) (node (node (lf 10403094675) (lf 134155384815724) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 1153029269497610302) (lf 46734412161093) (lf 46734412161093)) (lf 9445746397716005191840) (lf 3375433)) (node (node (lf 1302559) (lf 720657313769357326) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 16846282987) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 123158993305676) (lf 13221666949) (lf 13221666949)) (node (lf 12819194023) (lf 936846589766008882) (lf 12819194023) (lf 12819194023)) (lf 1990867) (lf 13872483031964266987576)) (node (node (lf 9961593097067841052682) (lf 950349691261059092) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12953526425) (lf 1044936275599491120) (lf 12953526425) (lf 12953526425)) (lf 679963) (lf 3375385)) (node (node (lf 810731505810817156) (lf 855771899257929736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5302198343) (lf 1153052362060709992) (lf 5302198343) (lf 5302198343)) (lf 133056612319460) (lf 3424599)) (node (node (lf 123705863954585) (lf 87970862727188) (lf 123705863954585) (lf 123705863954585)) (lf 1695823) (lf 132507192058063) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 113260301500446) (lf 13356032135) (lf 13356032135)) (node (lf 167130062790672) (lf 1044942876427747396) (lf 167130062790672) (lf 167130062790672)) (lf 9003002017000365523092) (lf 140754267570396)) (node (node (lf 7600770206283894702214) (lf 1004393987374891044) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 173727132631092) (lf 1098992666072973360) (lf 173727132631092) (lf 173727132631092)) (lf 2056347) (lf 3326245)) (node (node (lf 10330573011789929414664) (lf 6789203534629336137736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 57729796874249) (lf 16443547813) (lf 3244397)) (node (node (lf 160535408967717) (lf 81371108605972) (lf 160535408967717) (lf 160535408967717)) (lf 8781650092566125265038) (lf 62129722695761) (lf 113259898847256))) (node (node (node (lf 9731907717) (lf 109963645616186) (lf 9731907717) (lf 9731907717)) (node (lf 3825639475) (lf 140753864228980) (lf 3825639475) (lf 3825639475)) (lf 1728663) (lf 140204310388927)) (node (node (lf 114908697059469) (lf 127557509644336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1144019871287689374) (lf 8781695112063214223410) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 1843423) (lf 3178809)) (node (node (lf 119309428072601) (lf 6789041407241773760524) (lf 119309428072601) (lf 119309428072601)) (lf 119311039013001) (lf 16577781927) (lf 3408249)) (node (node (lf 12416508069) (lf 828752502127525924) (lf 12416508069) (lf 12416508069)) (lf 53331750395921) (lf 7852679219) (lf 113261777895476))))) (node (node (node (node (node (lf 155655) (lf 1572928) (lf 155655) (lf 155655)) (node (lf 15637733513) (lf 1071946882005975076) (lf 15637733513) (lf 15637733513)) (lf 62128917192721) (lf 16846348531)) (node (node (lf 13490135177) (lf 139650460008506) (lf 13490135177) (lf 13490135177)) (node (lf 3825639461) (lf 7010564478907416199204) (lf 3825639461) (lf 3825639461)) (lf 1630359) (lf 9408965512754617893054)) (node (node (lf 114908697043081) (lf 1004407182856798264) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543153) (lf 7674728341350577111096) (lf 4362543153) (lf 4362543153)) (lf 12986944728738600517712) (lf 3277117)) (node (node (lf 7969822190145161576584) (lf 855771899526365196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262138234951729288) (lf 7584161865) (lf 3539321))) (node (node (node (lf 4630618117) (lf 116561118134336) (lf 4630618117) (lf 4630618117)) (node (lf 1925291) (lf 101165807632432) (lf 1925291) (lf 1925291)) (lf 132506252353737) (lf 974963)) (node (node (lf 1207006482449645572) (lf 1071979315988381704) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1098979476296319140) (lf 7674728333653995716650) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14564368537) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 630578717843881992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747322053) (lf 1153035866970128452) (lf 117111747322053) (lf 117111747322053)) (lf 942181) (lf 3391821)) (node (node (lf 88521357615255) (lf 936836692953399310) (lf 88521357615255) (lf 88521357615255)) (lf 100344827939109294114947084) (lf 1639371844329750628) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 131955220676686) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 882806692772347960) (lf 16040419471) (lf 16040419471)) (lf 102762089264516544363790356) (lf 2089211)) (node (node (lf 9731956871) (lf 14161281072) (lf 9731956871) (lf 9731956871)) (node (lf 4228341787) (lf 936853181466918960) (lf 4228341787) (lf 4228341787)) (lf 1810643) (lf 3359007)) (node (node (lf 954862087250813060) (lf 1071944681372106760) (lf 954862087250813060) (lf 954862087250813060)) (lf 15503843527) (lf 7047258149) (lf 3440993)) (node (node (lf 123705863905425) (lf 1098966279941685268) (lf 123705863905425) (lf 123705863905425)) (lf 100949364644900102929465358) (lf 17114718439) (lf 112160387203096))) (node (node (node (lf 9740205138888510980100) (lf 105565196386356) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1378164162030895155) (lf 114359947591760) (lf 1378164162030895155) (lf 1378164162030895155)) (lf 778263) (lf 17181868252)) (node (node (lf 26939175854089) (lf 1044951123033391140) (lf 26939175854089) (lf 26939175854089)) (node (lf 35738356244511) (lf 140753058463792) (lf 35738356244511) (lf 35738356244511)) (lf 6241820749) (lf 3326247)) (node (node (lf 84122774184073) (lf 855758703239348232) (lf 84122774184073) (lf 84122774184073)) (lf 114912455614661) (lf 7047274535) (lf 3244399)) (node (node (lf 1876133) (lf 9002812830075578630164) (lf 1876133) (lf 1876133)) (lf 62127843434573) (lf 13577312604388730732592) (lf 1294366)))) (node (node (node (node (lf 1138821) (lf 1736788) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 855775199403425830) (lf 15637880969) (lf 15637880969)) (lf 123709085573321) (lf 2007157)) (node (node (lf 9597722763) (lf 139651667968076) (lf 9597722763) (lf 9597722763)) (node (lf 7852171301) (lf 7010591500505180471332) (lf 7852171301) (lf 7852171301)) (lf 6510288981) (lf 17248952545)) (node (node (lf 936828446616682632) (lf 1071979320820219984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 141300197744801) (lf 8781587028970692018232) (lf 141300197744801) (lf 141300197744801)) (lf 1585320401457315920) (lf 3506497)) (node (node (lf 3959676955) (lf 1071944681640542220) (lf 3959676955) (lf 3959676955)) (lf 5302231115) (lf 16175145189) (lf 3359103))) (node (node (node (lf 10000343173) (lf 113263120072776) (lf 10000343173) (lf 10000343173)) (node (lf 12550758539) (lf 127554087092272) (lf 12550758539) (lf 12550758539)) (lf 8855446076609906966728) (lf 139654554599654)) (node (node (lf 13758505101) (lf 122605076348942) (lf 13758505101) (lf 13758505101)) (node (lf 4362543157) (lf 828760191729549360) (lf 4362543157) (lf 4362543157)) (lf 1008925627771322520) (lf 3195149)) (node (node (lf 99516071190675) (lf 7674485120582419595272) (lf 99516071190675) (lf 99516071190675)) (node (lf 125907840311429) (lf 1153049061915164752) (lf 125907840311429) (lf 125907840311429)) (lf 1594336947366314084) (lf 3457359)) (node (node (lf 8191075032088930599054) (lf 936826793187737614) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912724033677) (lf 1639371844329701452) (lf 139647641436176))) (node (node (node (lf 9597689991) (lf 139654083887216) (lf 9597689991) (lf 9597689991)) (node (lf 16040583311) (lf 1071957877122252856) (lf 16040583311) (lf 16040583311)) (lf 119311307415701) (lf 17114816755)) (node (node (lf 13892722831) (lf 122608298491966) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 1044942872669356080) (lf 138001260109995) (lf 138001260109995)) (lf 1827019) (lf 3490079)) (node (node (lf 10671562903) (lf 7674593206973476683784) (lf 10671562903) (lf 10671562903)) (lf 1646665) (lf 7852564549) (lf 3539297)) (node (node (lf 1008894837821472912) (lf 7010501419716539875348) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 114912858267791) (lf 1974385) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 7527109350565335220276) (lf 84122371432583) (lf 84122371432583)) (node (lf 133603213598867) (lf 127554087125096) (lf 133603213598867) (lf 133603213598867)) (lf 103367511432038938879508502) (lf 14093884496544365527102)) (node (node (lf 44531361882121) (lf 140752454975524) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953575611) (lf 140753461166128) (lf 12953575611) (lf 12953575611)) (lf 14832804045) (lf 3326251)) (node (node (lf 101715631349909) (lf 8560226073697495678984) (lf 101715631349909) (lf 101715631349909)) (lf 114912455614601) (lf 16040927463) (lf 3441009)) (node (node (lf 19730325510) (lf 1153022669609173012) (lf 19730325510) (lf 19730325510)) (lf 44535523123217) (lf 141303419314385) (lf 113260301500446)))) (node (node (node (node (lf 1204363) (lf 109963645616186) (lf 1204363) (lf 1204363)) (node (lf 127555698213000) (lf 91270203408422) (lf 127555698213000) (lf 127555698213000)) (lf 123709085573265) (lf 16443662549)) (node (node (lf 10403045515) (lf 7600977398250670227520) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740181) (lf 8560226089090658467876) (lf 101716973740181) (lf 101716973740181)) (lf 6510288969) (lf 3187075)) (node (node (lf 3422724115) (lf 1071984269629177960) (lf 3422724115) (lf 3422724115)) (node (lf 140750441922720) (lf 1153049060304551992) (lf 140750441922720) (lf 140750441922720)) (lf 141302345375905) (lf 3260741)) (node (node (lf 12550627475) (lf 140746883989516) (lf 12550627475) (lf 12550627475)) (lf 15772278987) (lf 7449976939) (lf 3473791))) (node (node (node (lf 11074117765) (lf 139651399532616) (lf 11074117765) (lf 11074117765)) (node (lf 1392780) (lf 17181179952) (lf 1392780) (lf 1392780)) (lf 8855446076609772716176) (lf 1693418338862825560)) (node (node (lf 43432789811215) (lf 1071979316391034894) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953526453) (lf 1071954575231434800) (lf 12953526453) (lf 12953526453)) (lf 761883) (lf 3375377)) (node (node (lf 117108257235077) (lf 87970057420808) (lf 117108257235077) (lf 117108257235077)) (node (lf 1026937276696404100) (lf 1153052360450097232) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1925351) (lf 3473749)) (node (node (lf 8191210140077751713934) (lf 1153035863346249742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 990906280989769868) (lf 13503521126143666995278) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (node (lf 130854635782286) (lf 1044939577892864062) (lf 130854635782286) (lf 130854635782286)) (lf 9003002018649834406084) (lf 16846250171)) (node (node (lf 10671480967) (lf 14966587500) (lf 10671480967) (lf 10671480967)) (node (lf 1126004372998013082) (lf 1044949469739221040) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2056403) (lf 3227941)) (node (node (lf 1253401) (lf 882780298319101960) (lf 1253401) (lf 1253401)) (lf 57729796874309) (lf 15638241477) (lf 3342697)) (node (node (lf 1008911880453030032) (lf 801722100888240148) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8781650092566125297862) (lf 62129856913489) (lf 102264782405656))) (node (node (node (lf 110511187370119) (lf 8265096207105371308084) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089973376486105234) (lf 130852622024812) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 2023641) (lf 141304358953199)) (node (node (lf 10035389090457605734408) (lf 1071979318001647654) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819325087) (lf 1153022671622438962) (lf 12819325087) (lf 12819325087)) (lf 778319) (lf 3326257)) (node (node (lf 119309428007061) (lf 1153035862943596552) (lf 119309428007061) (lf 119309428007061)) (lf 128107668906181) (lf 16577847527) (lf 3277173)) (node (node (lf 1368199) (lf 747687708834709540) (lf 1368199) (lf 1368199)) (lf 53331750395977) (lf 1153054011731804368) (lf 139648580960286)))) (node (node (node (node (lf 1409359877) (lf 131953878499386) (lf 1409359877) (lf 1409359877)) (node (lf 163834346553387) (lf 855777398426681386) (lf 163834346553387) (lf 163834346553387)) (lf 114912724066449) (lf 16443547829)) (node (node (lf 13624500363) (lf 1004407179635572744) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 7674674288259443916838) (lf 134702591025317) (lf 134702591025317)) (lf 5973286937) (lf 3350935)) (node (node (lf 12013707411) (lf 17181696108) (lf 12013707411) (lf 12013707411)) (node (lf 55530505183301) (lf 1153035866567475262) (lf 55530505183301) (lf 55530505183301)) (lf 9445746397716005126304) (lf 3408201)) (node (node (lf 10551960965571011592206) (lf 738678309348737038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 59928820162629) (lf 16040943819) (lf 86871082516496))) (node (node (node (lf 13221798021) (lf 131955086458956) (lf 13221798021) (lf 13221798021)) (node (lf 11476983951) (lf 1044932980823097394) (lf 11476983951) (lf 11476983951)) (lf 1728659) (lf 1693418338057388088)) (node (node (lf 9961593097067841052678) (lf 950357387842568212) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 105565532881048) (lf 101162317971504) (lf 105565532881048) (lf 105565532881048)) (lf 1007691) (lf 3408153)) (node (node (lf 954846693886673028) (lf 882793497022201864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5302181895) (lf 140753461166188) (lf 5302181895) (lf 5302181895)) (lf 1876069) (lf 3391835)) (node (node (lf 106113677910161) (lf 801728704534691860) (lf 106113677910161) (lf 106113677910161)) (lf 61028331806735) (lf 16175194343) (lf 1245208))) (node (node (node (lf 7305658333200028598407) (lf 116558836432926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 167133284139057) (lf 107762877825092) (lf 167133284139057) (lf 167133284139057)) (lf 778329) (lf 17181917428)) (node (node (lf 1187857) (lf 122606552743972) (lf 1187857) (lf 1187857)) (node (lf 21206925370) (lf 140751447654448) (lf 21206925370) (lf 21206925370)) (lf 9224371956932425629850) (lf 3162407)) (node (node (lf 10330573028832560988180) (lf 7674647250169005228040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 99135754527527676485877828) (lf 15369543845) (lf 3260781)) (node (node (lf 160535408844804) (lf 1071938082557001748) (lf 160535408844804) (lf 160535408844804)) (lf 8781650092016033906830) (lf 62129722695729) (lf 123155503644696))) (node (node (node (lf 10268778629) (lf 112162668904506) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579221) (lf 882795691481890852) (lf 31339638579221) (lf 31339638579221)) (lf 1827015) (lf 9445881521099734106334)) (node (node (lf 88520417992841) (lf 14160855088) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581121) (lf 1153049059901898802) (lf 1581121) (lf 1581121)) (lf 1827023) (lf 3211577)) (node (node (lf 6789122479188201341064) (lf 7674485122781442850828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 128107132035209) (lf 15503777959) (lf 3424633)) (node (node (lf 11208532105) (lf 855774099891798052) (lf 11208532105) (lf 11208532105)) (lf 62127843418129) (lf 7986896947) (lf 123157382692916))))) (node (node (node (node (node (lf 155659) (lf 1638472) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 1098968479770247204) (lf 12416491657) (lf 12416491657)) (lf 114912858317001) (lf 16577880243)) (node (node (lf 7379382255801213173892) (lf 113262583201856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825639445) (lf 7674647265562168016932) (lf 3825639445) (lf 3825639445)) (lf 2023575) (lf 17249067249)) (node (node (lf 114909770817677) (lf 1004417078864248894) (lf 114909770817677) (lf 114909770817677)) (node (lf 1441187619047669808) (lf 1153029269094957112) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 936836692819181580) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8560262142083443769480) (lf 13282160193960349040712) (lf 3187075))) (node (node (node (lf 2483200005) (lf 131954281152576) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 104464342564912) (lf 12550758539) (lf 12550758539)) (lf 123709085524113) (lf 1040503)) (node (node (lf 9731940491) (lf 1004392886252634124) (lf 9731940491) (lf 9731940491)) (node (lf 1098979476296204436) (lf 8560172049193664806954) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101272265) (lf 3227913)) (node (node (lf 1220629) (lf 7674476113383164837896) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 1044949470007853136) (lf 125907840344261) (lf 125907840344261)) (lf 876647) (lf 3440973)) (node (node (lf 88521357615247) (lf 1098966279539032078) (lf 88521357615247) (lf 88521357615247)) (lf 114912724082885) (lf 13429734148749317144652) (lf 112159850332176))) (node (node (node (lf 2617368583) (lf 139651802185806) (lf 2617368583) (lf 2617368583)) (node (lf 12819161231) (lf 936849888300892216) (lf 12819161231) (lf 12819161231)) (lf 102762974726248130400632852) (lf 2056435)) (node (node (lf 113809185431687) (lf 14966587440) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959840811) (lf 1098982770468175920) (lf 3959840811) (lf 3959840811)) (lf 1810635) (lf 3408159)) (node (node (lf 1237015) (lf 1098966279136378888) (lf 1237015) (lf 1237015)) (lf 13893165191) (lf 7852630117) (lf 3473761)) (node (node (lf 123708011454617) (lf 140748226986004) (lf 123708011454617) (lf 123708011454617)) (lf 100949364644900102929432590) (lf 16040911055) (lf 113259898847256))) (node (node (node (lf 9740205143286557491204) (lf 112162266251316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1378164161628233746) (lf 1071971071261786192) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 974919) (lf 2089087)) (node (node (lf 44531361898505) (lf 1044957720103157796) (lf 44531361898505) (lf 44531361898505)) (node (lf 69823350956091) (lf 130849266565168) (lf 69823350956091) (lf 69823350956091)) (lf 15101305045) (lf 3162411)) (node (node (lf 101715094462613) (lf 8781505937789120135176) (lf 101715094462613) (lf 101715094462613)) (lf 128106595147973) (lf 7449927719) (lf 3285391)) (node (node (lf 12148056197) (lf 1153019371074240532) (lf 12148056197) (lf 12148056197)) (lf 44535523155985) (lf 141303419363561) (lf 102265185058846)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 882796797167697958) (lf 101166211170440) (lf 101166211170440)) (lf 132505178595529) (lf 7852679221)) (node (node (lf 10403029131) (lf 139651802185806) (lf 10403029131) (lf 10403029131)) (node (lf 7852171285) (lf 9002839860469435924516) (lf 7852171285) (lf 7852171285)) (lf 5973385289) (lf 17248952513)) (node (node (lf 936836693155233932) (lf 127557509677160) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 141300197695649) (lf 1153035866164822072) (lf 141300197695649) (lf 141300197695649)) (lf 141302345441489) (lf 3547567)) (node (node (lf 10671579283) (lf 140748226920460) (lf 10671579283) (lf 10671579283)) (lf 13893214411) (lf 15638241481) (lf 3383707))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 11476967565) (lf 10738303024) (lf 11476967565) (lf 11476967565)) (lf 8265082710607389065360) (lf 7986913385)) (node (node (lf 13758472325) (lf 1004417075643023374) (lf 13758472325) (lf 13758472325)) (node (lf 3825639449) (lf 855781789896425520) (lf 3825639449) (lf 3825639449)) (lf 778333) (lf 3244301)) (node (node (lf 117108257235091) (lf 7674512142180183867400) (lf 117108257235091) (lf 117108257235091)) (node (lf 1026937276964864197) (lf 1071971067906326608) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1892581) (lf 3375445)) (node (node (lf 8191210140627843104918) (lf 140747018207246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 121510062301325) (lf 1957999) (lf 8264952072126085890064))) (node (node (node (lf 10134560903) (lf 98966650126366) (lf 10134560903) (lf 10134560903)) (node (lf 104465014505614) (lf 1098979474886524984) (lf 104465014505614) (lf 104465014505614)) (lf 134704738771093) (lf 17114816747)) (node (node (lf 10671480971) (lf 122608701145156) (lf 10671480971) (lf 10671480971)) (node (lf 855786745484361882) (lf 107759387836464) (lf 855786745484361882) (lf 855786745484361882)) (lf 2056415) (lf 3522847)) (node (node (lf 10268893319) (lf 7231889363602151653384) (lf 10268893319) (lf 10268893319)) (lf 57729259987013) (lf 7852564517) (lf 3162467)) (node (node (lf 1008911880453079192) (lf 7674584206371291693076) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 131405666967695) (lf 62129856946281) (lf 139648178307096))) (node (node (node (lf 9731907719) (lf 7600896326860307644468) (lf 9731907719) (lf 9731907719)) (node (lf 102266662445202) (lf 1071984265401319528) (lf 102266662445202) (lf 102266662445202)) (lf 1777875) (lf 14093884494345342271550)) (node (node (lf 44533509398541) (lf 122606686961702) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953575583) (lf 7674674294856513683506) (lf 12953575583) (lf 12953575583)) (lf 1810645) (lf 3178801)) (node (node (lf 119307817394325) (lf 936823496532164616) (lf 119307817394325) (lf 119307817394325)) (lf 119311039013061) (lf 16577798375) (lf 3457393)) (node (node (lf 19730841639) (lf 1044916484659019796) (lf 19730841639) (lf 19730841639)) (lf 62128917192783) (lf 140753663541480) (lf 116558836432926)))) (node (node (node (node (lf 80273610948740) (lf 112162668904506) (lf 80273610948740) (lf 80273610948740)) (node (lf 127555698196616) (lf 140748629737510) (lf 127555698196616) (lf 127555698196616)) (lf 132505178595473) (lf 16443662517)) (node (node (lf 11476787339) (lf 8265069192104676802624) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 936838889694953508) (lf 134702591025331) (lf 134702591025331)) (lf 794713) (lf 3195139)) (node (node (lf 3422740499) (lf 130856044576876) (lf 3422740499) (lf 3422740499)) (node (lf 140750441873568) (lf 1071957873766793272) (lf 140750441873568) (lf 140750441873568)) (lf 9445746397716005191888) (lf 3293509)) (node (node (lf 12550627467) (lf 7674674273965792755724) (lf 12550627467) (lf 12550627467)) (lf 13893197963) (lf 7315742763) (lf 3506559))) (node (node (node (lf 13221601413) (lf 113263388508236) (lf 13221601413) (lf 13221601413)) (node (lf 11409850508) (lf 828760198708920370) (lf 11409850508) (lf 11409850508)) (lf 696403) (lf 1693418338862825528)) (node (node (lf 43432789794827) (lf 140752454795278) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115288703129) (lf 140749434142768) (lf 106115288703129) (lf 106115288703129)) (lf 680011) (lf 3457297)) (node (node (lf 117110136316053) (lf 801728703729385480) (lf 117110136316053) (lf 117110136316053)) (node (lf 1026937276964839556) (lf 1071984262045859944) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1990887) (lf 3539285)) (node (node (lf 88521357598865) (lf 738678309751390228) (lf 88521357598865) (lf 88521357598865)) (lf 990904631520952460) (lf 140203907735787) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (node (lf 130854635749518) (lf 140750240350270) (lf 130854635749518) (lf 130854635749518)) (lf 8117540287063797563540) (lf 17249034485)) (node (node (lf 13892706439) (lf 130856850292846) (lf 13892706439) (lf 13892706439)) (node (lf 1126002723126591642) (lf 114356457701424) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 2056395) (lf 3260709)) (node (node (lf 13745439023113) (lf 936823494652854280) (lf 13745439023113) (lf 13745439023113)) (lf 44535120437257) (lf 15638241445) (lf 3178861)) (node (node (lf 1351717) (lf 828743699055116308) (lf 1351717) (lf 1351717)) (lf 8191291231262545068174) (lf 62129856913457) (lf 105563317338136))) (node (node (node (lf 13490004103) (lf 9371900851529957670964) (lf 13490004103) (lf 13490004103)) (node (lf 133053390676114) (lf 17181180012) (lf 133053390676114) (lf 133053390676114)) (lf 1777815) (lf 141304358953151)) (node (node (lf 79724190736521) (lf 122608297689136) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 9002866889763781591090) (lf 17114325179) (lf 17114325179)) (lf 1040479) (lf 3162419)) (node (node (lf 101715631349897) (lf 720654015100207116) (lf 101715631349897) (lf 101715631349897)) (lf 128106595131529) (lf 16040911047) (lf 3252619)) (node (node (lf 1892519) (lf 90170691289124) (lf 1892519) (lf 1892519)) (lf 62127843418185) (lf 140753663492304) (lf 1474612)))) (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (node (lf 163834346430474) (lf 936842191719497770) (lf 163834346430474) (lf 163834346430474)) (lf 132506252353741) (lf 16443416757)) (node (node (lf 1155085) (lf 936823494854443016) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1153022670817132582) (lf 134702591025301) (lf 134702591025301)) (lf 729113) (lf 3547567)) (node (node (lf 10403111059) (lf 140753462091886) (lf 10403111059) (lf 10403111059)) (node (lf 42336097181701) (lf 140750239924286) (lf 42336097181701) (lf 42336097181701)) (lf 9445746397715736690848) (lf 3424585)) (node (node (lf 10551960982613777399830) (lf 87970460073998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 59928551661581) (lf 16040943787) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 139651667968076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040419495) (lf 1098976176351641650) (lf 16040419495) (lf 16040419495)) (lf 1744981) (lf 1693417238545760312)) (node (node (lf 87420906365067) (lf 1044951121959649300) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 1071957873766367280) (lf 1531963) (lf 1531963)) (lf 614427) (lf 3424537)) (node (node (lf 954862087250813074) (lf 936836692550746120) (lf 954862087250813074) (lf 954862087250813074)) (lf 13893181639) (lf 7315726437) (lf 3318163)) (node (node (lf 123705863954577) (lf 828750302298963988) (lf 123705863954577) (lf 123705863954577)) (lf 61028197523471) (lf 17114734831) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (node (lf 167133284016144) (lf 1071964474192019524) (lf 167133284016144) (lf 167133284016144)) (lf 729159) (lf 140754267570396)) (node (node (lf 9346855575561) (lf 950357388916310052) (lf 9346855575561) (lf 9346855575561)) (node (lf 21206876212) (lf 127550597431344) (lf 21206876212) (lf 21206876212)) (lf 1810525) (lf 3211559)) (node (node (lf 84628054252196339615170568) (lf 7674674271766769500168) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 99135164195684672269221896) (lf 1099005867796758692) (lf 3309933)) (node (node (lf 1315106070263537668) (lf 6789203541226405904404) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1712209) (lf 62129722499121) (lf 139648178307096))) (node (node (node (lf 10268844169) (lf 113262180548666) (lf 10268844169) (lf 10268844169)) (node (lf 3557187621) (lf 936838887815643172) (lf 3557187621) (lf 3557187621)) (lf 2023647) (lf 9445881521099733975230)) (node (node (lf 114908697059465) (lf 14966161456) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592313) (lf 1071954575231909938) (lf 4362592313) (lf 4362592313)) (lf 2089183) (lf 3178813)) (node (node (lf 7969714099905612644488) (lf 747685508469276684) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3449251)) (node (node (lf 15637733541) (lf 936838893184614436) (lf 15637733541) (lf 15637733541)) (lf 62128917192777) (lf 16577896691) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p20519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25cc025894b0a9e0afc332895105922584180828d0e06076a332c6e70dba087410d85270bf3000c0f842918dce255c025894b001e047449780270dfe1d8413885330bf2180c4b9854f0522077c36a86d70eee1d9c3ad87750096252c148854f12de19942d54761857e012c4a5892f004e08744a882c912c22e2c180870303b11bfe36e894d0a4e07c402386ff12591c0e36a87770e060b6a37fc96f0b2e16544a8824512e11bee25184888d6b00ec34ac45302850b76025827f12950a4e01d8b748097255c02581fb12be0c140ff896d052625444b785970bba14fc5da4219832e065400b404b852625444a6804b041225b42b282190d5a1a543ab895712de177429f85a484330a4c5d5895080970a4c4a8894d0096257c10c896103de1b7434a86ff12ae0c0c16e82c305b51ab636e86e70d4307c42b5c003043d0866025895f129a08640f789570dba1a543778b4b0ad30c1412e4219852625442b58bad0d4208642b446a1852625442b587b08d331e24356456b8096253437486990dbe2e4c3b0456985262ef44a8404b929a159c4b8829312a2012c001808b03da24b436f86990dd22eb4161824d12c1012e4a6856712e2149c1498951043e1ba434c86df03da011c496824d12c2253414989510a4e087c37486990dbe07b402580470dce1a5437d86ef0ad215ac4af82dd12ae228444f830304b60acc24f846d0e721a8435a80f3013e08d25dec21f01161d82439c4f10cbd1ec65d5821e8d2f16644b84525832a0b4a149c9570526257c1828525048a08f45a5894d04ba2d545dd452592ae0a4c4af8305045e249c0f082dd125a0434070825b0dde1a5436e8bbb129a07fc11f8b4b0be21ec2149c95703f608244a6896d0aca0a4c1178927048609144b0892d0602011c07081f10dba1e1c377825a8527078414940098d2e0022149c20912da255c4b885d705260b74117896f0be2249c292895d05822584120892d021a03843d84525841225b44ab85d70a7e0afc29685f904e10a4e292895d05262ef4104896d12ae25c42eb82dd044217c44394bbd841225b40fd894d0aca0b744ab8245125a011c0f886dd0d2a1bfc121896106020b6a3a8c6950dba07ba37cc7770e05149637c820912da07ec4a6856505ba255c132811504c6149429585fb125e00144b9803903e61b74117869512de249c3ab85dd0ea11be60fd894d041225b42b286f90d321b7c0f74bbb83de07b42b3804712e20914496474f8eee1d6a361c4a308b11a7e34f86c28ccb184c1cd8bba8a5b16542b185a50a5a1d5c3c3874e8cbb19742648664977710fc220833712d52ee602b848880b7016c24447158646184c38a87670ee92ede1248960976b169412e87590ca71e2437842dd85ba194c4ae82bf176709e4138826f0c0604744b9828f125d194e3298951058e0b723b0c24d1259194e0f18957045e25bc4938bb312ba0a0413d8283125e257c4b981fb0412194c4a6896d0aca07bc29f85dd0dca16b434ec69d0ec12ece16e82bf04f22ecc08e892f051e2ebc4b94bb385ba0afc5da46e18f0e1b7216ec2dd12ba1b8413d895e8dc30b744ae827905021b844974b978dba1a543ab85a48dc3255c104896d12de17740fd894d0aca07bc36e86950dde2ee234dc69b0dc11d462d3865387360e7c5ba896a8a83165c10e42dd85ba24bc08e803904f22ecc4a88bb7172e257c0fd8209129a25b45d6856516821ba437585f90c06194c34c869b12e61b7c3a8854103e22e4c020892d0a5a005c2cc819712e2093416a4bb984ba0bf449f816d05792e5e16e892f04f22d043018b96976f0b74497811d176b09e41374bb385ba24bc08e8279044209ba5d8c25d16ab1b743c386ee85bb09e44ab8b5512a225bc143828f12be25cc104896d0bba2ebc16489610602097437886990e020b725d7c60304e12d564ab828712be08244b6896f0b2e14fc2ee821d0dce1a543ab8b54975b08745d5c59712dd2ea636f87890dd1045608a8262974f00f42ae8332974b19e43494ba3807a157419a4ba18f0e1b9a5cfc7890df10ee627883b88d6316ac052c0a50ebe1cfc3584b9d8c0609d25cdc75b17331ddc36a4b97851225ca5cac4e7094214625c9c04703e12e463c786c4971f15542c94b8d8c060a643104b8b92960a2c4974b89808a0e22289c09d09b9144627d85130a2219f426b83d48e431dc43904b8789f6129c2138518970b13ec21c84a109112e0e1ba836709112e065c085e10bbe2c425c0cabb0bb62af25bfc59d0b952df624484dd0c0a14ec327862c96f70b5c32ac6550ca614ea5bccb53036a2dde0c88016871315940f94383871211cc1c14b7588a6156419b4b738cee1a4a2cec59d0b3613725b8c4ab03052dbe255818496db1d0c5b5c78b0e610e8e1c683a296d30e5c1ee4b6789fe122433884dc96cb0ae409b818288cb11ac232866a96c7088412a4b618c962d7e11082d496bb13ec20c84e90a2d2d6e325866296b30e3c1d94b578d8a1e3c35d42d189f2063432181a1030f19ac366874b0f2d05f60c3847702f90b3e16884db059d2d562cb85a496a705440c781b496a3154c2c94b4f832606ba257c07f02fd117621b845d095e111a5a6c4f3091a13842844b4b92e225bc2e98956969313cc20284990a192d1e24c8504968b023c04984dc96870b0c10e4b41823a09ca59fc0330161) (ReplayFast.packedGroup 6 0x2fc6343864509251e3e31e87790f1b1e3c27b878d0cd5258627d8960892713fc249497189f606fc4b842c9892e190c17582c892bb12944ae4445886e11125f7c50109d612a40dd851a97db184416e4beb89f6146c28b8be98856072a5f3c46b0c792f9619d836097c707145c34bd98c962f62332c4f90cc9257630f895c97c305240ae4459887213bc22c4bdf810210a40884bd985ee2f625eec2e317b11dbe242817e8e1f18f42d8876f0f011ae638786b88e531e3c3944bdb8ada172a212c68d08492f6627f8bd88dbb10e436e421b8872086a5ecc6870b7e1a023b7c5e308ab1dc43b7432986521152361c43909de187c361495d887213bc4ae4bd789e2198a5eac2eb030f13dc0c34bc5893e2f125e9cbc10c7104c609c8131002d2f462c28360979f13bc3314bcd8d1e0c4a5e5c60d0cb92f2631c828f02b92f1e24b8b4d0c220a425e2c15d0b3218e20c3c187033d1ba625286e8978702045b74bc196d61dea5dfc07900da005a5dec68f062d2eee3088638976f10dc18d84429767170c5ca4bad8d2e1de25d5c33b0e731e3c39c846c972b18a4315853a96eb1ab41834459894a1162212c4fb084a129c28b4b4f8f2a1cb63b8872c969701840b049738c3e13bc32f4971885614724b7c69112c125b6344896189d6146a4aec13708b1253624d894b8b0a18f2282c49507fe1412497cb45002d24b6323865e924f105c1ed477589d2107c28b474b819207523a4c4cb09b6198a367c43916e9199633281490e9a067c38786ce8e6713a421085188e63057438ec7450d7f1dfc35f470389d6192c32f426584ca1e3237ec50105ea2d3a360c49909e60634360819e8def193c326853a8dd713cc1fa85068dd310e427684588dcf10e422c46dd864a115236aca43060a289a366c43908a91b163a5874884df047413746c196ae057235ec5c30b8a14ea249c5bf0cf90b2627b85090e821e3c362878d05910b76249843705b91ab63a4874b0e191a5e3c7878c8d2b13c4330466589321422329c4f905ca06340cf45fd8e6215f63c5871c8a571dfc3994303886e12342238b6d16990b76223815d0e621e2c35e42c9833e11ac33542b38e961b32148c63904d31d243a5878284cb1e3c384426389f62e5210ec02903b9086e276832508ad07c6158849f02c1045e2be857b0911045629c812304e90016164895703e22584148895d05ba00144a6811712da1ba436886d30f0e1e2437386f70de2045413480070436254411f89710bae0c0412e411585ba255c08b896d0dd21b543bb875b0da21e1c37b86e7000a2534164829112ba14ac10e8951047e25c42eb8115125e0b74002894d0606037416489570096252c10e8951047a24b4070892700660244058839b12de056e2a585a6822f0b74002894d022e080c4af411783e225844ab83010b020b74164829112ba1ba436886d30f0e1e2437b86fd04ca045413182b30bfa17ec08b849f0c6a056c2ccc7830ad71d2c360430392ae07c44b0830106050016148895d05921ba436887870dba1bdc0f6800504c50c0e16e83030de61ddc36a86e88607096c4ab42dd85220b744ae42c983e2258414882c112b907c6148895d0096252c0f8894d04760924123895112e224b42cc86eb0eee1b5416441f185222574025894b04fe0c0c4a8804b12961ba40f886d1125a1e1c12686ac8607090c4b8856703de1b743c386d105222574025894b059309fc37442918522253433286d10f0e1b9c36e8bbb03de07b44a885270ad50a4614889610cca1b443c386e704760924123897312a10a46148895f12ae0c0c1648bb30096252c34a8951047e25bc5a5854b04ba194c0ed46958cca1b443c386e70d2e092c34a46978eea25c2329c6530da50b26025894b12ae1994148895f0592258418182bf050a1c0a332c29112be012c4a582850dd10b2615f829112be012c4a582c912a20a1437486d10f0e1b9c34b829112be012c4a5828512a21ba43688787049219944a646f98df21b525c5c95f00960a144a546778cee18b24b9c971125a16662cc808a8dd3012c5c5894a83e3011c37481f10a42149c0ed897301151ba636e86df0f0e1e2436886e903b6148c0454b8b83b6152c4b7476780a61222288c47308ea1442382c7670e09087e08e829b1739022e045821e96eb139c22c4b438a960772191c39f064525ce5d086d0852f0a5c4b5c60304e51c5e39f87168d2f1a5c10e48a186820e1a44fc11d006604ea3d8c3b109b91d862e786fe8a5b173c29646138686005a148c2910c26255c148823f047625c44b087610bae080c4b64695925a022c34a461392a2184c36887870dce1a54045892d0496091c4b889610eeb16645a147618c260c04369865304b91a5610f821b0b320b0c5db897085230a443c386d10c27012c4a5852912e60a5c4b7854b03b607745c580190052047434a896a8a53153c14681da85232534025894b0dba1b9c1488279052a0a5c4978973004e076436a87770eb614a44a886650586184c4b046ad92e2159c2cc86ac8c27012c4a5854f12de165c5de87608a53012c11c804b1296255c01381d90dae1d9c3ba86d50eee1d6c36987890de2153c048896f0ec2090c1228961125a0c04023825b03e2037429385290b56184c1cd8441016200dc4b5476192de25c45a586ff8b2a1692148c94d12ae0a4413782730c06)) (q (ReplayFast.packedGroup 6 0x13e440687bd10261244308812b199a189c16e815f09ca201c5ae880899bb08841674cdb89ae1a0266cc5b10cdd335e4d3830f09d6334a66ac19504e5334e32286609827054c6094cd1819206c2660c4e91981278613f89e0934f269c667c2bb0f79269e40689a719861a4409589c6999b05243f24ccb8c4e204a664c2ef019206ca663c4a7084e0e1a5d5c4f5175533162df85ee99870ad43fb4cc18842147265fc4eb0a3932f613f89b6934f0aec15a813e8fc703944d346af97321aba397c6470c4118ee29b862088bb020c1c1434f892e1f8a0afc437069e1cbc39b8b6b0e721a7c3bd815f06a618ea1a7c43708ba112465e815f0d761a7c39c8785069d32f61a883590e721de431d4cbb896614223f1c491093e1f8a1b5c37906d6122265cc5710ade12223f0c497093e126c3f04cb78cc232d632e86470ab61882653c5530cb932960ed86f905c128fe6528a3e828b05142834ca58506329251fcca7147d2f4e30884e517a5111618d8444996718e4658c2690a0d32be31387de995b189c4484cab893e1cfc35f863d08d60572654c6071681329e13f8a06994b0a344fc4ca385da2d7a650c2210461327e11082d6993b0d645304c9b92ee24a4075899e881f0cfc20783869933187432e4c978d3a169a616c42509d6107c61686948f1b16bc2f741458f1a1d0209fc145001e04fa64ac097002d324e2638516869f0d3c31d4c9189c2141a647c4870369323631386389917162c2c7853a991307d410744bf816a12fc1e24c87816a0672642c7190db5320e0c880d103591e562c2849b0c4e13dc1c6833b0b620f04395872d18ea1e5425c866899030d2c2444bc188862f0431a4c758e7e1c7c236863d06c2051c1548c7498ff11b43c94c7d87260eda63dc7830d8a142263cc73f0c7131de328868498eb017c0c24c738c8a198a638c33f07a931be039814f02fd31b639f871f0f1131ae23a848702fd31a601b833098cf121c0c04c65806e156419a4c638676007260ac4e1091a0fd418d8c1481ab06d4067c0cf01aa005a630cc3b0cc52d662058b5898bf07d402e4c5d80fe05f262dc3c701ca178a62cc31b1645315e2ae833698ab1cb43a34c53829a0612628c3e30039313e2d883c7078a11a425fc4bf0339313618c860d0d99312e24183dc9893135c3314c478e5a1e5433742d1816a0b425e9cbd3088d31161e08b4f0cd1310e35f87149883121c0d74c3f867602d438a871f06c130f623481609877135c1db4c39809a021a617c627185d30de009813a986b1cb43654c3397ee1372618c2af02ba11ac31c4c2f8b6219a2079c0b301e530b626b83b5076600dc19a4c2b87220eca614c4c10cd508b611682d48ed312843b447538eaa1d4a613c6270cd10b3616684dc984b005409d45fd8bfa110a38ac6c90e561c52611c6431843189c3354c1f86760f0a60ec0310661306e1c884dc983303341ec4c17819a04425b6cb6d088530162708611180930562228b6b0e86141a609c151002d304626c83dc981f12642794c0d8ab20cca605c38f07a930261c683c2980f12fc1e14c058a0e2db42234c0382a204925bcc6450d012d962aa83328f131e2431a4b478b0a0d8a352c73f0d4a1e1c18c860d08b51dfe0b086bf0efd249e322867e8f1709a4279478988ce0d723c3c5850c7d1dfe3a284f28efb2e443a084f28d4b1c7c39f858506ba119c31e41298c8a19f200ec38d0781002600e812900ca00243524777805a00c422b477180a212223b4c4e70a2d1c5627a8b468a9b153438a47638a022de2164c18d05910c0e270830285a30bac168476189fa249a10ec55104391d6629f876086471524191450d894a2d920d0c4f9034113ce279850c889310dc22443c389ea0f0a223c437088d110e21b84428a1713cc285466b89ee19aa0cec4f90339068e27c81a28cdb13dc336466989ee19a21e3c4f5078d0f0627a83c0878b13d41e246a78eee1a9a004c78900111c463c487108e031e2438046d38f121b4a3aac7890eb11ade3b886b688db1dfc236473f8efe1df2261c78b09851c963c587248e0f1c1c3b4473d8e0e1d5238cc7070e311aa639f86a88e771e1c3b146b38f0e1aca261c73d098511b639d846c97ab190c0c68bd48a0b13cc282419f89f2067a283c4f30a0d048609082728dbb128c27686dc8cdf13dc337432989de0ca2399c4fb0e6525c6346897092db13fc4b6496f89f625ba5c6c55b17192da627e8b688c1710ec3054125887a049228ec4fb0a39146e27d851a8a3313ec28c451789f6145a22dc43908b5115e21c84569803023c59f43d789fa0f5a28fc4fb0a3d0f6627e83d887ab13f41ea43db89fa0f6a1eec4fd07b91a1627f86848cfb13fc33e468189fe1a020d9c501036506b628081ac835f14040d741b18a0206c233fc4ff0cfd1a0e27f86828e9f129c3a74b5d894e2d725a9c50116a52ffe0a5817e97db027c07a41b58a0206d25a3c19d097e0f0a1d0c38d07411c7624c84f302c21c745a346c182921b02194c4390c360ca23bac12b17d91d3e27d84e908321462389c74f0e2515f627d877481870cec1d1835f0afa1c9205fc0bf0186005a284c4f30a112ff6242838697f70e3c274840907652fe627c8149033d0996132830697ef1924323853a8e3f1dfc38f4bf58d0e2fce3228694884b13ac212497189d625c25eec64517b9) (q (ReplayFast.packedGroup 6 0x1a6a013c1e10472078416d81ef02b6009c13c801f03b21b4437086d30de208cc04881d2885f13fc27d869283a713fc27d81d304b6097c17e85cd085e1a4c48f41d389fa140406e80e501e2074c06d8245047a01040f688f483a713fc27d88b5115e10bc12e82fd116e17ac349402783c2009c11940f789fa140404680f6804f056c0f782db03c209e411c80270da61bc413c81d301ba097c01386d10dc210bc452810311ad074e13c84fd09f6074c12e85cd004e1b44370842f114a24642ee85df122a24341be8432885f173427e84ff0b3e08fc2e582450ac215b421785dd11662e4c479442f91e22e4c458415b84f20b6c0f787550a9e1cec0ad842f0a5209740e9c22105fa0c0418281d28a53174c37f88a2885f0374217825f0ba6228a0e9c4ff0a020bec27d8501119a22740e98904804f08740ec81db0a52009c2a2870083a705dc0e9442f81ba0414217825e8dff13f427d85cd0ba6175c217843306fa24420adc2790a9e056c217825d04be039407888af06020904483442f8bb2174c485415b84f2007c0ec86db0d3a1b6435487170122153c0ad834d0eca10bc37f80dd01f6097c03285d3008622ca37fc279003e076436d869d09fa13ec21885cd0f66152c37f47b3922217b448e442f803e13f4280839b015a0eb4217825f00ca174c02080430f6510be00f84fd09f61404072842f03a2073417e815504ba019c2e980410f67036c459442f91aa233c2a5832082b713f427d8501085e0e6c05684330b9a097417e81d111aa16540ad442f89fa13ec217842d0b9a037412f40f781ee34aa3b2c5450bae158c66481da8de70374058454f8de62e6410e81d903b6007c01385450a9e1c062a5870112211d560f0823883df078411981ef11ee0b6c13c88ff0a96076c36886e1048208ec12188ad11de240c1dec0470d3507be26884cf05c62d7c39d82db04f222a447f854b03b61b4437083bd11de07bc0f68567008e240c12288ac877b09e447f854b03b61b6c34e84fd0a0208fc11e8903115a1d541de885b09fa13fc175888e877b13fc1de88f90eca0bac05a88c7020e1eda3b2c4ff0a0221842ca85b10b491d5613c854b03b61b6c34e86d90d52140442a88c70eaa1d9405a87b28ecb13f443f47558b2a152c27e84fb01ba040c083889b11f2007c02180650ba20ef42d383f511251cee0f082328e03228c460891b1212114c692469b8ace07ca16dc1e105b608ca2dac08d01b50b6e0f088a709fe140447488dd0eca088411282db0b6a0bf418082fb11c116d647488e711ba177412e86f30de21a6c3aa85b50eb223aa2dac245047e22ac46d8521808e0e2216dc2790a02226446d823f047608f447588e1115616542e9830104ba23b437786f10e761c0429085b5077a238c2f682db05d6217a290c5211769226627e84ff113222ac69788eb0ada172c2f388ec9a5f174c2b38d2e9133024427e85010482091447088eb0602174c2b3825d0de61a6c0f98041008a036c07b88989a5f13f427d804716aa037407280e91132238c1be84330bda23b23b2c1e109fe140443088dd11d2229c27e84ff0eca23ac1218245047e238445588db0602011c0f686e10dde096c05a888e8ecb024427e85010b2a174c69788db0ace16cc3b2873b0d361bbc0f9825f0082011c06e80db115534be27e84ff047a22ac44788c3016a0ef43db810711c532462468c909a5b13ec28081d09a57013406d4b9b9736169a694c02303b9349e1b98ba699fb011c2b28b5584be2d540f949df99fa277c1458a8299fb0a0413f89ca99a30bbc6684733895207143994cd1837a33422ddc02b01ee33f21eac5bb068a0f52619c4f1186534961bb855500620cd2691c49509e514b629f852c98db126c2c28c6c9a4300c42aa83770665347e5858ab90bba2c2268eca75146217745374bad8c4e2eb268dc4ef09e20cda68cc34d0b25344634583131a22057a68bc5590cb934562ad829d0c41344e00780b09a2313bc6864d0f892e0fe465941c7838e25ba686c68b19a532c6658863c9a1700540a14d098066050a28dc4e70942146a683c56f0c59103e2c8840e9a0b138c2834d038cae1372680c4e307f2141a375c4e30dd533fe01b8cfd811a02c267dc091016133e601c845a929700e401e84568f1713bc373472d892e0ffc3c5894a8d971b2c39686c909f202d419d846d096e0f0a0aec49f02b912f625e83c099ef12844b74cf58942139c677c6cd19de1b9a679c193039933c637386cd023a33be01d813a99db08841194ceb885216441c34bad8c722eb43344ce9872e005a10dc4a30435339e019803708ad02fe66b80be96ef2fdc33041b183ea093a05fc0bf02a7335c0d981b102a62dda672cb950d05338e06080c5002d2ece03d806f002d1a0633f8bb30d01338624c850899bf020c0884cc98b0e1cf436d4cc3837a332265ec6430289286651182c7143131a626b83b2978b044408583ad085231a24fcc4cb16c11cde23b84850709111e11f821282bf330c5e282bb02be0d3c4068ccf0c221384095844716d61dec39b869f186114e629c8620937b26f41408cbc937b26f414589f8979314243a2873f0d7e2f2266bc18f02a206ba642cc850641300e0c78c02978b057c4074b5d844208d24d3c02b01610f161f1838d07890b763068bc482bf330c15482bb134e0c3c0e08cd70fca) (ReplayFast.packedGroup 6 0x1a4505445d860a28d205bc0b70f790ca661084c1033d02de40386c1016e0ca424b82b11a8a301444284f3122e20fc1ef86dd04360c94306812717c21a7c3c286370b021172602c49705621b0460286931899352e6b48a56980b1d1435f814902c2017c3a08b910852352c60282e3107306245b04329892e20e432582f71ad622145a684f3101a0f7c40883ef06521a14404880b0906302a194c3290b92170c2e288370a76185436e4d6b892e0ac43a2873f0d7e2f8409386c3101a04ac3fb46c385ee192c19484ef09461b9c30686150c72188c35e8684816f201c36080b70d8535a61808a34922f2d3442446c39a8a204a05bc0b7110a2d34406861f0dba202205bc2b1092e1d043a28b910d7e2f8409386c3016e20323fccd43101102de0a482b1092e1afc0b0805f17c20bdc06e8b61182e0624405819d008602dc00446c182921b0440182d9122e194c02f8b911a861d0444287f8907310a434385910bed1b06158814910060b9448b86530d82017c5c881270e821b0c4428b4d1072350e20e8d42979f187c5e74c05829230126b3c05f024e05f209ec033027935960f08cec9ac7242c1184d618f261cfc31a4d5f99c6042a3b3c0570ecd357602680169ab7108c0894d598b0a1f0a6abc2b905fd32ee65d8c2084d706541354d0f892e343a060c0c10215355603e813302f930160ce8161016630126a9c6bb03e1182e30c860a9aa3049c6554d4f85ee204a6a6c2f719b9352e0d180b3022135262a881de9a8f2d141cc432b99ce02c201fc32b0eee339c4a5803e98c70f846314d45892e0ba43138149123a199469ec7411a7a061a6a1c0ad0225239e274840911ce302a6a0c4090a3134fe25485189a7b12d42844cb3892e32ca1e5c3cb091134ee2c2849b0e7e18fc233894c88870fdc22147d3855a0ac43e94c0987c63022221c4e5063616142214ce9857233a2221c49b0885187630e86170a752f062488bc09a731604306863498f3049c1534789894e103428b47358c4e236c5ea879308c631e2221c4430e6a2dac390877b0f1116862d083988d9f12843674d378d1a198269ac35308d921961578864989b0af4528463f8e7e1c7c31f8c4d06b930a6158849f0c4e0ba46144d338b8217c22ccc49f00c216140b085990c6d1c3e1c6870e9a630ba44484b178c3a185c35e491b97221a5c48d46a38c8a1a1c330406980d2011458b86a29a5f0a2c5474d1f9972164a62bc03d18ad0cbe68b832e9a1f189c32182eb0f1d30a631c877917221a5c6148bf89a0b079c1534c178822305a674c1e1054d338608e8274961b174c5864b51842e322c5a84af585022bd2664c28115592d4610b820f0ae62d425b2c37116c9319e08e829504e50b4e08e82d2962f1b840f64b0b957a2c5c2ec8b0a986307d41094c2d816a0f0a588cabd1622175c58b4c19806e0cda207c4a3081d301602f811097ff0f8c6824bd3868e0f72431c62710c52eee20b85c1183123ae15788ea976b08841284b9981ae005a5c0c4d907ad2db60f4823896af0bac6114b55892e14243a2873f0d7e30c2594c3f506362db4283499987b20f7419f84348eeb0abc3ba41458c860fd40a245398a6214e2442c4e319c1218e0a48bd490c30b94442454f8a9e2184431477591d611ac3ba496d92322892454c1490c4e22a448ecb910d2e247248fca2f0a2a2b5a3bac4e50ee922a6158849f0ef21aec31c828f11512476174891b984213045fc426585ce099446d491995721454561491785ca052442f8b5703e124565c88697034213046104911893e0ac431e48ed871a0cec476490f8b12163437b48fd91fa243c2eb8916921b13fc21c84ef0c8a2d12485c0a70156005a484c4a5025e2ffa483cb0716320e7c4cc426b84d60492482c475090e12ba092c14b0249240e23a8c6691ff053c02e48f9818a0d0c62f476f88e61dba47bc34300b92186172886091eb155419b48f389222eea387c43709ca130a2fec6270e1d01ae2fe835c80d301a4000806a8c6f18dc230863e84ef0a9c151860304ed23c60698b6891df053c03a817e91db189c32185b1188923ae24f812b17a523a6173881291cf11cc28c473989ee1a5c39c84b918411116272844490c30b9c43048e39702347a470c68d1859237624b8c048f0f12543c348a38ab2228a191c0250645229625088a4838f12a40e3432989460ca246dc64305ce308246bc64b12e523561ed83d9068e33a237dc4390df5233e02883690695231e0c985010c9613c426e46d5832606b217fc6d505fe0c0451242f185e23442460c2ed062122de25084e70d9905960b28488916b2c9c56a85d3165122ce26d86609163138c68748af85d619ac456c46b033d22ae325866091530ac40ae48a783c20a92452c4e708ad228e22983348b3715b42cd853a913b12a44b6489b89f614040e6466589661304332489980de3222449c5bd0b7214ea447c567008e2d52445c4e3059121e608181d090bf06345fc485b80ca1aa436c485582da073a3dbc023011202840ef47b3844a08ca3b2c8570e03222c17588788dff1a742d245a78b2a169a1dec6e1077910b61a6842c8d5f07d400b469b83ee08422a7c2e905ce2152050c6af0141134626884cf09fe140464f82fa804f0784013809f047114a6463830511910b6e27082c883df011434d41d38da61bc412f415b8082)))) (q (q (ReplayFast.packedGroup 6 0x1d04336cb910d2e19b433784c111591ffe1a288f08ffb07dc10a47fb92fa03ac4d647f9887a10ec13947d78ab20eca0d1c729172202d40d181a108d2301a3dfc14903451e5643287d68df3125c37c46658cca052424b8627123634f23c7c5750c591e1e18d8b468f0b05ac10a477f880a13ca3b7c34909111d7621d862080eb01d45b84737871e0f62399c1f511fd1c361c7840b07691b7620080610efd0b7605a8c4e8437086c36e812705b91a9624b858505b60ffc3a28d510d49034e0698b98897f1c341f884be8e1b11a41e34709871e101c63846c3820e17da360c2b91aa91896308844289f311ec0a7892e888316c4623801c87d313c420e80830dba0c9430a83831856322a17fc6e708b6128c5d3403f807e20120f8c4e1025618445aa41db8dc207ca0e9c54b03b500fe01f81d303e20bfc40883e9088213ac39984a90a320f7c20a881310121e54405444185fe203a1f4c89d101d0bfe28181d3007e07c427c82a9055a110417f869308b90bfe17f849b05b61d045c88c5d024e01fc1f487f7100625740c6880d034230540598809015a042a27cc1f103a600fc24d86251022161439683ff05b6119c3a2873f09f21e1c31fc611101918960f8803f0936110439682db08d6189c3a08b910ca6204c40182ff85fe1fda27cc49b09de129431f444183a62042135c03b114507c61a887bd007e09ac4098149093613e431382e9123a061c3bc86bb097613040f8863c84d7074c01f86250fa61b043fe87bd101e20442c283ff1a461d1465583ff1a461d1439f87870e5a119c2c2849b0e3e0d74220862305ee31dc2d785c9051e348c3a0872904d600743fd46c18d861c243fe86c08e131b0c3fe881a8d87126c38487cd0f7e161436147098936052438485850e5a0ffc2338d230e821d145c8873f0e3e32ac329878706ba049c220881909de1a92384c81d05b21ffa34fc70d0d8a348a312c1d3007e0d44312834d101e1a2428d8cc1065e298432dc80d06362022312c65b0f7a09e4333849b0d3e20442c283ff1a46353c41c86248d3f126c17188110b0a1cb41ff862308ce348c63b87450b5e172439f871f1956202c3c3835d0d3e1104135465b87d2200c3de849b10be2e443a084f307fe204216dc3ff09e5074e0e982ad0fee20fc40781d305b6196c4ae803f05523174093880d182a0c0c404860d0e0f13c45ad42db8cb625740e98707107e204c406880f05b6200a383c68708b9196e0e9835185621ef20e9c1d3107e203a0e9c3510c96074c01f849b17b2196c19488130c4e1fdc5e3880d09de198c30686390df31de448b87828cb70afc03f827912ba0ae46ab8a5112721be410a8a49048e0d645e28a4486a3074c41f870706a21b0440d435183a601fc01f849b03360d4443082fb1276204c2a6835b1a461d0434b88db10050d4603f803f069a13e4322868711b225245f884750c4624141a88a610076228c439865b09de0cc21a8c49b06ae0d641a88d2318ea1d12383c19b05722944343886105f6290a0e9c83f007e126c27c81d30e0e212c69887cb195a052448e81870ef21aec25d84c1122207c60f88c2106a631fa383c7071a8a1ef2383c1d310251be62e685ed0bce291c5268a4b07ea16542d482df0e0a1d7233dc7070dc9074e2e6803f069a0374322868714a228d415e82790d2a074c15f88d7065e298433d8a7306aa0d643848a6a8cf708341048949141200842a881df0df20b7a0e9c68714a20af451a80dd17e2074c2c0867a8e13252410080ff142e33f44d4467b8d0e0fa452b867b0bdd074e13c868714a21734539820d04122524504801f03a60762364c457181a1b9a361c3ff031a0b943128d228d3f0cec69187410e523142312c7410e8a2e4439f8be7033d153631384af0c7a12cc63d44af8c4e1e3a1f4c2e51005061e1588149093613e4313891d05d2061c3bc86bb17f212e431e81f11a6a1b22135c49b04d6348c3a2873f0e3e18f4233862506ba0d84010854c84d70ffc1f48844807f1e1401f40b788ba2942034c12d04d500fe4078807016e00fc24b808100d20ca4409862705a61fdc15683071a86202427185090e821d1434b89150e7e19bc059863d17be175c408432985d2204a169c4970e1101a64ae806905522f0c409880d028e0ba45a6874117221a5c1944069810212ac15c8bc314a212146758692807f02dc3fc82ff018202dc3fc8807007e0bfc24b84ab010201a45e1817d090a052c0a1803b00721cdc1c089fb0b020f7c27987450e7e18dc14687f680d31fe405b8807007e0bfc17b82d300d200cc01c8ca080d302dc3fc880705ee12ac040815501ba24143b78c77095e1a7c49d8069141912be101824b070a00dc08542d38c9612bc0a1811b05a512be255864b095e23bc0a5822c85ff0ae417b82fe845b005c10c822c807f02dc4ae803f01830ab43fb403f816e201c277803f010224243618bc3029e005c48680c08d87201c05b87f917b213bc361803f895604d401f46c3892e020417b8c171022202c1f784f30e8a1cfc361816711f208645b047098e121c3448bc6970d8a32ea3fcc80f100e02dc40187f9110b0b643fb47f981021fe424b84e30a121d045c88653028e0ae45e1486185d2218241fc4eb0d1a10ac28e47fd8d12313205bc0b70f0b13ac5c38806816f02dc40746c185b21ff234fc301126a) (q (ReplayFast.packedGroup 6 0x286e5278285140d0b0651c82c10586286a03cc1c300f205f203ac14f00e91e1e6b387868e27161420185e2864315243898320987b17442ec8a2e97270ae45c9449d893a1c7c35f8c3d06bd169e2e785a68643152401283209253313c07480f11251313e49a80e7133d3136515893f01d6261a625c4f10769311e2aa8b830b2530de33084f10161193e326864f0d7a3392612c00b186d2ede0068c24904b0d04544412b82562092366c5550aa61b325d4c11918092d5621e8b5483db13846594047808e07b20a0c1710281131626a84c50cc5010e02180e500c92e66015843d169f02346ae4a8b891e2eda4e8c4fd08f20f4c26e491d951624720d1c1a3050e0a1414489d091af1a742d5475383da2ea42a045638a7e158c3ac87530b0d1e1e1fb87868a9b125c2a646dd893a1b72399c02917311b2e0cd86ca80d7139403545b78c9e16da246c0730e650c2e271848c86130c2c18445a181f6235a04ec09d0b41211615788448f0f12443c342dd87e60b72476c3e511d91ce6313873885b7125416d475f810633aa334c4eb1a6d0f1e3348b4f078d1c5e18285df04b91c4e38b875f0b55150e2a1839f0646177438985ac97331544642821c8faf34743eb85d30bae29b23ebca2f0b9e28b21a5c34d069519c62e48b98896b0be42e480d9096a2e6433887d69823120c6084c4383c20ae41074c3f8c9622cc6514c3589d6192c69b451d89d6147428b84a9039530b623a8128985713ac3304c218e561e4c25e450787c6138c23084670a0e315400e4be580be16045f24a83892a318c3948a829837072428d4bff8c8630ba594c259060d1b2e28181ce8c1f0fcc24d858506761b2a296c60f0a5912362468b2894730b0451c4a838e822ffa48ec91d15060a2448e4c19993a29ca60bc4a508ad301626a84cf091122ce26588b297fb13bc3664b198292301228bc4eb0a2d2c065b784ab17f92b1658c827b160125361d680b08d971b2c5f2493781c2248a499c933058e24da363c585095d12f619d83eb0b6212f4613456b80c21614201894d0f021e0c390856b0d8d15f6346857c8d07145456244bb89b20eca236c68308da12ec6434c07897611b2526c0b507da0cec0a48c431499301624e8061187d241602d890480d7123c18d83e1067601aa5acc4f116b10a6e301829a97e3023459f4be983862ef2293c0210a4d16de2db85a281870c6c0614141805a05025f0c17502ce122228fc1c50a3d29ee28d8be90ed124be2778cd28613057c184851a8e330eb45b246ab89da2f82033c7190d56019a3c8ca6d06b22972319ca7b14e618cc5284087869a021a13ac60904e91c2e03082b108061614183870b0e3e1afc363c92f149919b6174866c88cb1e44363864308ca194a5f3c2b104c92f8601e8cf897bf1a3c3304bd9982612221e3c33b07da0f1a34fc69f060d244e2e985dd12252f2627888aa8eef073c01f40bf819202fc673877702152f1e0de8310859b0b2c16644b599b612d24b7c1c112dd2f1627784dc978713ac28c4b9380fa060a0cac2cf05aa06544b54aa589e2318246bc3ad19fd149e2a188d681171b845d08b930a4e022a337c6270cdd2546552835912a12e6617c80d90d0a135c26d83dd090a06d25c3c0cf0482335a5b8c08f01612146428831b10a52d5621d8274969705340d64b478cf2094a5a0c98101be24d2591cd4709b92bce1b68051069513e60a584f89527100c2c28ad4832306440d64a8f8c4e35845ab41a383460a3c6974a83851a2a0a545c28312392a260bd81690911287650e8a970a922a4a50ec5510a962c8a274c4e91a8123861fc850a8ee7064c3b948cd983614ea3b9c2f516c1179624a83ff0bca1dcc36282da8faf323c342441f883e1a3427586610cba238426b87d68d931ddc364474b815202bc00b41af835e1d2c0da451f8952147a465c8cd119612224f2c55518310b0616082c714391bb653b8a350ba629e2372c6e505160a3413f89e48dcb1b94140828f15111b964e4828313a117ee071898084cf17ec13346a18dca1bb43504a4d893a2d2a525c5c10be529260c781ac93a729244e9828115152926145827f13cd0a6e14d8b409487175c2ee8b3c88830f9422049eb82360662123c9eb038602040af8b6f02fa052c12380ab02860784188820f047608ca123c9eb03860204085815f16de052c0be831102be091c10781e103c6050a4f5c1c3010224244f5890b029e0aec5e14a0d892e32c24f5c2bb0102070c085890902fa04d467149cb837e2e1a434c62710d10bce1798d1084d3125c2c2850504d218d24d6c43d0872050a4bec1310d9d24be231846906c1247648e8a89050a2bca48ec27b04fe2a3a48bc8d111a6137248ac49709e5241608b8c8091f30bb415e48ef89c60fec28548d9823604ea46bc359064122be0298057091205d415e41a393d60a344e541a187e2068c3a081a08efb1df442f48ad82be0af22a7c8610a9d11162478444914712ac477489d893631d2422c49917911b2e1f98c5a8d5f0474357468387da1b2a061c3e1018512d6625868289630e442d1445f831a1a5c5c88643115d068605a83f1108a13cc25a84b108be068461a8c2c90e7172441c44bf816a0fc4422850b05c61d043428b910e5216bc25f48658802348a422c3f10a16068c3a0483f8b8e0f72398c73109e520e617b8c769033) (ReplayFast.packedGroup 6 0x2042175c2eb0fc929263038c668e1b0bb4386452599e21494677470d82be13bc15a8b5b0c96185438649f98c96328a440c22119ba27e442c41e783ce01f44408bc0891b035c24646af83860c5a134c2690c1a1aba4c2c3f9197912361a3848c90fb21f411c49058b9e2b6244ac949146a03ac4c747d383c6339c11c4795974e08e209cc1e1054a0a9c08e8139019e2f1205fc1bd05de330c05f8cd08eef07dc11f892e8ecb183463c44f5894a13d20b2c7d30f2900b601681648e2b138c6244321873e0c8224ec49d0e890fc61f888948d9309342f8463181b21ea22a7c1cf14ad02fe2658477017d123e0cd87768187123c06144f582d61b22236c54f0ec902d619d83ed09ea127c0a480b5149a241438a863108d9260e24d8bd082b3056449a4939944e2614075893a90d724e4435898292f30bac40146c789361b1a061c4e50185248649a8a2906b228b244bc0e901de24822d6c0ed12f116a60d481ce87cf0f9c1fd889682a3054452445238b52148c2d641f38b2a07ca5d8c103134d2e3e1928b8e8bf315942fc4435869a10d23b8c5d3114d013e02787708a432ec429044bb899612ea5f5c4c918752f6626b8c4a8f6305340da42b787561ec2052c0a5056d2f1e3238ca70b35193e121864e8d9b13b43664bbb8a022f625dccc1303692d8601a803d076d2d6606d8bb900a6036a453cbb103dd22761a6833290e3038467e48618b2e325c350473d86e22e9a2c3c5650b0e1cf43504065800601923f9c80511d2200a3c3c4cb09920be4620867e8ec32eec06685c10ec2131c2398bea89831fac3f4831b0fdd061e26081868f0b1fcc2c287e8822b045426e470190c21c022ccc11d1a1115ae3c38444813302640b9432b88720caa235c56b08d6166225ec2ef178d0f1e08c8cee86c3161424d84030c4e0f1c610833b097a1c7c0728360896f189c2d88785067612da3c2c62709ee1614610833b113906be0a8818f035d1c361108c5a8e131d245b046af80fe310c15c88a7178233a4357812d044621c233dc7b30c3916ce2788b590e121c34632866283e7159c0f9867b0b65164e0b6878486d70dac2c94c2b815a356a28ec68d082614725a0c3eb097b161425e4b198c8a1a24615476b85d23364220879708d20acc0cf44bd8b62178c3b587290d2e12f24a6cc351021158e2e785628c7700dc4a645a78a5e18ea15bc53f0b4d01e615b807892c31a244b045458a8a34a238cc0370e3113e624084f88e170964385446585d61192482c3ed163113a627d874f09d2241249bcc9b1682039449b46138c260e1a195cb450655124e314849291af235c36d4c75879a122260fc38d183d24be37b86848d031a1c497464f8c9e1a02638cbf70cd131865fb8bd698bb12542844c1f87c2307a5dfcbbf1abd316e1678cd505a9233632a88cc98930f8c1e28c550a15306e09781248a3f10ac28f41e9844201a415c8870826704cc0f482a29497104c5254be981b22d4a5e6c0ad15492f1612a825704461aba5e0c1331a0901b60a7806d03092d7e2048c0a8e6f036439b419383260bd45af4b93995212225b6c13317252b0e5a9827295170be443accd710e9279e322868493670be412b43af87520ebc26e49998b1a17da456c5f10a2a17ba44cc90b1abd220669c821690ff0e542d1485990b22d6a43eccfb046521ee0a7818480f304cc03c48778bba298a438c1e11132358a1c5c38b13311dfe1778bcc878f16c41e344b985de0c42230c4970971117e22f87410efe118c2308bd490df21dc11a486b81d62892434c4f11a19217615c81e710b9219e0578b6c90bb01f41074859971a08ca356c3ad047112e63bf86ad165112de25c84b71889214e0e48cf690a3131c6244801882e34ca095c12b0f811f861fa8d228eeb12940b886c88d8717fc316406b80d60aec5f4408b83860aec62e406b811601ac347865d116608cc32588ab178a0b5a045c06b04661a3c11a877510de19742ad80f917ee2f7c27784df0d86082408385f30b0206f40e4860d015a0bf42e680dd03c216440ff8baf027e022c42782f10fc21704433885310d621a431a8bc10ef2214422f8800909f09ec14389e68eeb01ac119868f0cba156c18b815f041221b41a7431588e611d42bf42618c960b5a045caa3158626cc54f826101161bba035c22100d50c4e2728a8a80d701ac34782f106260b8c18a884f0cba22b4436861b0eea08241a747758d1e197430d886d0ee9213e347865d1932185c14e87758472041c44985f2862701ac0af806b05521a3c32e8c1b10da186c1898581069f224c2f74313901e1534409406b8d1e0c4c18b81c9037a090c11285f30bde041c2118429082e329c035886d0b1214ea035c68f0626090c2f782390d1e1604178865d0c1a07841a7887f10f62204035887c869f0d3c3ba87d1951e204a3bac84f0fa221643ba885c90df041c361856d0be521b627786470c2a197a435c86d10de01ac435485390a621c24ebc6f919191c3e27a870e93ab316c4ea89d698b727546644bc589de2e324eac28704f6275243bc10d048a17ca0b9c439178905960b989ad02c9002e009800b028521d6067815290a7214c43b82c910e900360068d0a989f05ac016813a985b03c407287fa949f172c3eb4a398b8a18ac41c4961985a258250dc0151a2503460688b6893f7286c146828913f5))) (q (ReplayFast.packedGroup 6 0x24a451589a501ca24fa06fc0df0096107c073449d8292127c6038bf881cf039c49543e983c608e21ceca2b145e0e74514400581be001407383e91255077615e821681bf037c0ee44638a7616342f8445f87b60f642398c92888b086416b44378b121ff220fc3e9185a012a1f4cc2d112d09a62b6826887bb0f742ec85df16790f7659985d3166909f61ee83e9157a2acc13e89da87d30fa41ff827d13ba173c4ec43ff9576173c55f43e9956a173c55843dd87ba174c2ee89f115f609f458943dd96220f7413e89ef0bae27ca1eecaf90bae2bfa1e5c16b03a90e2e0b38175022d0c5e15e817104250c461ac835512bd039e07480e31249037e07380de83bb1fec07885ac814302840ee430f89fa0f2a186c471090205fa070ca2b130e03844d2430987fa2042179c3f907de20da178c12f002d0bbe24c877c85db2de45e38ca70b3e2e5433f42eb803e076206fcc2d0ff6037c4c942dd95d22b6c2ed8ae2827304e442183eb106104e61ff83ef105902fe60981ac80f304e403c85dd017d0b4629a839118650b161218bb885432fdc331429999ce08da0abcd170c3622da061c3e10636139421b80c307461c8c3938bab0a56055c22241918322005a13bc4eb0cc5077e00f885b03bd09a62cf853a848f15540f8423184f2068c48e811d0276068c0b189fa832f065c1448285152104565aa8114844f08f4085421b892e0ba44eb41f1899231a20f3c6870bed072610f8ce10c12198a0e1c3f518b106f62e38b5e832f2a341468b02828b01844328401093901e603c80be827304e456a8adf0ba22b8209cc1390bb617545734139920a2b5a05fc8b50bb2177c59b40798bae1784597406d80da0384074899680db26c4077897a80d704e4035807900da203a03cc139017e0724348831680db01b403c8197027202fc25e88130fca25e433287bc80db01e403681970c8a1a2c4b9880d1a220b8c1798b4d0e822e443de87e510be200a03cc139038612e4036895d101a138409c80bf0d5e1a2c66581c306220b8c03c8247092e065c0de81e7028a07c43f389850fd5051640e883d028a20ca0f8c4e1092e07c43a087430e8a1a5c5b5871f16ae20542b5881683e31414680882a83cf257405684f1047208d45d18223179a0edc5df82990542136409241bd80da257440684e1027202fc357868b1996091c4268269106901b603687f6832f065c325806d179e1fda0cbc2ed1101022e0cb822704c101b609c806d037a12e2036c08b00da20440f881e704ee0bac11841e780da022c40881f10c4e079c3de880d199a0abc10d830f0fce25e433241f18116189c03681f10f7a0abc396880684ef1ef415786650f0a09dc3f441f18116189c036827902720c240f3880d09460fa43de82af03e21834458880883e313bc325865f061a14920f3c1f10f79022e178881280db04e40458127017e091c03f81c303ce2034252812f026a01b444c41e783ce237213bc3ff095d08c64bc87e683cf20441ff8806839b2ebc4968270838f277c142828704f627220e0c41f094215f20dcc4ef16ed04f626a84cf19722fda09cc765038e04e40e087e48273203c0e680bf03721dfc40882ef0eca079c3d087bd05e6204c27b8b4910061d043a186430d2e308c5ff8c27101616bc06c83dd04ae09545a981e303ee0894118861d027209dc406813d007610dc2708aa5058a0e2c26142318fee07c41578bc5101907363b281b90399071e0dc81c704620bc422f869105a2052416e42d189d61e6c65787d50fbe2f5416887db0f121f642318a4b1021118e231858517962a3a22fc8831122218c3ee42dd9026332c5ea8802846306e43b281e793f230fc3488cf2838f066c0dc87650a0607320dcc1b9038e203a0dcc76503721f940f38c3f05e2200c24b8231101a21b4526865d0c1a186c44985ef0b021f42118c4e10592204a0f3c1e70eca06e43f241e78d1e20443d084050eca0c3434581c7017e117c32589f90442204c24b891519961d043a28b910e521cfc16e880b091a08640f381e3032a1fdc11887071802068a257c627092e283425984ae8ecb1d9405f831105de1f923c6c28315591d963b286910f191d9605f8bbd102202fc46087a105e2117e401880f08be204a189c3130eca30523c6c0bf062d09be48e826f03451c364278af513d91a96039887a890b0a9c08e82a487bb0f7424283470ec50f765b483dd09b22ee225cc0bf09710c2605f88c08577194410c82d4856b11cc242818482bf2adc1638aa0817f0ad40af80bf02be0ad4429880f05760c24187c2f11012204c44587e485770ad405682bb08461a94615830f10dd1a9615a80ad040e08e215dc15f09da0ad443483e905760ad405f815e85770ad40af885305760aa4184870d101e204435288068e1b1f2c3e68d590f9e343c3dd43098e1a200a15ac2b50e1a057c15d83090942200c3de8d1112de204c66587e5199a2f5215ac80f175a0ad4154849902be1a3c27786810cba2f7c409860d0c361e325d6c2b5175a0aec3e54bad8d1e197430682a902be0aec277861b092e1a8c5ef87cf0f1b19045fb8bad0b121e3215ac70d0552333c0af82b5178b204427781550f42200c24f880f0d4a2d2440387410e8a128c34b873f17a21f9417988130c8630bc64682ef178a202a5e8c2f114992f163068be919dd29363d0881308be) (q (ReplayFast.packedGroup 6 0x1ac1a888048baf1ca439084550c1d0b1e55582c715f9145e0358804896b036425a42ef8c1a09da172c2e505dd12d633884b50b92304222ec68917e5030e0618b1c83ab01ac0ea43fb8d12145a017c02b005e08e21f9c06b10460fcc41343f182ba2dea1f3c06b10f10b4e45c828b11850a7611f823284e701ac1f383fb07e106f61a281bc8437052c139405b829e016a0d0c14b025a060a060c80f10260304035819b03a211746a580b70602086c3fb829d109607a40d082bf05f5086e035819b03a20c0405b845d05b20b4c0f481a18cba183410d87ad103e068442385c119da0c1e10485ee85a7206c32e88ab0c9622cc277822119da2e3416b429d80d6066c0e880b7060e1974306829d0e6a33b440d40c180d6123c17482d30336030418283079796086a0f4c06b03361a4c40986af03a21b2c17482d31022066c06083050a9a17842eb8819122903060358ac9060e0bec0f480c08d5f01ac40982e905a62044349803f08ba2ca43d0451d8a3a2b1a259c5a7096604d2127c1f7049d0b7616e8b2b0bba2cc2350c16f0b26058c08b469197ee1a5209cc139102116ce5f0813e87ab0e3c1ea85b70b651a3e34789cd05022a12347c28b13c11a2e2ca88d68c9b2e544f342c385861d4a249c64d092511462c6890f08a111ee2a58b9b03a501a6034847a8cff16fc2f9426b869a09aa33ec55302b905664dd815914490a9648e82a48ccb129467384f88cbf31543f045658a7e165c2b286ff0d4119660158b4e8c9f17fc3104631848a090c0d945fb8bde173c40845f58bbe28d22e7c5cf16762ce42e98ae48143008c05042698bee17cc4cc82688b9f290c57585cf0bba2bb229bc5370a66318225ec15d0979176e09184dc8bb313ac5bb459b82da05c449c40bd8aa6166a05dc0bb000602f22eac8fd122623ec2e789008b6f185430d853a8b5b315c3a78ba28afb04d425286a48ad713f463a453189321cc2293ca9d1362265c5848ab911c621c2292c16d113d0bc62f888108523125c43282ad05210b1612282c4826b04d4178451380fe269a23cc11b1a1111465ca868487f3053417d436b8fe20fe43f542af855a0abc3e04303855a2012012c0250a920e7c358417582ea278c1458a8682eb0a0413f89ce81ab304c06a40e3812e023411b407980f2204204dc09b0a25003622886870d120a7c32284ff01c604fc006817102ce05d40b6829b1a9a11e41198239006634244d68a8b0236149c1818213047e149459f83af01ce1f5c3d543038a7213fc30681270aa632e468f8b9506d6337c07387b50606203a293c29f0a7208f41a483170aa62e5223cc451053e038c09f829b1a9a05b40ba816702e214e4005800d0d0e1964344864509fe1834093855b08f207ec01c8b9502862a2c244811b09ba149c117852b13a2036c05683988a57094c5d2824e8a4f08d41a4810b126e1ed43d183030f5e0b643dc4349848209144f340e388a2196414f84ff0872186c22786150fa60af40b88167025e0d240fd8527046a08941118b9501c5149e14f82bd025e186c30a86bd08721a1c34484ff045e24341288253002e2dcc457434989fe08cc11c8091044a005c5ca853b03ea0d24457805c88a30a7c32282bd02da0a6c34a8d4d0cc211443c3800d0a72149c29581e50472149459f452b972a193c0944527853e19143308451001a0af40b687870536353411a8033186e14963fb880505b200fc3f343dd87ba2bac57685d115b9147e5f586948a3b0a0c557451b8a362a441418a848a370a3413f8af68a0b259c2b1896485130a243c644f796b60722272c38b09651346413882107ca208a264c22504691316346865c89870be45dc44c181a6235225ec1c705470a8c3fb43e787ce20ea25cc6f70b6e2e5433e44b3869223fa152c2a50fed07b631381ec895f12bc45e828b11bd12be140827f1175127e2cf8232893b090c119447b80e6005a23cc43908763452232c1e1087610e40f286210989117e21c875c884b0fe420287a6883f019c242811d123a1fda153c29519c1019e15381a30fed00861ac85270042019a188c35b06222c1206bc34701ae0f5a209c47b08f210f420f43a188e611dc02e435387c60e82197c4e311c109be242826e85a314c416842fd80d61342159c0291a91062e15c8bc082bb180c29d415797ba1fca061c30115b9012602480c30d1a10ac3b4851f05fa07044b88425065e1fac3f484c1164a0f843b087ec8187012434681c10f4e1e743138bef0f32127c15884250f4a055c3da832f11d60c6c3cf8b070d1a10943d281c10f4e0c6c0ae8413018505760e087a7164a0f843d4863108bd030e3d480c3013e197414e823882af13ac346851b02ae2ddc2de8589115901260ae804903361a3421587690a3e1f240e087c505fa109419787c306362c941f087610f8d0576024819b0f3230d43d18643031a119416c879f03821e9c17e895d0a3a1ed438787a880931a3461488630c1a012438187a28093189c174891b0ef224442c082b102921aec0ae84af00be0bf4346819b02aa29ec27b842b0bea16bc33787930f2e0acc24e87bf17f20ce402483530316331c004882e895f0524174891b1aa5117e2e0845e87d302bc1f4441f80ba005a071c53b0ede005a036c06d132226ac0718ab881d3013464a40e181c203a44bb80ef133d03a607485fa81cf) (ReplayFast.packedGroup 6 0x11b42cd87a080e3315c4ae803d0aba346c5d38293069a11940288135012a08240fd8167049e08bc0538cff00e2243427b865d0cc62d6c3d08789035211b4267864717ee0d045f0878f0a0a1fdc28e828301ca2682127c10b012e08d204cc42f02e5025662b813505262e9c251805116de120412782730216025404c427396de314c15a86490c8a192c3238c8b07f211b45808273198e10a4349863284e724e43d0424f98ae2e9c0288b6f026a00f42ae8d1b052608bc0538cff0cca24345ad808597ee0fe4127405180a209cc0428ba684e701440188273010a3032139c051010a09ca199ca95051a2caa139c28f00a23074277877508b213d42be4051806209cc028836906610a3e111823280a309cc018887d09de01441398031010601bc1998c0d0f2a242c2998b5b02061fdc20f8a3f054e0a3a028c27300620f1c6068c1d10fa08cc3aa806f012225f402843c784e600c41b4c08310f908c648e823117250a1e1e382fe84e72e9c04183cd174e00c42ae8d1b1a4e315c1e58273050e195c3b481d4850f226c251832a84e72e9c1e58c570c3e081c3d083cd06d2128c018855d1a36349c2d689a70b762dc404983d7050e195c19589170a5209ca1e5c3cd174e0da4018855d1a36349c62b8d210cba198c17f84cf0c8a2fdc1e585ad081a15d42f88692881b128c37d811903c233ba1e5c3cb1436078467a43cd974e020c5d383690062157468d8d2718ae34841e68207081a187c0b2440d8f42238c036876110210fee1a78810879b128c33182ff17ee078409d8207023230140b2857511c60bc2076c935189a03b44c043838b120d3a1adc6170cb90d564a8835506b6253a1becaa9154e0d5c4a943098706201c184837d0a7e255a1bec35506b62552184c3830612201a0d4cb4705f506960d281a8838b1a340e2430995aa25641ab8acc8353069c0d48762838b161440841bb838220420c0c5c907f614444b0417993ce1a4a0b5c7a106122044212883a829313bc40640ff881a201a07bc1c50f41038e25c8ac8809b1d3c0e084fb09421b3468f402f805e03fc106820b06fa30e411c823301c6196407b8b99044a08841208245009a21d469583cd029227ac0968bf1075e00b432286051a0d05260a58181120612a40a489e70d2611b452b41498b120522026c20b047203dc01780e901fe0df461c814b087a0834111822502f205ac65c804d0293163425e841e809b03fc0178c390c7601344d3814917f606ec2da414981fe10cc06c83e6816b05240aa848f0f421b7405a82b10e45065e3478293032d1e361a188ff05790c1e18380b68f13251c3f18a328f0f07842c4867a895712ac40346bd83d608ca2fac6bd12d1178660c894884d328d453585e114e5096e2b8856d07b5014611c80ad046602445d8810504d2204412d863104d208e405685bb046602445d880510be918c65328a670ba628aa12dc269102208e40568105046602445d880ab01ba09e431885f514ca27fc51585dd14c6348452c82b30da61bc4106825b060a291a2fac233047202440568bb104d200fa1ceca6b0bea29da1b5c61d0cb909a6119823901222ecc119823906d61e1c2f38105041a09a430b848486d708e405687871a4217341b585bb020a08cc0488bb101ba123c66f8bb3040a201c0a887eb0fe20e741fa8a67134a223c5084787847202b4082823301222ec405585f10f0e18c660986308f0f08e4082836b091e17c42e680ad0b7608cc0488bb101ba1e1c4d28a63145633f411f8a108f0f1fc411c80ad0fd60f8c40087ec86d708e405682330122144a01fc811007e0daa3c2c591100d01a603e80688eef08ec3bb41f38ba607ca2c3c77f042914fe565835915a90f96645860517050e161c2880685e70bcc41d83e51085106e20d8806844f165429f8b97171104e629f8586821f27dc146828b04fe28cc4dd829b1445038608780e10f41042e08581388323089c11e8139926e1e82038c011011a0642028c151014e0414015890b182601c402881ad170204e2268c429100d06460a8819087df1c8c1f584d107de201c3a786ca8b5b098c2d645058a0a258a144c28915811dfe0f082bc80ef01dc403477d96ea303a19fc33f100d0bbe17786348edf0bd466e44a7894e201a3b2c245046d0c461888b088ec317c42d4c245046901ae03585a887f301ac1fc42af80d60aba181c06b060514ae035852a801b01ac00644d180d613420eec06b03b90c5e0358316879701ac1e5475d80d621523a9c06b1a59055e03581568a9f01ac2a7448f80d6123a236c06b08d9059603581648e6b01ac3f9470180d61c020d7c06b035d04ae035812a8e6301ac5d2442f80d610ba393c06b16e5074603581d0839f01ac0e741cb80d6072a15ec06b05791c8e03588868e1f01ac410470380d61f0237fc06b10511a4e03586928def01ac42b42fb80d60bea365c06b11111af658d835716390a3e35e8a07051e26da35ec28d05162712290c06b0256270c4cd89bb0a4226e2040c081100d0a1e528828714120a143fb42878d7a0a1c3fb46bd938e30945db8039002e0474520827b0fed1aee1c188068d63131c26b86608d5f021440346838e9e201a25cc683144d124e11285b6825316fc09486a3198a124c31584c7194e14ec11284b88d13194417b82210e76316a01fc06b007d19c60f082168bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x12020a0c22f008e1ecc110824504822e1c21a807914a62044228846c808f024446888d301ce011c0158279045e27fc146827f05160a145348a3b1382291c08e8a49002e0504227804e808f269451580e7045e27fc53281d30da21b4c37086f1096e011c50844b78402081452384a30ad112b6626811280f7044c041807b11391206110848104b9128e2ef88768927173411085bd100619ec3fb813f05b21482134c2690bee2042247c78510211206401823313fe299418082d90a96294c0e986db0d3a16942ca824314cd04e62cb8138886b18c461e8a310bbe29d2077c923126a044c077893e81db03b4089443381221bca073c0e7022110c60c8823488570ddc40842c185820b3c4014429867e0cac1b3442786d201441b64425894e037c28c4423871e03721ebc4a707ad10860f087b2883f2e543bb441d82fa12221edc33f06560f6a20cc37916c9105e1bf86ba882b0dfc40844118b822042207c0ad189510362ac8334880f066424443ff895602040bf41ad8e92053406481ac87d7020408843e597ea20421ebc1470a310f3660980170332317a1e5c085022603240e743c7833e0c9422b439986da23d41b340dd867e0f5a043c0dd010d0e1e06e8434869b03741a6438181ba10c206dc0dd01b5074606e81d083ab03740ea41cb81ba072a089c1130f41044608887a086830d043d0432b86561e821bfc4d10f41020e04187a0810302043d040ad815a1e821bdc4230f410de621087a086ef105c3d04375882a1e8207dc0fb0f41040608087a0820f041c3d040f981f21e82188c42b0f41042608487a0820b04143d0407b80f61e82066c0cd0f41032606487a0837f06fc3d0406f80de1e82062c0c50f41031e06387a08197032c3d040a7814e1e82055c0ab0f41040e08187a0836f06dc3d040fd81fa1e820b5c3110d7500fe01f816a86e705c427241398bba04e21a9c4e306a502f630080bc852b0a5429243718b8e1ffa1a6c34d08650dbe1a684ac866b0d3419a4331869a0cc21b6c387100d0da61bf880686cf0e044034365880e201a1a2c371100d0d0e1b98806864b0c944034341883a201a195c411100d0c9e1ba880685ff0db440342ef86ce201a15ac365100d020e0418806852f162c4034293864e201a143c58f100d09ce1bc8806849f0ddc403422b86de201a10dc37b100d067e251880683330d0c403417d8682201a0b9c3eb096d05a61a2883e82c7201c4e587a0828f201c21387a08243189c19d858509363084622873f0c820bba03fc07f0f4104362788c7281bf106440340598d0e2042008c05900221dfa058c24f146101660088c57174e128c01e855d1a36119402c85810e7a0d9c05886150c3e16442c581ff0a762fdc0dc842f01be08bc0868489024213642d186751a0d048601e8ba700b202c42c881ff0b16315c30a855d0a76187c0dc80df045e346c00885810e7a0434232842f0b3a094462b8ba709460d9c232842f0cee122208fc95b01e22bba086c465085e15745fb8b45045e14ec306803d028e304c0b2810d032a0b8c0908b7b0312136431b85a30ef216bc33c8b910d2e067c33787f4821b11942178b45007a0594609848718ae2e9c251810d0b3a21fc1298b5901f216b401f8a46821b00f4609811f0331037e62b80b1174e01642ae858b0c2a132429d40b180b200f42ae8d1b174e162c15040758bbe174455f40598aba315c02c81b900a21ff202cc55d18ae004403a86150c3e01640b288e305e2023e449881080b3014403a821518ae187c2ae803d1a362e9c008846506ca02c402c816501bd01662bc85eb0b6e10bc2cf859d0df608d4047811f00b2005a06fc657021a128c40886690852075446480de8163187c05886810cea0594408810d96220ffc2e985dd1625037e3d081d5065621aa058c2150af61b0a03ac55d007a346c02880750cc62fdc2bd821480eb00f462b8ba70aba346c00880748127037c042c10d0f4101d62518663099e2fdc1a086fb03c20a1a008c051007a119462b8ba70aba346c00882ff0c2a25742518085030601d4240814b0436005c04982350cca195c38687f68127026c115865717ee322c10a85790bf50216042803d18ae2e9c2ae8d1b0946024c23e84cf0cc210bc3af87528127014401e855d08ca315c5d38d1b00220bfc042820903f6024c05882350c2a05a42cf878f02c505a6028803d0aba119462b8ba71a36004417f8085041207ec04980b102d201e41b28a890d8614d42fd82350946195c04d85150d26103c3af839902e607440d281a711ed01e62f88078816308d466980b109fe167c33a8163904a16da058c1630925024e049808d01f202c20b1c3410c5615fa049c22f02d207ec17f820911ee024c00a81630b6e06e450d810717c614ac2dc85f082c7128c45081070161024e251801712162dc4049875302e6195c5fb8341180a15d42fd408580a200f462b8ba70aba346c00884a305fe228c484817f02fa0a5c00b808b00e208bc0538cff0cca24340424071846a32540854011807a157468d8ba708ca0a4c008866302c6133c32483e500e1059e01e855d1a36119433184cf00e31a845fb401198ae04bc149895d007a157468d8ba70946014403880110d4a08240fd878d0c2616840b38662849f2514075898c82cf04bc25186a512ba1e34322864b046a02565c382411abe) (ReplayFast.packedGroup 6 0x9409c41598382075411489328273098440182330ab618344088585027213ec1d78657027a0b1a09cc1d5143211ac12c8702824708d40568c25010d00e6119802501be0d0420d8039033e0c945fe855b02462f243488803052e060c3fb86af040e07f4562815f055e2c545518139153d048e0cf832517fa1854119855b09e20f1c14c84390d2610bc091819f064a2ff432b84f1078e10e4357812f030616dc25883910cea0edc0ac874a830705f414b8384824710bc0ea813b11b20b0408c82d10e4e107429d40398836037c08a803904e612ac20d834101be0094119855b0b4e2fdc34a881103aa0b0404cc7310fad00e620d80df004a00e45e48d4d0d2500e606f841b0466026401c81150ab61cbc09184ff08be050c08d83af046904ae08c8142824708cc06f841b022a156c39786930d29045608681948133106c06f8099022a043434941158466078c29c82330ab6106c06f80990d262e5432b88030836037c1a080990d2620441b28233004a0f7c2788235075a1fdc08a8209040e0e1416c81990d962034391874b09c212fc60186f6822b275412c86cb101a237409584f9030502661198cb50d290096278802501322f240e483c704e202645e48b55004a106c1b2860301df1a542678bf3116613c431085a70aa62dfc2fd4099804a09c404c819f171a03bc1194099813208cc07782708133009413884f1013204541db83251719045613884f1074e07345c6409984e2195c012841b0752045404c8b8c804b09c40128115824625aa012c271004a192c5d7402584e200941d68b5d175d009614d8695004a09c4301811509e20a2c21c861b08ae10bc10f835711990a2e138828b060e087a145c29b0fee204434a8271085e14e42d38b8d0b0a19f419088bf0516239214dc0250ff20dec3fb8271022a0a6c5c68239075e166428081d105a50a6e27881cd8536115a012c2710c0604542378471039a195c1658621094a0d3c009800f02460ebc168853b06ae0dec0ea808700490d5e3498a39175d0d3e4b58270864717ac1e7834c859709c40e6865708e211bc2ad82330642048c1658b9c86430ebc11c41cd89e22f240e642cd88361a4a08ac11504e314dc3838270822b04545d7422980c20b643814115822a10e4114829b114908a627d84f1075a0e9c1668234822b2e3427d84f104660c841c8864904520452190c233081211740e085a70cfa172c11c81c1102213ec27883a90baa173c16686570bb62e72183c29b193d0b0e4558802811700544b5808a8533252c14c4035806a1bca15dc2b90d5e19c2099c18b0c0604ca0f7c68d03dd0a3e1478016850b1a34408427f820608e213dc2f7100509a630f897d10a2035a090c5b10241099e17b82ba80df06fc0648151022201bc00b424d864a22da116cc1316a61d8c03b83cc83df3264638858906b632641a741db8442200a0ecc68d062232fa0cac6930cb9060e3578182832335944014159829e101a094c773100503c60568b5c81d71a1c09440b18c961c241108d6503290296179801881472d8c40140978802210a00dc17d06d9001e01b822c8007042c00185a91461000e49a8981003600040768003047228bc0f081e3041207fc5128a0b008a07bc36f86e3173e1a6438886a900c605540ac80970146001c09f813b087e04741918a23145209ec13384531465025e1cd839f0e7a28a2001c0030b5e1f5c4084003800203b41bd837f146a17b411c892103ca078c44e400181da000411c8431000602c404b80a5145e282c2e688950bda089c51640a58b9a03ac4c5897f0ee20c1c2f680f0812f025c44a8811000602c411c800101da042c11a87d7014a07944c08a2f0b2a1a4c0ec8d190ade06420ecc345064228a204bc23903c6079444a8811004a000c0588431000203b41ef810b046a1f5c0528097118a282c4c0891f03b201142b38595002228a41cf85490b56076c3ab41d989f6239c06f8d190ae215bc5dd876701b5029607585d31315009607680250006029411a84750216225434981918482279a052c23903c6079400180b10862000407685cd112a17b405284ab094a0cd43c8892101d625fc078c227131102960768239112a10c42f68586804b143c44a40038b52042a000c2391292250c11a893501da042c00082450bda02c42e988108003250c11a89351246078c0f280ed1282177440885eb032202c44988025087e158c3ac85430eae24f4370889d07120e6c0008003014900962ca85630eb20cd43ab893d0dc217e401240ef84422eba076c01901de03b4078811283af170426041418106044a070c269073a20444cc8785028228240708a7680f72274055807a828328d400c820b03c62524078835702262984056889c81c309a41ce88110f0a16244cc8a350032075c11c80e114c20d5c10e89490da60834378871714a1038601b81b90669008e38783e10e45006601180190465008e5158019143e299401181fd0416284453184a30ac9008e00c8a1f0046039c49f824d0496294c50880450585008e51581e114ce10d403c87f70412082c0ff8a471716284418288a68033006401180e1095a09140234023803227fc4c380e1095a1d9411e802314ce284436885670ea1008e011854503b2298c142820d148d011e1058078803328ac532822f13fe050400c8b430da61bc40238245086a)) (q (ReplayFast.packedGroup 6 0x8401684af09ba01dc026409983aa26f203bc45d001608e405480ad07d21fdc01282bd137a07440bb81a5034e300c1e6848d0699013601c8657001608e41d484f1085e1fdc012802d095e13741f480a900420aa4306869301be143c28a81c50c6e1de434b82bd00aa31bc10c402d89e2009401c800b04720fa405483a9004210bc32b89ad09ba11e446c844f0cca05c40b6800d0d260134109838b0d8613a2010c42f0cae1fdc0e389ad09ba11e408d88d9026a15f46278c88801700e430687f700160d041bd88110b0a0084181863680430084005837907be1fdc016834080c308945ca8348805b1e0c362849b09e6059c365400b8072002c103820b004208bc2788061076e0e441c784d9099a147c63e81e308ca156c3fb8025005a0abc03b80df038a021c612815e80ef01dc04c841a805b01cc00b8125025e169c3108af30bfe00b204cc7f7010e0abc0ea8c2500b901de1a6869304361abc17f8077172a045c244801702320f1a005c021045e13c403083b70722136428f8c7d03c600e42ad81950016037c20d84ab030614ec34985ff0692042c26181d0801713c4010822f00c20edc1c7851f027207141a686a30b021fdc0ca8391099a119401c855b0c1a0f7c00081d1029a0264350816f0015026660b83030132059e16c81da8273008411780610a3e00e41ef81390fee18340d4400b8b6e14ec00581668353126c18186370352076a0cac04102731454000406183c6008411784650072156c3fb860d004a0f7c18c83a70272065419a844b093607240e08409102216146368793039a07b415786370f021c841b1835d00c20cec3e341ed88ba01c428a8bc900a907363fb820b040e0c0c0af41c983c608bc232860d0392081c0e681d5055e01720e6c20703c6119403981cd060601720e6c4f103a214040d28d030e19072624d804100e20c0c0e888c7100606a431c8637199616141f241a98f061b1427982d90d95065606f822b064a0ad41a1804100e20744280814d0c9e1222038cc6f02fe052c0384139874e119401c855b09e2114c13586b501be106c11582b50232046c09c8b670d25059e2ff81458696122209cc72f0d2900e65eb86410e0e200c086803903820de406f8409012b20443fb805785b2048a01cc65d021a00e4166404183aa000201cc65d021a00e41bd869280731fdc086802509e200e4372891d0d5a197434985ed0abe0a840fb831680730084111853709e207941508bd7099e008426a87490e0e07dc4288b61045e2a9419a83190fee19743208803021a00941ef849b0d26102c44985ed062a1b9c16c86cb0dfe1c8c313833b00720aa410381450e06306c09a8167012a0dca01cc43700be0d7c38d86970e6a19aa010c02507be13c4119803900420104383810d10a21d244018b6103ca04e419a8aa501521fdc02b81598936035616c86cb101a1bfc27082c911ba189c65e86f7024e0b8c60180d480af2f5c320865d021a070420481c51022048c12c82ad00ae082414441238dfe0d84391405795c60a0c55840418466156c01080390a72169c5fb86950082070422e84090a2a204468c8a4e808308cc01c855b004208d42d38bf70d2a04e401287f7008204fc0ea82af05820174104820700ae056447c880280831fdc119855b0042169c31085ff08be010409c860d00720f7c27881230d4603ce18180f2824708cc0f184f117ee13e43fb86950272008401c8025102210bc3498d19069a0ebc244830f0ad611e41a3868504fa11143a581fb031e06a208bc7f7027e07540b2805c808313c41198039004201042ad860d0b4e2fdc01080390d2a143c1b7847108de009411a83af0fee11e408b88110b0a0c0c0af817b13860a0451e41178d2a143c1ef830309e21a8c09c80f399960264148880e81331b2c40681ed0dfd0156401873505b2308c37f40418ab6169c68c85ed196d00861198025004212842528041089e1fdc1578055027208240ea805c80ab008402087f700720094252844f055e1284119813903aa0174103805480bb28dc14089be80ab1284252844b0272075416085e100aa015e04c881080ab1284252844b027207542f086570466078c2f581590962200c2db844503f20c52020c021094a128401c8233004a13c4383810d0cba1aac40186930fee0dec11a83ad08b630940438158804300840ca8bfc804313c421c80390466156c091823501520eb422b813500e6053c08b8041004217b468c842f197101060fa81348043008421c82330ab6048c01c84f1046a02a41d68457026a01cc08b8657029e04e430683df042a017425982a9068e16dc25885af0bd620442c28d3b0c6e1cac3b687810e261c8412c860f0e45008621c82330ab6048c012803909e208d405483ad08ae04d40398117029e04e402b805500422e143b3832305fa0942010c4f10466048c01c823501520eb422b813500e6015410a82a90b2610e42ad8615022e195c020809f093604e430686230c721e0435b80210b6e18b433a84b0804305541ef839b0ac215d43eb81c901e600843c88a0f044e297a0e4ca1314b62884536854910c1045e0a786950d22133c09e8117096617ec2ba8766824713c409c812308ae06561d6823482bf27a41408af0827302b411a4123804a13c414c88d904c2200c09d81190fee00e4091843902b208d43fb82af0072) (q (ReplayFast.packedGroup 6 0x4411c80d3023e00443d9809704660eac110824100f20f64106804f00cf112c2268066809f0c94018843905f602b427f8b95009e1d2c043814b1972051204bc03101a6047c44e85bb010610cc12940078022034c04b8007047604ba073c1d101cd046601087f6812f00dc0188237047a0012003c00701a6047c00887b303ee07d429d843b024a03bc1198223002e01e410181390232046c09d82b7076211c427d847f08fa025c465413b802e047419b819702621fda09cc06702ba1a3c15140858106021209acd1b0dcd04ae0698078824b034c08f8bf6800f034c08f80110f660b8c00381f7024a1cd432a8192800f07dc17180d3023e00443d9853b024a07d42368221059e19541368007046d04965ca892e823f155403c411784f208c40d140d3823e034a072ca27127603944d140d3822e0d0c0088345042604941bf881101a608ca092c01101a9045e008805b023e0356083823880b70044356801100b601b601b823880b701b40978125022e0354008811f066210e45b283df06320ddc11c809f0b420414109823b02a604ac252830d18d6242402d80168257203c48a87430e4a04ac05a87bc82571fac3f684e3074501b609780d5002220442c2812b026a0e1c44e8b650a7a156411c8105042608ec5168a0114aa29c4180806c826b04ac06a80f1022904be0088232825700c401b80d500221ab40858387019a10b2086c69301e2043208bc117024b004408f80a70471045e08b801119d9045e08b811f80221ab406b4117807609ac00880ef075a1c640828331113a085c29982a7186204c451f87f681df004411c40d5802203bc40886ad00a2035c11c82330156106408380d481e71c0437b40f18ab2103444e861f001503be00881c10622035e11c8233006e10ca06ac21301a708fc3eb401b852e006a05ec041079502660e780188127033404940978a0213340e880ad076900460f0800b0021025630e8bd680ef073c07040758956129c0e7406d851a329202ec6bb06aa0df2023c047012500b63b78802800b0014042400d894e128419a400b801a00b400585890b7a01e2016c00d0382002c278802d17ae21443a482a117b207c4207832d0aba15540548293046601e4699803d858a00e602b81d1003100b6005802d00720ee462583910b6e103401e823880730034005805d00f216e4005805d015e02a4056802d09e200340e085b7081a12ec35187f71a66015c01c8803175e056201cc5f70cae01e4110877319da216401c82d7059e11140e884790d92092403983a118dd0176057802d001a002c2a98bf70d2a179c036867d0b6e017419a84bb193d01b611284b080bb200c006855317ee1a542f381c1005a126c05780a9015a13c435187f7001619f42db83d5066a12ec06a805787da025a016c00d0f0a003400580790b7216dc01680af015200340e0800b00f2015c119823f048a090c109822d0d5e0f9c2494057805a02bc056800d001617dc32b81c109e2119411780390d5e12ac27c86bb06da0eac23e819909ba1d2c23c818f03a205fa01ccb8d0fee0abc09f81d500ba0b0410386c901cd00b600687f7001608e43b080930106081c35782af00d9003601287f71022002c006810d17ae19740f88693005a06f463082930aba15542c28403066500b60058bd7021a197434981f10c821c1c40180250fee2044278802d05b20fcc09182dd049a18fa016c8110aaa0a8402b8296801b1fdc181860d004a1fdc408800b09e200e41d9838f072201d42c086370ef21e0c34b86c5012a00b410482330442200c16c872307e62ffc37f800d00ed02562a9856d17b616dc0ae845d1a9a200c16c83f3101a3244365407589e20ecc1c9838f09760fa4306881100f2238c2d7804d0d76081c357823304420b1440181cb05b20fbc00c404d8b0a2a4c31b82590ef21e042eb8722807300e41f48517001601e4408855908be00943fb84f104b20b64401864b179208845ae842f0756137410c80d715260c942d388591a9a14e42e540398ab20fa401287f70016013410482330f660884401807505b2082401287f71022002c01c826b080601de5d78174807308242ac845f004a1fdc0058325052e0bbc3108bf702ba00e42ff869502ea10bc2d940758ada091468c815d08460b641f985cb001a05d2026c5810ab2117c18c860d004a1fdc408800b005a02f42b686951a322e3c2178327049e0bbc29c86210c6e05742ff877b09122dac09589d5023e20342488281089100b65858075005900e6408840507e62d7c365402d961a2ae2012c7f701e2200c010c2d90a2d002e3fb802509e2002c01081c106f61ab401c802d182e0262016c039001600841f4802d0bda0dec20d804d184a021c0ee404d847202a409a8073186100e60108039038213c4351837b08361fdc30683df01e500b601081c109e21a8c1bd841b0fee00e430683df0d2a191c079861b070606e2010c00b0fee00e401283df004222cc5e4869517e6200c4e9802d04d6126c5f580ad015202bc0268409012a113c03b409581aa1fda03bc6b10c3606e40b485c701a617ec08c813c809b2fcc34a864117920254401402d8042009400587f713a61a5432384d500720d9407783250c36113c0dc8beb052e05f40c180af0bf61abc09d85751751008621780390cae002c3fb802509e208e41f480a90752) (ReplayFast.packedGroup 6 0x72c212809700ed015e210800a80ab002c02a856d00ae108430e405789e200bc331824718c10156017800b007a13c400283b30722214430e81e104f2009414b8403143a015412c8ca51532174c54b4055805e287400582790736015c56b8ad914fe165446b821c807b06ec01780070152002c433802500aa01e40cc80d9019e187404a8bf70e9207c435e803d0525015600581e10f660314005802f012a091c5fb402f801609e4017806100ce021c02a82b903c21ecc0ba81a280ab034c012839b03aa298452e80ed08f6165452f402f80aa00bc00580df163202bc0c8406780c2002c0f08233004a0e6c3d9819102ea068c0a282b903aa282450189fd01da148c120823b140a1d5c4ce83bd13e90186017802504b2145a02ac00b03c2015411983a9004a049420487b300ce14bc0b4806f00c2025a043c02f001609e4012839b0e66087436886d70db61b4c37087050d3a1bc4043812504b20b82043c025010e0f9458c81c8810f00bc00581e1046600941cd8191015e0724043852304ba090c0768301163d02be005802503ae096437f86430245021e02a800b03c21ecc05780d3004a0e6c0e4852302ea068c15c81d50f22250c53a8201010e056c50a4057959e29f456881d30a961a2a017c51700160644012802f03460ae402b840901be075c58c81d911d21c2a02bc00b005e068c0c883df00ae069c1f2814501c5068e00581e10f66034c34d861d0abe3182071c2a904ca1a7c4254057801607843d9802500ce1a6c15c81d50fae28d42e28096805f002c0f087b301c605d4033829700aa0ea40128057005e05a40e44175818a03bc1b540e38b02002c02a819103c21ecc1198027015e02a41ef80250812037c0eb8b190346038c106802f040a095c171870b03b212a40ba8073002e10f42428cb90c3907663e78b410f8d038e24d88e90e16038c11d8c430f9e1f1c1a885fc80cf173403340418082200a079c2bf01e504562e6811482f317340bc41d783de20420e6c5cd070d07262e6834c838f173421641c183b220420dec1d7102106c62e68380835f0afc13a408b8116200a058c0b1100506a62e68d18834f106c40841a5882e20420d1c5cd17b506666998810832f1e1c408403f8b9a00fa0cac5cd03d103ae075881083270fc4401406980d2200a0c7c6891005060e33f881082fb13144084175857e0fe2024c049102105be5ad880282cf064c401415f96ba200a0aec94d10050566334881082af079c408415390e6200a0a2c811057e055a0a0c2bf0e6904fe6768802827b1734623413b8b9a1cc209cc839100504d62e68b5082631bf4401412b8daa200a092c40b102104763258802821b194440140ef8bda2042076c5eb102103a62f4881081cf179c40840db8b7e204206cc5b91021033e2de8810818b162440840bd8be62042056c58d1021029616a8802812f1734349408d85ea200a036c2bf05f5015e02b802500da0d32037c5c702d203640e886ec80db01541d4800b03c2359411987b300ce14bc0b48573048203640308693188611b42a740678016187408a40578b1a16242f6869080ab1d540054053841608e2027c0cf0799009601280ad0ea90106110826705ee06c201dc1cf028100e6255808106cd00de2538366800f03bc1dc400581a6047c00887b3000a1934069811f02560044003803700da0cdc19a829718c100de0088037066e0cd414b867b001500de008806c800f00443d980d3023e04ac01d8007001e00dc44e800c806f03c4192403181e2003614b85b6800f04ac00380110f66034c08f800504a2095c5da80310076112c2c08223006e13ec006806d002d00de306820f0552095c12886370ef21a5c01b80cf192a130402880c500720c9201bc453006e013c020885d00aa1fda027c3cb10ba1fdc5ce87350d1d00ee003801101a600141288257176a04ac018820f0446013c01d86cf0f160c9c2528053006e02f2029c0cf192a13040e78057018900ee01d80cf192a1304062805304c60144192805780ae0062029c16d039501460678c95018a07443798000809f0044069811f000e00141288257176a04ac0188223001e013c028889d064e04d2028c6cf002613b437386e908e606bc0e78c0b01da036c056404f802604c408e87f70e6a146a018c031049e083407480f1090a09bc3fb400d8872014c3b38cb9172a1b0a002c0050a02001c069811f00221ecc027821301de00dc028823301520ec41d582411826104c033800d0b12118c00587870a6d0036408811f1a3232e41ee800d0219019e6098501064e006c17783cd031e2df2028c04f01de00dc008821301a6047c44e878500a2094c064808d0de5014640882f904461bcc1ee806f0d25013e0278051087200c428080d3023e00443d982330e6e088c609812b041a019c65c88cf0a762eec2ff86070549013e0698096800b001c069811f000a013c04bcd2500f1013e008823304820884069821301de083c4f28037015a0cd407380a50d05001600380d30022013c1078097046608841208005015a039c13180a5814a072a04bc011009e083c10980d3023e1ecc04b82210482001406b8037022222740cf82970a7602940e784e70ed20bec15e8b950ce6186430582950dcd029640182b90231025e109811f046e094c01b808d113a1bcc3c280f9019a204413180a4809f)))) (q (q (ReplayFast.packedGroup 6 0x1c1cc40a9800e23d201fc007007e0012051c005000e0bca04fc19500090276003865a812f001c2894095865e0012048c9830009023e3638004811b2d04002408782e6001203dc76b000901e6230800480df04f4002406b82760012033c0070139018e16d800480c31894002405d8882001202dcd3b00090166221800480af04d4002405591da0012028c72d000901362c1800480932d24002404584b2001201ec5dd000900ee1fb8004806b0ff40024033880a0012017c585000900b62f180048057025c0024025800a0ff4009400b936a06ac06140058a2e002c4078007000a05740ac8285004a08cc11c8223001e1bcc01981d70fee06bc4e9402582b2191c0be82850ab6176406283fa802b001c11980350469002e0038015055a1fdc15480050bde2024477874316d60784005831312ba203200ac007000a03ac00a87790f061a5c36288ef111a1be446d82e30161005624b80eb002a1604665863c802b009400a860d03c21fdc30882d9029205ba012c0150c1a04fc00380050a0603ac0a08749047208cc04886f30056084c11d823d01ca07443d881d4802b125c0758ccb0c71003e0038015001e1bca005c48f0575001600580590a2e001405b80250016081c11c8105041a055a012c025091e002c012841502ad00960058667005a00bc01d8011004a084a01dc00b005a001402c8a60805f001428b802f127a28a41828a61148a039c1018a5d14be00ec507402f800e016c2aa811301562272012c00500b600941258110805b0c64002802d003200bc01e804501d203bc53c40458bc203b4537403d863216041ac85e101da2512017c0050632002c0178581008900be002802d00320c640058667005e00f4022c0590bc100f6002851701de29dc51a80b70406285c01dc04503e500be4a480ef128100b6002800b07be01640704025800e047c03d400b8016001401281c11095009600585170092203a009c0071011002e0038809000a002c2158013022200641fa808280270334005c80b0016145c11c823503c222140ed400b802602cc01283e3071a0eec2718517000a027c0058415020a1f8419d87410e861ca439283c107460e942d7831d063e1654016802f00a21eea017c697092a140c05a87f5005e236c17180a2805f333439c402d89c60f8c0028025002602cc05580a7017e1d2430685ef199632ca009c3e3000a004c016402587c6138c00280250166004c20a80810226027c285801307c6138c3a087430e521c9460483a306720c6401c402587c60e342718517000a00bc24a87e106761d043a187450e521a5c392873f0782009401e83a3074a0c6c01d810500aa01340a6812b11b6204a02ac005005e00941f187e10e821d0c39284e3007a0e8c1c683a50076041419d87290782165418f831d00260554028c0b9000a16943ad869d0d4e1bd4031825f1269013600287f50fde242425280ab014e005c0a7818502fe0aa409b87f70c4e18f42968c8c807b001404f803b80fe042a012c495004900be002841507d500b620a8018804b1f843a2871f0e821ca41fa801318c602cc2d7811117ca01e2011c0810075004e32f8c1e80170f8c00c400580460644002802306b60092002c00b01ce001414280128017002c016802f05e20a74109402f81aa00b60f08022804b002c0118025005a023c35e81eb088d00b6012802300f2009e0838754804b008c0f080c5015a1ecc29d4013891e002c01680a7015603e42c08023004a004c0138c43000e126c0e78c130ec60b8c17c85ef199618f43bc87830d2e1b14611888d0dd6212a013c0130046009c0e78c130ec608ec39d4027825a065c6744025805a029c055801703ea002c01680f90156029c0128107037a126c01180270826310c05681e10f6608cc0178183017a050412185f4805f001c2f781cf0b02039c5fb825713660b8c0358ccb164618f426f87790f061a5c3628c2300ad009606785710ae615bc0128252805b1d540114025800e014400b8413074223fc5dd81ce804700bc08c8025005a059c3048022805f001c3fb81b701ee00bc16c80eb0e1e1bfc37b888b0d9500be01e80f7001600bc3fb81db009a145c156815f027e041c0088ccb0612017403c81a50b5e036424d830100aa137c277806111e62032030c7790f061a5c362866f00af14244254055800e0c0424d804d199604fc00887f7055a05bc30685b70c72097c3bc86ef0d2e2e843378541111a212c0e18848807b1fdc181858101ee06dc3fb805501d600f202ac02f03b6057c09f80f903fe155c12980d901ce19744598192809b036c0c78629027100f616c80f30dfe1534365402f8232033c0af8107018a01e2012c15d039d008e064802d011a2b0a005c1030212002c02980788017001c13f81fd040e082c208800b010601fc08180fd021207843fb816505b2008c293400b8206057a003c4f1001600bc012800710ce02a401e805500f201343a481e104660a7416282110426045402b842502ee072a02bc03d009a0094017800b00aa078432e811504f2100c0e28a9316562c9c54a82590a8e3292026c057005e015403c85af007a13c400580250c1a2c5c30e85c70af215dc03083b30d62025c033804d055207841084067894e0da2030c02f00aa01e40058b17007a001c054886709e2009407881e10466127412282bb045a) (q (ReplayFast.packedGroup 6 0xb6407803100ce00041958c5d0e862dac3a0808d019a016c01087f712ba0ae4016405b83b609ec12a40538312014a003c067000e12a4047805a800f001c58c806700ea0dd402d80f71016021e043881280b7001c00d8b1900b501d600d8b1900ce13ac000851901ee016e3e787c7006602da003cb1900ce13ac2538091028e0f5c07b87cf0f8e189c003807500b6063419c808303b604bc1b3409181fe0002047c3750001023606c85168017002c28b408b8efa145a042c2e50a2d020604f851680fb030428b4013920e004a03dc353002501e6189801280eb004c03d851680e71c5400940719a96145a037c507002501861e2801280bb2a0c009405b80ba004a02ccc5100250156185801280970154009401d803a004a023c8a90a2d00fe60a80128077194c28b40398636004a01bc3a5002500ce1c680128063138c00940238562145a00dc03b0025003e1558516801b0b9c28b400785d2145a000c5170002004c0078007037e003401d80cd005e006c0158b2d194e01ca00dc4b5000f001c3f2401189de12944ae87f70026145c01d82ad00b5003e0098059001b033406e86b1001a033406e84c702c60f6c2e4802a801b033406e8395072e134c263833f09fa00341eb80f7001e129c0418085006e02ac00880cf006209a43fb82bd022d003606683db067e02142e4802b0035001e00980070076008c033801901ee0604409851705d217bc03887bc800f008c0038067067e129c041836d085202ac00880a9178603e41ed80dd093e135c00682768047001c033819b00460cfc01f801b810602ac03b84ab007200cc023801b0aaa06e201fc33f0336012c058804700ea00fc04c404b80ce020c055802b0c8a0cfc0cd84fd050e0a5c0258099003212ac01c803301f2346c21c83db0cea1994244404b80ce02ac322833f033613f401f81cf01f200e401983db1a3610e4332867500dd008e0098067000e02ac01d819b0132008c15c87f700c2006440680790eba13bc0788c168047004c01d80190026019c00380a7033600ec04c809701f201f40f28011009601cc011407d842e083c03e855300e501f6428829d07b101e6009875d0572116440680610fed001e003823880e7096c0574071830e023a003c011000d008e28b8309060a05aa003c00700ce024c0098517005e00ec105820715aa0c1458440078046019c0cd8075000d008e00980670336044c00c803b0046129c5e14069818e2f4a033c0010a2d01960408c5280bf025400940598076006202bc927090e22cc0da4053821a076c13d80a4808f12ac357804586da034c1c24035817e0062019c4ab01590096321808e800b15440024015829a06dc0984007810610a2002c0890141000e03280a08003014c3fb800109d6000c16c82c28007014c3fb800305b20472001c00300a61fdc000803309d600140228663000e0b640454007800e1fdc25484fb0172005411c81e5171a117c31085ff004a275410482070612145403840258286052c08d848909ba019c1e883d30792011a001c0530fee00041568005000e00cc2758013006a13ec0228439116e229432b8025046a026c00189190af9000e002816d02e2014c3fb8033008a0b6404580b90005014e0008b1903c2001415c8001006612a402981a119120a3a029c00503c2257400980450d5e00bc24d87b300a6183430e80591092189c046863510821de41b8869711b601a2029c00500e6078415c8033090a0a3a019c1e3000a01f43d980330fee0ae40c5813300ad00ce0f182d9027d00965a280b8800b1ef40008005008a2c640c88be71025003e25380ff01a9001602280010562009415e896c800300040ea880f0066001424584ab094a05ec279874316d6003c15687f7005b0784048400f80020754255802f101e00cc022807905c60122002c00f000207540e8880f0066011448a87430e9a1d1c5b586b908aa02f415482ad0fee00142c0802d013a017c5f68052813b16bc0a68b6d03c214340548add005602441b3848305f20312048c01306262032002c00103aa07440a680bd055a1fdc5b681e10552203c01989150e8a1c7c0078091000a0db4286802f016a02745904005806624543a686b90e8a1c7c24b804500be1abc07a802f000a0d8c1cf801281230ce410b805f01221aba05ec80f0066003c00081d5008a01e417180490b0200bc35786bb000f00440034049922a1d1c22a87450e7e125c016863d0c6e16bc311860d018a1972007c0c3017a0cfc00081d101a6075425586af070a1604022880f0066053448a874708aa00b42d780d1002a01243fb82ad001d01260f08b6d017208e2007c80f008a00cc2c089150026138c3a38455005a16bc03c8a0d05c6188c66580c505d9000640780330032030c02480bd067e0114357848d146a0004015800f0b9223c400b86c103c6043c3fb40d98b5e1724336881281af067c2db8bfc8093203c0198019017a011451a8049096a00aa024c7bd101e00cc00c80c3017a011402487450d7e0ac424c833f0032034c512877d05c61f9466682e5065205840ed85c902a6017c128847504060e1206ac33f016100162f28004800f001c06b40cf800e2792062c1790009030e00381cd000902fe0028007038d02f60028007036102e600386f2816f048400240b5800e0cc2058c007084d02be0d48004815b) (ReplayFast.packedGroup 4 0x4011880f01160b8c0248581005e008404180150c1a18bc00d89e70b5e005c405401b88ea120c0224017800e0044000802301160b8c024802f010601342c0805f0e821ca4018805900e60ce4234833d0166011438e884503be1d2423b87f7036a07840e789f6802b001c40780010046022c1718049005e008402f87410e5200c4659862308ce202c4f385af003900061ef80010145000e322800301920be402b4003800e004401181cf00ee294451a80d30efe0af45308a0904f225cc15985510052203436c80390d52020c4a480030086263c07d89a880230554003c7bd000e019c00884eb01ee2c6469f83751016019c07b84eb07ae12a4043401180221f940338014802300b4008814d00ce06dc00d80cb19062d2c0a881b30996136426d806700fe042c055801700d6198200bc06700d2005a00dc01b00ce06dc01a4011805a1fc4031874500221fbc01f8055024e18346748118805b04643f28067095606dc0a6806507fe0a7c0d6402186560002003c007005a1ef440780a30102019c03f805f0e862dac3a08729172201042d7880b006600ec1e180b300b600843fb895d101a0ae40f08c430ce2108403c8233050e107a01dc469077e00ec029819c8083202c02c806108d202cc01d804103b6078c119402d800e1ef40168081101d))) (q (ReplayFast.packedGroup 3 0x2ec16f8043009601444254009800600ac3fb81e1000a01f4069802700e22824530855105661b4436b86b30e0a0b7c03680c902a226a405d87b70776263c05f80a701560414027400595ba28d454080d30202041c56989af000a2652001c0670002000c407800705f209ec04287e48007001c0008003004600240628623101e00c450680510b02020c00d40098012203c2d7805d0b92202a004c0070b5e000401180210012203c0188a0d00de202a004c80f000e005401e80010046001c02f87430e4a1d043948031004216bc405803300b201cc03d85c30b8a00dc234833d01120c6406b871d0a6200244064015800e) (q (ReplayFast.packedGroup 2 0xc0338001000e008c0b18129001a0092001c4eb0003001c008800504f20af400780030056019c0008b0f01a629440838012800b019c00080070022000c01587f700460784002807d001201dc00c8b0f1536002c00a8975041a020c0178b2c802b001c0018ccb0046007c17586d10dae1b6435987050d52) (ReplayFast.packedGroup 0 0x440980030fca001c431804703221fda000cb190001000e0008b191026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20519 : (runProg 6 (evenMask 217) (s20519,get4 s20519 0) p20519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h30 h64 h78 h84 h87 h88 h91 h118 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4141 u14 14) u27 27) u78 78) u91 91)
  have u81 := (R (R (R (R Z4142 u14 14) u27 27) u78 78) u91 91)
  have u33 := (R (R (R (R Z4143 u14 14) u27 27) u78 78) u91 91)
  have u97 := (R (R (R (R Z4144 u14 14) u27 27) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z5090 u14 14) u22 22) u27 27) u78 78) u91 91)
  have u60 := (R (R (R (R (R Z5135 u14 14) u27 27) u78 78) u91 91) u124 124)
  have good : Claims4 f s20519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5126 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1023 84),(R Z7302 u16 16),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2067,(R u113 Z2924 113)⟩,⟨⟨Z185,(R (R Z5657 u27 27) u91 91),Z185,Z185⟩,⟨(R u30 Z1313 30),(R (R Z7433 u64 64) u88 88),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2237 107),Z3261⟩,⟨⟨Z388,(R Z6482 u88 88),Z388,Z388⟩,⟨(R u30 Z1627 30),(R (R Z7729 u64 64) u118 118),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3599⟩,⟨⟨Z614,(R (R Z6920 u16 16) u88 88),Z614,Z614⟩,Z1885,Z2628,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5149 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R Z7327 u16 16),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,Z2090,(R Z2996 u124 124)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z6007,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1353,(R (R Z7577 u64 64) u88 88),Z1353,Z1353⟩,(R u107 Z2269 107),Z3341⟩,⟨⟨(R u65 Z446 65),Z6713,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1754 u33 33),Z7818,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2490 49),Z3656⟩,⟨⟨(R Z748 u16 16),(R Z7057 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1964,(R u113 Z2726 113),(R (R (R (R Z4756 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5172 u14 14) u78 78),Z88,Z88⟩,⟨(R u87 Z1188 87),(R (R Z7352 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2175,Z3105⟩,⟨⟨(R u87 Z329 87),(R Z6220 u118 118),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1467 30),(R Z7650 u88 88),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2311 45),Z3437⟩,⟨⟨Z509,(R Z6774 u16 16),Z509,Z509⟩,(R u107 Z1818 107),(R u49 Z2524 49),Z3758⟩,⟨⟨Z813,(R Z7182 u16 16),Z813,Z813⟩,Z2017,(R u87 Z2823 87),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5257 u27 27) u91 91),Z159,Z159⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z7382 u16 16) u64 64),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,(R u43 Z2213 43),(R u126 (R (R Z3208 u94 94) u118 118) 126)⟩,⟨⟨Z356,Z6320,Z356,Z356⟩,⟨(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62),(R Z7679 u88 88),(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1545 u14 14) u22 22) 30) u62 62)⟩,(R u45 Z2330 45),Z3501⟩,⟨⟨(R Z590 u16 16),Z6857,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1862,Z2575,Z3817⟩,⟨⟨(R u86 (R u84 Z920 84) 86),Z7240,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,Z2050,Z2859,Z5024⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5130 u14 14) u27 27) u78 78) u91 91),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1030 84),(R (R Z7306 u16 16) u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2077,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z5667 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1320 30),Z7442,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u107 Z2241 107),(R u126 Z3293 126)⟩,⟨⟨Z397,(R Z6640 u118 118),Z397,Z397⟩,⟨Z1657,Z7754,Z1657,Z1657⟩,(R (R Z2458 u16 16) u64 64),Z3614⟩,⟨⟨Z618,(R Z6927 u16 16),Z618,Z618⟩,Z1889,(R u84 Z2661 84),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5156 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1077 86),(R (R Z7336 u16 16) u88 88),(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z2094,(R u107 Z3037 107)⟩,⟨⟨(R u86 Z283 86),(R Z6056 u88 88),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1413,Z7618,Z1413,Z1413⟩,(R u107 Z2275 107),Z3357⟩,⟨⟨Z463,(R Z6732 u16 16),Z463,Z463⟩,⟨Z1771,Z7834,Z1771,Z1771⟩,(R u49 Z2496 49),Z3680⟩,⟨⟨Z753,(R (R Z7067 u16 16) u64 64),Z753,Z753⟩,Z1973,(R (R Z2758 u22 22) u62 62),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5182 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1192 87),(R Z7357 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2179,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u87 Z334 87),(R Z6256 u16 16),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1503,(R (R Z7666 u64 64) u88 88),Z1503,Z1503⟩,(R u109 Z2316 109),Z3463⟩,⟨⟨(R u43 Z519 43),(R (R Z6778 u16 16) u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1830 107),(R u49 Z2528 49),Z3762⟩,⟨⟨Z823,Z7191,Z823,Z823⟩,Z2023,(R u87 Z2833 87),(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5597 u27 27) u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1279 u17 17),(R Z7386 u16 16),(R Z1279 u17 17),(R Z1279 u17 17)⟩,(R u43 Z2223 43),(R Z3232 u64 64)⟩,⟨⟨Z363,(R Z6336 u118 118),Z363,Z363⟩,⟨Z1582,(R (R Z7683 u88 88) u118 118),Z1582,Z1582⟩,(R u109 Z2357 109),Z3519⟩,⟨⟨Z597,(R Z6862 u64 64),Z597,Z597⟩,Z1867,(R u49 Z2590 49),Z3825⟩,⟨⟨(R u86 Z926 86),Z7252,(R u86 Z926 86),(R u86 Z926 86)⟩,Z2054,Z2872,(R (R Z5064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5134 u14 14) u27 27) u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z7314 u16 16),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2082,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z5701 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z7466,Z1327,Z1327⟩,(R u60 (R u43 Z2245 43) 60),(R u126 Z3306 126)⟩,⟨⟨(R Z404 u88 88),(R Z6676 u118 118),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z7759 u118 118),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,Z2479,Z3633⟩,⟨⟨(R u109 Z659 109),(R Z6972 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 Z1924 109),(R u84 Z2673 84),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5160 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R Z7340 u16 16) u88 88),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,Z2099,(R u60 Z3061 60)⟩,⟨⟨(R Z295 u78 78),Z6152,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u60 Z1432 60),(R Z7638 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2299 45),Z3378⟩,⟨⟨Z495,(R Z6765 u16 16),Z495,Z495⟩,⟨(R Z1779 u97 97),(R Z7838 u118 118),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨Z774,Z7131,Z774,Z774⟩,Z1987,Z2795,Z4834⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5238,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z7361 u16 16) u64 64),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2200,(R u109 Z3147 109)⟩,⟨⟨Z341,(R Z6270 u16 16),Z341,Z341⟩,⟨(R Z1514 u94 94),(R Z7670 u88 88),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2321 109),Z3488⟩,⟨⟨(R u107 Z551 107),Z6812,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1841,(R u49 Z2532 49),Z3769⟩,⟨⟨(R Z827 u78 78),Z7200,(R Z827 u78 78),(R Z827 u78 78)⟩,Z2034,Z2843,(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨Z174,Z5602,Z174,Z174⟩,⟨(R (R Z1302 u81 81) u91 91),(R Z7390 u16 16),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,(R u107 Z2227 107),Z3238⟩,⟨⟨Z372,Z6384,Z372,Z372⟩,⟨(R u87 Z1607 87),Z7692,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u126 (R u109 Z2363 109) 126),Z3546⟩,⟨⟨Z605,Z6871,Z605,Z605⟩,Z1875,(R u113 Z2604 113),Z3830⟩,⟨⟨(R (R (R Z959 u17 17) u20 20) u23 23),Z7284,(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,Z2058,(R (R Z2889 u88 88) u118 118),(R (R Z5068 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5142 u14 14) u78 78),Z35,Z35⟩,⟨Z1062,(R (R Z7320 u16 16) u88 88),Z1062,Z1062⟩,Z2086,Z2982⟩,⟨⟨(R u65 Z233 65),Z5972,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,Z7476,Z1342,Z1342⟩,(R u43 Z2249 43),Z3320⟩,⟨⟨(R u65 Z434 65),(R Z6692 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1731,(R (R Z7765 u64 64) u118 118),Z1731,Z1731⟩,Z2483,Z3641⟩,⟨⟨(R Z665 u78 78),(R Z7000 u64 64),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1939 u97 97),(R u49 Z2694 49),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5166 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R Z7345 u16 16),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118)⟩,(R u109 (R u107 Z2129 107) 109),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z318,(R Z6172 u16 16),Z318,Z318⟩,⟨(R u84 Z1453 84),(R Z7646 u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2307 45),Z3399⟩,⟨⟨Z505,(R Z6769 u16 16),Z505,Z505⟩,⟨Z1784,(R (R Z7845 u64 64) u118 118),Z1784,Z1784⟩,(R u113 Z2515 113),Z3716⟩,⟨⟨Z809,(R Z7174 u16 16),Z809,Z809⟩,(R Z1995 u118 118),(R u87 Z2817 87),Z4863⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5250 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1221,(R Z7377 u16 16),Z1221,Z1221⟩,Z2204,(R u126 Z3196 126)⟩,⟨⟨(R u87 Z346 87),(R (R Z6289 u16 16) u64 64),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1520 30),(R Z7675 u88 88),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u109 Z2326 109),Z3495⟩,⟨⟨Z579,(R Z6824 u88 88),Z579,Z579⟩,Z1853,(R u113 Z2556 113),Z3811⟩,⟨⟨(R (R (R Z904 u17 17) u20 20) u22 22),(R Z7233 u88 88),(R (R (R Z904 u17 17) u20 20) u22 22),(R (R (R Z904 u17 17) u20 20) u22 22)⟩,Z2046,Z2850,(R (R Z4993 u27 27) u91 91)⟩⟩,⟨⟨⟨Z178,(R (R Z5653 u27 27) u91 91),Z178,Z178⟩,⟨Z1307,(R (R Z7396 u16 16) u64 64),Z1307,Z1307⟩,(R u107 Z2232 107),Z3246⟩,⟨⟨Z381,(R Z6472 u88 88),Z381,Z381⟩,⟨(R u87 Z1618 87),(R Z7723 u118 118),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3555⟩,⟨⟨Z609,(R Z6889 u88 88),Z609,Z609⟩,Z1880,(R u113 Z2614 113),Z3858⟩,⟨⟨(R u84 Z972 84),(R Z7296 u16 16),(R u84 Z972 84),(R u84 Z972 84)⟩,Z2063,Z2893,(R (R Z5119 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5127 u14 14) u27 27) u78 78) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1024 84),(R (R Z7303 u16 16) u118 118),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2068,(R u113 Z2928 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z5658 u27 27) u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1314 30),Z7434,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2238 107),Z3262⟩,⟨⟨Z390,(R Z6484 u88 88),Z390,Z390⟩,⟨Z1630,Z7746,Z1630,Z1630⟩,Z2435,Z3601⟩,⟨⟨Z615,(R Z6922 u16 16),Z615,Z615⟩,Z1886,(R u60 Z2639 60),Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5150 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (R Z7332 u16 16) u88 88),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,Z2091,Z2999⟩,⟨⟨(R Z270 u22 22),(R Z6016 u118 118),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1354 u94 94),(R Z7596 u64 64),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2270 107),Z3351⟩,⟨⟨(R u65 Z449 65),(R Z6715 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1756 u33 33),(R Z7819 u118 118),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2491 49),Z3671⟩,⟨⟨(R Z749 u16 16),(R Z7060 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1965,(R Z2731 u118 118),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5173 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),(R Z7354 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2176,(R u45 Z3121 45)⟩,⟨⟨Z331,(R Z6236 u16 16),Z331,Z331⟩,⟨(R u30 Z1468 30),(R (R Z7651 u64 64) u88 88),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2312 45),Z3439⟩,⟨⟨(R Z510 u78 78),(R (R Z6775 u16 16) u118 118),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u107 Z1819 107),(R u49 Z2525 49),Z3759⟩,⟨⟨Z820,(R Z7183 u16 16),Z820,Z820⟩,Z2018,(R u87 Z2828 87),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5267,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1275 u17 17) u27 27),(R Z7383 u16 16),(R (R Z1275 u17 17) u27 27),(R (R Z1275 u17 17) u27 27)⟩,(R u43 Z2214 43),(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩,⟨⟨Z357,Z6328,Z357,Z357⟩,⟨Z1572,(R Z7680 u88 88),Z1572,Z1572⟩,(R u45 Z2331 45),Z3505⟩,⟨⟨Z592,Z6858,Z592,Z592⟩,Z1863,(R u49 Z2576 49),Z3818⟩,⟨⟨(R u86 (R u84 Z921 84) 86),Z7242,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,Z2051,(R Z2865 u64 64),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5131 u14 14) u27 27) u78 78) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),(R (R Z7308 u16 16) u88 88),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2078,Z2942⟩,⟨⟨(R u1 Z206 1),(R (R Z5671 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1324 30),(R Z7443 u64 64),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2242,(R u126 Z3294 126)⟩,⟨⟨(R Z400 u88 88),(R Z6660 u118 118),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1658,(R Z7755 u118 118),Z1658,Z1658⟩,(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨⟨(R u45 Z633 45),(R (R Z6928 u16 16) u118 118),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1890,(R u84 Z2664 84),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5157 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1078 86),(R (R Z7337 u16 16) u88 88),(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z2095,(R u107 Z3042 107)⟩,⟨⟨(R u86 Z285 86),Z6112,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1425,(R Z7626 u64 64),Z1425,Z1425⟩,(R u107 Z2277 107),Z3359⟩,⟨⟨Z475,(R Z6736 u88 88),Z475,Z475⟩,⟨Z1772,Z7835,Z1772,Z1772⟩,(R u49 Z2499 49),Z3683⟩,⟨⟨Z758,(R Z7108 u88 88),Z758,Z758⟩,Z1976,(R (R Z2759 u22 22) u62 62),(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5186 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1193 87),(R (R Z7358 u16 16) u118 118),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2195,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z335,(R Z6262 u16 16),Z335,Z335⟩,⟨Z1509,(R Z7667 u88 88),Z1509,Z1509⟩,(R u109 Z2317 109),Z3464⟩,⟨⟨(R u107 Z542 107),Z6787,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1833 u97 97),(R u49 Z2529 49),Z3763⟩,⟨⟨(R Z824 u78 78),Z7192,(R Z824 u78 78),(R Z824 u78 78)⟩,Z2028,Z2834,(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5599,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1286,(R (R Z7387 u16 16) u64 64),Z1286,Z1286⟩,(R u43 Z2224 43),(R Z3234 u64 64)⟩,⟨⟨Z365,Z6340,Z365,Z365⟩,⟨Z1588,(R (R (R Z7684 u64 64) u88 88) u118 118),Z1588,Z1588⟩,(R u126 (R u109 Z2358 109) 126),Z3521⟩,⟨⟨Z602,Z6863,Z602,Z602⟩,Z1869,(R u49 Z2591 49),Z3826⟩,⟨⟨(R u86 Z927 86),Z7255,(R u86 Z927 86),(R u86 Z927 86)⟩,Z2055,Z2874,(R (R Z5065 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5137 u14 14) u27 27) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z7315 u16 16),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2083,(R Z2971 u62 62)⟩,⟨⟨(R u65 Z227 65),Z5733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z7468,Z1335,Z1335⟩,(R u43 Z2246 43),(R Z3315 u124 124)⟩,⟨⟨(R Z405 u88 88),Z6678,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1673 u88 88) u94 94),Z7760,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,Z2480,Z3635⟩,⟨⟨(R u109 Z660 109),(R Z6976 u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 Z1925 109),(R Z2675 u124 124),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5161 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R (R Z7341 u16 16) u88 88),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118)⟩,Z2100,(R u60 Z3067 60)⟩,⟨⟨Z300,(R Z6156 u118 118),Z300,Z300⟩,⟨(R (R Z1434 u20 20) u27 27),(R (R Z7639 u88 88) u118 118),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,(R u45 Z2300 45),Z3382⟩,⟨⟨Z499,(R Z6766 u16 16),Z499,Z499⟩,⟨(R Z1780 u97 97),(R (R Z7839 u64 64) u118 118),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2508 113),Z3710⟩,⟨⟨Z775,(R Z7136 u64 64),Z775,Z775⟩,(R Z1990 u118 118),(R Z2809 u23 23),(R (R Z4838 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5241,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7371 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,Z2201,(R u109 Z3150 109)⟩,⟨⟨(R u87 Z342 87),(R Z6272 u16 16),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1515 u94 94),(R (R Z7672 u64 64) u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2322 109),Z3489⟩,⟨⟨(R u107 Z556 107),Z6813,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1847,(R u113 Z2550 113),Z3794⟩,⟨⟨Z828,(R Z7201 u64 64),Z828,Z828⟩,Z2035,Z2844,(R (R Z4979 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5604,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z7391 u16 16) u64 64),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u107 Z2228 107),Z3241⟩,⟨⟨(R Z375 u16 16),(R Z6388 u118 118),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1608,Z7695,Z1608,Z1608⟩,(R u45 (R u43 Z2383 43) 45),Z3547⟩,⟨⟨Z606,Z6872,Z606,Z606⟩,Z1876,(R u113 Z2605 113),Z3831⟩,⟨⟨(R (R (R Z960 u17 17) u20 20) u27 27),(R Z7287 u118 118),(R (R (R Z960 u17 17) u20 20) u27 27),(R (R (R Z960 u17 17) u20 20) u27 27)⟩,Z2059,(R (R Z2890 u88 88) u118 118),(R (R Z5069 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5143 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R Z7321 u16 16),(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,Z2087,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z237 65),(R Z5984 u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,(R Z7478 u64 64),Z1343,Z1343⟩,(R u60 (R u43 Z2250 43) 60),Z3322⟩,⟨⟨(R u65 Z437 65),(R Z6696 u118 118),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1742,(R Z7802 u64 64),Z1742,Z1742⟩,Z2484,Z3652⟩,⟨⟨Z724,(R Z7037 u16 16),Z724,Z724⟩,Z1943,(R u113 Z2718 113),(R (R Z4739 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5167 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1185 87),(R Z7347 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u60 Z3076 60)⟩,⟨⟨(R Z324 u23 23),Z6174,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u84 Z1456 84),(R Z7647 u88 88),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2308 45),Z3432⟩,⟨⟨(R Z506 u78 78),(R Z6771 u16 16),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u43 Z1789 43),(R Z7847 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3719⟩,⟨⟨Z810,(R (R Z7176 u16 16) u88 88),Z810,Z810⟩,Z1996,Z2819,(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5251 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z7378 u16 16),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,Z2206,(R u126 (R Z3205 u118 118) 126)⟩,⟨⟨Z348,Z6296,Z348,Z348⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z7676 u88 88),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,(R u109 Z2327 109),Z3496⟩,⟨⟨(R Z587 u16 16),Z6829,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1856,(R u113 Z2557 113),Z3813⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u22 22),(R (R Z7234 u88 88) u118 118),(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,Z2047,Z2852,(R (R Z4995 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5654 u27 27) u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u30 Z1308 30),(R (R Z7397 u16 16) u64 64),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2234 107),Z3255⟩,⟨⟨Z383,(R Z6474 u88 88),Z383,Z383⟩,⟨(R Z1621 u91 91),Z7724,(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u109 (R u107 Z2409 107) 109),Z3581⟩,⟨⟨Z610,Z6891,Z610,Z610⟩,Z1881,(R u113 Z2616 113),Z3859⟩,⟨⟨(R u84 Z1017 84),(R Z7297 u16 16),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2064,(R u49 Z2902 49),(R (R Z5120 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5128 u14 14) u27 27) u78 78) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),(R Z7304 u16 16),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2069,(R u113 Z2930 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z5662 u27 27) u91 91),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1318 30),Z7436,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2239 107),Z3263⟩,⟨⟨Z392,Z6540,Z392,Z392⟩,⟨(R u30 Z1636 30),Z7748,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R Z2456 u64 64),Z3602⟩,⟨⟨Z616,(R Z6924 u16 16),Z616,Z616⟩,Z1887,(R u60 Z2645 60),Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5151 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R (R Z7333 u16 16) u88 88),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,Z2092,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z6020,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1355 u94 94),Z7612,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u107 Z2272 107),Z3352⟩,⟨⟨Z455,(R Z6719 u88 88),Z455,Z455⟩,⟨Z1768,(R Z7822 u64 64),Z1768,Z1768⟩,(R u49 Z2492 49),Z3672⟩,⟨⟨Z751,(R Z7062 u16 16),Z751,Z751⟩,Z1967,(R (R Z2756 u22 22) u62 62),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5174 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),(R Z7355 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2177,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u87 Z332 87),(R (R Z6246 u16 16) u88 88),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1469 30),(R Z7661 u88 88),(R u30 Z1469 30),(R u30 Z1469 30)⟩,(R u109 Z2314 109),Z3460⟩,⟨⟨(R Z511 u78 78),(R Z6776 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u107 Z1827 107),(R u49 Z2526 49),Z3760⟩,⟨⟨Z821,(R Z7186 u16 16),Z821,Z821⟩,Z2020,(R u87 Z2831 87),(R (R Z4913 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5588 u27 27) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1276 u17 17) u27 27),(R (R Z7384 u16 16) u118 118),(R (R Z1276 u17 17) u27 27),(R (R Z1276 u17 17) u27 27)⟩,(R u43 Z2221 43),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩,⟨⟨Z359,Z6330,Z359,Z359⟩,⟨Z1575,(R (R Z7681 u64 64) u88 88),Z1575,Z1575⟩,(R u45 Z2334 45),Z3506⟩,⟨⟨Z593,(R Z6859 u118 118),Z593,Z593⟩,Z1864,(R u49 Z2579 49),Z3821⟩,⟨⟨(R u86 (R u84 Z922 84) 86),Z7246,(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,Z2052,(R Z2866 u64 64),(R (R (R (R Z5061 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5132 u14 14) u27 27) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),(R Z7312 u16 16),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2080,Z2946⟩,⟨⟨(R u65 Z221 65),(R (R Z5686 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1325 30),Z7445,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u43 Z2243 43),(R u126 Z3304 126)⟩,⟨⟨(R Z402 u88 88),Z6664,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1661,Z7756,Z1661,Z1661⟩,(R (R Z2460 u16 16) u64 64),Z3618⟩,⟨⟨(R u45 Z634 45),(R Z6929 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u45 Z1892 45),(R u84 Z2667 84),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5158 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1082 87),(R (R Z7338 u16 16) u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2096,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u86 Z289 86),(R Z6124 u88 88),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u60 Z1426 60),(R Z7633 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R Z2294 u124 124),Z3373⟩,⟨⟨Z488,Z6742,Z488,Z488⟩,⟨Z1776,(R Z7836 u64 64),Z1776,Z1776⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3684⟩,⟨⟨Z772,(R Z7112 u88 88),Z772,Z772⟩,Z1982,(R (R Z2760 u22 22) u62 62),(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5189 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1194 87),(R Z7359 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2196,(R u109 Z3143 109)⟩,⟨⟨(R u87 Z336 87),(R Z6264 u16 16),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1510,(R Z7668 u88 88),Z1510,Z1510⟩,(R u109 Z2319 109),Z3465⟩,⟨⟨(R u107 Z545 107),Z6800,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1837,(R u49 Z2530 49),Z3764⟩,⟨⟨(R Z825 u78 78),Z7194,(R Z825 u78 78),(R Z825 u78 78)⟩,Z2029,Z2840,(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,Z5600,Z172,Z172⟩,⟨Z1299,(R (R Z7388 u16 16) u118 118),Z1299,Z1299⟩,(R u43 Z2225 43),(R Z3235 u64 64)⟩,⟨⟨Z366,(R Z6348 u64 64),Z366,Z366⟩,⟨(R u87 Z1600 87),(R (R Z7686 u64 64) u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 Z2360 109),Z3525⟩,⟨⟨Z603,Z6869,Z603,Z603⟩,Z1870,(R u113 Z2602 113),Z3828⟩,⟨⟨(R (R (R (R Z957 u17 17) u20 20) u23 23) u27 27),(R Z7256 u64 64),(R (R (R (R Z957 u17 17) u20 20) u23 23) u27 27),(R (R (R (R Z957 u17 17) u20 20) u23 23) u27 27)⟩,Z2056,Z2883,(R (R Z5066 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5139 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z7316 u16 16) u118 118),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z2084,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z231 65),Z5761,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1336,Z7474,Z1336,Z1336⟩,(R u43 Z2247 43),Z3318⟩,⟨⟨(R u1 Z414 1),Z6680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z7762 u64 64),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,Z2481,Z3637⟩,⟨⟨(R u109 Z663 109),(R (R Z6981 u64 64) u88 88),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u109 Z1930 109),(R u49 Z2682 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5164 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R (R Z7342 u16 16) u64 64) u88 88),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118)⟩,Z2101,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z309,Z6160,Z309,Z309⟩,⟨(R u84 Z1450 84),(R Z7640 u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2301 45),Z3392⟩,⟨⟨Z500,(R (R Z6767 u16 16) u88 88),Z500,Z500⟩,⟨(R Z1781 u97 97),(R Z7841 u64 64),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2511 113),Z3712⟩,⟨⟨Z776,(R Z7162 u64 64),Z776,Z776⟩,(R Z1993 u118 118),(R Z2810 u23 23),(R (R Z4843 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5247 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7372 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,Z2202,(R u109 Z3151 109)⟩,⟨⟨(R u87 Z343 87),(R (R Z6280 u16 16) u118 118),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1516 u94 94),(R Z7673 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2323 109),Z3491⟩,⟨⟨Z565,(R Z6822 u88 88),Z565,Z565⟩,Z1849,(R u113 Z2551 113),Z3800⟩,⟨⟨(R Z829 u78 78),(R Z7227 u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2043,Z2846,(R (R Z4991 u27 27) u91 91)⟩⟩,⟨⟨⟨Z176,Z5638,Z176,Z176⟩,⟨(R Z1305 u81 81),(R (R Z7392 u16 16) u118 118),(R Z1305 u81 81),(R Z1305 u81 81)⟩,(R u107 Z2229 107),Z3242⟩,⟨⟨(R Z379 u16 16),Z6392,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1612 87),(R Z7696 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3551⟩,⟨⟨Z607,(R Z6873 u64 64),Z607,Z607⟩,Z1877,(R u113 Z2612 113),Z3847⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z7293 u16 16),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z2060,(R Z2891 u88 88),(R (R Z5072 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5144 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R Z7324 u16 16),(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,Z2088,(R u126 Z2990 126)⟩,⟨⟨(R u65 Z239 65),Z6000,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,Z7525,Z1348,Z1348⟩,(R u43 Z2251 43),Z3328⟩,⟨⟨(R u65 Z440 65),(R (R Z6700 u64 64) u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1743,(R Z7807 u64 64),Z1743,Z1743⟩,Z2485,Z3653⟩,⟨⟨(R Z746 u16 16),(R Z7053 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1955,(R u113 Z2719 113),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5168 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1186 87),(R Z7348 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u107 Z2141 107) 109),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z325 u23 23),Z6190,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z7648 u88 88) u118 118),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u45 Z2309 45),Z3433⟩,⟨⟨(R Z507 u78 78),(R Z6772 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u43 Z1802 43),(R (R Z7850 u64 64) u118 118),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2522,Z3735⟩,⟨⟨Z811,(R Z7177 u16 16),Z811,Z811⟩,Z2006,(R u87 Z2820 87),(R (R (R (R Z4909 u14 14) u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R Z5252 u27 27) u91 91),Z139,Z139⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z7379 u16 16) u118 118),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u43 Z2211 43),(R u126 (R (R Z3206 u94 94) u118 118) 126)⟩,⟨⟨Z353,(R Z6304 u88 88),Z353,Z353⟩,⟨(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62),(R (R Z7677 u64 64) u88 88),(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1543 u14 14) u22 22) 30) u62 62)⟩,(R u109 Z2328 109),Z3498⟩,⟨⟨(R Z588 u16 16),Z6833,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1858,(R u113 Z2558 113),Z3814⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R Z7235 u88 88),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,Z2048,Z2853,(R (R Z4997 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5655 u27 27) u91 91),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1310,(R Z7427 u88 88),Z1310,Z1310⟩,(R u107 Z2235 107),Z3258⟩,⟨⟨Z384,(R (R Z6478 u88 88) u118 118),Z384,Z384⟩,⟨Z1625,(R Z7726 u64 64),Z1625,Z1625⟩,(R u109 (R u107 Z2419 107) 109),Z3582⟩,⟨⟨Z612,Z6895,Z612,Z612⟩,Z1882,(R u113 Z2617 113),Z3860⟩,⟨⟨(R u84 Z1018 84),(R Z7299 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2065,(R u49 Z2908 49),(R (R Z5122 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5129 u14 14) u27 27) u78 78) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1029 84),(R Z7305 u16 16),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2076,(R u113 Z2934 113)⟩,⟨⟨Z189,(R (R Z5665 u27 27) u91 91),Z189,Z189⟩,⟨(R u30 Z1319 30),Z7438,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2240 107),(R u126 Z3292 126)⟩,⟨⟨Z394,Z6608,Z394,Z394⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7753 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2457 u16 16),Z3613⟩,⟨⟨Z617,(R Z6926 u16 16),Z617,Z617⟩,Z1888,(R Z2651 u20 20),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5153 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1076 86),(R (R Z7335 u16 16) u88 88),(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z2093,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u86 Z276 86),Z6044,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1359 u94 94),Z7613,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u107 Z2273 107),Z3353⟩,⟨⟨Z459,Z6725,Z459,Z459⟩,⟨Z1769,(R Z7833 u118 118),Z1769,Z1769⟩,(R u49 Z2495 49),Z3674⟩,⟨⟨Z752,(R Z7066 u16 16),Z752,Z752⟩,Z1970,(R Z2757 u22 22),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5177 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1191 87),(R Z7356 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2178,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z333,(R (R Z6248 u16 16) u88 88),Z333,Z333⟩,⟨(R u30 Z1471 30),(R Z7665 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u109 Z2315 109),Z3462⟩,⟨⟨Z512,(R Z6777 u16 16),Z512,Z512⟩,(R u107 Z1828 107),(R u49 Z2527 49),Z3761⟩,⟨⟨Z822,(R (R Z7187 u16 16) u64 64),Z822,Z822⟩,Z2021,(R u87 Z2832 87),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5590 u27 27) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1278 u17 17) u27 27),(R Z7385 u16 16),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,(R u43 Z2222 43),Z3211⟩,⟨⟨Z360,Z6332,Z360,Z360⟩,⟨Z1576,(R (R Z7682 u88 88) u118 118),Z1576,Z1576⟩,(R u109 Z2356 109),Z3517⟩,⟨⟨Z594,Z6860,Z594,Z594⟩,Z1866,(R u49 Z2588 49),Z3823⟩,⟨⟨(R u84 Z923 84),(R Z7247 u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2053,Z2871,(R (R Z5062 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5133 u14 14) u27 27) u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z7313 u16 16),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2081,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z225 65),(R (R Z5692 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1326 30),Z7451,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u43 Z2244 43),(R u126 Z3305 126)⟩,⟨⟨(R Z403 u88 88),(R Z6674 u118 118),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1670,(R Z7758 u64 64),Z1670,Z1670⟩,Z2478,Z3620⟩,⟨⟨(R u109 Z657 109),(R (R Z6931 u16 16) u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u109 Z1918 109),(R u84 Z2670 84),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5159 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1127 86),(R (R (R Z7339 u16 16) u88 88) u118 118),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2097,(R u60 Z3054 60)⟩,⟨⟨(R u86 Z292 86),Z6148,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u60 Z1429 60),(R Z7635 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2297 45),Z3375⟩,⟨⟨Z489,Z6758,Z489,Z489⟩,⟨(R Z1778 u97 97),(R Z7837 u118 118),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2506 113),Z3707⟩,⟨⟨Z773,(R (R Z7117 u64 64) u88 88),Z773,Z773⟩,Z1984,Z2787,Z4833⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5235 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7360 u16 16),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,Z2197,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z340 87),(R Z6268 u16 16),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1513 u94 94),(R (R Z7669 u88 88) u118 118),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2320 109),Z3467⟩,⟨⟨(R u107 Z547 107),Z6811,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1840,(R u49 Z2531 49),Z3765⟩,⟨⟨(R Z826 u78 78),Z7196,(R Z826 u78 78),(R Z826 u78 78)⟩,Z2032,Z2841,(R (R Z4920 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5601,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1301 u81 81) u91 91),(R Z7389 u16 16),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,(R u107 Z2226 107),(R Z3236 u64 64)⟩,⟨⟨Z369,(R Z6356 u88 88),Z369,Z369⟩,⟨(R u87 Z1606 87),Z7691,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u126 (R u109 Z2361 109) 126),Z3545⟩,⟨⟨Z604,(R Z6870 u118 118),Z604,Z604⟩,Z1874,(R u113 Z2603 113),Z3829⟩,⟨⟨(R (R (R (R Z958 u17 17) u20 20) u23 23) u27 27),(R Z7283 u118 118),(R (R (R (R Z958 u17 17) u20 20) u23 23) u27 27),(R (R (R (R Z958 u17 17) u20 20) u23 23) u27 27)⟩,Z2057,(R (R Z2888 u88 88) u118 118),(R (R Z5067 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5140 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z7319 u16 16) u64 64),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2085,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z232 65),Z5769,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,(R Z7475 u118 118),Z1337,Z1337⟩,(R u60 (R u43 Z2248 43) 60),Z3319⟩,⟨⟨(R u1 Z420 1),(R Z6690 u118 118),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z7763 u118 118),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,Z2482,Z3639⟩,⟨⟨(R u109 Z664 109),Z6995,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u109 Z1931 109),(R u49 Z2688 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5165 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u86 Z1146 86) u94 94) u118 118),(R Z7343 u16 16),(R (R (R u86 Z1146 86) u94 94) u118 118),(R (R (R u86 Z1146 86) u94 94) u118 118)⟩,(R u45 (R u43 Z2103 43) 45),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z315,(R Z6168 u64 64),Z315,Z315⟩,⟨Z1451,(R (R Z7642 u64 64) u88 88),Z1451,Z1451⟩,(R u45 Z2306 45),Z3395⟩,⟨⟨Z501,(R Z6768 u16 16),Z501,Z501⟩,⟨(R Z1782 u97 97),(R Z7843 u118 118),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2512 113),Z3715⟩,⟨⟨Z808,(R Z7173 u16 16),Z808,Z808⟩,(R Z1994 u118 118),Z2815,(R (R Z4848 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5248 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z7376 u16 16) u64 64),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2203,(R u126 Z3185 126)⟩,⟨⟨(R u87 Z345 87),(R Z6284 u16 16),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1517 u94 94),(R (R Z7674 u88 88) u118 118),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2325 109),Z3493⟩,⟨⟨Z567,(R Z6823 u88 88),Z567,Z567⟩,Z1850,(R u113 Z2552 113),Z3810⟩,⟨⟨Z883,(R Z7228 u88 88),Z883,Z883⟩,Z2044,Z2847,(R (R Z4992 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5642,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1306 u81 81) u91 91),(R (R (R Z7394 u16 16) u64 64) u118 118),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,(R u107 Z2230 107),Z3244⟩,⟨⟨Z380,(R Z6464 u88 88),Z380,Z380⟩,⟨(R u87 Z1613 87),Z7710,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3553⟩,⟨⟨Z608,(R Z6885 u16 16),Z608,Z608⟩,Z1879,(R u113 Z2613 113),Z3854⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R (R Z7295 u16 16) u88 88),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,Z2061,(R (R Z2892 u88 88) u118 118),(R (R (R (R Z5115 u14 14) u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5147 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R Z7326 u16 16),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,Z2089,(R u126 Z2991 126)⟩,⟨⟨Z247,Z6005,Z247,Z247⟩,⟨Z1349,(R Z7530 u64 64),Z1349,Z1349⟩,(R u60 (R u43 Z2252 43) 60),Z3339⟩,⟨⟨(R u65 Z443 65),(R Z6708 u64 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1744,(R (R Z7814 u64 64) u118 118),Z1744,Z1744⟩,Z2486,Z3654⟩,⟨⟨(R Z747 u16 16),(R (R Z7056 u16 16) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1962,(R u113 Z2720 113),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5171 u14 14) u78 78),Z87,Z87⟩,⟨(R u87 Z1187 87),(R Z7351 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2155,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z328,Z6214,Z328,Z328⟩,⟨Z1466,(R Z7649 u88 88),Z1466,Z1466⟩,(R u45 Z2310 45),Z3434⟩,⟨⟨(R Z508 u78 78),(R Z6773 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u107 Z1815 107),(R u49 Z2523 49),Z3756⟩,⟨⟨Z812,(R Z7178 u16 16),Z812,Z812⟩,Z2015,(R u87 Z2822 87),(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5254 u27 27) u91 91),Z141,Z141⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z7380 u16 16),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,(R u43 Z2212 43),(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z354,Z6306,Z354,Z354⟩,⟨(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),(R (R Z7678 u88 88) u118 118),(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62),(R (R u30 (R (R Z1544 u14 14) u22 22) 30) u62 62)⟩,Z2329,Z3500⟩,⟨⟨Z589,Z6842,Z589,Z589⟩,Z1859,(R Z2574 u118 118),Z3816⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z7238,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z2049,Z2856,(R (R Z5001 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5656 u27 27) u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1312 30),(R Z7428 u88 88),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2236 107),Z3260⟩,⟨⟨Z386,(R (R Z6480 u88 88) u118 118),Z386,Z386⟩,⟨(R u30 Z1626 30),(R Z7727 u118 118),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3598⟩,⟨⟨Z613,(R Z6918 u16 16),Z613,Z613⟩,Z1884,Z2626,Z3861⟩,⟨⟨(R u84 Z1019 84),(R Z7301 u16 16),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2066,(R u113 Z2921 113),(R (R Z5123 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20519 ok20519)
