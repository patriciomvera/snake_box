import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s24153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 927847086018904128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129756332400842) (lf 9150666047623862812768) (lf 129756332400842) (lf 129756332400842)) (node (lf 1957999) (lf 7674647268860702900266) (lf 1957999) (lf 1957999))) (node (node (lf 110512261177481) (lf 131952335257712) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953460881) (lf 7379562407478526738462) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 1044939574134423612) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 864791195556511798) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 936856480001851404) (lf 6510321741) (lf 6510321741)) (lf 17249018081)) (node (node (lf 1008911880453079184) (lf 927853686511222860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670170696942895236) (lf 8265006138411358617658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 17181179964) (lf 7047274535) (lf 7047274535)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 954876380364570702) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071971074416623758) (lf 116010826154026) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856946257) (lf 1044936280431722544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 147335430619140) (lf 878307491057238046) (lf 147335430619140) (lf 147335430619140)) (node (lf 12550856883) (lf 8855364983772758523934) (lf 12550856883) (lf 12550856883)) (node (lf 581655) (lf 8560226073697495678984) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 1153035866567475262) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691241495) (lf 900822184887869498) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244535) (lf 1080969475228827712) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589553824) (lf 7231916388498450808846) (lf 140752589553824) (lf 140752589553824)) (lf 3514795)) (node (node (lf 95119098552453) (lf 1117015865977405536) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 8855364999165921312826) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 6567806592340562624548) (lf 62129453998121) (lf 62129453998121)) (lf 3244349))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 12819243151) (lf 7600815249972386922526) (lf 12819243151) (lf 12819243151)) (node (lf 114912858317001) (lf 129756532932668) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 8707908134668730171440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365063) (lf 837761894164414504) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152768077988) (lf 7084369471799921393704) (lf 134152768077988) (lf 134152768077988)) (node (lf 5973385289) (lf 114359947362316) (lf 5973385289) (lf 5973385289)) (lf 141303956283577)) (node (node (lf 2080595979) (lf 900825483422728227) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 7379535399074901999670) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 828759098391920660) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 8486322021408760414342) (lf 864783497096069160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 140749837729828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408201))) (node (node (node (lf 13355786375) (lf 107214867136570) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731369614) (lf 7084369466302363254814) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178546321) (lf 7674512142180183867400) (lf 132505178546321) (lf 132505178546321)) (node (lf 8892402629997261095088) (lf 936853188446388286) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 97317584773257) (lf 109962706837576) (lf 97317584773257) (lf 97317584773257)) (node (lf 7010591510958326464662) (lf 7527172394363048755240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 936845484885409804) (lf 778333) (lf 778333)) (lf 17248936127)) (node (node (lf 10551960982613777399830) (lf 1080969471201902627) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 8855337975369133785142) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 140748898172970) (lf 7852564549) (lf 7852564549)) (lf 3260709)) (node (node (lf 128104984289447) (lf 837769595913191478) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 9150512912042392404040) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 828759099599880230) (lf 62129722712141) (lf 62129722712141)) (lf 3473751)))) (node (node (node (node (lf 548871) (lf 3506539) (lf 548871) (lf 548871)) (node (lf 1342104577679573002) (lf 1116998270368809024) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 61028331806735) (lf 116009885581324) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194347) (lf 1044928579018129450) (lf 16175194347) (lf 16175194347))) (node (node (lf 900812293645844612) (lf 136349106503747) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766673) (lf 9150449838557864919070) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 7674638242969750470664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114389) (lf 1071964470836232252) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704425477) (lf 918841538581725238) (lf 5704425477) (lf 5704425477)) (node (lf 34638576115755) (lf 1008906383632629814) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 140751447654412) (lf 778271) (lf 778271)) (lf 141303956119745)) (node (node (lf 417827) (lf 1008918479804039244) (lf 417827) (lf 417827)) (node (lf 4899528711) (lf 7600959380553625829434) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 140750643003460) (lf 16040927463) (lf 16040927463)) (lf 3195187))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 1008922874427998292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 950373881993625642) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 1062946276330930224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1207006482449645572) (lf 918841536971112478) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8929061901273685835922) (lf 8855446048566051340318) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777863) (lf 1153035862943596552) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 8781695121958818873412) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282224791) (lf 927843788759089210) (lf 12282224791) (lf 12282224791)) (node (lf 12953575611) (lf 1117002670294368328) (lf 12953575611) (lf 12953575611)) (node (lf 942181) (lf 1062927584633257998) (lf 942181) (lf 942181)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 94568604368926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 9150539925943575281722) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 7010555471708161441828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 86871082819614) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 9150341752166807830558) (lf 11476983951) (lf 11476983951)) (node (lf 114912858284177) (lf 738665108095467528) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363505) (lf 1044932977064640562) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124972175) (lf 1008898681950502947) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 7084387486198430908456) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 792723697592205324) (lf 8120967257) (lf 8120967257)) (lf 136904835801273)) (node (node (lf 1269899) (lf 918839882200645667) (lf 1269899) (lf 1269899)) (node (lf 175926223011888) (lf 8264979114614571089974) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925315) (lf 747687708834709540) (lf 1925315) (lf 1925315)) (lf 3473689)) (node (node (lf 57727112241189) (lf 1008898685172187176) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 8265069192104676802624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 109962102702152) (lf 11208417415) (lf 11208417415)) (node (lf 167130062790696) (lf 7822239229252087496734) (lf 167130062790696) (lf 167130062790696)) (node (lf 8855378520966094717072) (lf 1044923083607834632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852679219) (lf 1071964475802632260) (lf 7852679219) (lf 7852679219))) (node (node (lf 792721505079378056) (lf 116559776604244) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 9076653868811560468630) (lf 7822338313941447966760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 140749299908620) (lf 761883) (lf 761883)) (lf 17181819070)) (node (node (lf 855771900802187414) (lf 1116998271643877440) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 42336097181701) (lf 9150503894947532996662) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 140749300826160) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 101716705222821) (lf 954863186225037366) (lf 101716705222821) (lf 101716705222821)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 8560090982201348735014) (lf 16175177963) (lf 16175177963)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1008916277358231624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 950352989795991572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 8560145027595900534826) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 94568603475998) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607913) (lf 8855337962174994251806) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098997070630109332) (lf 8560090965708674318344) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007269) (lf 140751447654460) (lf 2007269) (lf 2007269))) (node (node (lf 1220741) (lf 1080963977066709046) (lf 1220741) (lf 1220741)) (node (lf 104466155454618) (lf 1008908582655885370) (lf 104466155454618) (lf 104466155454618)) (node (lf 1585320401457348696) (lf 792721504877281294) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3219847)) (node (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 9150485882748046737466) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 140753058922600) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 129754184655012) (lf 1117015862554853472) (lf 129754184655012) (lf 129754184655012)) (node (lf 62128917192783) (lf 1098994318964588586) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8707746005082144538672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794823) (lf 1008913529518686238) (lf 43432789794823) (lf 43432789794823)) (node (lf 12013838485) (lf 837764099965665320) (lf 12013838485) (lf 12013838485)) (node (lf 2023635) (lf 738668406630367244) (lf 2023635) (lf 2023635)) (node (lf 66528440393833) (lf 8781695128555888640080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153933104447496) (lf 1008908577555300387) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575583) (lf 1008919577772163150) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 8560226076996030562318) (lf 942187) (lf 942187)) (lf 3195149)) (node (node (lf 10847144904496058220550) (lf 918821195066474526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 7527172407557188288576) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 8781442902787499622436) (lf 128108608430249) (lf 128108608430249)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 11543904291) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 900814494077878302) (lf 16040419471) (lf 16040419471)) (node (lf 123709085556937) (lf 1071931485486940168) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347153) (lf 8560145031993947045938) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671480967) (lf 1116999921246863400) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 7822257249148155150376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991321) (lf 1071946878649925644) (lf 991321) (lf 991321)) (lf 17248985325)) (node (node (lf 10805797013) (lf 927847087293972544) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231119024) (lf 7527136373262611120182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 936838893184614436) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 26940786647049) (lf 105564660170816) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 9150593972437638709312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235)) (lf 3457359))) (node (node (node (lf 4899020807) (lf 112159850332227) (lf 4899020807) (lf 4899020807)) (node (lf 1369155863667154984) (lf 7084387480700872769566) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728595) (lf 7231862342004387381256) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 1062963873617641552) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7674638256168252850312) (lf 131952939393136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 136901614297257) (lf 8265069178910537269288) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007691) (lf 129754720993292) (lf 1007691) (lf 1007691)) (lf 2105585)) (node (node (lf 10805829777) (lf 927851485340483656) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115943859833552900) (lf 8855392018564662329398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 12349341756) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 128104447385737) (lf 864793392700719162) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 9150539935839179931724) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 1062940778772791334) (lf 16175177933) (lf 16175177933)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 954875280852942924) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 950356289404665892) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 8560090987698906873904) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 819744752982736926) (lf 10403045515) (lf 10403045515)) (node (lf 63225878470707) (lf 8265060166213724373022) (lf 63225878470707) (lf 63225878470707)) (node (lf 729111) (lf 1062924286098374664) (lf 729111) (lf 729111)) (node (lf 8121147507) (lf 1099008059235991612) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 173727132655674) (lf 918839888643194944) (lf 173727132655674) (lf 173727132655674)) (node (lf 141302345375905) (lf 7231862345302922264590) (lf 141302345375905) (lf 141302345375905)) (lf 3293443)) (node (node (lf 1315106069458231330) (lf 1117009268907638868) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13893165191) (lf 8855355991966666555450) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 7231871364596804927524) (lf 66528037642341) (lf 66528037642341)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 16040468651) (lf 6862945487022662680606) (lf 16040468651) (lf 16040468651)) (node (lf 62128917192777) (lf 950373882396278832) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 8707800048277673082928) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1216014782356905990) (lf 819747502097350696) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16443187365) (lf 1008900885806055464) (lf 16443187365) (lf 16443187365)) (node (lf 2023575) (lf 1071934784021839884) (lf 2023575) (lf 2023575)) (node (lf 1693419988264484952) (lf 1153051260938453072) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 153937533648904) (lf 1080966176089964602) (lf 153937533648904) (lf 153937533648904)) (node (lf 12819292319) (lf 1080987067414872160) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1153049057485979662) (lf 1990885) (lf 1990885)) (lf 3211535)) (node (node (lf 15503532199) (lf 1116979578671136798) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 7010564478907416199204) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))) (node (node (node (lf 4764852231) (lf 100065222352950) (lf 4764852231) (lf 4764852231)) (node (lf 16040583311) (lf 1008900885134966814) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556881) (lf 7674485120582419595272) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314353) (lf 114361557975100) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97316511015049) (lf 105564659515427) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 7527136365566029725736) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 101166881308684) (lf 15101272265) (lf 15101272265)) (lf 2097388)) (node (node (lf 1261716) (lf 1008911876090232867) (lf 1261716) (lf 1261716)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 140748629737510) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 101716168335525) (lf 116559776448596) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181295691) (lf 8855355999663247949896) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 765703200144965670) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 116559172468820) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107)) (node (lf 1675405039932162148) (lf 1071984267011932264) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10134659219) (lf 837769590141796387) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 8855392010868080934952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728667) (lf 107756703416332) (lf 1728667) (lf 1728667)) (lf 17249018081)) (node (node (lf 123705863954577) (lf 1080973872671359048) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 9150666024534118629430) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 130854233047150) (lf 1892455) (lf 1892455)) (lf 3260715)) (node (node (lf 128105521160329) (lf 1080966174814896186) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 9150593980134220103758) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1153035864956862502) (lf 15906676909) (lf 15906676909)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 8560118009301034107016) (lf 954868683783176256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129756131049668) (lf 116009886015530) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856929871) (lf 8560090984400371990570) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 756683911430455428) (lf 131951059927107) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16174686353) (lf 7527136360068471586846) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 7674611221371986198536) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 1062953972912341052) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 900819992575541302) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241820749) (lf 1071964470836232204) (lf 6241820749) (lf 6241820749)) (lf 17249018049)) (node (node (lf 303139) (lf 954875282128011340) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 8855301948771138011194) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 936853186835775550) (lf 7449927719) (lf 7449927719)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 1008919575893114958) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071970524325265550) (lf 116009885728810) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856946225) (lf 1071957878195994672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1207006482449645572) (lf 900809546275553310) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388627) (lf 8265096195010743402526) (lf 12282388627) (lf 12282388627)) (node (lf 974871) (lf 8707800026287440527368) (lf 974871) (lf 974871)) (node (lf 2040055) (lf 8560226106682844512324) (lf 2040055) (lf 2040055))) (node (node (lf 10671546515) (lf 900827140340645946) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 1116998272247857216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214162190496) (lf 7674638246268285353998) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3547567)) (node (node (lf 11342749829) (lf 1117024659922944112) (lf 11342749829) (lf 11342749829)) (node (lf 57729796874309) (lf 9150512904345811009594) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 765702100633337892) (lf 66527500509225) (lf 66527500509225)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 10939924547) (lf 11074084997) (lf 11074084997)) (node (lf 16040583345) (lf 7822176178857304195102) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573325) (lf 950373883335802942) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 8781695110963702595632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956871) (lf 864783498371137576) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 8264961092519480180776) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120901717) (lf 127554087092236) (lf 8120901717) (lf 8120901717)) (lf 136905641238713)) (node (node (lf 3959676955) (lf 900825489529700416) (lf 3959676955) (lf 3959676955)) (node (lf 35738356260913) (lf 7527109351664846848054) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892547) (lf 936849887495585812) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 1384489) (lf 900812294115098664) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 8855355995265201438784) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 1062939679261163556) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424585))) (node (node (node (lf 10134610055) (lf 105564056191040) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731336846) (lf 7379517371482252951582) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132506252353681) (lf 792721504474628104) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 936856486981271620) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114909770817673) (lf 109964250415176) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925158) (lf 8265042157312772997160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1044931877552914444) (lf 761939) (lf 761939)) (lf 16577847487)) (node (node (lf 10551960982613777399822) (lf 1080969474624847936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 9150485880549023481910) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 101166882226224) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 101716168335497) (lf 864791193677463606) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 8265096218100487585864) (lf 13893197963) (lf 13893197963)) (node (lf 1639371844329750628) (lf 7674638259462424887334) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3178861) (lf 155659) (lf 155659)) (node (lf 1342130966965346338) (lf 918844284810657864) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 43435743043599) (lf 14161477644) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1062942977796046890) (lf 16175194343) (lf 16175194343))) (node (node (lf 900812294115631238) (lf 136352529252472) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132504104607917) (lf 7527172388865490616350) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 8560081958509419560968) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040053) (lf 1044949469739221052) (lf 2040053) (lf 2040053))) (node (node (lf 1243039678052057092) (lf 954870335600754742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 94905178124557991190806554) (lf 1080963977670688822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 1071986461069115404) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 1351843) (lf 1080976071694614604) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 7822320309438543102010) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 1044949473497514064) (lf 16577798375) (lf 16577798375)) (lf 3227955))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907620) (lf 1080980468466057300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843434573) (lf 1044951123436044330) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 8560145030894435418160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 147339658502148) (lf 927848736225869854) (lf 147339658502148) (lf 147339658502148)) (node (lf 12416606373) (lf 9150593953745941037086) (lf 12416606373) (lf 12416606373)) (node (lf 2023641) (lf 8781695088973470040072) (lf 2023641) (lf 2023641)) (node (lf 2023655) (lf 9003056050843736145988) (lf 2023655) (lf 2023655))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 927853684967718988) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 7674728318260832927758) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 1368103) (lf 819742003264143390) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 8855446063959214129210) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487591464) (lf 7231916400593078714404) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 107212988088350) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 819749700785061918) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353743) (lf 792708304429219848) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 1062947375842558002) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 1008898681950724136) (lf 13892722831) (lf 13892722831)) (node (lf 34638307680295) (lf 7379535391378320605224) (lf 34638307680295) (lf 34638307680295)) (node (lf 794713) (lf 882795691481792524) (lf 794713) (lf 794713)) (lf 9187586568371679461560)) (node (node (lf 1532059) (lf 918839888039215168) (lf 1532059) (lf 1532059)) (node (lf 106115288670369) (lf 8855274924974350483510) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 792723705108496420) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 26940786663433) (lf 1080956279210246184) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 8855365002464456196160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 8781532974780047196196) (lf 7315742763) (lf 7315742763)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 109960827043907) (lf 13356032135) (lf 13356032135)) (node (lf 1369155863667154984) (lf 8264961087021922041886) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8855446076609906966672) (lf 140748226887688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577896691) (lf 1098986073566904388) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233928) (lf 116561320181844) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526455) (lf 8265060171711282511912) (lf 12953526455) (lf 12953526455)) (node (lf 778315) (lf 104465953177612) (lf 778315) (lf 778315)) (lf 140753999085758)) (node (node (lf 855771900802187406) (lf 1116999922857476160) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042086981) (lf 7822347328837284118582) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 97867272781874) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 97318121808009) (lf 1008906381753581622) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 9150512914241415659596) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 1044936279760633894) (lf 15906726093) (lf 15906726093)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1080973871396290632) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929432590) (lf 116009886548010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 1153025969620500522) (lf 1958123) (lf 1958123))) (node (node (lf 2885787659) (lf 94568940027934) (lf 2885787659) (lf 2885787659)) (node (lf 132503030800529) (lf 9150485867354883948574) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098995421161226388) (lf 936849886690279432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007253) (lf 1062977062656868412) (lf 2007253) (lf 2007253))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 104466155389082) (lf 1080966176693944378) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457315920) (lf 140748226936846) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227907)) (node (node (lf 1351717) (lf 1117005970372755534) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 7600977394952135344186) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 6272640672762163413028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 11879669927) (lf 1117024658647875696) (lf 11879669927) (lf 11879669927)) (node (lf 53331750395977) (lf 140751649718314) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 8781532981377116962864) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1215988393071165446) (lf 1080953531370700830) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16443138213) (lf 864785697729937448) (lf 16443138213) (lf 16443138213)) (node (lf 1728663) (lf 747675606019325964) (lf 1728663) (lf 1728663)) (node (lf 13872496543863466164312) (lf 9003056057440805912656) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056275651919880) (lf 1008908582051905594) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819325111) (lf 1008922876307046484) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 9002947934765865107470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 10847144912192639614982) (lf 954849992085504030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 7600959383852160712768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 9002803831672416895012) (lf 136904835899561) (lf 136904835899561)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 11544060048) (lf 2617319431) (lf 2617319431)) (node (lf 12819161231) (lf 918828892587393054) (lf 12819161231) (lf 12819161231)) (node (lf 132505178579145) (lf 6051171642093026263048) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347121) (lf 1153025970157371442) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13892706439) (lf 100067102187574) (lf 13892706439) (lf 13892706439)) (node (lf 11437512780695877238806) (lf 8264979106917989695528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 91263491948556) (lf 15101272277) (lf 15101272277)) (lf 17181868268)) (node (node (lf 10738679956) (lf 927848738507571264) (lf 10738679956) (lf 10738679956)) (node (lf 1153027620231053472) (lf 7600923349557583544374) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7315726437) (lf 1044925284241702948) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 57727649128485) (lf 109962706681928) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 9002947946860493013028) (lf 15906726091) (lf 15906726091)) (lf 3490127))) (node (node (node (lf 4899020805) (lf 112163273441356) (lf 4899020805) (lf 4899020805)) (node (lf 1369155863667154984) (lf 7379535385880762466334) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 696403) (lf 7674584199774221926408) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 1071971072872398928) (lf 2007157) (lf 2007157))) (node (node (lf 936845490254913672) (lf 131952938975299) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953526441) (lf 8855364989270316662824) (lf 12953526441) (lf 12953526441)) (node (lf 614427) (lf 130854232637452) (lf 614427) (lf 614427)) (lf 2105569)) (node (node (lf 12953329823) (lf 954873085252239432) (lf 12953329823) (lf 12953329823)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 104465953980478) (lf 15906676901) (lf 15906676901)) (lf 3162411)) (node (node (lf 101716705222793) (lf 900822189719748666) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551661581) (lf 8855446073854818779212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177901) (lf 140748628918310) (lf 16175177901) (lf 16175177901)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 1008918476381487180) (lf 15772115115) (lf 15772115115)) (node (lf 1071971074416656582) (lf 950352991003951142) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958095) (lf 101166881407024) (lf 1958095) (lf 1958095))) (node (node (lf 13624270987) (lf 878301993499017246) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357227327522) (lf 8855355976573503766558) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 680007) (lf 7674701293364533772296) (lf 680007) (lf 680007)) (node (lf 8121147495) (lf 140753326932028) (lf 8121147495) (lf 8121147495))) (node (node (lf 253975) (lf 878307492936286266) (lf 253975) (lf 253975)) (node (lf 21206900794) (lf 927847087897952320) (lf 21206900794) (lf 21206900794)) (node (lf 140752589619408) (lf 7674584203072756809742) (lf 140752589619408) (lf 140752589619408)) (lf 3318163)) (node (node (lf 10773348921001831055364) (lf 1080987066810892384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9150503897146556252218) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 7674593222366639472676) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 12819243175) (lf 7084306415907579953182) (lf 12819243175) (lf 12819243175)) (node (lf 12396716465226540220488) (lf 116010826219570) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107241) (lf 8781587024572645507120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365067) (lf 878301994170105896) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187349) (lf 1080958479844114472) (lf 16443187349) (lf 16443187349)) (node (lf 1108004269683425430) (lf 792714901499052044) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988130267224) (lf 1153052360450097232) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 153937533632520) (lf 1080971125435793466) (lf 153937533632520) (lf 153937533632520)) (node (lf 1564855) (lf 1117015864433901664) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 8781713106670514438158) (lf 1876163) (lf 1876163)) (lf 3293455)) (node (node (lf 100616656707719) (lf 94569275457576) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 9150485886046581620800) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 7674647265562168016932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 107214598701110) (lf 9597689991) (lf 9597689991)) (node (lf 855780697633505422) (lf 1080958479173025822) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178579089) (lf 8781289765007005958152) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 129754720993340) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 105564660326464) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 7822284270745919422504) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 96761050169356) (lf 16711950553) (lf 16711950553)) (lf 1999084)) (node (node (lf 1310868) (lf 1008911880586788928) (lf 1310868) (lf 1310868)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 801734202898137130) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 92919941079177) (lf 123156846215264) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 9150503904843137646664) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 7010528451209908797478) (lf 15772246187) (lf 15772246187)) (lf 3473749))) (node (node (node (lf 110510650499207) (lf 116561319952468) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 8264979101420431556638) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 6567788562548890320904) (lf 1728707) (lf 1728707)) (node (lf 13724918087124272316500) (lf 140753059119208) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8855446054063609479208) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 114354578489356) (lf 1663131) (lf 1663131)) (lf 17248952545)) (node (node (lf 12953329809) (lf 1080973874818842696) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167502018) (lf 7379562422871689527354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 17181376672) (lf 7449944167) (lf 7449944167)) (lf 3309867)) (node (node (lf 6789194545579406164104) (lf 1116994971833925690) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 8855446078252865290324) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 6567833617236861780010) (lf 130307497500845) (lf 130307497500845)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1008911879311720512) (lf 1400875) (lf 1400875)) (node (lf 129756332400836) (lf 950352988990685192) (lf 129756332400836) (lf 129756332400836)) (node (lf 13503521126143666995278) (lf 1153019372550635562) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 900799099506311300) (lf 131954482741360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766697) (lf 8265006123018195828766) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632900) (lf 828759097586614280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007283) (lf 140750239547452) (lf 2007283) (lf 2007283))) (node (node (lf 1220629) (lf 900819991971561526) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 918834391085056054) (lf 67624059232307) (lf 67624059232307)) (node (lf 794719) (lf 1044949469739221004) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 319523) (lf 954875284275494988) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 140750240350270) (lf 7986798631) (lf 7986798631)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 1080977169931173966) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 950363986388828202) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 1098979475960266800) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1207006482449645572) (lf 900827138461597726) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16308953267) (lf 8855392005370522796062) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038938879508502) (lf 8781587002582412951560) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 8781587035567761784900) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 918836589504331834) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 918844286689706056) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 8560081961807954444302) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 15369314469) (lf 1117024662070427760) (lf 15369314469) (lf 15369314469)) (node (lf 44535120437257) (lf 8265096210403906191418) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 6567833613938326896676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309885))) (node (node (node (lf 13221568645) (lf 107215269134371) (lf 13221568645) (lf 13221568645)) (node (lf 16040468623) (lf 8264898036627138740254) (lf 16040468623) (lf 16040468623)) (node (lf 114912858316945) (lf 140753058463827) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074417) (lf 1153049059767681072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113809185431687) (lf 878307491728326696) (lf 113809185431687) (lf 113809185431687)) (node (lf 134152365310100) (lf 8855256902879259574312) (lf 134152365310100) (lf 134152365310100)) (node (lf 729173) (lf 130852622024716) (lf 729173) (lf 729173)) (lf 141303956185305)) (node (node (lf 1302683) (lf 900825483422752832) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 7600896327959819272246) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 1062930883168141332) (lf 1892515) (lf 1892515)) (lf 3408153)) (node (node (lf 26940786663461) (lf 927833891879370792) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 9150503900445091135552) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 8560145024297365651492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 105562780491840) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7527091324072197799966) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 101165808287752) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818463007429755056) (lf 1044942878038360132) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114910844559497) (lf 112161730093132) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 8855337967672552390696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1062946276330831884) (lf 761931) (lf 761931)) (lf 17181884654)) (node (node (lf 10551960982613777367054) (lf 1080969471201927232) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 882802294725836848) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 128105521160359) (lf 900819990696493110) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634004080183119200394) (lf 9150593976835685220424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 8560081975002093977638) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342130965958639626) (lf 927851484065415240) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465414) (lf 129756532932620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 140748897353770) (lf 16175194319) (lf 16175194319))) (node (node (lf 900812294115631236) (lf 756694358199435294) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 132503030833297) (lf 7600959365160463040542) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 8781442887394336833544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712114405) (lf 1062963868517138492) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220755) (lf 1008906383028650038) (lf 1220755) (lf 1220755)) (node (lf 105015911276715) (lf 1116992774689718326) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517712) (lf 7674512145478718750734) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075)) (node (node (lf 1368227) (lf 1080976073842098252) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 8265042167208377647162) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 140751448309840) (lf 15638257863) (lf 15638257863)) (lf 3277107))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 129754184655018) (lf 1117009265485086804) (lf 129754184655018) (lf 129754184655018)) (node (lf 53331750412361) (lf 1062965521945559082) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 7674728336952530599984) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 9150666011339979096094) (lf 12416606357) (lf 12416606357)) (node (lf 1777815) (lf 1153049057083326472) (lf 1777815) (lf 1777815)) (node (lf 2023607) (lf 1153049061109858372) (lf 2023607) (lf 2023607))) (node (node (lf 819742003734659206) (lf 954865386523361338) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 1008918478260535372) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 8781532962685419290638) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 10846928731713944436742) (lf 837756401773658142) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 9150593969139103825978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205353373736) (lf 7674638258362913259556) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506497))) (node (node (node (lf 882795696851320965) (lf 92369916657704) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12819193999) (lf 837764099294576670) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573265) (lf 882780298318807048) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 140749434224690) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671480971) (lf 1008913530189774888) (lf 10671480971) (lf 10671480971)) (node (lf 11437260579116744491030) (lf 7527109343968265453608) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 936838887815544844) (lf 8120901705) (lf 8120901705)) (lf 8255332411)) (node (node (lf 10671579275) (lf 918839882200670272) (lf 10671579275) (lf 10671579275)) (node (lf 141300197695665) (lf 9150422830154240180278) (lf 141300197695665) (lf 141300197695665)) (node (lf 1597603) (lf 855774099891798052) (lf 1597603) (lf 1597603)) (lf 3522841)) (node (node (lf 57727649128487) (lf 100067102031926) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 8855392024062220468288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 8560226089090658467876) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 109964250185800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 167133284016168) (lf 8855256897381701435422) (lf 167133284016168) (lf 167133284016168)) (node (lf 8855446076609906933904) (lf 6125057697579801018376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 140750643200068) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845489248256136) (lf 123156846370912) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 8855355982071061905448) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 107764488110092) (lf 680011) (lf 680011)) (lf 16510730430)) (node (node (lf 855771900802154638) (lf 918844286085726280) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681079912863791333380) (lf 8265069186607118663734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 855781796473192498) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 101716168319113) (lf 1080963975791640630) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 855775192826740774) (lf 15906726061) (lf 15906726061)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 1117002668415320136) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 17181179987) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 801737494722134064) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 94568603738142) (lf 5033271307) (lf 5033271307)) (node (lf 8855301943827363070096) (lf 7600977379558972555294) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729159) (lf 1044936277747367944) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1071984262045827132) (lf 16443547861) (lf 16443547861))) (node (node (lf 1745045) (lf 1116999922186387510) (lf 1745045) (lf 1745045)) (node (lf 102816283967642) (lf 1116994973712973882) (lf 102816283967642) (lf 102816283967642)) (node (lf 141302345441489) (lf 6125057700878335901710) (lf 141302345441489) (lf 141302345441489)) (lf 3252619)) (node (node (lf 55528088969221) (lf 1008922877850550356) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512007) (lf 7822338323837052616762) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 6494001601647080685604) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 12819243179) (lf 774711505487986718) (lf 12819243179) (lf 12819243179)) (node (lf 62127843418185) (lf 101166881595440) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153029268558086192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1216014781350232070) (lf 1080971123556745246) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16443138197) (lf 900814494748966952) (lf 16443138197) (lf 16443138197)) (node (lf 2023623) (lf 792711602964119564) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 1153049061915164752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 153937533648916) (lf 1008908577555374138) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564859) (lf 1080980470345105492) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1153035863346249742) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 12282306727) (lf 1008893187614048286) (lf 12282306727) (lf 12282306727)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 1153018272636338212) (lf 128108474212521) (lf 128108474212521)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 11543904323) (lf 4764803079) (lf 4764803079)) (node (lf 16040583335) (lf 927836091842150430) (lf 16040583335) (lf 16040583335)) (node (lf 114912724066449) (lf 6124958618387998687240) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057660081) (lf 8560226096787239862322) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13892837519) (lf 102266125443130) (lf 13892837519) (lf 13892837519)) (node (lf 11437512784544503480342) (lf 8855274917277769089064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 855775192826560524) (lf 14564368585) (lf 14564368585)) (lf 17181868268)) (node (node (lf 10738679956) (lf 954868685058244672) (lf 10738679956) (lf 10738679956)) (node (lf 1153027619828400288) (lf 7822284278442500816950) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852597349) (lf 1071946882005975076) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 57727112224777) (lf 112161729937484) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1153035864822644772) (lf 15906726059) (lf 15906726059)) (lf 3211601))) (node (node (node (lf 4899282953) (lf 113259361976387) (lf 4899282953) (lf 4899282953)) (node (lf 11879686313) (lf 7527109338470707314718) (lf 11879686313) (lf 11879686313)) (node (lf 680003) (lf 8560027915313891016712) (lf 680003) (lf 680003)) (node (lf 66528306159701) (lf 1098992670636671056) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 136350985904248) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 9150512894450206359592) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608356753915930) (lf 17181376524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2105537)) (node (node (lf 15100813471) (lf 1008916278633300040) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342661) (lf 8855446061760190873654) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 114361558630480) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 128105521225897) (lf 954865385248292922) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947140) (lf 9150593979034708475980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 8560145025396877279270) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 1080976070419546188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936862535504150670) (lf 950356289807319082) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 882806693846089776) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 878304192522305566) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 9150503881753393463326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778311) (lf 7674728314962298044424) (lf 778311) (lf 778311)) (node (lf 8121147447) (lf 8560172060188781084734) (lf 8121147447) (lf 8121147447))) (node (node (lf 188423) (lf 900822184887795747) (lf 188423) (lf 188423)) (node (lf 21206925373) (lf 954868685662224448) (lf 21206925373) (lf 21206925373)) (node (lf 123709555343520) (lf 8781388847497343172622) (lf 123709555343520) (lf 123709555343520)) (lf 3326211)) (node (node (lf 1315106069256880132) (lf 1080987068958376032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 40136939708425) (lf 7822347331036307374138) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8560036937906308562980) (lf 66528037642313) (lf 66528037642313)) (lf 3178813))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 11879637135) (lf 7379454321087469649950) (lf 11879637135) (lf 11879637135)) (node (lf 12396716473473078771784) (lf 14161477692) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192107217) (lf 9002947953457562779696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956875) (lf 837761893560287267) (lf 9731956875) (lf 9731956875)) (node (lf 16443023509) (lf 1116987276863143976) (lf 16443023509) (lf 16443023509)) (node (lf 1777753) (lf 90170691190796) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 8781713156148537688168) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269787) (lf 1116994973108994106) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 1117024660526923888) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 936836693356052500) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 127005875314855) (lf 819747500822282280) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906181) (lf 7600977398250670227520) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 8560090981101837107236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 102265521307706) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731369638) (lf 1116987276192055326) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353737) (lf 1152999579059339272) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 17181376572) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 97317584773263) (lf 105564659540032) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669491) (lf 8265006128515753967656) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 855780690384781324) (lf 16711885001) (lf 16711885001)) (lf 17181868268)) (node (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 7527172402059630149686) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 93469226270762) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 128104447402149) (lf 131952939237488) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 8265069196502723313736) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469458493610) (lf 7231889380094826070054) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 123154966773827) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953460905) (lf 8855274911780210950174) (lf 12953460905) (lf 12953460905)) (node (lf 1990867) (lf 828753600028393480) (lf 1990867) (lf 1990867)) (node (lf 1675403390463279188) (lf 882809985133166652) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12013707411) (lf 837769590745808950) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 9150593959243499175976) (lf 34638710399027) (lf 34638710399027)) (node (lf 14094516378) (lf 129749620326412) (lf 14094516378) (lf 14094516378)) (lf 17248821441)) (node (node (lf 15100813457) (lf 1117002669690388552) (lf 15100813457) (lf 15100813457)) (node (lf 7822338331541218279556) (lf 7527136375461634375738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 104464342564924) (lf 7986815079) (lf 7986815079)) (lf 3326251)) (node (node (lf 8560118009301034123428) (lf 900825488254632000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062963875027697860) (lf 9150593983432754987092) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906480301) (lf 828759099868315690) (lf 15906480301) (lf 15906480301)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 58827831861259) (lf 1080969473349779520) (lf 58827831861259) (lf 58827831861259)) (node (lf 1695823) (lf 950373879711924232) (lf 1695823) (lf 1695823)) (node (lf 1648378493627318350) (lf 936849888971980842) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7379454313395251101828) (lf 136350381768824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 8855301933377975222302) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762089264516544363790356) (lf 7231916385199915925512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114405) (lf 1062957271447273532) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704425491) (lf 918834390481076278) (lf 5704425491) (lf 5704425491)) (node (lf 67624059232299) (lf 954863188104085558) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 1071971067906097164) (lf 778319) (lf 778319)) (lf 17248821441)) (node (node (lf 352291) (lf 1008918477656555596) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 7527172404258653405242) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1044942876427747396) (lf 6912794663) (lf 6912794663)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 96768634470564) (lf 1117005966950203470) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535523156041) (lf 950367284923760682) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 936845484885508144) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 147339658502154) (lf 918823944785068062) (lf 147339658502154) (lf 147339658502154)) (node (lf 16308986035) (lf 9150539910550412492830) (lf 16308986035) (lf 16308986035)) (node (lf 1777875) (lf 9002947931467330224136) (lf 1777875) (lf 1777875)) (node (lf 2023667) (lf 1153035866970128452) (lf 2023667) (lf 2023667))) (node (node (lf 10671546503) (lf 918841538850160698) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 1008916279237279816) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 882806691564388366) (lf 876645) (lf 876645)) (lf 3211529)) (node (node (lf 11611185285) (lf 756691608480841758) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 8855392020763685584954) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 828759099465662500) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 89620802043934) (lf 11074183301) (lf 11074183301)) (node (lf 12819194023) (lf 8855193846986918133790) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573321) (lf 639585914816921608) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 8781713125362212110384) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671497359) (lf 900827139132686376) (lf 10671497359) (lf 10671497359)) (node (lf 134152767963284) (lf 9150404808059149271080) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510288969) (lf 747687700647411724) (lf 6510288969) (lf 6510288969)) (lf 141303956185273)) (node (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 175926223028272) (lf 7822257256844736544822) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 8781587009179482718228) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 22542605918217) (lf 954855489643642920) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 7822347334334842257472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1153025969217847332) (lf 1925227) (lf 1925227)) (lf 3490121))) (node (node (node (lf 13355835527) (lf 107215269789760) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 7600878300367170224158) (lf 62126769446953) (lf 62126769446953)) (node (lf 8265082710607389065360) (lf 936836692550746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1990771) (lf 1062957276547874884) (lf 1990771) (lf 1990771))) (node (node (lf 114910844690577) (lf 113262785298510) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653869361651826838) (lf 9150485872852442087464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1071953475719790604) (lf 1007709) (lf 1007709)) (lf 17181884606)) (node (node (lf 720663361889681550) (lf 1080971125838446656) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 8855355989767643299894) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 936845490254381104) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 128104447402121) (lf 927841588460765238) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 1639371844329701452) (lf 7674647266661679644710) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 10994736881380117200906) (lf 954873081829687368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 950352989393338382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974511) (lf 7674701312056231444522) (lf 1974511) (lf 1974511))) (node (node (lf 1138699) (lf 878294296917508126) (lf 1138699) (lf 1138699)) (node (lf 106114751733905) (lf 8265042151815214858270) (lf 106114751733905) (lf 106114751733905)) (node (lf 972894631594852500) (lf 7674647250169005228040) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443547861) (lf 1071971067906097212) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408787) (lf 1008913531129298998) (lf 14295408787) (lf 14295408787)) (node (lf 104466155454634) (lf 864793394579767354) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944728738600517712) (lf 738678309348737038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 1400995) (lf 1117004870861127756) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 8855337977568157040698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1099005863165591656) (lf 15638257831) (lf 15638257831)) (lf 3309875))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303844) (lf 1080987065535823968) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434569) (lf 1071972721200316458) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 8560172052492199690288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789794827) (lf 1008895937332641822) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187379) (lf 819749701456150568) (lf 16443187379) (lf 16443187379)) (node (lf 1728711) (lf 8781713103371979554824) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 8707908152260916215888) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 954870335869190202) (lf 1543675913) (lf 1543675913)) (node (lf 1581247) (lf 1117004869317623884) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 1153029266276384782) (lf 843843) (lf 843843)) (lf 3178765)) (node (node (lf 10847144912192706764834) (lf 900806796556959774) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527523827993837576) (lf 9150666026733141884986) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915945) (lf 8560081973902582349860) (lf 136904835915945) (lf 136904835915945)) (lf 3522881))) (node (node (node (lf 1105927) (lf 107213659177000) (lf 1105927) (lf 1105927)) (node (lf 16040583339) (lf 864785697058848798) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595473) (lf 936823494652559368) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 7674701316454277955634) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13892706443) (lf 1080971124227833896) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 7600896320263237877800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729161) (lf 1044925280483049484) (lf 729161) (lf 729161)) (lf 8255266875)) (node (node (lf 12550660251) (lf 918841539252813888) (lf 12550660251) (lf 12550660251)) (node (lf 869299194036617376) (lf 7379562420672666271798) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8929278100447367282850) (lf 882795697656070180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 57727112241161) (lf 102266125287482) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 8855446067257749012544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 109412288176133265261412394) (lf 8707800041680603316260) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3440975))) (node (node (node (lf 1122313) (lf 112161125957708) (lf 1122313) (lf 1122313)) (node (lf 167133284139057) (lf 9150404802561591132190) (lf 167133284139057) (lf 167133284139057)) (node (lf 8855446076609772716176) (lf 6493992579054663139336) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577880243) (lf 1044949475108126800) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845490254913678) (lf 123158389948512) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16711622839) (lf 9150503887250951602216) (lf 16711622839) (lf 16711622839)) (node (lf 679963) (lf 114361557975052) (lf 679963) (lf 679963)) (lf 2105593)) (node (node (lf 855771350710796430) (lf 918844288233209928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 8265096208204882935862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 140749435043890) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 128105521160357) (lf 1116992772810670134) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 8855392030659290234956) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 1044926379994873894) (lf 16175177957) (lf 16175177957)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 927853683088670796) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967695) (lf 950352990869733412) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958119) (lf 7674647272159237783600) (lf 1958119) (lf 1958119))) (node (node (lf 2885804043) (lf 107213927727134) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 936823494652952584) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1071986461069115452) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 864793387331960867) (lf 14295408773) (lf 14295408773)) (node (lf 173727132655674) (lf 900825490133680192) (lf 173727132655674) (lf 173727132655674)) (node (lf 141302345441441) (lf 6493992582353198022670) (lf 141302345441441) (lf 141302345441441)) (lf 3260675)) (node (node (lf 1315073083908046852) (lf 1080980471888609364) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15503843527) (lf 8265060181606887161914) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 6567788577942053109796) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 11879669903) (lf 6715371534432717832222) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192781) (lf 936845485086998576) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 8560226095687728234544) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1216014782356905994) (lf 1116999920575774750) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12416491669) (lf 927836092513239080) (lf 12416491669) (lf 12416491669)) (node (lf 1630359) (lf 936826793187459084) (lf 1630359) (lf 1630359)) (node (lf 1693419988264583256) (lf 8781713142954398154832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056275651919880) (lf 1008913531397734458) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819325087) (lf 1117009267364134996) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 8781695092272004923406) (lf 1925349) (lf 1925349)) (lf 3162383)) (node (node (lf 11342766215) (lf 1080950781652107294) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 801730897652367396) (lf 132506789159081) (lf 132506789159081)) (lf 3260741))) (node (node (node (lf 2617368583) (lf 13087637648) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 954857689606422558) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353741) (lf 6493893499862860808200) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 104465953177660) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417992841) (lf 107214867365946) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015777091763) (lf 9150422822457658785832) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 936842186350477324) (lf 16711885013) (lf 16711885013)) (lf 2097396)) (node (node (lf 1310874) (lf 954870336271843392) (lf 1310874) (lf 1310874)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 140748495519780) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 57727649128457) (lf 113261241565262) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181279307) (lf 8265060189303468556360) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 8781713118765142343716) (lf 16040943819) (lf 16040943819)) (lf 3293521))) (node (node (node (lf 9740205152082650513412) (lf 113262785069134) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460909) (lf 7600896314765679738910) (lf 12953460909) (lf 12953460909)) (node (lf 679955) (lf 8781388844198808289288) (lf 679955) (lf 679955)) (node (lf 66528306045013) (lf 140751448506448) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422724115) (lf 136352529481848) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 8265096200508301541416) (lf 16711622825) (lf 16711622825)) (node (lf 1728715) (lf 104457765879820) (lf 1728715) (lf 1728715)) (lf 17249018097)) (node (node (lf 106113677910161) (lf 1008916280780783688) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 127555698163816) (lf 15369543845) (lf 15369543845)) (lf 3244331)) (node (node (lf 128104984289417) (lf 1008908580776837178) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 9150666036628746534988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676941) (lf 8560172046994641551398) (lf 15906676941) (lf 15906676941)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1117004867438575692) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656526) (lf 950357389318963242) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946281) (lf 936849889374634032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 864780749256523806) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 8265069173412979130398) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974919) (lf 8560172030501967134728) (lf 974919) (lf 974919)) (node (lf 7986896951) (lf 8560226103384309628990) (lf 7986896951) (lf 7986896951))) (node (node (lf 450583) (lf 900822190994817082) (lf 450583) (lf 450583)) (node (lf 1564735) (lf 1008911881190768704) (lf 1564735) (lf 1564735)) (node (lf 140752589619360) (lf 828759097989267470) (lf 140752589619360) (lf 140752589619360)) (lf 3350935)) (node (node (lf 11611218085) (lf 1117015863829921888) (lf 11611218085) (lf 11611218085)) (node (lf 57729796874311) (lf 8265069188806141919290) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 1153012775078117412) (lf 66528037642281) (lf 66528037642281)) (lf 3195197))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 16040468647) (lf 7527028273677414498334) (lf 16040468647) (lf 16040468647)) (node (lf 12396716473473078755400) (lf 116012436029500) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107185) (lf 1153035865627951152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113809185431691) (lf 837761900606865448) (lf 113809185431691) (lf 113809185431691)) (node (lf 101167016476820) (lf 6863008542915004121128) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510288981) (lf 96767761055756) (lf 6510288981) (lf 6510288981)) (lf 141303956299961)) (node (node (lf 2080595987) (lf 1116999922454822970) (lf 2080595987) (lf 2080595987)) (node (lf 1564831) (lf 7084387493895012302902) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 12282290311) (lf 837761899331797032) (lf 12282290311) (lf 12282290311)) (node (lf 119310502109321) (lf 7822338327135587500096) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 855785095276511268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375433))) (node (node (node (lf 11208302727) (lf 102264245608506) (lf 11208302727) (lf 11208302727)) (node (lf 1071953479747289230) (lf 6863008537417445982238) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085524113) (lf 720657313366704136) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107210014896) (lf 882809992917844030) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 114909770817679) (lf 107215270019136) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091751) (lf 8855301938875533361192) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 882802288551657484) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17249001711)) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 7822320307239519846454) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 855777398426681386) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 101716705222823) (lf 136350985748600) (lf 101716705222823) (lf 101716705222823)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 8560054953404329705510) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 110510650499205) (lf 123158389719136) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653521) (lf 9150422816960100646942) (lf 11879653521) (lf 11879653521)) (node (lf 1728659) (lf 7674593206973476683784) (lf 1728659) (lf 1728659)) (node (lf 1675405039932047444) (lf 936853181466918972) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 837769597792239670) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321749) (lf 130849266171916) (lf 6510321749) (lf 6510321749)) (lf 17249018097)) (node (node (lf 15101075617) (lf 1117002671837872200) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 7822284280641524072506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 129753110380604) (lf 7047274567) (lf 7047274567)) (lf 3178801)) (node (node (lf 8560081976655523119240) (lf 918839886764146752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114362968260804) (lf 9150666041026793046100) (lf 114362968260804) (lf 114362968260804)) (node (lf 8855504637150434525356) (lf 7674638261661448142890) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p24153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74c63f8ca105b2163c0e0801b00d601a403282a9055a0abc29c866f18c2329c25d803b0ac6067436487630b821fa41cd83b50f721af664e830d86b2120c1b74065991200ac63985e3038a31fc0e182d90322074c650858f0382019462c801f03060bec15382ad055e3184653803b0ac61af4641819d04361d6c3af854f107620ac2b387730f420c3465146bd8306025c104877710561d7c0ce45e38bc63c0464485e305b20644603824b048e329464d8c971e4e18747618627194232a42b381e50d791c4604b87109e03320c64b8f010eb620ec3b98f2b012e316412b8253194a326c760c5cd1d813c9e780834304d71d74793826a9e5700ac6398183041a1c442e682ff1e5632922f1c5e310761d6c780c02b18e63c041578ca69e0700ac6398037189d3c060c185630331178e63f802b18e6060c1568c61192e178c641878705fe326c65486e10e1b32942c185cd1e01178e0158c730306322401d81970ebe20ac3d08733189e200c3868c588b9317242f14803812202823c3c7730ece082c104852b0b97001c0d8430d85f600ac63981830b96320c1868c9b192e0d0c18c471183060822386c24d1936325c1a1831c841f1b0c64941af8f0620ac401402b805606bc0ec8c92835f324c1558c8f18fe00ac0e187871906061c1078c9303de32842c08f030eea1c443b481af0596326c77e8c590ee61c343bf8c8904b23294313826c9e0731fc0158c9303de32842c087871906070c7818f178602325a781c187041608242988007001606c4407829e9e03061c3b387730362001c1064731907a1cc22f2c5e5194523ce420882c90171734652470b8e1600323c3cc93101617643c3480b8056076463f818503de32841078c89194a189c0cf82b90556329c64785550cd21e1c2ea8ca30cc223cc4054787992e1e1c1558c8f05fa326c15b8c6101ee00ac0cf82fb03de32840ec8c7f0b0206140e1820f0316087439e824d011e1da462c80ed189e1c4402b8855006a1c3e387800c8f0f1e1c78b482590561e823c3c7870056076463f818505720adc6538c610cd203dc14f47878056070c0ec8c7f03de32842c087890e221da439ec185035e06c416580571936093462c455d904a20f440042719e3e09c21fcc3f909f900ae7818ca719263cd42ae804718c23c0c653804b193a120c64b802b0022324c0d382ab191e062407b810b0e7a1c343c3829f06023c046414f3790761e1a3a6c1390e471c8c3a64f358cd23c5e1558c8e8abb3c0c2ae86da905319f4085871b105115762ae8c611926325c7818ca7031615cc0d482230556320c6478187060219a407b829f1e2e1e2c4158776901717242bd85e30a66202c41d87f88d7b163c0e085bd00d201ac36286bd09753cce1af83829e6316242df4f2f8b1216f23dbc7b71e5b204c4134f2b84aa326a794c7311e4f20f43c04f01989e32741078c8903160bec17e821d193617541268ca3080a3c02781c2b919252046781820c8e3f1c7c4084f2590761d9a780c3f31e013c8e0d8805718b13c861f380a88e2b1c543b547ff8a661c7c3ff45cb8b96082a78fc76710761dfa78ec12b05cd3c6e3bf826c9e331b446544f17989e024c1044f158ed220f43ba4f1386be012c2bb837e9e23090462c474186be012c2bb83808e371c6c3a048239046154641d8772841f083c2a88c92901f1da441e87888ab712b417343719dc60562107c371193a15dc1128ca3192e313c10f8c83034e172c2ae8c61041e323c1598ca70ab6318401a80930b96301c78885e50152203c39ac7e90e693c461af83e706fe0e0c787c4d50921083e01a835f0126061c18080f7041e1dcc386872f0e7a02a408583e709020e0a2aec2b719250dc6627821f1906024c1128ca30b96061c64b855d07e600e41b88c8f0602083c781c7730e1a3c0a1b8c03906b20ac41598c61194e120c05483711e1b1ccc3dac82b0f6915460f48f0b193a1544015804718c20aac15c8c8f194e325c0c480f70cd2120c0858f0d0e7915460f48f0b193a062c0d482b705560ae42a88c61191e329c64b80f709060624334867d10463c363868787053e0c0417e8c83046a326a785c18b009615dc0d44f0990561d7a783c55f00760672782c5db013a0872781c72f01513c0613280ed13a93bfe269851c9dfb061c02b81b09df721043a74ef99df63be421a842714493bee77c8a130856283277cca17143a10bc5054ef780a616040d84ef5840207ec2b685ba9de7069c08882c69de30524777c09d09f93bb61a3883110661eaa28bc5170dc93bae25081369dd320743e245c589b2117c28e40c181820ef22e1c5c50a6a170a63ac1cd038a31d2773c44307ba10721dec14502cd0ed61de83b509750f460a6802887970f4425483ca9dcb0d7c24585750705175e2eb84fc9dc7051c0a480289dc31fb42d6c83f0fb116ae2d685250b551f4e1f184228e431c843e94edf87220f74220841c9dbb084c1894edb8722108276cc4510a353b5e12883128fab1d3c42087428f671ecc41e87d48c0b15ec2e686049dab15a42dd4ed38bd63b462fb854e9d9f17b42fc854e9d9b134435b4ecb864a3b12764c6250c423a4a763c505097e13fc2884169828a05a2762c12102c13b0e6528ca30c463222286c4cb0a193b060c382ff04153afe0c1819a989b3afc01b803118993afe665802d18e1) (q (ReplayFast.packedGroup 6 0x32241a18c96801303fc0328c89032a326c0048c8f005631cc0c18c9300d2316411a8c7f04ae09246528c830b9a082c3ba883d0f0209a413781c303a618747618ca1041e32a211ac2cb038a09a43c1882b04aa172a034c0651912065464d8009191e00ac639818300d231fc16581c500ae09a478f81ac80d3324c6548235105601a211acc93195203fc0328c89005631cc3bb87830e2209a41378c830386074c30e824b19423b0c107c58f0d8e07862b385bc80d303fc0328c890012323c0158c7303061d7c3c5852503a632842c780690d8e14940e185690b7a192c2f28ca280d3329c2b1866900d106762b485bc81ff065464d8009033a323a032c19519360024647819d0012323c0328ca70cd200ac63985630306083c64180ff18fe08f40f08c59012e08443bb882b0ebe1e2c034c069053d03fe1078c830012323c0328ca70cd200ac63981951936060c165829b0f1a204c3b6877901fe31641228ca50b9a160c11a40ff812e015c07f8210841f00246478065194e19a40158c73032a326c0c18237046608e462c8c7f194a0b2c02b85830536203c0d94065805631cc10780650abe3c6465142558a52060c12a420f832a326c0048c8f005631cc0c1852b03c231fc165820f194a08e41228c8318b20c2402b809703661da441e87750411083e0048c8f032a326c0ce802b18e6060c0f08c7f0a560024647819519360b2c2e68c83046e316402b81b30ed220f43c4853105350786119823f1016320a032c19519360024647802b18e6060c032820f059631fc6498233047e08f46418ca518b20c242bd809719420844361877703c220ac651875f0bc9083e2bc819519360024647802b18e6060c1c18ca5047208fc1228c8318fe3164184858100ae025c65082110ad219143bb882b0ed606b40e1820f0b790e0e296819519360024647802b18e6060c2c18c7f046608f46418c590612025c1088777105609563c5829a833b0bf464b4069800a0672032cf03192e0024647802b18e6065464d82fd030606743ad883b0ece1dcc1058069190631fc11b82cb00ca316211ac1b3000e08420cac235032a320a11ac383005631cc11a82471912071463f4195870600ac6398183032a20ac3bb83b51912071463f825504a616a22f2c02b18e6060c3274195832a1d7c2f2464f85763c1c63045e5805631cc0c18f03033906563c58009191e00ac63981830a52065463080f71e2e0a7a0cac02b18e6158c6538565193a0e0c0ca85270306012477283e7189e024c4084383805631cc0c1838318fe091c12a82531906329462c858b0eee20ac3af85248b97060c3af876b033600040d643838b96320c0158c730a4a0e0c3ad8c591076096438645cb8012323c1278ca50b061cf42e587668013002464943b58486202c0158c73030609041da4069846601a464145e1904a1d7a2e5c83b0eb614920f0c64f0ace163c0f085bc876b0ed462c45a9994a31642c5c5cd076914960158c730306162a1c1c057030616a40d885250a5606641c183b48b53060c3b38769107620f43ad87750332149c1da458b9e06065a031c0630975145e25585168a6f204c3d143b5812e0832034c02b18e6060c03440ff8a5606ca004c02b18e603fc0158c73055e329c2b1800905f6060c0ce875f10561e8418d8c96870715443ad40699d8201a410442db8fd21ee216ccf250eb503fe01d82ad18c102a60c1819c80d71d7c41587a1063501a604b8ca5048a3162032c05703650026034802b18e6060c1578ca70ac60ab4630803b033a1d8c3f487b90ec2204c39f875f10561ccc406875b10761dcc64b80650322301c62780090b5231fc16c81c9194201ac16d82a90026009c07a80ff021612042418c9d015215ac1c083b50b16153a054c53701520f9c1c142db805631cc1578ca70ac60ab4630803b180e0bbc16d82dd0b860e6c1da86bc8b53019411f823b0466329464d8ec119050b661568c61005631cc0c182af194e158c01d819d0eb620ec3b3806505b216a42c18239194916a60158c73030608dc79142d9989e1dcc3b38c97005631cc0c18c83012608343c3852b05fe3bf47888c9a8153171c0158c730ac602a40498c830baa1792004c2ad18c201a40158c7303060abc6538563007606743b088130e7e01940c881c303ea077c1768ca118fe0aa4009802701ea042c2418c9d090216040158c730306158c01d819d0ebe20ac399875d107a20043ad883b0ece172c05483e707060df42b8839b194616a42d38675001101a603282ad18c20abc65385390a8e152c33382d9038607d465081df18fe32a42f08ca3005631cc0c18563007606743af882b101a01a42c087330eb620ec3b38c4f0b9602a41f385e784ea17fa2e5c02b18e6060c2e545e1805631cc0c18563007606743af882b101a16043b08813104e1d7441e88010cfa12042418c9d0bce313c004c02b18e6060c01d819d0ebe20ac2c087330eb620ec3fc87670d92002400385330bc202a2364c581005631cc0c181b08bcf169c2f3839b07ce0dea2e4c61f0b9101a60158c730ac61874324865300d10b6603282ad18c20abc65382d90d5e0a94654834d05f1178e1ca802885b3199c0158c730306158c01d819d0ec2204c413867880d700ac63985630c3a19143278069994a17246514065832200ac6398183180e32242f181c3038a) (ReplayFast.packedGroup 6 0x141428887f30fde1fd441988370e8e1aec35c8673094604d409c8105090601bc36d82c713a215cc7858e650b7a14fc1c985ff08aa0f227afcb231ebe3d967938b1c9ec7047c16a452b8d5614aa304c68f0d0618227afc23509963d7c590859f1d8e1fcc3fa88371ec31aec33986d69ebf3d6c46d88df1ebb1b747ac86d89eb7236c46f83af8dca1b7436b86850c1104c611a8b23163e2c5c2d183af02622c72793c479022a3c9a1d7cb17164608d41d78ec69eb317a464146dd8bde1a4436e4e7b964608d458b85a30b8639ea228c4510a391f1605686ed15721d2e30086328e9315b42df46818bca0eaa246c5050d020ebe3f987ef0fea20cc41b87471e9d04c623c807509a204c4251849f02721d243a5881d0fea1f1441b83af0d760d94339848c9e9f134403a85a31e9d3d5e2828510826311e426885a31eae1ae42508835106e20743fa87c50e960ebc0988365020a123a7abc4d100ea168c09c80650d71059e28481669eab04144064f4589323d123e1c8330f853d4e26781389ea3214c42b854e9e9f3d0c09c47578de21d5a7a6c33f10351e2e415878a9e9709bc35c477986762c0237fc6ff0ef13b960bc8ee49e930cec37647b98c6610342ef87b8889f183437284b50196113a7a3c69d0d7101a619e8068890f11cc24342558a1209527a2c509068e1ea43d5884110661d3c41881611e87128c35c4f418ba2320a78bc38707612ac636d82c10586011c5584edf8c7232764188833103131fe3a78841105a1ae251ac4d714692af6133834695770d9c1d54ab9886e10e42188b19162e3b7c58d4719801a1fa438c4ab7823604d2559c33510352ac62b981a88e7b0ccc39e47cd90821f3209dc26713b904c609d849902611ec638287b0946b11e4248420b88f2082a4ddc7af0691206e378876d8c1e1ba23a2c81d10351c4637786a30dcd12463448490869f134478b4235846a1c441a74235846a1d141a742e3821a04440144117822e31fa11acab905c628d455882350d5a2acc37686e70de22aec4058abd099214141a7861b156e10c428987eb10821d3c4dd81710ed928d611a8f3d05c70cec11a42e185c212e4171434f846a28d4175832b193a0d3a79fc6ad1e753cf60a5873c9e771bd43734f278d26124251ac80b157a13447938a3502362acc7958ab10c9e1d3c42087431e6a04d279cc6f30a413cd6082815a9e57052c0ab4f27846a04a4793816884ab058412a83469e4f0cf411a4f239dc6054a78cc5ad105d3c3e23c8f0e9e2f04d40328ecc8f3720fc3cd4aaf88e60d9c24248f391e60b423c8c8410f2108d611a8745155d3c463098c82955f08d437a8ab5146a055c11a8aaf02962ac4193832f1b093b1615d815491e723cc3c84ec3829605526bcc3870fbb21043ee84a499071a9c355854e956b05cc55a4c618dae1b642e8856f0bfd2ad6413833109721b9a11ac2350e222abc55c811f10162af4264850515661a746308ab5146a0c9463983470de22aec64188410e9e1e4476287c105a204f455882971e2d320e26485051d851c06380834698c32abc4058abd09921414559869d156a28d419286d70ce63b344168831108220cc3a787ef18c23b1255acc8304691ec622e84d90a3508d640582f91af608d437d880b157a2aec4dd85c5156a170c2ce8d76846b2ae45578ab30f6228d4192880b157a1424268812118e60d1c17c8d7b046a1a74788813d1d961d3c37886e110822aec6bc882d0c4e1ae2788c3250a1204840aa8f11020a210409a874f0e8e3b1441984e90fde144278bc33506213b0e41687eb0d7218c428947b1955e202c55982f91d862ac4190833f1ae51ebe3d887ae9e231d0c35e81348fa320743e84f038be23c0622d84009dfb1a4c36b4ee588c61482761c337029e05ac06389ba9d831c1c28f4ca78de6147a651c4cd1943167435c4c9d850226ea64dc129067205a2227c44f08411d663d88758992f116428e479390661e4a649c135191f1fbc352c8330e8d1a8635286a10a9d320e0b889ba98ff043c0144c738f521eb442087f50e9e1fcc0b08c6189d2144262cc8410f220b42603c11f064e2092413c33102d105360a6874e904b132c28281430ee60582338c47d0ce1204619b86ec901b11e4248480b8dde1e32400c5050d011f6622283dd07fd1f06090864e8f730f4c20147a380de04e2046c12901191e5e23c848c8f1b1a2c36b47898fea1fca3c3c17d07051de635187568eeb05f428f47738faa04d23b6ca350ed7046c327408d82e205a2045c60f0dd5003e045800f01191d9e19f86e68ebf184c30b854e8eaf183c372474582f626ea39ec2a106211826304860b0a9d059e08d8160829b21043f540c1824e030205dc14d0176059a296c4c508e614b2388c17d13751c363d887968e133b1c1a287018fe61fd43d6464589b61912364c5f10db11af608281548d0f020c1e6464582fe1912340c4cb0a21193e284832302860582322c7090a3d17963ec883f0f81172e23984bf091216a67708ec68a5b122409a87d9107e1d121c1c4db070514ae2c486e48a531a04343854e876b1fd43ab43838e02147a14dc6b704df1fcc3fa883684ab1d3c42087a8846b0c946b9419b807e066a107c4d5091d082e1b9848e832b134409c40ff80ee1d9c41d872480d31ab43734065906e00ae3fa874a801300240ca8c9b00ca))) (q (ReplayFast.packedGroup 6 0x39d42418e631cb20b1c18e88310f4a0f9c39a80ab19dd0c5e0388b2309a205f458f8b1d09fe143c3f786a50fce1fac77d8473071205c4527811b0a1202ec09a82ed16021a743ee8055062e0e8435c4317805e046c05d81c311ba2364387807702821c9c39581610f3e1e14193831704d209fc71342a185420b82292c4b50d9501ce0da82e080e305c40be8a4f163e046c29280df01c6039c2488b1d00e213fc2864071899602ec46e88d9163a13fc77287eb0fda1fbc2d686a5100e2c64419883b162e01c40398367090e041c17b8d27105633b241dc7cd1df6046c05d81c311ba23641cd844909ba16e41e68b1b070a13cc02880af0e1e04d2419c0bb05ee20c410185b90ad60dea418c1a503463cca403c4ff1dca1fbc35287eb0f9a3bec265811b07ce11542228b17163601c4039838709e602bc09a80bb0386237446c81070e160bdc397877f014609a466c4525900e12441c4c17d163e132c0b88a4f023602ec46e88d9163a13fc77287ef0f861a940998105020e04242928b190012035c03e808106fa2c5c1b383ad1a0234ac1c4882b9006024438987328a4b070c46d88df07ce149440ec079102b01f41b845258a4a313c404c7630e6a02aa403c17d163e05c45278491099602ec58e84ff1dca1fac3f68efb0f9a16b44038b1710122c641b38487090a041433982f71cc6204e78982c69013201c58b807300e201bc08d80bb07ce20242438365073a1f6458d84f3015a09fc0764809823602ec46e88d9020e0bdc67780ab0e661c4c0a0809102bd201e037811b0176070c46e88d9073613742dc874f079e0f2c58d838506ca13cc24380af01621c3e017810700ee1c3c39347fd80c212ea3fdc2830cc11fe609280288f73141c3dc44f38a0e13ca2e5c50518e5172627f85ca833715940cd45538aa617223fac1cb18e91fa60e78ef68a27060c78341638a12058a0d6c18503590a7e2828512853b062414e420d83120a7a0d8c185036106ce0c281b2830f061c1064209830e0822108c18704210db61ac836c86df0d641b7419983060662207c507081d12262398488890b11cc242415f8a12057a0b2c50902c9105628384148827141c209440d8a0e1032208c5070821065e0c181968e3b1fd438e47c78fea1f1a389c82b0e251ca641587288fc320f43f0470f907a1c3a3cfc83d0f3d1d7641e875c8f9720743e547bd90661ef23f3c83310611f7e41f87de8f9320fc3e444f5908213d23ccc8410f311e9e3d388148fcb1e9c40347bb8f4e1eea1c7c7e9071d1f5e3f487d68e771fa439d472b8fd21caa39fc8130e7d14ce41d85328e1720ec385473790761cda2e7c8090b9d14ce3fc85328fc71ff429947e18ff614ca27ac7e509e91f7e3f384f4894b1f8425247bd8fbe129238ec7e309490e3e3de838e801b1c7400647178e2e0032389c71300193b9e09081618a120582772c4cb0a1f14142874ed98d3a3b32765c5091d953ab63828ee4904f05cc413420f88f2083a2c5c1870b150dee1af837a87030d7c1c0410388fe040a0d4c18b035107060c681c0892711e4249448f88f2123a1f2c36307c90df61af837c86ff0d7c1bf421d831e0872154c1910551114626c845086570cac79f4e7b8d4e19c2656c18f1e091d3626c8ed88a2b1d3459040bb817614544e88c6982fa2ae623186fb0a41145655c851513a22c8c11a8b210b3e237c0be87750b8a14842698b170b86116458e8075195a2c641b38c691d59145628a89d09ccb032c7734c69808a0df228ac23502fa171458b80751572170c5918b210b3e31a465384a90a2a362c21a842f16322c6c77387d9018a01140444ab98f0e2742558c129067205ba412cb1d0923135c24847f3863e059a248c479022a12423e2c11b023e293c2888b008177202c05d44f382be13cc207474f872211241e7474d88622ae40658b1a8e8f0f541fa450d8996141409c8c8f0a190b8e2658ec70e9a1fda098c11b104902ee09882f916462c7c11a88db11be02ec58b848d09fe140458e8b1908f204547938693092612ac78582c505ae0a9437686db0c2e3b4a05dc0bb1e4e2c7458f82f9046a2c8c2658ec70fe61fd441b82e30f8a1ab47ad42e3963e02ec7938b1d1d8e1fbc41987470fe61fd440f88370fd621043a782f9046a2c8c26585050de22c842cf86ad0d721aec2518673026a1b6c08285df13a20b8c288c33d011902ee58f8b23046a12ac26a8b1d017614423e2cb210b3e3d8205dcb1f09aa2c7425582351646132c28288db11be3b1c3f587f30fde21043fa88330e9e20dc40f87470de22c842cf86b90d76128c33981350db604142ef89d101760b8e5278159027a059c0af831f0f8904c658f813109560b8c26f8235162e2c8c2d18ab11cf6236c46f86e50c1a182458d86d3085a18ec31e8e6e956308d458b80751646168c3788b210b8610e46bb8c951cde1de6071800e85c72c8c58f82e309aa2c7425582350a23132c76387f30fea3d6c41b86e71642167c7a3877885c7135458e8b1f095608d459184cb11b6237c76387eb0fe61fbc42087f510661d3c41b87470de22c842cf86bb0d723d1c33984a3160204d4558810509061b6c15082c713a215cc5878f0b0176399452785bd028616240b3831f0dd902ee0a284ad02e203040aa80bb05c504c67b28b1f02623d7c3788b23046a2c842cf84ff0996) (q (ReplayFast.packedGroup 6 0x27327aac4c509962cca79fc17b13b53c760bd89de9e3302a43ddc7bb0ec93c1e30a86110a9d3c162b8837e8e3b1c7441b47598eb220e277bc39108350fde27883f69dd717bc7ac4ee189f6100273ac3870f3d399627f84bf08660d9c0644d758fb20f746b3c3810ae21002068c0cd01a200a26a8c5a31e8d350e0db806c9a7b1bbc680c6a30dc933062d9854e98eb186c2114c738aee3cca633c7d10fe1317e214879e989f0c9c591c1431dcd2c8618f86010dd92c7e30b86130a512c762e885fe96370c7c0dd4b198de2210258bc12907790ece1d983b109063baa587c11502b10b9609486ad067a0b92580c6ad067a1bb2527c14b0db21b5c27e856f0ba617fa4e8c4a30d6d0c5e17683168d531aa4152867091bf134c79348db8de62106356833b0dcd1cf60a5873c907f134c28d406581e201947a345e58c36107a092c3b30bca1212081c1250205002600489d0904b320c37245d78ce63d5220cc5d708320f923fcc39108391d3e26a8f268a2b0f841ff40f1823e04e205dc04506f900260048c690175002605d800901e2145458c8b21086a171458b466582561fe228ac0bb0012109407885210df6325c2548451162e2c842178e65163503c60be80bb8012109405d8b1f0a2a0a4c3328b19086610a458b8b1b01021d3c06580f08e9f002458f8665163210cc58b84250176020428a85b708522c6c14984cb07960d943a784d5163a2c642808171149e03b40568f5702361fac3f68efb0b5a057c2438807827a1f6e08281588f973ccc2b885750db519960048b1f0cca2c5c2168b1b0a2a10941ee85f10801199605d85150526002421285b70be21bc433247218ce61b6a340cee10909145658f8515001109ae1b3848707ea1f2c3ed4153835607fa064c4870b5a1fb4287400984d603242318b2108be2c5c0a98b230b3a113458d8387099e116458c80091e6a137458e84d3194d137628183670d02121a139c40d0c661c8440f4153819200241c140c980122c7c0a984770fd61f3426e81190942047c08d8b01149e0cf4356816d015a032458d82730dd913760a98b1f099611dc3f786a509ba04d23e2c14502ad137600480bb09ba01e403e810511b6237c79144dd8f8a041400484dd189d16e6091802889bb041458f815308ee1fac77d800901763b0c587814318cd054e58f8b23107e054a209c33f0e2109ce300841282a709ac29287ef0d4a132c004815300de036c639813282a7054c26e82728a4b132c14f44dd899602ec27f88410a1e1fb43f785ad0d4a1224243867306ca137458b836716321f14099826b001202ec13f880701d2031c5274153801202ec46d88df02a601e403e8f2282a72094420800918be132c13580bb09fe143c3f685ad0912121c339836509ba2c5c1b38b1902a60514527827f100d137626e85b90a4a0f3241fc83f163d319604f8028907f2c8c412826b001213fc420883f18ca143406d8c738232046c1de8a4e907f132c27f850f0fd63bec0828009017601bc097883f027a05145278c6782be2376056827f01d120fe00481548d7b01bc09941038546040a2cdcf19090909ae0048f3900122c7c1358d3d11ba09ce08a8b1c84d709cc41f8b23001202ec0e18d7518ce07e40f681f30102362c6a88d67162e166c01d859d04d63afa139c0090d7a09cc58e81151a791af600481050d7a313e52788d9828a055235ec0091aea00bc097810500de2c7c00480bb03863b0c58786bd0a02330407980ab03d207d43998d5111b2362a35ec4cb0a1e1fac77d80090176050c0af80ad04fe03c2139cb1f001209cc52781450d7a237627f84cb017635d428787ef0d4a04d408f82ed160120c62878ee1091109ce58f84ff107e132c00480bb023635d428788310fd604d477d82ed04e62c0246cc5591e123afa420c2f7017520fe05d800905ee35d2409c81309250c1618284f4907b0e843ee4389836a098a18bc1b505cd06ee0dd8f1c80e316741d9400980e22c8c0be8b1f00120c5c1c48b1c903b19cc76c47a58fce1e9441983650ce6124a1c4c4d1022a11dc3498f270fde124c26a8365162e1e9436b86db0ca22c8218bc071164613440be8b1f09fe143c3f786a50fd63bec00480e701be05c4527811b017604d408282731602056409e814b0292058418f81b504b61ab437685d9043909ce082811b02b204f40a58161064e2c3a004c0bb11b6237c18b8273022a2074004427387120c5c0b88a4f023614240be8b1f00e22c8c26880bb022a11dc34987ef0f86350c240880d1cea124c26a8365162e09cc24f86b107550e260b88a4f023605f458f8071164613444188139071204d2418cb2309a21a94418483b84de0a7a419c59d0d7520c63f7829e90573bec3f5829e8f4b1f0c3f3859d07561c6e24f86b887130c5c0828389162e12040b88a4f023614240be8b1f00e22c8c26880bb05da2c0434e827308ef134414f42738fd61fbc3f386b9005e070c2ce83a116421f741498477186e042c139871b0f090e260be8b1f00e22c8c26884d50416203458c86730a02143c3f787e70711182630486e48f3f0f54206438981760bb476c8b00862f05c4527811b02fa2c7c0388b2309a22c741c484ff0a1e1fb43f785ad0fce1a9418b813500de2c7427f84d1017600bc3cf8673090a0d943d28b17074e1aea3d2c3cb0b2a1aea3cfc105163a) (ReplayFast.packedGroup 6 0x31e22fbcd9518dd15a62fb86d886a30d440ea81c918f50d466f481c719210c666dc82ff1b4106a60e48198800b1bd437481a91dfa001418c823906a20a5c37a86e9000a233c2e88efd063208e4187863f1e761aac3538cbb0bfe1a4436b4351847e37b46ed82fd1bb106a637a81a90db10a4647d88ff190506a679d86ab0dea1ba438881a90c760bcc7ad41a98dea1ba42e881a90596001414b8f3b0d561a9c195856905e60a441a888bb04720c3c2ff8e0d11f623fc76845699e76001437a86e903520b2c14b8711065615a411c830f157e382457f4abf8596383455f88fb11fe2d34775859f169515a637a80051dfa0c620d4c1a90ad2233a31dc63b03c115a637a86e91dfa00141a08319047235342b485730ae2371c7084d4d9e761bd437485d1052e0c3c00286ab0d4e1c4431f85ff1976382413e81e09977235446b8ed091a3063c2ec8fed0439233e37a86d886330d04474835283531bd436c86f50dd2001418c85d11e7609f40d48235039236fc1a58d4c9177069434882c08a6326842ce89768a4f054427e43199e76001437a835105e61b6437485d1063206a62b98fe703510c6645d8234800b3cec35586a70d2e12d425586f50dd21c4419583410db21b5c2e885f90bfa17cc3498fe71e663fcc7fc81e1000a063c1108ecf06a60c6429382cb0a621a1c45dc1c9039a36a2343c01f119e23442ce817b0d0e231a298ce2b1b8a3a0474e81c51f1d149e48589090a063fbc0bf890e86330cac79d86a70d561bd436c8ff90a4e1c442f981e10dae3fcc2fc85fd0d261ba42e88fe71e660d0418c8df51bee37bc6ce803f0aca3fd47b943198dea1b5c36c800504420d4415d8f3b0d561a9c1958ff90a4e3fcc1a08d9f06321d8429b831d1be50c662ac80a9033200ec01b81d3197500161958f3b0d4e1aac37a86d91ff2149c38885f303c21b5c7f985f90bfa1a4c37485d11fce3ccc1a080050632377c6ed8dd91b263fdc6ee4319852e0c3c36c83191c260b2c29882fd1b46072445c88bb1d9d0c6614b830f1c2238247fd4005852e0c3c1958f3b0d4e1aac37a86d91ff2149c38885f303c21b5c7f985f90bfa1a4c37485d11fce3ccc1a083191ffa00146e3cf091b8900167428301000a371c2984e859ffa3a1218ccfff063137b618083091bd93ffe6f98d9f000b156400243199bee37bc18c8d9c9e133a0474e83198aca00161808319000a1e843ce8f090aa202a400182109ffb0c247fdc2cb0a6323ec47f8ece8a4f06340e0801f1d9d0016298852706020c643d08f090f1602a4002820c9ff30bcc14283509fef0bf418c8559007e3fd63d08f0901513fce11282b906a13fc67f88ff312f610dc4b74ff3887210cc4c64ff1933a25dc21789909fdf22ec4898f4b12293fb60128c82906312fc41842918dea0a4417983509c1b0c2417e8e0c9c133fb418482fd1c113fb674083011c213dee25f8f7a9fd715a42de476d8dea1db27c4cf890d71371e6e382cb1b3d36560e78d949e9713242cf8f4b1ead3fa61938e529fcf005400b8c829fcb134c28f4fe382e61f127f0c4c91ead3f7e272850e9fbb05cc1a94fdb8a02143a7ecc501086e143a7ebc18d031607fa7eac14b02b13f4e641854f0c2e1b92304c6d90c121b5a2ebc7e70d4a175a41dc4c9087220ec65042d3830a062416944ed89da10327e8c73f02153f3e26881348baf134476c85d702693f360dc85929f970f8c014420b89aa082a2e9c5d307c93f26089815a9f8f01e406180e88c133bac3044fc5881e1f442524fc39dc6055a1e8c12302da05ac09383d09f8302f406180289e2305240a3807d00f200a21ebc6e71e221ba21c7c4ed07aa0f5c3ee87e300aa0e3a7dfc5a70fca1d927dec4ad096e0f327ddcf3f1dcd3ee612581fe9f6f0e64062841c82a716540a94fb58ab23afc7d9c2d903613e660408f988f771eec1b64123824605a2768c5d11da13ec62fe86d89f5f169c03b88058e5620127d6c42908230f542084fab8be61b622dcc1270b713ea6063816a8e3b1c7435c4d798a0e35e2291c4d908be148a7d3c7e70d713e962ef874a9f4711642904fa180de0f222a3c5470bfd3e7e0a383e509f91dce09087731dcd3e7612886ec9f373c243994f998b6e11841e5412d8be608c207cc0f902593e5e7bc81349f2b046c3b981669f2701247994f918a0612227bac4cb17f915a62b48f749f1f15940cc85e18bc20c72296c5030a593e3608f8134890f0d9c2434f8b8d6e3e26137850e9f0f13443f386a50d72128c09a4f85812e08227c1c44b0a413e0622b85209eff136428f4f7d864a04842e5834486ef0b8415881fa841f0ddc089820e9ef705347b84f798d4a1fbc7634f7788b603b2135c4c104d53dd62b386d49ee70bf418c46558caa146a2b7c6730fce3b62194cf6d0dea1b642b7814b06521ba41898f3b0ba2063c2588c8306c613f27b8c4ff0a1d3cfe0a68ec691d300240bf80091e7e23a40044f6f897205ba7acc1bf00513c7616381a306e123ae0a187eb1df63b9a2dac5b10b6a153a474cf6f1e3a23ac4748f589e3b3db41958ec70fde1f9c78e4f59865e3d067b686f50db215bc79d8f410dd13c767ac868b1db23c727b7c6731edb1bd436b4f6b8ba2153a7b4c01106e13c36786836c9ecf167c35d4f658c361bb27b0c13d02b13d7e10d83129eb709f41a84f5982f6)))) (q (q (ReplayFast.packedGroup 6 0x3420c8bcd0e9e2ee2006c6ad1df61cf45c18da3063e1bb430b84c912ce258c006838b8ce60a2e35486db1d9e0022006c5ad0a023e44242810702120dac3e68efb02361404282896112ca1ab439e8b830286368c0af831f0dda180430d8bcb07aa10a405780b10f3e1aec145800d07161b3c3ff4f7386522a1c5e78f3b0fde1a943f58efb0992313c55b8b831ee304147ea4f678ae23e4a7adc05f010d1a0621983670d02143a777ceef06250dde0da83769eb3041455b4f45822a3f522b7cf1309250afe0c582be86530ca455485010ade0cac5364f29834607ea2b7c4d11eae15bc3f7432986560ca47944f4189a204e435c806f0b2a0802794cf2917562dd462787530adf15bc7b64f299e763db40028673063e3ca2409c1150d26204a79dc50110013ca63f587ef1df61f9c6d18ed916953c8e55b8f1f991e2002390c5df0e413c267268f229df339341be4edf8b3a167c4e14a4f9ca2293a76ec14306463d147424a4f8de6293a768c13b04693b0676f86b89d5f1bcc36c86d70bda17e43428fd29d3b1d7c3724137833e047c34e87e70f2604dc76c82d1020a19cc14b82c49d0b050c1918254949f0cd452784b10dcd0fde27383f68fab3a6c28c8e8c86670c8c08d8da30faa0652150c33305413a061f98e2c9cab1bcc3734e51866a3942729c275036a199410a825a9ca3052c76e4e4d8222056a724c2ed033e07ea715c36108f612ea010c02108fe3e7a70cc53d0a8a16ec7eb459b8986166a11fc23f04761bb270ac0c3037e01b26a1ccd907da387a1cac0c3072a350a709ce6d19ea0fb473b4e1182920f8c04f406d872a01b2511c4370856288a35dc4730a061f7a35ac6b5092e1aea706c503098616741b3859b8b361aea44dc2670469226644c889b00513826191832513c1381628f84ab0ecd1fe622487f89c07032c30d84209bef04544064137823e1a7426887e70d4a1e4c6d4813705aa165403781ab033e07fa6fac15702b637d40888ee29beb09fc7e34ab583a62ad2148c6ad052113d60e684f49be71a747a54ca189a23d9a419c4c719410196268806489bb130426e449b898e20ca1e6c49b079920c627f8830835315640d44def89a23dd26d4c4d11e8d03c626880f0833715d46d441838306066a064c4bf09fe03226f6c4d3091d03060b880c0854f0a9c73d4de98842107c1cc8fca883310b41c3840c813713f404d84189bcf05f42e24d7386be04542474d639ae60d0c6b14177828a05da6f2c32f0009377e06584649bbb0a041aa4ddb86be0d8c22d83fe9bb30d7c1b085430a76136422f83c7079202042de4daf86be0d8c2014d9d9d5e38dc3118eb0990311541ff45318a6226723fac5f71b5e1fd46ce81d11901371e1b1847b029613f26e2c36308f6051427e4daf8bee322c6d781c71bc936fe7bd81609b7b04a41734dbb929e0d9c4ab4db9817e0f8c20e4db7889a05f42904da989160e02660c5af19810c560c8818f06291fa60c287e8905303dc0178669105136962e583469b2700dc6c94da38286059a6d0c42d06a5079e3b48731014907060f381c09b3f01dc6cbc72b0ec5078632581e09b2b00dc0488d9398f202a26a6c05f00b6097a65dc2151eb107062c7805f038118162048604992301040434c7b87361192182c2d911a10c0e181830498f33e6c0504be980a622325efc75d0f0209b255fc3a90b4d09a61a18268956b1564313857b1f7e066247ac6270af6169a478c62904d9234e003807691a3015c44648cf80ae06c245dc715036122362c181b08edb015c2c081b0865b015c19646d59dca0a7c2728495081d1b3625f8f70859f1f943b842cd859e128c16646cb8af615647df8687806e3afa31dc3bb1e2513d602b84f48b6709b479480a489eb1604196c26d1e3e06c20bbc32d02ed12764c28983005105de0bb8fa8879b0f345ec842d17d1126e21b843108722f521e6c42908662f7a07dc3c10ad601141c0409981f602640144353898e0a7a1a8c4950942143c0a681608517126c24e86cd028613d2142c5b30d9509de022856b07820dfa00ec5d50ae6088c2ff40058dea1b6414286f50dae00747a08f3b004e001435586a7096a12ac388832b06520aa413e876d0dd2152429d801f0bfe3fcc7fc81c10c7609dc1af8017003e0d4c0bd8083079a11bc30d8ef91bce36ec72a81c90d0d0a1637a801d1e823cec29d86e90bfa0a1419488d0850b17f414242898e8a1fc2142c01d1e823cec01386a706560a1419482a8850b00747a080050dea0c3c46b8e051c9a0bfc729427d82fe3b0200ec6f50dd20074307827c803b063c0c5822705123cec35586f50e220a141458feb00390a260c7818b0512089a13ec27d11e21c4447a80051e761aac37a8feb046a167c36a4319873616ea13ec191000a1bd4729818f03220c3c46a832b11a61bd4193889304fa3f7200ec0050daa063c0c8830f0dea0cac00e8319117222fc55a8fe911190c660c5818d0322074c0e68d96803b00140c78191061e062c1a8801d1b4a36dc18c827711a90d460c78191061e001445f823511760d4413b8e149177064400286f51ca50d460c7819105fe09dc6fd401d802a06340c8801d01060d4236ac18f03220c3c0c5818d1b7a37a47248e511c060bfc46a88bf038a09dc70c463f8ae215d436a45f78bee074c0e681d718d917de2fb81d50392) (q (ReplayFast.packedGroup 6 0x3caa18ec31d0a5a379c430885d1d5e273a296c60b02361bcc36b86d90ce614b44f98e0d11be27d22e3c8db168114b62ef817d0eea3f9429084ab084a1b943008c9d0b3a171c5c581050a59182e3058de70f6227e2305c60b0de61dcc36c47df8bd20a443ab477390ba218440c89f88c170f9c0be8c69171e237c77c8ba706ce1bcc6c4431d863a046c268864f1d0a1d4c3aa87e70fa2182c3b98de709b21bcc36b851b0ce610942238fdb0d6e1ad424f86270f3e236c4f3477382363a1432787530d4a3f3c08287e7066601bc13285c70de61b5c3398fdb0d6a167476f89d3101e2792305c60b0f62379c44088851d5e2772305c31d0236193c3a986a51f9e04143f387510b5a13442e388df0de61b5c36c86730d221a1435b86970dca17443058a2b1426140c557460b9f56182c7a8431d8ee627c41f3831c8f172f2c4a889531eb91dce1f386f30dae19cc18e8fdb0ee50c7637986d711be379c31f85c7057a0aec67a8dc11cba39b401c8fd306391dce46d89e28dd71cc4393460d820a171e0be815a8a2f1eac1a344e78d5a3d22045c6ad0676022a225c6fb0c1a112c7c185170a3512de3ef875086231ab419d86ea85331a7435b42738ace16ea09fc2670b3e3b7202cc0591ca20a6402c814b0fc2046c19a8311052e2c2434e832505a21e5401585c6826f1f9c35287931b523b647e7819505a20b5433480f7096d01663f082990236134428488c90ee63eac1398b49126a24c45d5869d026e09541a384ef027e05043d487ab0f7a3bec3c887e70d4a059416a8da91f9e065402c87e9005e3fda09bcb490d3a232408d826504ce2b4c09b87530f56059c1a2813d027e0c6c0ac8b0f0f4204145d2878b1f9e0d3c33a8743041a3162139c7731bca0a643f08fab1192046c0a183331d0a193c03782650ea21d4c3cd87c90d4a3f3c08284e7026e09cc4f544e78d5e0be465d8b7504ce2b0a139c10502b2051c3f38fab09a21abc0cf81370462089c486890f16ea177c2fc85ed040a320c13986e50dda1b44123824d058a07fc076829705521654212830b0a821ad427384f10b760fd43a7848316dd09ce300861b04962db40ff83d508561654139477385321f84464895911922c4408d84d102860ccc742864f16122ce43a9869d0ee6099c3f38793005e1ae465182d515e31fa402980fe92bb1cac03b495989a21bc43ab86d70d2e19cc35b882d1df6368c49b89331eb923261918fec8b8f171c0ac48199dd60eba3f0c2991bca057439e87e106762c6435686ed0c3620640c089f707ce11ac1918d83144628ba40cc6ad06761bb430d860116321cf408d84d111923a1449b893317562e7c1ea842b12b22b4c2cf863704e620642ef87e70db619cc650495984f20bb46fa880f01c6387a464c2790d5a0cec376861716321cf4464893712662eac1338ad305da067c0da823105c20a9476748c984f21ab419d86ed0c2e186c3008b1902360ccc327806f0ea61d5440787e70d4a1f447e788c904ce075c4ce899b0d6a19cc465c6db0d523b3a464c8c911962bec57883d50856104420680af00a20e1c571870f0e9e2bda407c1b51c911f8619d8b190d5a1bb4300861b1622046c742864f16722cc4132889b0ea61d541ea842b05da06d43f386a50fa23d0424f840c8b8f04147e744b7841a203c3f442999bca3fe46f2895f12ba25644ad811b09a20f9c3578b811f4e368c3a987551eba1f9c35287930fa2003409a8139020a12dc5ab869d1fb636a416a82d1197619cc2cb859f0b32014c0d8829705320be436d8769058a067c0d287e10b8e17fa25bc95b12be3d74006833b0d5a12dc37686b90c02186c24f8bc908561e7a7aec6f11eba1d5a7fec4fb02b11fe6062839909761fe426f43af8de20eba7d3cde51702257c4ad831f064e206c5ab800d0d5a1bb4300861b17920f5421584b704e6177c36d8add8d221a143af44b78d5a1bb430d8bc90c02206c006895f12b60f9c2ca859f0b3a2b745db81b505da0b9c17084ad096e0a943af8691034a1b6c7d3857108d60f1a34ac69510193fee08a815a9ff339440044ff78e321dba7fac68f0bf21b6a7f9c7570de23bac369425b836a09fc12d4fef88923b6a7d5c6f11f553e9e13f842b07aa3fcc7f782738c6609cc40c849f1f4d3fce2ef800904f208c264ec6b5193a18ca7f7c5950b3a07fc0408bb69fdb0c945a44feb80ea04e27f4cefb02c13f8e27b84228a7b14ec2a185ba86ab14f42a285bc851f0bcc147835498e7012c639463f8c7e0dea1aac17f0e0e0d52739c14902ad151e3138e728a7314e42a34fdd8316063c1134fdb9db21d663ac8c4e9faf067c1134203840607ec2c78ed49fa715947fa4fcb8fce32827e3c14b06250d3e08d834e9f7f06dc0ff4fa980b6020a7cfc18b058906fe08186ad0cca00a40df82e69f370ae42b74f939df6368a7c7c1b504b52f8e26184cd17c53dee33988309eeb10a47ed4f738992041479d87ef1e1f1a9455b456f9e1e15ba65dc69d0fce1e4c76c82d10ce60a5c16149658732108a4b0c0d300511ffe1cc80c509f6107238bc5011ead069e0d382308ab712ac2ad4103828e040a35dc6730d0110667e8871684c3098c65d8260801b00347f18145140e0ca60b88156801b0ca45e78a871ee62d6479d87eb0f9a3bec3f686ad0e7a2e0c6d1831f0dda180430d8bcb07aa) (ReplayFast.packedGroup 6 0x20407580ad02be3c3c3a948dd823623240ad81051ff63934268815709f604f46b38425053e1fac3f78efb0d4a2372464c06b1192142c3798ca700b21b5c255894f12961a443428e9c98d702047de8394979315c479948c980d623247fd84d117912f7e4ab89551eb9197e0068bc2889f1bc422743af82960c520cdc3af1c9a3fec30e806b0336142c6f380590dc62ec43798e7483373fec03584d102b604140cd865f1191066e0cd800897933cd432fcab70d4a1fbc32f8ec7177d0d3e0828673069d1b8e6f386e2875f0ebc35782f91792400c0358bcf16b23cac5c1815b020a301a464c0591781066e0cd84551fa50ebe3568bc900d60ebc08d88c916322b7c7fd807505c62f32464c06b163223225e4c06b0a162ae43798fa31dbd0ebe4af895b075e2f3a464c96312ce38545dc475786ce2622369c52b04e63b5436946e388b2055c27d8d668337055c0ad85fd09f61b6c20180490335197e79d80588bdf3e1c3d5452d887213343d2437d873617a455b83230d4a39b43f7835280d70df413f806a88a310e414f406b80d60df4296865f1e5613342f7815b020a1142331c6f30dad1146331845102ae23247c5466397923e9a32fc52d099a197c1928f350bd1197e795837d0a5a0e6c35785ef0cbe01bc03c86630b6a0ccc47f4663866623ea32fce1902b6041426685e9064623fc6fa45ef85da35c419d8d628bd33e5455b84e91e3d0a46128866083c73c9478d406b86fa0a4c30e852d07361bc46bd8d690d920a4417d8efd0c7e36046c4806b1b220e8c1d381e31b1901ae0e181f903de31ac6ab80330aca01ac75f42918de235ec58c86c906fa0a4c6b48ab90c3a14b41cd875717be165414888c91b0a1b8c331865f0bd217bc7f3837f1b120e9c0f1cc6b03c6036c6ac84f51a252f7e3788d7b0c3a070c6c881f903de31ac6ab803117be065a64ec38706a61fac3e68c5e95d701645754af98fd61fbc77d87e71e86058256ac439193a0d4a404c31f1ec90df6296837d15721bcc7d186f307361abc2e18d9107360c743ca43cd8d523b4c36d437d9e5614b4802839b0d5e170c266837d00b20f344918ad2879b168c4048d7686fb39347fd839b099a0f3457c837d1986248c1cd86af0b862b546a9859d1b0d354e56883671599330e2d1807500ca401a57cc4451ae90f361cd86af0b860f342ce85a315f22b54579811b02860c8c2168dbe879b35dc1e683e71013056c66182b70576354c6c780370ac6202405443cd88ca0f346c55007891a01d427f83331ef1401635786f11af62c6417c50038de235ea800c07506653ffe090832502c93fde0c8818d05d13fb607480f3015a10942074fd382ae17f47704f7989922b447628ba7168e10c4273829f0c0232763f887451e7d171e3798fa28a5b327429685c69cab329c2558e548b8f32742e285c709a23e9a2e3c323064a171a64ecf2b193937060e58be8993b32746e084d11ef23e9e0ad8157020a3e2e09e8f949ef30c8c46489371266385670a85b49ea310c479f4f4985ce1fac08c8efb0c9d16d67268fc2840306d430982e104020a942da4f3f8b3e099c31b4e038722380a70ac07b0256385277cc43109fe132408d87ef0d4a04e455b87eb0f9a317c208849f00aa02bc7a5870e861f06440c7830e993b37047958c9c9d8b2d1c5578b9c9adf1a0c5b64d618d261b6a64ecef91ff60a442648c9d1d8e0a7c5d384250862055c5ce84fb0c363bda64ec4c919390a4626486f11f561b5c6bd8d810dba1b6433982af1d8a17a45988d6f029208746b083010522235446b83ae9b8313446e089231e562e32780c31f06461bb430d8e6c9b8313447958dc11ff62e2c77cc3231e6a04c2491c14306463cd47ca491f9246247c7ae4eef8ad616f2776c387084e0eb2143c2870102203a775c19f050e08c276fc05917851c76268869d0e393b7613c82e7101e01f47294e758d5e170c6c8859d0b462b7a736ce6d087210b45d04e6d971210c45c74e5d89f63c02724c4fb02ad0de627d8ee306f20ffa033c4ad05cd018e033806291bb04cc0af806f11b901b603d806c9c272d3c6278b7a9c1b0bb41734487886a121a5e4c323064a2f226a8c4cd1aa111462288c9708b2055c26980f309f601f46b3cd6707fd19f608d8e8484ab0c9409082548abb19f42ae85a69b8332747634d839ef22ada67acf3f1b4532763f786a51e6a2ada634c4390f4931660828f86979301645a14ba58aca02a20dfc33b037d2dbe2138e7496db1d7c27342e7836a1ab419d82e696af0dcc26a84dd00f60f2257dc71511191e563ca8bd90b462bb23cac59f0b3a2b821dac69d02420ed210dc3df043617721dac2d10f2a1e241da8afa96630a6441688371df61e2457dcecb09d23d5a57bc4c91f1526ee0fa85c2907326ec41c49d189322742557c61b09cd293e34e832502420b5435c834709ea05924f8c50b00b127ae133834893cf0c7c1a3495989923df24a8c4c30a0612122edc5db09f924d62b8837a92631a44342854e80b3379418e8058921b1c543994819836a07fa3f0c105058d111e26c84470a351ec677686b68bb73bbc18983e58bb60f923bac82d1df63b2a18ec31d07ce052c18a8dc71eba293a3b9c4251c25182e2ce8da88bc7067c17c44dd86c2178a243c5030b3a121c26e85ad093e20bc65142a185da06d4150452d82fa))) (q (q (ReplayFast.packedGroup 6 0xafe2ce86328407100c20283dd08d9066e21c8a06820717c422983fc81631f8c46484e680db064415f401185aa040c6f284c90a1605740c08011033601b4763829f08a225544ab8bb5084a10c45e387d907ba0e447db8db906ea00a2036cde505aa057428581810022066c3f587ed0fde1fc42d687c30d4a1d14101806d0f9a3bec6d1831f016210e42ce861d09921ab40ac86ed09f6180431985df0802100c36d844506ca19cc6bb87b880db1fbc35284c91eb201b2141c95512ae080456d406d8a16379416a815d030200443f582031df6368c18f87ed0b5a066c264815909f61ab437686e7050613fc170845509120ffc339835f00da0b9e0c88f9e85c30c7c35686ed128e250c30b87e307990a0e4aa8957176a115430b84010da20f32101c7ef0d4a1f9c6f282d502ba142c0c0801105060e6c2ce84390e7a3d3c56480b105da246448d87f10e8a1fac77d861d0d5e056409e8f1102ce0c7c35686ed037618041b88f1d0c6e068c132820285071fbc3528de505aa057428581810022066c264873d16fe2dec48d891900da02c608280b080db1fb42d684ff08aa1224339811b0fd63bec0ac813d09f605240b3815f07fe0f3418f80ad06ea1aac37683710cca1644036419b89920454105819b053e11442128431128e250c58783790ffe2eca0cdc11509921fac3f78efb033631a408a820b128e250c3568da3063e1a4c46e419b8fde04541058f45099231a45bd4161819611141ee841e802305742858de503020b540b080111d8e2f7c5e640119bca0b540ae850b0302058437186af0fd61fbc77d87e70d4a0b841cd819b05f6050c14189630236368c7a7815f063e2b7c05682ed036a096c13f8edd04c6176410e8cad0c2e00446b380e31de90a0e22d828283371fbc35287e703362e0c7a782a115bd0b863f685ad1bca0b540ae850b0302058437184c905c20bec1cf84550506258c5e684ff09ce122430b867307990a0e26481430fde1a943f58efb05050b866f282d505c21cf45c142e182ba142c6f281810337066c0828b0283373ff478141618dc613240b0829f084a0b841da896303362c3c1ee8fb706f10b8608a820b076a2ee20b0c11504163d1437184c90fd61fbc77d87e70d4a0e7c0b08143076a258c08d8f4f1b46057c56f831f015a0bb413f81b505ce0b8413184ad054a1a543af43b59e0613ec587416189923d1408a820b073e1fbc35287e70dc62e0c22d8f4f15920bb408d8f4512321fac77d81150d5a056409e8379163605821cfc7ef0d4a1fac77d8bb916f6116c0a182838236057c05682830f4603b214dc67305360a7a16acaff079e05961cf84c902420c942e5834712b21a7413381651eae0a7c274863118fe3b2a0b2c69d02421fac3f78efb0f221f9c627816505aa1ae418d80570b0222ec3d0439f89922cc419283b50cd204842e583470d3a14244148f571d8e0a7c27484e31d961d4c3f387930f7a1ae416a839f0aaa15fc0e6855c90531fac3f78efb0f221f9c52743cf95fe344c6f2850b02ba06041e78105022a20a434e84c9156e20ec35287ef1d8e0a7c5da84250862380c5e348298992360c5e643cf9faa2d4c414869d099220ec1e78ec7053e255c4aa8bb5084a10c45e381590fb20f741c88db9028e0dd47db8028879f1a7441d8fd50242132428487eb0fde3bec3f386a5189e384c6ab8da901e22b2448d891916fe11542ca806f08e60f2c3ee8375070a0dc41e784ad072920a61058828829b0534228482989021a74090869b16f6384c7ed8327180e1d4c3f386a50f2636a407882d10b3220a25a9c69d024213245a98b830ea63bec7ed83270fce1a943c987eb180e1ae42aa80f105a22d667638828969f101424586da95ff36146898d8f15fe3f545a78c5916ab1a4c1ec4b4f95fe05646898de50992240c4808b4f16aa13fc76387ed0b5a1f8c1ec4b4f96b2082c34d8b4e95ff36146898aff1b1f041408a8b6b9b1e37d45afc4c91d8e0a7c228842508622d7c7018b6a9beb1fbc3528dbf82363f3a6c7cb71160f3b1c581c7ef0d4a02c257fcd1309922c2c57f8ec708a22c0c3a78b0695ff3f544b08aff1b131fac77d876a9b0b05742858d819bca060262cc4c90bfa0f640ac81090ce604f427d835f0802109414f87eb0fda1fbc77d85ad0fce31644e881609aef13fc2424c59864623ec5a384ff0fc525866f280088fc719cc3428691090a1d7c1b281090bd61b4441247a5850603b238cc5f51cb916de2db83c68d7b249c4928f5c8d3713242ce845108721fbc62c87a48817033c4b04377820a1af41bb43d98bfa1b6a084c4fb080502c62648ab6815f02c405786750cee11cc352811b0a12102c1ec87bd0d361f8c55b810702121c62081c10d020511061ee84411ded35d67ce825c9ad31d5477d87d10fd63f7c2074489890a12241b281051ac73ff41ff419b8872066a3dcc4cd179a2f1c2ce838707560d943dc860109cd35667b28bb29aaf167c7a34b5396b2313c5c144a38d2e128c24f869d02c22d4418f86ed0c02186c62f8b529aa7251c4a18f5c9a271bc43644cc38bfa3baa4adcb7f064e2d5246ec6ed1193185c1e6420181020bb413f833b0402139a0fdc27f036a07ea371cddb12cd066e2168bca81d7066c464806b1ff6393437180eb12be256c6fa40eb823623240ad810509a2055c09e88dd08aa) (ReplayFast.packedGroup 6 0x1d3c0a681bf051613242808f570fde1a943f58efb063e0bb408d8ab7020a01b47b0815f015a020435686ed0402184c13f825b004a203c10e428b899214047ab87f70f5e1fbc35287e70fda16b43e4839b168e23e447e8b4b156e10dc1318b4507aa3be40dd860109061adc35a86970c4e279c37642638892380a0dfc1bf124a249c5cc8b951d8e1fc43a284e70402180430d8acd1ea22e4a0a6c1650de21b6436e87de815f0594264814d015e0c8c13182830646050c264828b05aa1e5457c845120022bb216ac28b09920bb44098f491d8e11445f7428b97b20ccc33e813f00de0994570880f1649098e05783230992113c1418fab0646098c6d18efb16561fac6d0426392da25bc7ae40af82ca053435684c9015e098c145850106ea3d5a145c4c9170e2e642ce84510bd2201c57c42638de2113c48f8efd0dae1b9433986010d7a14042198c9d0d022e72057c165029a1ab4264831f0dda1b9c30086f1015e098c2808f570fd61fc43e68745051610cc5b782bf1e7e186c56742bf90122e82145c31f0dda18045658b8f1e023cfa131cb87159a2b545cc40af82ca0534356831f0dce1bc4376860109920bb440980af0a023d5c3f587cd04c62dbc76286811cca19cc36d85d10fc215cc0cf85fe84c7180448e892117162e3c77c861b171102be357850b170e24944938b99015e186c30b84390b3a1b6c23282731cdd0536264826306460534141c50106f23d5a0a6cb5d120e24247ae8da3029a2d9a131c4c916822d0c47d88ff1e7610cc7ae87ef16961f0c2ce883b0d36127c55d8b46837f05945a141bb92a21c841fa41a39e8a052c18a8de51b8e01c4285815d0302059439e8f5d1faa04145b540af95ba139a038c2d51bca0044285815d030202bc7b98071037613242808f570fde1f9c3f58efb0a16056409e81a30d5a06fc32f828304c606440c5806d058a0bb43398ca111850a0e356839b0fd63bec1ab884502ce0c7c376861b0c023be44a9426382b204f426485011eae1fac77d81670d5a0c7c376861715ba0a2a0dfc6f10fe61b9a0d1c159028e04f403881bb099214047ab87ef0fce1fb42d687eb0f9a3bec28584a3037e197c141808102ce0c7c13f81a3057e098c48c8c4f12010afe48d8c4f1205068e0d1804d06ca254433986db058a0aa435c86a70a7216543768fb9044d098e26485011eae1fac77d8159027a059c1418437028e1d3c3f887450fde1f9c3e58371057e1c84040831f1f820e5413f81b71f7a098c2ca874a857f1324359859518d50a0e7a58ac9189e2b020dfc5010c3a1bc422786d70f1619cc2148af683771d3c26485011eae1fbc3f387eb1df6142c5bf8bdf12ae25546d1865f12b60a0c2738ca10c2e0e2a038c50100e204142648f2280e3142c26481bb05ae197c2808159027a01c40df8191031625544a186bb058901c621b84c90a023d5c3f787c30d5e150c4ab894705ce123403888c500de0bb41c241bf82b204f428584c903760b5c32f84370a023d5c3f887450fde1f0c0df837705ce1ab41cf859d06ce1a041d5867306a21b6c18f85df057e1bb21cfc6ad027a1fac77d89451282059c18f86ed0c02186c77c8bb2870b09fc0da8ef486ef13247ab87eb1df62dfc5da8da3091a256c56d81b505da3c4413f8f28837f05640a484fb09f204f421b86af0a16137c26485011eae1fbc3e187eb0f9a3bec1b881bf05ce1ab433287f909760e141bb859d15750dde5d981671642317a173c4c90a023d5c3f587cd1df6128c41d8e12837f13247ab87eb1df62dfc5da8da3091a256c56d82ed037d0b5e28086f117be354c35d86d6837713242808f570fda1f243f58efb0fde142c77e81151e4e1a4c40986f109561b6c2b784930cbe177c16283650a5a10dc1fa8e1307aa0b5c6ac40af82ba142c6f2818105aa0044264894916fa25344a7894b02863d7408d865f03761d3c5df8ec70fd61fbc77d87cd0fce0b9c6d1815f0d5a0c7c37682010c02186c56c8bbd1942167c21880af0e3610320ddc50b0cbe046c4a5894f16fa13243578bb108a21fac3f78efb0fce1a941738da31e9e1ab418f8ad90dda09fc17681b50c2e06ec1bb88151de901c61b38070857f180415f42e796fa313c5a842d59bca3fe2058c3e1013d004616a801105ce02c21bec5fd045d0b9e19181430d5a132419d84e70c261b9c30b8d89053e10941cf815909f60ffc200835f0da20b9c1e686850a9e1a441e640b19b0a344c16a873d002202c40828115160e139c30d82c9099224bc4968f7906fa08045c540b189ce185c19d873d0d5a0b2426483b501623b1c14f8ba708623b12058c6ad0676139c30b83b502b2180430d873d059213243f687f10b5a1d141ee8489079e0bb47bc84ff016224e44948f51117d0f3e39e84e70c3618043f887450fda16b41ee84890d5a0cec30b83b502b2132422983ce891324ec6d7892b0bbe10c431a43cf8e7a0b247bc827f079d0f76356833b09ce185c1da81590e7a0b2426483dd09120bb47bc84ff016224e413388be89131cf41ee82650d5a0cec2738617076a056426483cf08a713fc03680b087bb36bc2fe88d6879f139c30b873d05921abc497892d1ef23c440da82011de90ed67938693092612b436d86a906be3fdc769439f820a3e521bccf930fd50dd63f587ef1df61a946df82e1900e059a0cdc19b13f9)) (q (ReplayFast.packedGroup 6 0xb644e68f39023614241c189df02ee115c22189dd13ae16741c3871d0de6305234bc6850d511a560be80ea8c8b047c34e8da9107a03c22c8c4730e39136e0368d8c81171bdc04542d98c8a27520bbc59113a6164416c8b2511c2238c0bb8c9709b62ca4075848d14a10b662c889d30b220e0c594850b00b2294447088e3091909f616c87e882ef05dc26c827c8c8b01644ef41778a16191459489d302ee294402c8b250dfa3e8a1efceed00de0f7a343ca5b14ba1674528467b80ea3d4a33cc1431f2918fe6478f8c8baf0ee433d45c585f60aa2186c03d06190b3e2c08057059d0b560228f04826f1a7409b40c181820b52066c0cd0b71145e08f85d689af32941d38ea48807045c51a40c7818e2c5a1efc38707aa3fb2140c44307fd032658f8d3c801b27b406484ab050229b40068b7502fa329a006c0c90d462de400682f580da03aa147c0c709810a064888913091903260648a6d1222244c24689ec81930a3c0648b7505021e345bc4281801a0a02147c0c916ea00343778b79050301b407589ec829b053479540c99222244c37984d70dc902663528516801b27b40bd800d16f21c0c17a8ddc801b27b40bd8ffb051e0d040648b61013200345b3409993da05ec488891308aa0a0404c40c996e20a3c5ba89ed02f60e6c0648b6702ae056c27d8e4d020a359c7b684251ef503261478b7513da05ec1b384331e6a0322147c9ed02f619142e28b7916c21c1c7d183df16ce18fc5b8828f06ce2b142e185a31b0d0c4e7248402829f053c19b831289bb160c2e684dc8cd30c043348f85104619e233dc1f50b7d0b3e0d882cf0b4919be69b8d2d074e316a32fc033189918de03680588c6b0cfc376461381a20934091460f80be32422faced10011097e0c6818f04bd176e2ed8ec91d16187c74645db9d1e3a543158e968b6b00fc78c836c824b0d9c0924569808207cc06c8fa8891b05c406085b4865f10dc7724005800a00441978a02800b00440028a02802321ec43c8011145a1bbc2b48d008023176c4f4848d002228a42648f570fde1a940b289b3028a1f6c7c645db90f621e413189d8891b004451485010bb50046379848d1366142c0088a1900b21e3451645dd85ee067c66081fc8bb7004450c459189b2329a246c01102ea051465386f3094e12ac256848d077915be0ba851e89471be4351876685370ce42514011802237945014011853621ec43c8011145a1bbc2b4cb1f0dad004614d861b1442183c5158601002226cc2ae8a2908620e1479f89c70ad227a40948e0c8ad300444d9855d1452134414d860f1456186c5108431053e1fbc3f382990ce60f644ec455d82ea0dd2008c29b0c1e28ac30d8a210a0e004451486f30e9a236c50789e9070e167408f83251b521c7441684ef1fd1004614d860f1456186c51084c90862004414f87eb0fde3bec3528ab7023604143278ec313e90a6e43d88790aba280c27389e90ad21bcc3778a29145a0a6c0b289b2853721e443d84e713d215a43798a290dde28b434e84c90de228ac0a2833f0dda14e435386ab01aa3b4c51086db08620a6a2b4c87910f61b9435386ab1da61b622aec6f50aba17ac36c455d8dea15a441245399ede1bb2296c56b0701148e241830d0f6e19ea184c4f31afa0bf41848d5c89e70bf41808d5e89d717d42024305860a3afa272c66b0cde0b12271c5610152120c7e88760891300cc2448076812f025c2c580b50e761dea26ec1b1000e061a26bcadd0cc503ce0bc8522813303cc077815702b601fc03d8098841f1154107820b06e614540878b57022d13060b883bc894704a406a8499828a05ba24ac7051f05123604d86e48913365c0c1445389923e22227c44f1c8a189471f444f8c52189c75a43df82fa3f92034c6f100d10f7602883cf805a01da1e6c337029e176a1dac09b1edd0ec624c84a107610ece0a78ed710210e7e0e98686872b0244052438f80be076c044438b828a05aa194c14506510e1640b881f0f9a1e24772829f09ca12542064379868203aa0b4c17502d1058e0a1832302c50dde4158da286eb1bcc7024351897e35da18ac4c917c50b9e275838e85c3133c1d942d782e2236216acfc91f850496260812482670dcc107820b09aa1454082810f09ba3e8409942bf87be1772145c5f508050a0e30c842284b71fac6b487cd09e506fe649829e83470cd437641618c3605820a6c14d00da3f547a28105037e132c6c183350e22068a0dfc4cb064a17a20d1c73d16e5059e2658f7c815f1d0c3528efb0fde02ba0a6ce511e8a23a2057c80109d2059a038c4d7101901b600884c900e2068c6c280af0e9e01b4191814d04b60a0c0df426389ce2b7430b88ca837f0c8c0df813f19ea2ba212dc3230e9e1324141832302ca06fc6c48ec716be260c4c28200837f33d45f7414d82ca13243788fab0dae19cc0a685011eae1fac3f78efb0fce2744327414d96322c12036c01100e2068c6c280af0e9e13240a681bf0a023d5c3f587ef1df61a9403684c905c22ada036c071034636140b28011015e1d3c0a681bf05161ab426485011eae1fc43a2839b063e1bb4300806d04b610dc79f88c1117a2b4477c8263159d096e18f86ed0c0213242808f570fde1a943f387ed0b5a1f243f587cd174e0afc55b842907aa1e7c0dd849f09061ada036c071034636140b28011015e) (ReplayFast.packedGroup 6 0x31c00883bd05ea12540818171116a22a42188fd90fe21d1427386011e7e225c143888e82070ef4008806b092a0bd426480c7020610c414f87eb0fde1f34352851111520f542738601081a128479a8fce8207326c45a40c7963201ac0088175018e0d7c1b18103131201646e288b0818f379c063417580d6004404483bd002e009c012801f099205d418a829f0fd63bec3b583759b8a226218ac42910b6376c484428f89aa1e5a0bac28f0b6e05d2147c4611bb6132400b8027004a007c1478ec71eea1d3c24e428f8d3a0d7c3f787e70d4a1ae42ca83cb00de03c212cc7ad0f123b1c0024175800a03cc097cdc51095031e1af801706c2007c26c84f308ba031a035c80b011201ac4d080110b6e26640ba8ec681e70c841ef406b901600446f3888a8023022440583bd01e60044097806b134225fc263817508a101ae04480f3002201ac12c80111b8a109c145c8b100b2262212cc3bd101604bc2648431053e0ef4405812f0fd63bec3b5869b051d04be4bd89a5133a1334216829f0fd63bec3b58dc5116901ae00880f300d63fc4232808904b20c54405853d077a141c1af828b12f626744cb898d070e11cc36684ff1cca0d9c34087eb0fde3a8c35887c30fba04bc1d6428b802203cc0358ff108ca022412c8315101614f41ba860105160d7c2ce8ea3088610447ec83670fde1f9c27383fd1215104600b8027004a007c24e86cd09ce1fbc48487e707fb1a74419437590160ff47f88465062a14f41de835f082216747518eb10dc21b7c74f83230642110c22788a91212137c1ba444f9fb2319c5b744438eae2652208cff108ca0ef44bb897312de1b343f587cd18be104425080ad12ee25cc36687f10e8a238c79f88c70fde1a9422143fd9fe2119429e83bd1d6a14c42ce859f12e625bc46386cd0fd61fbc3e686a507fa317c20888e3094202b4221c27510da03b40cac06f03290ff675a85490a76187c22785e71d7101ae6e2808901e6004412c842706be0d8c035846d07fa17f442b406b80d636bc2fe889680d701b40354427802212946d7425990160ef44d089a5133210c436681758fd63bec6e2876b116d05a608f871c8023142c0798089101600444bf897b1b8a229402c813f12de231c4718cc310d900460798089002205f472a808901e600440be853b02d21bcc28f85211f4612ac07286e5049e1b6458e86d702b60af41134169811203cc008817d0de6147c25586e5048609640744011877a0e1c4058507002205d464d84d3067e05a408c888b110a001442d859d0b21004640583bd06c611ec27e813d070e0d7c267884b06461dac3a987e70f86222c4428f950b3a10bc08283ab0d6a37b4241801081e703cc149cfab00c903ce044880b01e625fc145c97705160a3e6e288a4851701b4035886c81e703cc14583bd098e3dd43f58efb0112202c1478293163224541908dc5164622da149cdc5084e01ac14944278c6e0a4e7d58896851f03cc14583bd07ce202c233888b085a371437884db10950a2e1de80f310160a3c43983bd101603cc147828b10ad0a3e2168ddb131e11dc3f58efb1b8a206c58c88a9063e2c8c4844177822a124a079c0f302ed05e622d84ea82ef110c4c440f390160ef443f85430a7605dc2e088cd134203cc3e787e70d4a3d3a079c9a10b46109c1ea8387081e02b402c88b102e213046c88d8b0cba03ca0bbc293134201644588171051e03ce4d084cd0a0e12b408c8129121e1a740bb8d731329031e04183c88113219c231880b0ade257c04488a10d2a25aa044c8c512d60ef40bc80890df6259c6ec80c70b3e251c48184cd085e354441a8ee900ea3c5a044c179118a25ac1af80170a8614ec00f80f31f463f944a385c1011236ec2d18075193d15be405856e8b6f13546b9446390ce202c1de835f0b6e259c7cc89470ade257c35183e7084e118c1af86fb107e36ec753456f8ade25aa351c6e3129d16de405896b0b6e1a8c4818dc511421d646d446a390ce202c4b58511114203ac450806d02fa257a2dbc61d10ce202c4b5859d128e37644af856f9b8a0bd445044d389a635ca145c35f06c60a2a279c35f06c2136422e85b6894b17f447744a39afa13cc6b6449586be0d8c64044578fd63dd2221cddb10fd0f7e0a18fba877b0ef44058992877b0ef46f283df0de60c744738fb113010f7e6e2880b132626444558de500da03ac43b43bd9b8a22aa1bac1291c550c363d3877c85b315541d3830c82ff047c7e78c8f1fc105de1c3847306ce1f7425287bf0fa20f7a032c06502ee05e41ba41778de601940bf84a313be05d42b7811f0d3a13440bb8fe50a4212b400283bd08e602b416c89dd0b3a115c22189d70a0e0e1c38e44578ade12b40ba83bd0a423dfc06a846885b33f9400284730a4210940bb84951f02275c4ea8507070e0f547e2417f80ca236c0ba8383161a05dc1cd89cd1d5a2c2c2ce86a880cb115c0bf86a308ae236c285817d00ca277438286ff0d920b62032c6b300ca27321cec6f30e99019628586af0c3a002428481210d3a1bcc16c874d09a21b4c4e9859d19460194622882d105e1c7477d85ad11be1b5c1ce8ecb000a19cc2748484826f04dc3d546b39016277a04cc09902711a8e4d4817d08af1a8c22b46a987061bcc3698d908d47171c55c86f3194e12ac63086e488af236c1c1850b1352))))) (q (q (q (ReplayFast.packedGroup 6 0x162421141e1802a129460e41df980a071c60d8015093a30720d8c1b1185507460cb875b1e4a0e820d8cc050062005460e81d5032e1d8c39581b118521d6c79281c5032607441a6822e83a301dc02883a1181d06c61d4807700a2014c607823d18350056602803103a2065c3ae8781036230a400a88f1185d005660281b1185200c40e881970eca1f943b1872b002a30ac2ac86310752169c24a8581181e095c60d4015980a06c4614803103a2065c3b1872b08f216240ef84ad031a005460d805300ee0e6c1d2852d184d077e13281c5032608aa0d8cc05006207440cb875d0f021d6c7928265084a07841cd827d185606c40ef8c0f00a2133c0f2823f1835079613281c50326300c23888cf0b0e16140d6826d023e1f7440b8fa50451077e602826503c209f461581b10c860e6c052841703be11b20d8cc0504ca078413e8c2b073606c461741e1980a00c40e881970ec61cac13281c51842064c24a8c0f045601dc0298c1b055e30ac2b3864d03ca163c0f085bc855f30746048257185e189c365427d838a064c1a6822a83bf037c60940a583be029460242738a3230ca052cc1d055e029211fc643184207942e181e18d8e30ca0d8c03103a2065c3ae87810eb63c946108dc1183607942c7811d185a188c136411d8ace19342df40a5806207440cb87650fca1d8c3eb872b0e6a1d6c792850b1842300c27b847108f2129c614851b023a30ac36381e107360e94613856b06f60f9c2008c090c9609cc05285790b1e001c0d88c1a83c33084363803103a2065c3ae87810ec61cac24a8077181e014c60d81e50b1e095c0f08c2f185a1884136411d83a200c42ac8631075212542d385ab087a01dc21f857b0afe15f426883d5023a1ef43e7841483bf30140188c2104fa08fc0e181f503be065c6158c1b0ec6014c39582af18520ea41e78c08855f0abc619434d88f20e6c1d38c2707f624d213ec0310c3a0d34616855f04fa30ac0ea81970eca1f9461986490cba30bc614857b157d09f625386590cb6146a11fc27d18660abc6028031047e065c61484f7095e1d6c3b18f250e560e84607841d00a227144e5842f00ed0e86122823d185e2fa460d43558b1212b2157c519182509f613c81c4847f301461084af094e07540e38c2b18361b1c2e1858f1dde0f220e2cc21038a0e840ef8c1b03ea30ac1aa8c05055e158c018823f04fa3afa1d0c23f04690d5611f81c5184207cc11a423f855e158c0e2823f1856072460d823d181e3654604423f838630cc1d081c5184213e427b847b08fe12c436386590b860d5414a823f1836071c602807b01b201fc632409f88f611fc0c6805f005213e427b808301b2027a1d0c1c505e63082157cc31055e1b44619434d894e194c32a42f38696304a157cc2d1862071461082bb182200ec289875b0ec23cdc39f853700ca09946108c33069a002461882bb055e307c60880f718461b0423c8f5502160c6c17e83470f561eb43f387891d8e2cec3d882990d320a7216fc4f902b1071660e8c231842071461581d3046a0bcc0048343184a30cc16f86e1185d0b7e0e28c2b03a61564610823503321d943f2871f1866189c2bd8ab50b4a0bb416f83a089830ab40ac43a1899a30cc601847108f21b6c03284c1166a003459c811f1d8e0b8c3f583a105a513061cd84790be2194449a8c290746309a16fc6d10aa630b20e2cc231866308416f8c1b038a08d40fc82f3180a00240188343184a1b8461782eb9b821da43ae819685bf308c61081e5046a074460281c105be30941a182eb001112b623e847b0ace3daa252c0e718251276258823e892f18c4136449580a201da21dc36d0f6610ea243c0570812119e46884638ede1cec05a445d89ee106a1f5ccef19e20fac676445787363c12228c5cd17d23c540c3444f8bc202a21d9c03b09c50cde19b83b2871b00fc1c643e589a23e32107c495041d00963a7881280470094011438f80de197a173c043071d027604e83e48377140c0dd426186ba0b9a12fc25f04c1110e08f8cba884f13447ca44118986121a1fec17101dd0f7e26585e884d7140c135402380463da21dec4c708a10eb62658ab6873b04547cd438d8aca1eec0c143758ac2148a1abc35718fa37840eb8dea86af0d5c0e581cd19290d5e64281cf1c410c562148a24860712cc27e41758c3618d2044c33f0c36035429c40119b8e0042035c4ab0dc9004600880891bca05d403589370d2a2182044cde502ea01ac17a808885a71a7408f87dc82eb37140088dc7113904be2148501092e127c2878c670f3d040e2778ee6818f131c5b787cd08ad01ae405806a81130044430406b802224fc72888f6804f120c6a240119bca009c063806b0022202c0448059020621fc24a8988820737641ce88728113202c00880c7004e02244588dd910950226194887f0aba212a013c0c700d6004404483bd020604bc0ba84c9053e1fac77d876b0992009c14f412f820601ac2648089018e00441de82f5092a009c23b8f7508622632013c39b004e16dc097402786ae005c0138025003e0dd427f84730fee1ebc3f786a50fce1fac3c884c90a0e1a741908da9023e03c47c687dd0e120d1c16982d103ae0e34143c30307b61c3a097cdc51159040e081806b099202241de80c702ea0a7c3f58efb0ed604ba0bac4311109040e03584c90112) (q (ReplayFast.packedGroup 6 0x3b1c3f786a5023e132c09a406586ca0a3a00cc065034a296400c8960834b276c47688ef091904de08b8fd4803323b447780190e7a2c4440586971eba2cec59c867d113606944ed401996120c9408d88ed11de202c7ae8b3b1672016434e8b2d026e0d1c1a289db02da2c440a1876b06663f6c21387530ce604143f387930db600643058da909ee0b442f5821d164e18c40ef830108aa335a09bc3250f523bec3b58136834b0bb447682a104fe2c44199806f071206940fd430986120194599430986120db452b43538f521eb43e687890da90c26184880b166d0c266f2830884b70e1c21684c70236096c1a9456f84ca15bc2bc45218a4238dc72086211c851486290862b0c4a391a290c5211c7115e66ce86290c5e3af22b7c6270c623ada2b4ca8300da2f121c4c331071107f606581fc82671094099455f833a08ec163442f8a1210bc6d145538a0213fc0664433886626d229ecbad0a7a29ea2a5c437055d14f602c8b968a630cc437643958d3a0e52297c3fb046110f621e8a44875b3c7c1d6452d886e2f6a1cac4ff1e950a7600880cb02e502961ca80a50539004e00d801282e714ec0b9436b86d619dc1a842bf8d561a9c7678fb107b21b7c15f45238322062c16045218c3e38ea0d5c1ab09ed0b0e16285e30585147e12586ec82d7047c0b541258a060492256c02d10050e360eb84ac84bf0e3412f4285839e0a12153c501054d0b3e0e682ce87eb09841fa451b9f9e2d6407843d789a23faa12cc25906910c461eb83110021144e190834487130cec35681b51aea0e22188c61b0621143e71f8e3507da33a21ebc33b07ad0ce609483388a0f085470844f78d3a3d8a19cc339062d13ce3398ecc89df00c40ea83a91b3e0782276c43713fd13ae1118f0a862b0c5451744cd8c3600440c784cc89c719c476744dd89ba056a1a5c5f9069513760ac81450301136e1e1877887ab07741e180431eb50c3618683d481bb03746bf405d80ba1ff2269c56d1e6105ce2a58363066205ca266c24f07ad079e2b68f2e81570e9c24a40a78122079a001c0a7000602aa1cec39d18e50d862a884dc82e70d840b944c587360dfa256c3a70959079e01681e711a112e60e6826c896700c463c81e0895b00cc2ab8495100a23d2238c65b078611c218ac315143906be47a81af04d9129e01684a590061bac24a44a3807212761f68f0d0155118e048819700ae118a23fc58903e21d2223cc051016911c6072846e8887163c3a4443f828a022221ecaeb15f910ce02c8a1a885f050c25b422b9c1a273210dc68f1add05b60b6822b1da61b6c56e821b12610afe15f893088371a743d8441784ce20e465044158b2a3efa09bc11f026d0dd601e837487df09746f441b18d1a06c21eac6250c090e7e1268f9c80d71bcc03541e180620782011c559073d006600c802287a3134432242d389a20b4a1e7c18f0c250f262cf85ef13d50f1e44d8b3c876b1bc4304438d86c20d8c0b942ad9d9e3582153c4291f5a319c77241fd80223f020dec2751fad05d60de81fc82db1a14153412382520cf43568123055a0ba2091c6ad067a36f206ac33f01a30354091801101a1035619f817501aa12e40b6434b8dca17b464143318c3600443af41698a0e1a742ce842f19460e1c41681690f9a13b215fc217057d05ce211801082d71a747a040cd819a2a5c1a58de5177d03361c681731c9a26144c18331028a05cc0b580cd104d0e361c68bbe874319cc331438d86962a5c1b6c32900090d2e1b68bed0696202c5f8436d871a0db45f8438d8f0e00121b6c3410d2a00121a6c3410d290d2e1a0830980da03ac00242f788660d4a179c3ef07d50b6e6a18e1c855f1a742294271839a09c2142c0530b023eba138c2710ed909f61d381de84e71cec3c2425d86c20d8c20d80108487347c0488cd881a303441e8423f8992143a11dc56d0b7908ae30b86ab034501ae035851e841319ac37641c589460c240e282ff1ab5080e3528443020a0f920fac4b10769079604d816e83c315640ea8ebe83bf073c0168af083a313146f741c5861235aa043c18d031e0972009c013010d06c617b828483531b441634197839a1db20c9c057030a3c94385852f119d029639a878e813f0734486876c80831544104403b808607b404140159842005460b82b705bd00566108015014a30ac01d8c110082064c0f98569013e303c60d81c90b02015c7d981a88077304c0d88c0f007602946158193038a306c0e4858100ae3ecc0cb41c5802a038461081f3001e0d2c05284af094e027c02283c709f212cc11d816f04e606020c9c1c50326089a0d8c1c50326089c2588241048a1bb208ec045179102a62ac81c90b02169a052c0a5002a11e407d8c270aca00fc61081f9001e0e6c1e180a918521d8c16d836d07da3022052cc130326071400a80e1044d00560ef81e1023a30a460281d1181e014425784f7083a005460e8c21036207d40528031032e27144e48763085a25720f0c1c5002a09e460e41d1980a005460e823d1836071c01881d0823b005460e8c050062047411e8c1b038e074208ec015183a308417981b1002a307432d8c2103ea029427b84af03c2077c60981e5184e08ac1cd846f08da108c2c4811d040508ae27c84f7095e12cc1c683e7030211ac0b782430845079632d84f7095e0ee42b585d708da) (ReplayFast.packedGroup 6 0x2216bcff50011069e0d38008858714bc004425d84ba002215fc2c300110ad638c800884a7094c0044235846a00220dec1bd001108be1178008855b3ec4004417982f20022107c20f00110a865aa8008840f081c004429d9986002212fc25f0011077e0ef8008836306c4004412d825a002214dcef30011057e0af8008852b17b40044225844a00220d0c1a10011088e1118008843f087c00442218442002210bc2170011085610a8008833f067c004428d851a002213dc27b001108c61188008851f17ec004428b8bf20022113c22700110a1e1ec8008850317f400442759bca202c600828115522f3c2688009028a09d42fe83d902b219cc15d82b5057a0b94118800d04ca0a1c20d427590160a045548009028a0ca44cd8089067e081c2358135001a0a1c7308c4305f213f40cf8275013a089a140c99b05020a2c140867300122f3c02c8bf3051e00340398bab02862d545fd84c30eea0a62147c0091336081a140c0090dae0f64377828085170324600428780122f3c1908e5117550a06600805917e509fe1be800884f33794543423b8b1e08ea131cf2506c109862ec815480230044205425d80220afa129c01109c5086e008821a846b0044156422f80220d2a116c0110d4108ae0088930845300442dc421d80220f3a10cc0110805084e008848c841f00442ee420d80222db2105c01115b9081e0088262840300447ae41fb80223fca0efc0111ca506c60088eae83370044784419580221992064c0110191064e0088f0682e7004429441178022045a0b6c0111905059e008837082c30044771415f80223b3a0aac0110a9d00a60088028829f2a8c02c8bfc8283084c004413b873616fa09bc19b140904d618a8a23026a10c450d41359446285a093c5f30011041e356818d03220cf409482e881e73f7400440af84520022046cdcf1ba61b446ea40858996046c19280af0271007e08f851a802300441af869302ed005e13a80088023153414e847b06c613f409e8dc51b8e005c6f280090022023400f4011909600442a6861b02e6097427380ad084a02143f58efb02be03cc090890281e7058c76588fe810b202c23b86cd1331019e7d58008803f202c14589a0802f37944058011002e15242a685430a76007c22586f3088e1b642dd8db7010a019c2ff861b02e60c443748241049a094c0de82f906ae213a060c279001102362fe8dae8117094403440739ca20022034c22d0011019e008835f06c60a0202ac22f001100660fe80e88013002439e80548013015400c832b00110066034807300aa006406086ad067226a200cc0550032046c3278efb0fd63b1c18482ed00ce3c9a034c055011a01cc0458341018226a414d89d701e61fdc3d7834700d217d2079c85310ae00642658ec7053e0c2421883b513b9030602a85110676041a045c3410032046c74281310c9e226c0828efb0fd63b1c1848a351632277417a83c680e702341a080550032132c060811b0b96273c17a8b1500e60d1c44d808b162501ce0608055139e0d0400c82f5162a2354178833b036a156c039408d811a0c8c4e7808d06460c7c1a0801905ea1c4458a40738d5a0bb40d8827f07120a94039408d863e0154079808d020f015458c80550d5a225c44980190996296c3888a5d0dda180430b861b14aa10c41c2829f1e7e1fbc11a86a5036a09fc18b82ed040204640ca8ef481e703044d4805500d20d0402a80190536275c18f812909321ab41cf80ad028a2774218835301e608d42fa829513d60bf417f8dfd098237ea079c129059208aa060ca4d00aa14444e740559bca015406080f3001226a400c81650d6503ce060801909960514044833f002203cc0a7830f0432041c19b8499024e04dc0ac8309020a18fc7634107867e0c3c0a28089002212c40b683cc81e703cc6f28009018201540a280891e9a104c4e7811f0032132c2828321068a0d1c09d885110aa27744ef89d70d3a10c441d847713a61fac3f7874f0f221a9418484f705a23e3409c847309fe014c14340f39bca030402a80190996142c3d586a51f1a041426e40c1939a01566f2805501820ca452540c180320bd44058b0c80ab00646f2811f01820b8c2658ec70fde1a947c6802f020a1f9c3f685ad0f921e243f584730a0a0b5c0798893112a22444058a5d0d3a36a476682d30ce6120c33a8055112e3d741e8857f0db6296c2ef8d57020e1554387807714a605840b6872514aa293429983db0d9e180c10385ce820f0dac1308437037503ce00c84cb00123b1c3f786a51f1a041c08f82e3005e1fdc3d787eb0f223bec2398167064a0bd40798ecb1ffe0c6c0a087a10f3a1ca40c9880b167a2acc58a40c1823e0064265830903be07ec0a2817102aa041409a86a50fde3d5c2808dc511ca03020fdc1fb0612077c00c84cb1126225c52985011eae1fbc3f386a51f1a041451a83b514ba36a428b84d50d0d07ee0fd830883273cdc39b8051023e132c55e80b5032601dc6bc82cd0d3e08320fdc0191bca002419283df020a0bd40ef8a35165e3cec3f58efb0f823d1458a41df9bca002400c84cb03be3e34082820b02b2056c09e814503f601b47658efb0fd628d46898b29077a2cf20fdc20b0032294451a8d1314ba1a6c52d41df80321d0c3528efb0fde3d5c2748d131d960ca400c889314b6083c1de8a50834b))) (q (q (ReplayFast.packedGroup 6 0x129c64c40b3814a00cc0598447019e3a6a059c1c31c5200cc05984431d26075c07cc2e7193102ce03482471d060294714808b00663fbc0598e9b01d632640eb8e93019f396c363823a816701a40528e97011634a40198e8d01de10240bd8bcb02820ff45d08323154102be0ec8e5a814b02940598df0814b35fc0458d291c52015c05780e3046201a464c81cb014a1c9479281ad049e3a0c1658e4b0556396a052c0a5015e08c467e80e3193200b471481cb011634a401984950736134c0f78e5a815f02942c480af011600cc62080ed046201a4021847f03e215b42ec839b00f60edc1e283c103ce033c357822d02e6199c25d8375042a08a40ca80f881bb38a425c8e92814b35fc74980a5193238a40458d29032e3c943bf81cd01c6125c74640a59c52022c69481970ede1cac3b48731039a33f4118802d01220f7413e839b1d0e3c84789408b82f235fc06b8c9919fa00b406e80691d1a38a40458e87074a0702045cd7f01ae326467e802d01ba01a471480a50736022c74b80f508dd022e06e808a814b037403480a501ba35fc03482311e260f9c67e80d719323a34714846f0c5200b40e580a8838309241288df11d2e03d60e58356814b094474b40338852099407a80a5038200ca07ac0f51d0e029464c82b51d363a4c32e86471c523a5c1c68d2902f3037c6bf40f5814a00cc0bc80f51d26119c0e0c43b00d105e60bc84611d363c4c23b40f58b2a00cc07a8d2904ae1fea07ac0a5015a1e92052c27b014a03ae0718d7e814b03ac019818d02f23a34330858f04ee070474382c919fa08c403483ed0072010c18882470492085c0aa825f054634a433380f5014a392a075c0330167092c034403382f237c40198c9901663a1c13b827b1d2638a40e685810c3a0cb414840b39be200cc64c81cf03c63a4c0198c991c5202cc69480d701b60d4c03440b3839a155c2c080331932187402b819704e20b3c3b7877106821cec3f285a707463a340718cfd01d602ca0e7c28d056a05e40e78cfc807b0d6415582b7004e392c6a280f7007a10620e7ce8d06ca0fb472d82b9004e05dc06640a98b6609b40038afb0f05009e15c82b7004e3a62019c0330396073c71484671d2500ce0bc828501520e6c0198e871e2611d474983a91d1a3a6c23bc65d046111d60bc8f13051b3a6c32c82308067187401983a51d260ad47464285805a33f2054c0530c3a01dc39687e5051a3a4c05482851b86155474c82b91cb50a3614684678cb23a6a146ce2906ae0a3215ac6571d350a4669480d71afd0a3674b86411d35078e0708d7e82f305e415a81e3051a3a4c58780fa851b0a34714806908b618742ca866104a234a427a846683c70a34714806908b63a6c64c8f77052211cc30e864104923a5c6f881e31b8111ce0e5846f849237c2233c24b1be10c3e258830e885309ec71443759a8a3a641ba8e86867310a40978af6861b0c342c5430382da1032177c091054b00dc19c416f828a0c0c0b740b985de05cc15282c0816f02dc00380b888971a0c3478154888f38a474986271d2d0d4e1a986608877092407642f387d60fb41798e66837f132c0df430f895e11f4187442d885a18ac3128dd6885b373c30f8dd081670244059441b82da1bb211dc1dd0475103e32c86c71375103626686e48817001c24444038ac6159475540af8316063c05742a9858a139415440118022259401443998806278c26e8a050732001408f84d1020a3e5a201c863040d0f6e34b815e866b1bcc36c41a38ad22f020a5c33502963d7c0d143d982da1b921e8c23700a90f3e11c8054879b15b4118436b823e046c4d5435d8d16198a1adc2810657005c1b542df89f201740b04133826637944324133826621641ad82df10860594064888882670cac432835b05be210c39e885f0ed60c8c18b8efb026608044358439110504ce1ad811b05be132c42187430fd63cec763829f10e204cc002435b879a21d442482df028a0d6c1ae83cf110610c4265829f0fd61f34207840d015a180419f8538879f3d3442443cd887e212216fc2df1016222216fc2df10b221f433184d10ce61a741ac847506b61a4c0028ecd105a20bc16985ad09c2121216fc8db10f907f60fe80ec80830b7c15882bd056e1b6c1118015187a30ec605830101260c6c020879c878f017c08843b5821a07f21ccc11509b9034e1cc80d308390e26023815a870b10a43a3401f823e0d1c20d87a90f561eb43c887e70d4a1e2416886b90aaa007a197c09d0ba602ba064c6ef01921b5a184c501065d05d62d78174806700cc1844261807e2e92067c18f04c10026067800886fb0644336815486ef058427e4371868638fa1b6c73d13f50dae0cf823086c705f42e340139db6004c1f74361834208c2088c111021a00a2188c57306210d7e140840486af014c07f8dc084c31624130435384a203ba178c05708cd05d6178817486a30e8c01c855707da10ea1a5cdcb074e31da19ccc791d7d0cde06f818085d31ab417443339bbe11ba09bc337066604da19bca05086e281a199c337066611042768bc286670ccc503433784ea2f042208332834705b40d14333940a10c4500414f829e033218bc4cb06ed0a2631c8289053d0c56290856f0c5a15e2188c56d0cc10c3e2c981548613155c1d3828485db0d942d4835085cb379417a40098a0e) (ReplayFast.packedGroup 6 0xb94509402780e6009c07b8a73065227cc013c107004e15740534027820e051407c80b301ba0c8430e850b02120994133886913860cfc04480a508da10c4621819f004e13f4099c08b065d042608480b301f20374190813282e31c04292413381662854265869d003d0426209810781f203dc4d740f9865203e4053817d01ee228c331820b00d503e619480b301ba0c8407b880b1526132434e811f003e09941338a3d033e0a7454584370a023f64157850d0fd616540378791035607fa06ec0dd01ee298c19480dd13c903de06e80b301ee279407c80a706ba0d345b140f99bca037407b89e505ea2d8c06e8905019103de40580b301ee0c94051826702ca2854573807317220c5c14e852c81ef029c1ae80f712fa06c207bcde5014e1a5402c80b51415037606e8869040d037639e88db019e02cc053833b155e1c44052843101ba2a4c5c880eb86460c5a06ecde511b6029c17a80cf1146081a067c107040d02ce06787c50165033e6f280b302e227f2059cde513fa37945408de50166029c17a880b177502ce1ae8de501662ec42ae8a81063a2eea05ac6f3055902ce6f2836313f902be1408400814f029c4ba80af01922f92057cde5176e02bc547806704ea016409f8bd706b62b8a057c329142102a61b88ea0814f01cc5c640a5941a02945ee83630f0e2f545f080590aba2a32052c971014a2a341098a0c814b37944058be105ea2832051c121012f132c6d2408b842a089a01ac0351691020e03d811080e326f40418de500e226f456188b905ea03245634071937a01c4041c329146d01c66f28ac1137a1e1c0be8379158d015e0c5818f04fd013e3088615045500f623284fb0666108a01dce631ce20fcc1f54035969a01b452f40338662106a013c2870d0a1a4412e8530802704240ac4001866a37940008e97002600cc26e82b71cb5004e1e78230801f0a843a040018026000401a8df08003015c01d8c990086004c019800103d63ea2000ccfd004e3a340078e290c5209b43c187810e2a1cc44468001000e028201dccfd004e3a340078057005a00ec6f8803d1c5218a41ab80a907360e941f38f131d0d00f602b821f007a382a01dc013006b00d411e8e28806b004c1328034802733f40138e8d001e015c30080331a52024420482f11be2004c64c8051012e382c10f8e290c5209b413984788027062c02181db0025009e0138e5a806b09240344027804e326401a8e2900ae180401d81ef03b2111c6f88dc11e4a1dfc06e403b9afe10943ea800f006637944e08d7f084a180474d89c90302132c14f87f70f5e0d1458089c1137a0be419086bf102226fa013c00f00ae33f40278df10b06396c01d8d29119e02443b48731004d00ee019805b0075013e02b8043006a38a400786010066076c7ad83d507360eec74984471d0e155c0d7403580ae087c02b8e0b006a07a472d40358b9a33f404981870eee1dec38a8735009e326401a8f211afe00cc74d804f1932173467e8093030e1df43d385190cba11c42358e93080e15ec3034035801e00cc0008035007222346a28e871be20eec3074027804e015a027c5cd19fa024c0c3877b0e6a00f46f8823d095a34a201ec00f08a2024c67e400f801e35fa013c0a1000600e41f3863b1d0d003e01e8d29009e015c67e821f1c16009c0078e8c804f162c3bd8735012210240508001012d003e0e18033009e01c401e8d2900ae087c705858b0eee1ed467e800f09b60e6c1dd8e931d0e396c01c8557004e0dba038c04f00ae01c401e8d29193233f42c5877b0e6a12b2027ce5b00ae022c64c8043007a34a467e81c300660adc1558d451c9603dc0c480350266024440187330e26013c041408b9c5201a402b81d70396396c7498df10ada163c12380570316180410b81550556082473d403d8146326401e8e2908e601a201ec0a31cb6015c64c823d1be2014c0458cfd046e09047058e830b9a024c0c387770e2a06cc165803c8147015c0e1803300863ea2045c5830115015e02b83d10461022e11e8df080af34a46e18cfd0462015402b808b0146326432d8051006e024401982331be2071c17888d1080e1dbc3958077073611a41f380a6814708c40458033078607dc007408b80aa08c46e18e930146072404540a380aa08c41198dc31d26156467e8037060a37c202bc18f1a5233f43008e8d0812029464c80571d26176c1a88e870146396a009c0131389028e022803303e6004c13d8a2480af029464c8d2919fa3a342048037012208cc6f88057016a396c39c8731015e3a1c1f680a2815f0f042078e9a814b34a467e80911d1a02940e3808a814b34a4243808b846637c2038c21f1c1500ce0608032807b0aac72540338462022c6948e29006602bc6f8818500ae02940e181cb039a326472d8e9305720adc67e8091007a3a1c1e080fb00e2170a052c08b1a52015c71480a51d2e23443b4876f0e621cac39d80b30c523a340758c991d1a022c694803319fa03a4048802d07ba1f5405a839b080e3c8423240b3811634a40528e970b060cb471440af811634a4714803319fa02440598179019e02bc57284431d2603e401683a71d0e3c4c1f385b2819f02cc0bc80af011602947f7839b19fa34a474b803315e6102474680eb019d05e667e808b1a5238a40528e97006618a42238e8d03ba110c1cd83c3019f)) (q (ReplayFast.packedGroup 6 0x5be45981b082c32ab4006869d023e1fac3f787910fce1a9416883e5052e041427981e882ab08bc36c40c1818200120a5c4af1fc50526013845f000905161728004823b0924076c0ed000902ee022811d06fe0b5c05d411d823a01143a78f330d221b6a08ec11d0e9e0b5209ac61902a903961e58027026a05140728c88828b0e8c1d48c86826b0f2c0138e3719160e94717413398e60e7401240b9836a005c0cf812d041e05d405c40f18e1a1c8c27b81cb01e104b610b8226824f338c72083f31c5d04566678cb1032e331a086c43d147e01b457740ff9bfa347c7108e23061a387a023c58d0b121082007c047050211540078013057a1b6a077c2470a3d02c662e8d2f074e34e2041c11102cd011e05884051ac6011c041818b044a0ed407640e59c5a0e9c71b40b185023b840ac804b0106062c08680c103f9020e14080831dc2039407180188107020c0ab80e302b2010c0c5810d016201ec04080290a2a0f8427584008163056408a808302ae038c3a082230809020e0ac815701ae038c070804300d202c42b98083022a0e041af40838316020a061c05301fe2fa2030cee1169e056202dc17d000900f606180048033055c0a3803d07120064002812302b600f40ab80f30712058415e86db024e018402d82871c9203bc03d8c7508c900f60918157028e0524079815b025a04dc72681110032016c030800501de01ec01e861b08c900660798019000904a60b6839e81d303a4002412381e606c2067c58103923ed202bc2c705ba0b12027c461004d005674483ed19fd0016039816f00ae052c37880cf0246001421f8134800b033c02b814b0de2048c002843f08d5001600a804f101600140448e58800b013c00a80cf101600140448e0705fe0cfc7304089833e03e2027c0150246033c0a2833d02522c0402081e4802b05bc09180cf028a202c02b814b0de2001421f833f026a11ac00a84fd009e39fc7308e0f0602393c0c8819b0265013e0678145000a05bc19f805702961bc4091843f026a11ac00a84fd1016013c0f781af0112005c09941af85fe0bf41a18e071c0237fc0c8819b802e081c07c4015802a310c17f8c3e82df048c0678145087e0cfc04e816f09fa12c41cf4123819e0514091827f026e0cfc11b82390a71048e14380cf028a0af40ac40cf9016013c02b81ef09a200146c080cf124626d40ab8281050e056c1898ee10ce6041424584250245033e02b880b009e052c21986f103de00140cd8d81040e033a0cdc8471102082443740579016013c285855d0362211c02b805910dd052e0a58d810dae35ec15d81e682970ab40a2833f0ece07d43744005800a202c0274005800a278442e8206800b217410089f9036227dc34e883b004e1d3c00284ff042605fa09fc74f004d04de1408230824720c400240d5903a07a204bc11b012d03461c88026819f3934067833f071601cc06a80d1043a06440e240cf80e6033c7048f3507bd033e067819f002e26ac34e88470992019c4db836b1076009c3a7800509fe0b8c763817f00de1fbc08287e7033610547a340cf8a1608a409f800509fe019c0678287135626dc4d8859f0a95035642e89e101aa05944d640cf8452033c1008673000a1a14348820b041a052c09181b3038204dc27f869d15ed048e091813f934e26f40b289c88247048c4d589b7072a26d2091c12304ea04fc4fb41239d8e05943f78fcb0019033e0ee884d108e0ebc033885d027e2202044c0cf01123604357812301f235c2091c33b1e7a081c0c8818f038a2172067c3a1042902262ae81ef1e9a1abc19f8123019e03e40f38105079202240064123828a06bc2ae89c9087e27140fd89cb086214943fb87af00e626fc28989bd09ce2ac412b812302b107ee42682150ce607ea114c11503cd085611d822900ce085411e821504521abc07c82410476019c20b833f011302241194241847608541148067047a105c44089b702ca06c413a423d882e003211dc21500ce272c11489bd0476269c2ae843f139227142188ed904de149211dc9bd109a05940d889c88453236c114423380e627e2114c22904ca03cc10342298d5a019c19d86ed0c3608541a487ad0f1208a44e489cb138a10c4292422986921eac3f386b50b46105c01382750e9e096210ac1dd036207ba0e1c4d9004d013e02788870361013e02780671465013e02789b9028a28c426581c313de2c3c0028ec70fde1a941098f8c8387221c103404f946208544f7836d0386221c0758431086e10e45138a1f009e009a10ac1c314620c941ef8213820a079a104c43701d507ce1288245044d00ee179803a83df37941cc41a39bca068a0f5cde5066d04de6f2813683d3379415f41e79bca13720f1cde512c507766f2886283b3379444f41cf9bca25a20e6cde51781071e6f2894a8387379450441c19bca278a0d9cde5140906be6f289c0835b37945bf41ab9bca28ea0cacde5170906266f28916830f379459f41859bca2df20c0cde5170105ee6f2891882f3379454441739bca2a12084cde514c1041e6f28a7081f3379417c40f79bca2d6a06ecde517a502ce6f28bd0814f0f2c01340a582e61b5a027c441009e0a1a044c3211cad009e0138f4d004e02244518200804f009c0448a910652009c5094089804e019c4bc81b1004e019c044880b17cd02260338027014e) (ReplayFast.packedGroup 6 0x5c007803502b604141d681bf0a0210940308b4280cf040c033801d002e01d2033c01700ce01d60e58a5e80cf0134081402f8206005c5a6804d0206005c5a6801d8526021200bc017127a081a00bc0a311b6040c30e84d1005e072c007806714ea1c5c28084370fd61fc43e687450676139c557860114ee3cfc15381c918be04bc51c80ad0ce6128422980171f1e1b6c2868595003a01bc40c4067801e01b408d800f005e2abc0ad8105075a06fc2808431172500be033800f005e016c0ad402f80ce003c02d8e49005d019e0e5806700c2132c21281e7000a1494006859d0d3620ec3f78f87093e1f9c3e1810509360eac0ad84830191019e0e5893d14fe019c1438281001a018400281e300ea2e8c56b825b002e0d840568137067606d415981df05d101861438673015e01841af8e4905da0322081c10302f6081a081c195030e1a742688067001a041c41d8131035a037428b87ef1fb21494081818482631a7441d811f09a2062476384ff05c61fac3f687ef02fe1f243f38da91db216642cb86730cea120c14386db030a177c21b83f4820f0654007850b0396016c083815b1c920164017818482071094030407580ea0ef421c85a10fde1f0c35283b10cf5015e0e180568203032c05e40f59c4218a473740d182da03ba064cba900da29e205ec0d102a6108205cc5750335028e033800c810b003c0338010801f028c00b80850396003c29e40a3839629ec569811b01462eb429e8d1305020a1c0068673194220dc0158fcf07ae04140028ee102b1028e49980c88133030400c4085830202145a486ff0099021649980b880af052428e404d801a004402b804c80d7005c0cf840d044d015e0e5805700b601ac042880b17590216357869d0a7a0a047708159069e1b6a035c05700b60c9428481cb10162eb429e800503c6182c5cf882d070e3bec08182d280af055c09e825504ca0062026c1cb0022003453d805b070629fc0ad8e49020a00bc53a804d1dfe147453c8411038501361c18a7f03ba052453b81690c0201aa017c1e51dfe147420083ff03860a3c024819a80230034008802f009a0c94051816507be099408280f302b204f47dd80c9175101360e584cb023e0b2453c84ff1d8e0b8c3f7806f10161f9c3528a7f1f1a37cc14c8da9020a28e4339859503d20564060819f037a07fc080805701dd00be00681cb0022047c017804d14ea01842128005037e1a6c0828a3514fd0136265811f1fb210dc3f781bf020a28d453f869d1076037428b402f801a0044265832502ca0f7c0828159027a3b2c77d87eb1fb20ef406e848f02de12445cd401189960c84006811f0022021404c813904ca099c35287ef0a4a0ef40e5843101e600bc040807b00fe29040048082805f109407680cb00990046006806f018204c4190880b002200bc026c1cb018203cc2128431086e03b454a80bd007a0a0408881a702cd00be0e5850b023e0b240068525037e05c43f587ef0fe2041401782670f221d1402681611491013606080f300de0b24006819f037a04b411881370bbe0a2c094816d01da03bc2068c7b03fe1b442ca81e90c660a5c07a82cc8023072c06080f300de047c065800903ea03b421281530a4a06fc03a87ef020a1f9c0ac860b09f6051c52480f1033e186c09682310022108c115828b009a12a440681ae82630c84098816501d604142128431086e03b4065815909f602bc4058bea83eb078c0f7c0cb01d9058607c8202801b072c006412181a2107206ac32502421a743b587530f260b4414b87e701a900160b0800482a7054c002407f80fe0012027c04f00090206040800480f701ec00241e788b600120f2c4590009078e222800483bb113400240df81be0012073c0e700090386070800481b7036c00240e381c6001203ec07d0009032e065800480f301e400240c5818a001205fc0bf000902f605e800481af035c00240d981b200120e5c32900090726280833881470c94051405780ae0aa2030c28100c1071628083848383156420141b38736137a0d7c39b06f5066e1cd838082fb0e6c2e140278772009a0bac3bb004d05be1b9802682c3115401341538892009a03fc07f004d02060408026829b16c40134145877e009a03dc07b004d037626a8026803f0e4c013400d801a078c0d8800d003e09d40a2880b01b903c61cb8282818f18340024097864a3dc41ef400f833e04da006c00d003e1bbc3798275001e0a1c08d814517ee140479d87eb1df6193c5d78fd5020a0eb2007c00d0de609d4377801f000a0514063814d001e2ebc09b832304ca025a063c6730996046c0638bf70fd61fb477d85ad0c9e2ebc7ea81051f223d145ff400d801a1b5a063c8011e76154c3448bf6801b19cc00f82ad0d0a1a44345800d04ea031c0788059131503c61058154818f268c0d8400d9dfa0ab400689a300cb0cc40aa400d8992154c7ab87ef0fce0a64420800c803f05bc13a80f11536140400f8aa509222ab426482d711663d5c0a986db0bbe0a540b68065040e0582032c2750a022ab42648f570fda1f2418f86ed0c02186c55080c7070a01940134153803e1a4c55240f1803e0a84552401f82ea0034039880b155a1a7413c8a7d064205bc13a84bf1d8e007c08f87eb0fde1fdc13280f105c61e443f38203148e01bc27b8da90112054a0bac8b3040d)))) (q (q (ReplayFast.packedGroup 6 0x18c01187610e7e15640e982a5001600dc0258571020e06bc024848100ae042c6a340638096015c68340038176014402e81d30ab208842ef804b0032035c65b8d351a56008c15286d10ec21d8c047800b012a34cc79687350766000c6868063025e09ac33f4063831e018a02ec05d017601440c28223009602446e88ccd1b92092c6cd809f013a346a04fc05d01ae0262048c05d00a2061411180e31aaa017407180bb0446353c125805d01c6014411180911a92027465e40918446017407180db1a1d017602881850446088402e8091000a0d2c06c824b01d2016c0098407013e0e9c6298c4908c631b204fcd991996118c68c409180a20614111804b0121017602881850446012c02e809180ae374202ec0510446088400280a700ba092c2fb809118a631c46248c6d013b00e404f8802812316541c780911962345413e8d188123125439287271e4a1cc4401811480bb06146e58c771a3a334401c81d7094901461118221009601446d680051b56017463783a702a6027404880a781be088400c4091800a36ac6378db50da236cc6648c191a2e03a425687330f6a0b642938d3e80bb08840288223009636b40718d4a80a30174110804b19c2014462580e3197d0146110805d009633840028cdf074e07542448051196a037c65f405d84421654053805d01ca015c00d405d816e088405380050122038402e8d2101be3592070c223044216540ea87f50492315a02ec091000e165411080a7000a03841d3805d01be318a070c2210912315c06cc0df0031029e1108037009602dc0038091019e036406d80a681b3348c1248de2816f15646c940a781c63442025c145014e012c1108223016e02ec66f8dab0ab2365469080d71ac902de02582230442051409d842500ae339c6d88c8d0966001c2774057844202b2025c145014e050402b804b1c61015e10f82390276050421285951a1606d42ac8d951b2634ec00380d909de015a053c0b70b2a0d9421283a3014e155c0a0818f094605b460680e100f601fc724837682db02dc0a081450aae0e8c2518ce4816f0e8c2ab8145027608842518ce7028a088c11085570746128c664803f19b605b43708cdd04c216d4227875b0ec2052429b87370636094419180b7196905b66748db5006e127207dc8d30549028e405816c803b007405140418082028a042c0850145025e07d80a28027028c00980968023004405141af802606ba02bc057014503d607a80a281e303c405140bb802602ea0dac42d0145068e00981a2829f004c0a741ad8512028a077c0ef0145069e009843c833b3d2c05140e781ce028a0cdc0131ecd0276009809c832b2af4051418d8d36028a0c5c4110145009600980248043004c01041899d82028a04dc0130135061e65080a2830b189c05141818b3e028a0bec267014505ee0098bf482eb004c53240cd802603320b9c013153905c60098a9882df004c453416d80262da20b4c01316c90596009898682c3004c0e3415d8c5e028a0abc6290145052621580a2828f10d405141458c62028a0a0c62b014504ee31280a2826f10dc05141338c66028a098c5a1014504be2ce80a2825b10e4051411d80262bba086c6390145013e02780f8820f004c22b40b3816605ca081c0c5022d04060e08d948167004c0e680590165020e1f1808281ff038c00c40858c3a021207dc61d0275025e30e8c7a801f025c007401185f6187400840f58c3a0c62078c61d02f903be30e855e81cf18740ce40d19e8a003a064cfd5001d02e60f881f70461017662b8d21074e3492009c09900ba039c09b805d000a0a1c14082bd00250176060805c810f07cc076405d85020172031c07b022101760258404809f01e408840279a9a044200ec01d004e03fa022c05d00c603b2020cea91c6618c475240278c62151a00ec0f51cf1006e060803d025a0014013801b010e106a00dc04f003600f409680b9007a089c0c78005004e011407d819b1e660c3c0a2801d008a009c0b682df07f1006e05c8045007a022c002802701e6006c0148041098a01ea020c16f008a010205cc005007a089c02fc24d01d9013e01e8005009e011408e8226809f0634002803d044e0924027816700be03b205ac08101d9013e01e822704920014045818d078e03b2013c5710ad60072002c0b502920012006c18f01a1001604c803d01ce08c405a804f000a02e42b885df02a6089c14a80f3004e05d41b2800d0dde05b407781cb0fea07fc086843d06121fb43e481c5148201b457a40b9807a039c1188571052a03cc18182268083010414340b5818202d401e82c30462089c07985710baa13140d7804902b6056406f84fb017231ec078844b101a12a463a40b981e600f411882270baa15c431e865107b102d605a857107f606bc262805b1f9102d6060804b807a08c2020c6930171006e00d810f02cd00f609982810aee012c060803d000a0a840cd403d80d215dc025804103163b847788b0f0106066c01e807b01d902be01e8082810b1bcc1ae808480ab062c0c78054815b094407640858a560c62039c073001d01d60a0800e80cf186c08040618196179202bccaf0c5632aa026cfc7001d00d6795800e805f1cf4007401d862a1984006401780b6015a007c80b0206003c0268103003a003e00b8067005e003c4f880b51685003e033811b02ba) (q (ReplayFast.packedGroup 6 0x90c6d3819b1b26159401f403784460acc36d402b80d2089c1458295007a0224158837d0926067c07780310046389461a8e1d19b237f46a08e21090600ac01b81811c360bfc183842f154d00c60d3801100e100be118803d00610046008802e801f049c007405981d600ba02bc637001d014e3b5802e80a30654017404d8376003a025c18b001d012602c800e808f1e7c007404587ee003a021ce85005d00ee1f9800e80730d9c007403787d2003a015c3f1001d00a6281800e804f1404007402382fa00ba00ec323005d005e190802e802b0524007400b828e003a004c137001d001e1a3802e80030304017800901e6001c00b81cb0002006401c81ef010201ec03f80d702ce02f4090810507c6045c01480fd0092011c36b817d0ce629142e48a42801303cc00c81ef000e010c03d80d701060482003c0c103de03040038231008603040038231007a03cc01d8ffd01a6059a003c00f001200040e5814701820a2c003800b009606bc0f7801d0da2005200ec00f004e051c111801d1c7633847168dff06d20d9c0498a430142076c39782631bc500760078027028e008c04c836701ae290c0f6801c800f3ad40038e768017032c00780c10002072c0a3828b0da2005401e85df0012009c076800b00f2034c1e98ffd02ee04141358a42802b003c00481470182089c0018d051d6637342b180cb1b2a34c2005c00f0ba2051c060800901e61b440058e7b0269002e07680f3002a002c1134015805e000c1278e8b1c6e0d0c74f400b80860ac40b34009801e030400081cb028e048c0798595009a00dc300858901ea00542ef85d106aa002c099822d0d8a207c022878900561f1c00480cb05ee08640768aa300de0b840924015818200dc00a8069017202b2025c0f30096043c08983ef017e040a01bc03700973ff4065841e806f030400a859501e6032c0768079017207c403e8227006e012a00ac0c1009a032c00a404d8ace0f32000c0c1000208c41138003009a00dc02880cb001e08c41458147044e000c07680bb002a373468281011a610146007802f000208c41138003009a00dc0a385df01e6032c076806f00fa01e40b3804b0c0204cc40b881f1df61f1c1d8864f00e9012e0258ef1084212d401480fd072e094a01bc00f005e051c11885df044e03cc33986d1011a3a4471f8d091d6a02a40be8037001639dc75d86c3048e03c46fc81f905d632a2026c0f3019603b4090807b00fe020a024c23101e61b441458e7b0325011e287800e8073089c05d804901d9000601e80011ffa0182013c00f005e051c0be81311c6d0056023809680030064017800f004e00e415b805102ba055c0008343002a0fb472f86e11cd1005667586e119e50006017800f0002005411186e1009a0c8c73e83ed19ed014615b82db001d00e615b8773001d009e01382b71ced009e01d822302a203cc01c804b09fa0f8c065802701d9012e257845c8073003c01781510c6e00ec01c82230dc2013402583231cfd012e0178343056e398201cc00f044638b47138c39186e33846ff803907e20fa404986d101421cbc2a880511c76026c6918e2d1c7a15846ff804b1c4d01462e6858b00a2084201dc00f056e00ea018c03119c1014601785090286058c18384b6809719a41588e168093094400d4041818a2592017c80b005d00d679d800e8063003c7408e38805f00bc2ae800f005e06c40ec89f1039d00be0e580b3006201cc01a8179005e03da01ac00f039603040188035021218dc00c4035801e072c05981370a0208fc3f787e7018203cc0188da91db219cc36d8003044e022400c800f0d3a04dc280823f0fde1a943f3806d02fe01040b58105034206dc0b34031806202640e5804900da00d2024c1cf040d0106007850102f206740d5403583b2081a017c00f064e23ac79d400f801e00bc0e580991016068a017c00f02c206c2007c1cb001e00bc0b8803506ba05ca01ac02f001e05c419a828b0de6016c00b812f010a3642017c00f00e60c8c0a1802f02ca202c0bd8427020a081c06a8168805f1dac3a986a50236016c00b867b005e0e0c08e83350de6329c14584ab00d500be0a18323018e109a007c041001e03ac3b5812d1df604fc3f58ec70199003e01a800f00da00bc051404180820334024817502de081a024c011034a04140644041808205d400880d0808305bc2488173031a0374273821b01821e5c05d803d000a021a01fc6d10536148c735856319da36546c98d27011e02ba018c1cb0165008e02081851d45002e2b385d10b12029407a40078006089c15c86d6800701742ac805103a6000c17781850096001c67f8cfb000a33e40c1875b1e4a065c1258cd2800f000c028805d03a615640258d9503321d6c3ae8f250f02065c0038269049e092c66a400783a615640cc87630e5636540c28d07000a340c01f800701c602ac6284007830a3312001c007044203fc00140078006001c11080a701d20014028859501621464009818500ba074c30d800a800f01440c2805d03a6000c00280a7001615641258023188e315401b82a5000e033a011c55903c200c43b1872b01f601dc0298cb28017165462d8d2d0cde32e420584b28007014402e81d30ab20614025800300c6008c01b87630e56002c07d80571949002e02881850442012c00580ad09ad002e028805d030a) (ReplayFast.packedGroup 4 0x69c10380650066067c0de85c50da2022c02f81e9009e0b02006c00b0396002400185450a8214d4060820700ca0cc400d8e1f0da205dc71680f90112053c01c814d037202040ff400b8396002419581a70046030401740038396202c0018009884a002400a8001153e01245fc40038006002c4058073001a003c0af80c101e5003e03981cb0db60cac3398055006a1fbc3f3880b001e061c1038030801f004402c880b040e29ba006c1cb001a046c024899f02be0cac0d38023008500360e588af155608d40af814f0db600a4339832b034e039c01181810b360d94060800e80171a1473d40038182064400183db0db60acc1184003839601cc405802b040a0a5c0c880370462085c2ef828b000608ac0948303003200fc012802300620034005802d002e009c77280110fd61fb43f787f114de1e643e485ad0fce3e1c3a286b5020a04cc0ac8601027a006c20d8177063e29a4185848309e2013200bcaab14d6047c00b869d11e63d1a016c1cb006208c414585df0236015c02c8053003a050c5bb87510ea61d543cd87c90d4a1e4c3a2830b02720b34099804500de00b406180f503fd009611885df0396009401e800b01f100fe25e8df703a1002e212800b016900f608681ad102e208477d87af00a6001c00b8a6a804b08c40128cd90352))) (q (q (ReplayFast.packedGroup 3 0x1945bb85c500a2069c19586d1007e07a40828f8c802701cc0e5800b1556007400185450a8214d4000806703260e5c267800d03d6108c7fe81050cf1002e00185450a8214d40e5800b0002019c0c98397001a07ac21184fb1ffa2c3c082804b029d0036739815b1c920104088400b8396000c2a2800b002604fc0a78029001a00542ef86db065619cc0d381810b3600ec060820701f2336200ac1cb0006012400580130012003400f84d10d5615142a08535040e0cc4535869d031216540c08fcd034d003600f86ab0a8a150429a8023034e0cc40a68fcc8017000c29f80210a8a150429a80730396002c00682650046) (ReplayFast.packedGroup 2 0x52c3e981b31ffa044425d8105023204ac7e78a6e800f00d43fb87af0fd61f343f78011001201640108007020a081c03285c50da207a2003c009000e0c7c0194007840e1a945378a671f9e3e1c00384a1030a011a005c0030a8a150429f853500e6072c0058aab00a600743a98efb0d4a1ea40098021040e)) (q (ReplayFast.packedGroup 1 0x16c04c40019016072c00480030d5615142a0853f0a6a01cc0058059006a004400787ef0d4a001c000806703260e5c0028155001a1b440f581770846) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24153 : (runProg 6 (evenMask 217) (s24153,get4 s24153 0) p24153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h64 h70 h78 h87 h90 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,(R Z4861 u8 8),Z1040,Z1040⟩,⟨(R (R Z1993 u70 70) u110 110),Z5863,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2787,Z7582,Z2787,Z2787⟩⟩,⟨⟨Z186,(R Z4034 u8 8),Z186,Z186⟩,⟨(R u87 Z1235 87),Z5268,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2155,Z6801,Z2155,Z2155⟩,⟨(R u126 Z2973 126),(R Z7771 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4474,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z5444 u22 22),Z1471,Z1471⟩,⟨(R u45 Z2331 45),(R Z7016 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z828 u76 76),Z4624,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1781,Z5712,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R Z4883 u8 8),Z1125,Z1125⟩,⟨(R Z2047 u111 111),(R Z6410 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2843,(R Z7647 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4216,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1281 90),Z5294,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2223 43),Z6869,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),(R Z7807 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4519,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1573,(R Z5469 u22 22),Z1573,Z1573⟩,⟨(R (R Z2485 u110 110) u111 111),Z7111,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,Z3337⟩,⟨⟨Z921,Z4700,Z921,Z921⟩,⟨Z1847,Z5734,Z1847,Z1847⟩,⟨Z2647,Z7412,Z2647,Z2647⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1182 87),Z5201,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2076,(R Z6586 u94 94),Z2076,Z2076⟩,⟨Z2871,Z7678,Z2871,Z2871⟩⟩,⟨⟨Z331,Z4271,Z331,Z331⟩,⟨(R (R u90 Z1355 90) u94 94),Z5353,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z6926 u16 16) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3091⟩,⟨⟨(R u45 Z633 45),Z4553,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,Z5654,Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R Z7228 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3418⟩,⟨⟨Z986,(R Z4789 u8 8),Z986,Z986⟩,⟨Z1879,Z5763,Z1879,Z1879⟩,⟨Z2678,(R (R Z7452 u28 28) u64 64),Z2678,Z2678⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4008 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1198 87),Z5248,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2094,Z6758,Z2094,Z2094⟩,⟨Z2889,(R Z7742 u28 28),Z2889,Z2889⟩⟩,⟨⟨Z396,(R Z4334 u22 22),Z396,Z396⟩,⟨Z1407,Z5382,Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z6976 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z747 u16 16),Z4573,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5676,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩,⟨⟨Z1022,(R Z4838 u8 8),Z1022,Z1022⟩,⟨(R u109 Z1925 109),Z5799,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2737,(R Z7502 u28 28),Z2737,Z2737⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4865 u8 8),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2006,(R Z6050 u70 70),Z2006,Z2006⟩,⟨(R u127 Z2815 127),(R Z7600 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4039 u8 8),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1241,Z5274,Z1241,Z1241⟩,⟨Z2178,Z6823,Z2178,Z2178⟩,⟨(R u126 Z2984 126),(R Z7779 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u12 Z474 12),Z4484,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1477,(R Z5449 u22 22),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7026 u64 64) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3309⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4632,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1793 43),Z5718,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u94 94),(R Z4889 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2051,Z6426,Z2051,Z2051⟩,⟨Z2850,(R Z7656 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4224,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1306,Z5303,Z1306,Z1306⟩,⟨(R u107 Z2228 107),(R Z6873 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7824,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4526,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u127 Z1602 127),(R Z5478 u22 22),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2492 49),(R Z7141 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3353⟩,⟨⟨Z932,(R (R Z4769 u8 8) u22 22),Z932,Z932⟩,⟨Z1856,Z5740,Z1856,Z1856⟩,⟨Z2652,Z7426,Z2652,Z2652⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),Z5205,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,(R Z6716 u70 70),Z2082,Z2082⟩,⟨Z2875,(R Z7700 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z335,Z4293,Z335,Z335⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z6934 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3098⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4557,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5658,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7293 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3436⟩,⟨⟨Z993,(R Z4794 u8 8),Z993,Z993⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z7468,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4014 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5252,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2098,(R Z6774 u16 16),Z2098,Z2098⟩,⟨(R u49 Z2902 49),(R Z7751 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z400 u70 70),(R Z4346 u22 22),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1412,Z5391,Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R (R Z6981 u64 64) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R Z773 u111 111),Z4578,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1744,Z5684,Z1744,Z1744⟩,⟨(R u113 Z2550 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩,⟨⟨Z1026,(R Z4843 u8 8),Z1026,Z1026⟩,⟨Z1950,Z5819,Z1950,Z1950⟩,⟨(R u126 Z2762 126),Z7517,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1068 u23 23),(R Z4871 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2020,Z6182,Z2020,Z2020⟩,⟨(R u127 Z2827 127),Z7607,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4193 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1245,Z5281,Z1245,Z1245⟩,⟨(R Z2204 u110 110),Z6834,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7786 u64 64) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4498,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z5459 u22 22),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7056 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z5722,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4895 u8 8),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2057,Z6442,Z2057,Z2057⟩,⟨Z2859,Z7669,Z2859,Z2859⟩⟩,⟨⟨Z318,Z4236,Z318,Z318⟩,⟨(R u90 Z1341 90),(R Z5316 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2233 107),(R Z6886 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3054,Z7834,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4533,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u127 Z1608 127),(R Z5489 u22 22),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2499 49),Z7158,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3373⟩,⟨⟨(R Z959 u23 23),(R Z4776 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,Z5753,Z1862,Z1862⟩,⟨Z2664,Z7431,Z2664,Z2664⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3989 u8 8) u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),(R Z5213 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2086,(R Z6728 u70 70),Z2086,Z2086⟩,⟨Z2880,Z7707,Z2880,Z2880⟩⟩,⟨⟨(R u87 Z343 87),Z4304,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1383 u28 28),Z5367,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6943 u70 70),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u78 Z698 78),Z4562,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1673 u94 94),Z5664,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2522,(R Z7301 u16 16),Z2522,Z2522⟩,Z3462⟩,⟨⟨Z1001,(R (R Z4803 u8 8) u22 22),Z1001,Z1001⟩,⟨Z1889,Z5780,Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z7476,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4019 u8 8),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5258,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2102,Z6786,Z2102,Z2102⟩,⟨(R Z2942 u125 125),(R Z7755 u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z404,(R Z4354 u22 22),Z404,Z404⟩,⟨Z1448,Z5398,Z1448,Z1448⟩,⟨(R u45 Z2309 45),(R (R Z6997 u28 28) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u78 Z805 78),Z4594,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1756,Z5694,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩,⟨⟨Z1031,(R Z4849 u8 8),Z1031,Z1031⟩,⟨Z1961,Z5825,Z1961,Z1961⟩,⟨(R u126 Z2774 126),(R Z7535 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1082 87),(R Z4877 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2038,Z6302,Z2038,Z2038⟩,⟨(R u87 Z2832 87),Z7638,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4206,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1267,Z5287,Z1267,Z1267⟩,⟨(R u43 Z2214 43),(R Z6852 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3002 43),(R Z7792 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),(R Z5465 u22 22),(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨Z2481,Z7075,Z2481,Z2481⟩,Z3325⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4684,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),Z5728,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2639,Z7404,Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1178 87),Z5197,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2066,Z6470,Z2066,Z2066⟩,⟨(R Z2866 u64 64),Z7674,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4266,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1348 90),(R Z5322 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2240 107),(R Z6898 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7839 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4538,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u87 Z1615 87),(R Z5499 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2508 113),(R Z7166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3384⟩,⟨⟨(R u87 Z969 87),(R Z4781 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨Z2674,Z7436,Z2674,Z2674⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4003 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1194 87),(R Z5217 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2090,Z6742,Z2090,Z2090⟩,⟨Z2884,(R (R Z7735 u28 28) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z385,(R Z4329 u22 22),Z385,Z385⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨(R u107 Z2273 107),(R (R Z6972 u28 28) u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4569,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5668,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨Z1017,(R (R Z4807 u8 8) u22 22),Z1017,Z1017⟩,⟨(R u45 Z1904 45),Z5792,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2720 113),(R Z7492 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨Z173,(R Z4026 u8 8),Z173,Z173⟩,⟨(R u87 Z1230 87),Z5262,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7760 u28 28),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4469,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1464 u76 76),Z5404,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2324 109),(R (R Z7002 u70 70) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3296 127)⟩,⟨⟨Z812,Z4606,Z812,Z812⟩,⟨Z1775,Z5702,Z1775,Z1775⟩,⟨Z2575,(R (R Z7359 u16 16) u28 28),Z2575,Z2575⟩,Z3522⟩,⟨⟨Z1035,(R Z4855 u8 8),Z1035,Z1035⟩,⟨Z1975,Z5844,Z1975,Z1975⟩,⟨(R u126 Z2778 126),(R Z7556 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1041,(R Z4862 u8 8),Z1041,Z1041⟩,⟨(R (R Z1994 u70 70) u110 110),Z5903,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2790,Z7583,Z2790,Z2790⟩⟩,⟨⟨(R Z188 u76 76),(R Z4035 u8 8),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1237 87),Z5269,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R Z7772 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨Z1472,(R Z5445 u22 22),Z1472,Z1472⟩,⟨(R u45 Z2334 45),(R Z7019 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4626,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z5713,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7371 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z4884 u8 8),Z1128,Z1128⟩,⟨(R Z2048 u111 111),(R Z6414 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2844,(R Z7649 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4218,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1283 90),Z5298,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2224 43),Z6870,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7818,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4520,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z5470 u22 22),Z1575,Z1575⟩,⟨(R Z2486 u111 111),Z7112,(R Z2486 u111 111),(R Z2486 u111 111)⟩,Z3339⟩,⟨⟨(R u90 Z923 90),Z4710,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1849,Z5735,Z1849,Z1849⟩,⟨Z2648,(R Z7414 u94 94),Z2648,Z2648⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3895 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1183 87),Z5202,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2077,Z6606,Z2077,Z2077⟩,⟨Z2872,Z7679,Z2872,Z2872⟩⟩,⟨⟨(R u87 Z332 87),Z4274,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5358,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z6927 u16 16) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3093⟩,⟨⟨(R u45 Z634 45),Z4554,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1627,Z5655,Z1627,Z1627⟩,⟨(R u113 Z2513 113),(R Z7251 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩,⟨⟨Z989,(R Z4790 u8 8),Z989,Z989⟩,⟨Z1882,Z5764,Z1882,Z1882⟩,⟨Z2679,(R Z7457 u94 94),Z2679,Z2679⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4010 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1199 87),Z5249,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2095,(R Z6767 u16 16),Z2095,Z2095⟩,⟨Z2891,(R Z7748 u28 28),Z2891,Z2891⟩⟩,⟨⟨Z397,(R Z4336 u22 22),Z397,Z397⟩,⟨Z1408,Z5385,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6977 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z748 u16 16),Z4574,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5677,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7333 u16 16) u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨Z1023,(R Z4839 u8 8),Z1023,Z1023⟩,⟨(R u109 Z1931 109),Z5802,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2756 u22 22) u62 62),Z7506,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4868 u8 8),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2009,(R (R Z6062 u28 28) u70 70),Z2009,Z2009⟩,⟨(R u127 Z2818 127),(R Z7601 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4040 u8 8),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1242,Z5277,Z1242,Z1242⟩,⟨Z2201,Z6824,Z2201,Z2201⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7782 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4492,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1492,(R Z5450 u22 22),Z1492,Z1492⟩,⟨Z2435,(R Z7031 u70 70),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4634,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),Z5719,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z7383 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R Z1144 u70 70),(R Z4890 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2052,Z6430,Z2052,Z2052⟩,⟨Z2852,Z7662,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4228,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1335 90),Z5304,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2229 107),Z6875,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7825,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4528,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u127 Z1605 127),(R Z5481 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2495 49),Z7152,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3357⟩,⟨⟨Z936,(R Z4772 u8 8),Z936,Z936⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨Z2653,Z7427,Z2653,Z2653⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),(R Z5210 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2083,(R Z6719 u70 70),Z2083,Z2083⟩,⟨Z2877,(R Z7701 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z336 87),Z4295,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1371,Z5364,Z1371,Z1371⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6939 u70 70),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3102⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4558,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1668,Z5659,Z1668,Z1668⟩,⟨(R u113 Z2518 113),(R Z7295 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩,⟨⟨Z995,(R Z4795 u8 8),Z995,Z995⟩,⟨Z1886,Z5770,Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z7471,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4015 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5253,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2099,(R (R Z6778 u16 16) u64 64),Z2099,Z2099⟩,⟨(R u113 Z2921 113),(R Z7752 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4348 u22 22),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u90 Z1440 90),Z5392,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2303 45),(R (R Z6993 u28 28) u70 70),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R Z774 u111 111),Z4580,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1748,Z5687,Z1748,Z1748⟩,⟨(R u113 Z2551 113),(R (R Z7344 u16 16) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩,⟨⟨Z1027,(R Z4844 u8 8),Z1027,Z1027⟩,⟨Z1955,Z5820,Z1955,Z1955⟩,⟨(R u126 Z2768 126),(R Z7526 u28 28),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1070 87),(R Z4872 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2021,(R Z6242 u16 16),Z2021,Z2021⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7611 u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4194 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1246,Z5282,Z1246,Z1246⟩,⟨(R Z2206 u110 110),(R Z6842 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7787 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4500,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z5460 u22 22),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7067 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z883,Z4664,Z883,Z883⟩,⟨(R u107 Z1818 107),Z5725,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7398,Z2626,Z2626⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1175 87),(R Z4898 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2060,(R Z6446 u64 64),Z2060,Z2060⟩,⟨(R Z2861 u64 64),Z7670,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4238,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1342 90),(R Z5317 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2234 107),(R Z6887 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3073 u64 64),Z7835,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4534,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u87 Z1609 87),(R Z5494 u22 22),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2505 49),Z7161,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3375⟩,⟨⟨(R Z962 u23 23),(R Z4778 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,Z5754,Z1863,Z1863⟩,⟨Z2669,Z7432,Z2669,Z2669⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3990 u8 8) u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1191 87),(R Z5214 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2087,Z6733,Z2087,Z2087⟩,⟨Z2881,(R Z7711 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u87 Z345 87),(R Z4322 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1384 u28 28),Z5368,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2269 107),(R (R Z6950 u70 70) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4564,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R Z1675 u94 94),Z5665,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2523 49),(R Z7302 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨Z1002,(R (R Z4804 u8 8) u22 22),Z1002,Z1002⟩,⟨Z1890,Z5783,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7477,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4020 u8 8),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5259,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6787,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z7756 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R Z405 u70 70),(R Z4355 u22 22),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1450 90),Z5399,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2310 45),(R (R Z6998 u28 28) u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u78 Z806 78),Z4600,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1768,Z5695,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R (R Z7354 u16 16) u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3517⟩,⟨⟨Z1032,(R Z4850 u8 8),Z1032,Z1032⟩,⟨Z1962,Z5828,Z1962,Z1962⟩,⟨(R u126 Z2775 126),(R (R Z7538 u64 64) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1083 87),(R Z4878 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2043 u111 111),Z6350,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u87 Z2833 87) 127),(R (R Z7643 u28 28) u94 94),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4208,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1276 u26 26),Z5288,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2216 43),Z6857,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3007 43),(R (R Z7793 u64 64) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4516,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62),(R Z5466 u22 22),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u62 62)⟩,⟨(R (R Z2482 u110 110) u111 111),Z7076,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3326⟩,⟨⟨(R Z906 u22 22),Z4694,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1837,Z5729,Z1837,Z1837⟩,⟨Z2642,Z7405,Z2642,Z2642⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1179 87),Z5198,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2072 u8 8),(R Z6494 u28 28),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2867,Z7675,Z2867,Z2867⟩⟩,⟨⟨Z328,Z4268,Z328,Z328⟩,⟨(R u90 Z1349 90),(R Z5323 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6905 u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7841 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4540,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z5500 u22 22),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u113 Z2509 113),Z7167,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3388⟩,⟨⟨Z970,(R (R Z4784 u8 8) u22 22),Z970,Z970⟩,⟨Z1876,Z5758,Z1876,Z1876⟩,⟨Z2675,Z7438,Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1195 87),(R Z5218 u22 22),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2091,Z6745,Z2091,Z2091⟩,⟨Z2885,(R (R Z7737 u28 28) u94 94),Z2885,Z2885⟩⟩,⟨⟨Z386,(R Z4330 u22 22),Z386,Z386⟩,⟨Z1389,Z5376,Z1389,Z1389⟩,⟨(R u107 Z2274 107),(R (R Z6973 u70 70) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4570,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5669,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7321 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨Z1018,(R (R Z4808 u8 8) u22 22),Z1018,Z1018⟩,⟨(R u45 Z1905 45),Z5793,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),Z7493,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3712⟩⟩,⟨⟨⟨Z174,(R Z4028 u8 8),Z174,Z174⟩,⟨(R u87 Z1231 87),Z5263,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6795,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u26 26),(R (R Z7762 u28 28) u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,Z5408,Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R (R Z7003 u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u78 Z817 78),Z4608,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1778,Z5708,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩,⟨⟨Z1036,(R Z4856 u8 8),Z1036,Z1036⟩,⟨Z1981,Z5853,Z1981,Z1981⟩,⟨Z2779,Z7567,Z2779,Z2779⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,(R Z4863 u8 8),Z1042,Z1042⟩,⟨(R (R Z1995 u70 70) u110 110),Z5978,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z2810 u23 23),(R Z7587 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4036 u8 8),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1238,Z5272,Z1238,Z1238⟩,⟨Z2176,(R Z6819 u28 28),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7775 u64 64) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨Z1473,(R Z5446 u22 22),Z1473,Z1473⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7022 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4628,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z5714,Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,(R Z4885 u8 8),Z1134,Z1134⟩,⟨Z2049,Z6418,Z2049,Z2049⟩,⟨Z2846,(R Z7650 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4220,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1284 90),Z5299,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2225 43),Z6871,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),Z7820,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4522,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,(R Z5473 u22 22),Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z7113,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R u90 Z924 90),Z4712,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨Z2650,Z7423,Z2650,Z2650⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1184 87),Z5203,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2079,(R Z6685 u64 64),Z2079,Z2079⟩,⟨Z2873,(R Z7681 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z333,Z4276,Z333,Z333⟩,⟨(R (R u90 Z1358 90) u94 94),Z5359,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6929 u16 16) u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3095⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4555,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5656,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7261 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3433⟩,⟨⟨Z990,(R Z4792 u8 8),Z990,Z990⟩,⟨Z1883,Z5765,Z1883,Z1883⟩,⟨Z2680,Z7463,Z2680,Z2680⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5250,Z1201,Z1201⟩,⟨Z2096,(R (R Z6769 u16 16) u28 28),Z2096,Z2096⟩,⟨Z2892,(R Z7749 u28 28),Z2892,Z2892⟩⟩,⟨⟨Z398,(R Z4338 u22 22),Z398,Z398⟩,⟨Z1409,Z5386,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z6978 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R Z749 u16 16),Z4575,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z5682,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7336 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨Z1024,(R Z4840 u8 8),Z1024,Z1024⟩,⟨Z1939,Z5808,Z1939,Z1939⟩,⟨(R (R Z2759 u22 22) u62 62),Z7507,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4869 u8 8),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2017,(R Z6086 u70 70),Z2017,Z2017⟩,⟨(R u127 Z2821 127),(R (R Z7604 u64 64) u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z193 u76 76),Z4190,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1243,Z5278,Z1243,Z1243⟩,⟨(R Z2202 u110 110),Z6826,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u90 Z2987 90),(R Z7783 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4494,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1503,(R Z5451 u22 22),Z1503,Z1503⟩,⟨(R Z2456 u64 64),Z7047,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4636,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),Z5720,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4891 u8 8),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2054,Z6434,Z2054,Z2054⟩,⟨Z2853,Z7667,Z2853,Z2853⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨(R u90 Z1336 90),Z5307,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2230 107),(R Z6877 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7826 u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z559 u76 76),Z4530,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1606 87),(R Z5483 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2496 49),Z7155,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3359⟩,⟨⟨(R Z957 u23 23),(R Z4773 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨Z2654,Z7428,Z2654,Z2654⟩,Z3618⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3986 u8 8),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1188 87),(R Z5211 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2084,(R Z6724 u70 70),Z2084,Z2084⟩,⟨Z2878,(R (R Z7704 u64 64) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z340 87),Z4296,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1381 u28 28),Z5365,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2250 43),(R Z6940 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u109 Z659 109),Z4559,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1669,Z5660,Z1669,Z1669⟩,⟨(R u113 Z2520 113),(R Z7299 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3439⟩,⟨⟨Z996,(R (R Z4801 u8 8) u22 22),Z996,Z996⟩,⟨Z1887,Z5775,Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z7474,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R Z4016 u8 8),Z139,Z139⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5254,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2100,Z6779,Z2100,Z2100⟩,⟨(R u113 Z2928 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4350 u22 22),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1441 90),Z5393,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2306 45),(R (R Z6994 u28 28) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R Z775 u111 111),Z4590,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1754,Z5688,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7345 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3503⟩,⟨⟨Z1029,(R Z4845 u8 8),Z1029,Z1029⟩,⟨Z1956,Z5823,Z1956,Z1956⟩,⟨(R u126 Z2769 126),(R Z7531 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1071 87),(R Z4873 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,(R (R Z6289 u16 16) u64 64),Z2022,Z2022⟩,⟨(R u127 Z2830 127),(R Z7634 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4195 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1253,Z5285,Z1253,Z1253⟩,⟨(R u43 Z2212 43),(R Z6843 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2992 90),(R Z7788 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4504,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z5461 u22 22),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨Z2478,Z7068,Z2478,Z2478⟩,Z3322⟩,⟨⟨Z899,Z4676,Z899,Z899⟩,⟨(R u107 Z1819 107),Z5726,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7399,Z2628,Z2628⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1176 87),(R Z5193 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2061,(R Z6453 u28 28),Z2061,Z2061⟩,⟨(R Z2864 u64 64),(R Z7672 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4240,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1343 90),(R Z5318 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2238 107),(R Z6889 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7836 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4535,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z5495 u22 22),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u113 Z2506 113),(R Z7162 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3378⟩,⟨⟨(R u87 Z967 87),(R Z4779 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨Z2670,(R Z7433 u64 64),Z2670,Z2670⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3991 u8 8) u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1192 87),(R Z5215 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2088,Z6734,Z2088,Z2088⟩,⟨Z2882,Z7718,Z2882,Z2882⟩⟩,⟨⟨(R u87 Z346 87),(R Z4326 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1385 u28 28),Z5369,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),(R Z6951 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4566,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1677 u94 94),Z5666,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7304 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨Z1005,(R (R Z4805 u8 8) u22 22),Z1005,Z1005⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7478 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4023 u8 8),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1228 87),Z5260,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6788,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2949,(R Z7757 u28 28),Z2949,Z2949⟩⟩,⟨⟨Z406,(R Z4358 u22 22),Z406,Z406⟩,⟨(R u90 Z1452 90),Z5400,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2312 45),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u78 Z807 78),Z4602,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1770,Z5698,Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R (R Z7356 u16 16) u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩,⟨⟨Z1033,(R Z4853 u8 8),Z1033,Z1033⟩,⟨Z1964,Z5829,Z1964,Z1964⟩,⟨Z2776,Z7541,Z2776,Z2776⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z4879 u8 8),Z1093,Z1093⟩,⟨(R Z2044 u111 111),Z6402,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2840,(R Z7645 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),Z4212,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),Z5289,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2219 43),Z6863,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3009 43),Z7798,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4517,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R (R (R Z1545 u14 14) u22 22) u26 26) u62 62),(R Z5467 u22 22),(R (R (R (R Z1545 u14 14) u22 22) u26 26) u62 62),(R (R (R (R Z1545 u14 14) u22 22) u26 26) u62 62)⟩,⟨(R (R Z2483 u110 110) u111 111),Z7079,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,Z3327⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4696,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1841,Z5732,Z1841,Z1841⟩,⟨Z2645,Z7406,Z2645,Z2645⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1180 87),Z5199,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2074 u8 8),(R (R Z6534 u28 28) u94 94),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2869,Z7676,Z2869,Z2869⟩⟩,⟨⟨(R u87 Z329 87),Z4269,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),(R Z5324 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2242,(R (R Z6917 u16 16) u70 70),Z2242,Z2242⟩,⟨Z3083,Z7843,Z3083,Z3083⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨(R u127 Z1617 127),(R Z5503 u22 22),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2510 113),(R Z7182 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3412⟩,⟨⟨Z971,(R Z4787 u8 8),Z971,Z971⟩,⟨Z1877,Z5761,Z1877,Z1877⟩,⟨Z2676,Z7439,Z2676,Z2676⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1196 87),(R Z5219 u22 22),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2092,(R Z6747 u64 64),Z2092,Z2092⟩,⟨Z2886,(R (R (R Z7740 u28 28) u64 64) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z387,(R Z4331 u22 22),Z387,Z387⟩,⟨Z1390,Z5377,Z1390,Z1390⟩,⟨(R u107 Z2276 107),(R Z6974 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z724,Z4571,Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5672,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨Z1019,(R (R Z4809 u8 8) u22 22),Z1019,Z1019⟩,⟨(R u109 Z1918 109),Z5797,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2731 u125 125),Z7494,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3716⟩⟩,⟨⟨⟨Z179,(R Z4031 u8 8),Z179,Z179⟩,⟨(R u87 Z1232 87),Z5264,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6796 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7769 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4471,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,Z5409,Z1467,Z1467⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z7005 u70 70) u94 94),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u78 Z818 78),Z4610,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1779,Z5709,Z1779,Z1779⟩,⟨(R u49 Z2577 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3525⟩,⟨⟨Z1037,(R Z4859 u8 8),Z1037,Z1037⟩,⟨(R Z1990 u110 110),Z5854,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2780 126),(R Z7568 u28 28),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1062,(R Z4864 u8 8),Z1062,Z1062⟩,⟨Z1996,Z6006,Z1996,Z1996⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7591 u28 28),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨Z190,(R Z4038 u8 8),Z190,Z190⟩,⟨Z1239,Z5273,Z1239,Z1239⟩,⟨Z2177,Z6822,Z2177,Z2177⟩,⟨(R u126 Z2983 126),(R Z7778 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u12 Z463 12),Z4482,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1475,(R Z5448 u22 22),Z1475,Z1475⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7024 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4630,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z5717,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z7378 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4886 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2050,Z6422,Z2050,Z2050⟩,⟨Z2847,(R Z7654 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4222,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1287 90),Z5300,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2226 107),Z6872,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7822 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4524,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,(R Z5476 u22 22),Z1584,Z1584⟩,⟨(R u49 Z2491 49),(R Z7130 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3352⟩,⟨⟨(R u90 Z926 90),(R Z4768 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1853,Z5739,Z1853,Z1853⟩,⟨Z2651,(R Z7424 u28 28),Z2651,Z2651⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),Z5204,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2080,(R Z6713 u70 70),Z2080,Z2080⟩,⟨Z2874,Z7682,Z2874,Z2874⟩⟩,⟨⟨(R u87 Z334 87),Z4280,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5360,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2247 43),(R Z6932 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3096⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4556,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5657,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),Z7280,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩,⟨⟨Z992,(R Z4793 u8 8),Z992,Z992⟩,⟨Z1884,Z5768,Z1884,Z1884⟩,⟨Z2681,(R Z7467 u64 64),Z2681,Z2681⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1219,Z5251,Z1219,Z1219⟩,⟨Z2097,(R Z6773 u16 16),Z2097,Z2097⟩,⟨Z2893,(R Z7750 u28 28),Z2893,Z2893⟩⟩,⟨⟨Z399,(R Z4344 u22 22),Z399,Z399⟩,⟨Z1411,Z5387,Z1411,Z1411⟩,⟨(R u45 Z2300 45),(R Z6979 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R Z772 u111 111),Z4576,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,Z5683,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z7337 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨Z1025,(R Z4842 u8 8),Z1025,Z1025⟩,⟨Z1943,Z5811,Z1943,Z1943⟩,⟨(R (R Z2760 u22 22) u62 62),Z7516,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1067 u22 22),(R Z4870 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨(R u127 (R u87 Z2822 87) 127),Z7606,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z194,Z4192,Z194,Z194⟩,⟨Z1244,Z5280,Z1244,Z1244⟩,⟨(R Z2203 u110 110),Z6833,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z2989 126),(R Z7784 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4496,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5454 u22 22),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R Z2457 u16 16),(R Z7053 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4640,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,Z5721,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z7390 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4894 u8 8),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2055,Z6438,Z2055,Z2055⟩,⟨Z2856,Z7668,Z2856,Z2856⟩⟩,⟨⟨Z315,Z4234,Z315,Z315⟩,⟨(R u90 Z1337 90),(R Z5315 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2232 107),Z6878,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,Z7833,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z567 12),Z4532,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5485 u22 22),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u49 Z2497 49),(R Z7157 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3372⟩,⟨⟨(R Z958 u23 23),(R Z4775 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1861,Z5747,Z1861,Z1861⟩,⟨Z2663,Z7429,Z2663,Z2663⟩,Z3619⟩⟩,⟨⟨⟨Z88,(R Z3988 u8 8),Z88,Z88⟩,⟨(R u87 Z1189 87),(R Z5212 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2085,(R Z6725 u70 70),Z2085,Z2085⟩,⟨Z2879,Z7706,Z2879,Z2879⟩⟩,⟨⟨(R u87 Z342 87),Z4300,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1382 u28 28),Z5366,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6941 u70 70),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u109 Z660 109),Z4560,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1672 u94 94),Z5663,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7300 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨Z999,(R (R Z4802 u8 8) u22 22),Z999,Z999⟩,⟨Z1888,Z5779,Z1888,Z1888⟩,⟨Z2705,Z7475,Z2705,Z2705⟩,Z3683⟩⟩,⟨⟨⟨Z141,(R Z4018 u8 8),Z141,Z141⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z5255,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2101,Z6781,Z2101,Z2101⟩,⟨(R u113 Z2934 113),(R Z7754 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z403 u70 70),(R Z4352 u22 22),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u90 Z1443 90),Z5394,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2308 45),(R (R Z6995 u28 28) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z776 u111 111),Z4592,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1755,Z5693,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3505⟩,⟨⟨Z1030,(R Z4846 u8 8),Z1030,Z1030⟩,⟨Z1959,Z5824,Z1959,Z1959⟩,⟨(R u126 Z2771 126),(R Z7534 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1072 87),(R Z4876 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7637,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4196 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,Z5286,Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z6850 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z7791 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z505 90),Z4513,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5464 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2480,Z7070,Z2480,Z2480⟩,Z3323⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4680,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u107 Z1827 107),Z5727,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,Z7400,Z2633,Z2633⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1177 87),Z5196,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2063,Z6469,Z2063,Z2063⟩,⟨(R Z2865 u64 64),Z7673,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4244,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R u90 Z1347 90),(R Z5320 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2239 107),(R Z6895 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7837,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4536,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u127 Z1614 127),(R Z5496 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2507 113),Z7164,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3382⟩,⟨⟨(R u87 Z968 87),(R Z4780 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨Z2673,(R Z7435 u94 94),Z2673,Z2673⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3992 u8 8) u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),(R Z5216 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2089,Z6736,Z2089,Z2089⟩,⟨Z2883,(R (R Z7733 u28 28) u94 94),Z2883,Z2883⟩⟩,⟨⟨Z384,(R Z4328 u22 22),Z384,Z384⟩,⟨Z1387,Z5370,Z1387,Z1387⟩,⟨(R u107 Z2271 107),(R Z6965 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4568,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1678,Z5667,Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨Z1008,(R (R Z4806 u8 8) u22 22),Z1008,Z1008⟩,⟨(R u45 Z1898 45),Z5791,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),Z7483,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3694⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4024 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1229 87),Z5261,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6790,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2960,(R (R Z7758 u28 28) u64 64),Z2960,Z2960⟩⟩,⟨⟨(R u1 Z414 1),(R Z4360 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1454 90),Z5403,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2322 109),(R (R Z7001 u70 70) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3295 127)⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨Z1772,Z5699,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R (R Z7357 u16 16) u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩,⟨⟨Z1034,(R Z4854 u8 8),Z1034,Z1034⟩,⟨Z1967,Z5832,Z1967,Z1967⟩,⟨(R u126 Z2777 126),Z7547,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z4880 u8 8),Z1122,Z1122⟩,⟨(R Z2046 u111 111),Z6406,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2841,(R Z7646 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R Z244 u70 70),Z4214,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1279 u26 26),Z5293,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2222 43),Z6864,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3015 43),Z7803,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4518,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1572,(R Z5468 u22 22),Z1572,Z1572⟩,⟨(R (R Z2484 u110 110) u111 111),(R Z7108 u28 28),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,Z3328⟩,⟨⟨(R u90 Z920 90),Z4698,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1843,Z5733,Z1843,Z1843⟩,⟨Z2646,(R Z7410 u64 64),Z2646,Z2646⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1181 87),Z5200,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2075 u8 8),(R Z6578 u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2870,(R Z7677 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z330,Z4270,Z330,Z330⟩,⟨(R (R u90 Z1354 90) u94 94),Z5352,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z6920 u16 16) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3085⟩,⟨⟨(R u45 Z631 45),Z4544,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5653,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u113 Z2511 113),Z7190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨(R u87 Z979 87),(R Z4788 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1878,Z5762,Z1878,Z1878⟩,⟨Z2677,(R Z7445 u28 28),Z2677,Z2677⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4007 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1197 87),Z5247,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2093,(R Z6748 u16 16),Z2093,Z2093⟩,⟨Z2888,(R Z7741 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z388,(R Z4332 u22 22),Z388,Z388⟩,⟨Z1391,Z5378,Z1391,Z1391⟩,⟨(R Z2294 u76 76),(R Z6975 u70 70),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5674,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7324 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨Z1020,(R (R Z4810 u8 8) u22 22),Z1020,Z1020⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z7496,Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨Z180,(R Z4032 u8 8),Z180,Z180⟩,⟨(R u87 Z1233 87),Z5265,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6800,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7770 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4472,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z5443 u22 22),Z1468,Z1468⟩,⟨(R u45 Z2330 45),(R (R Z7006 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u78 Z819 78),Z4612,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1780,Z5711,Z1780,Z1780⟩,⟨(R u49 Z2578 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3545⟩,⟨⟨Z1038,(R Z4860 u8 8),Z1038,Z1038⟩,⟨(R (R Z1991 u70 70) u110 110),Z5857,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2783,Z7572,Z2783,Z2783⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24153 ok24153)
