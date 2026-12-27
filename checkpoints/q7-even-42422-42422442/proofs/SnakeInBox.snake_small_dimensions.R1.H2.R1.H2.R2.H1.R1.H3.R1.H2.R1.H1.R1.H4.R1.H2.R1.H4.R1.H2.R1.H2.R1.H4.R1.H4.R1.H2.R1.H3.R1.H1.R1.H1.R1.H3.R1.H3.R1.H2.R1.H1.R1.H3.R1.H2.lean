import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 136355548954736) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806795) (lf 87970057682952) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127590573) (lf 101166076067876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 900812294115631238) (lf 1135014319085289502) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4094107699) (lf 8855392010868080934952) (lf 4094107699) (lf 4094107699)) (node (lf 1777875) (lf 6789140486433576091660) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618513108) (lf 1062950674377605176) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956877) (lf 9297870661063897497616) (lf 9731956877) (lf 9731956877)) (node (lf 1126003272882405530) (lf 9150593972437638709312) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778319) (lf 127552879132686) (lf 778319) (lf 778319)) (lf 139104127525053)) (node (node (lf 123705863954577) (lf 123156577386536) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172896167502018) (lf 14161182740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 801732003874881574) (lf 16577781927) (lf 16577781927)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 918834390145531934) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 8707628889501600137224) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 129753378816036) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3020005387) (lf 1080969471201927232) (lf 3020005387) (lf 3020005387)) (node (lf 4093943829) (lf 9150666019036560490540) (lf 4093943829) (lf 4093943829)) (node (lf 5973385289) (lf 6936804511016068513804) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 127555966140476) (lf 17114783975) (lf 17114783975))) (node (node (lf 10000416900) (lf 1116992772810670096) (lf 10000416900) (lf 10000416900)) (node (lf 139101174472877) (lf 9372081006510169096264) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709958095008) (lf 6789140490831622602772) (lf 123709958095008) (lf 123709958095008)) (lf 1148555360443547838)) (node (node (lf 3020234789) (lf 13423263816) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 1062965521677123622) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 97867272945714) (lf 136904835915977) (lf 136904835915977)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 1490979) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 9298086841542593069086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 127552476479496) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 101166478721066) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 1117009268907638868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 1144027567264612430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 9395896332) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933496) (lf 15972810832) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 253979) (lf 8855355968876922372112) (lf 253979) (lf 253979)) (node (lf 140200551833759) (lf 9298240000213807661152) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990819) (lf 828743700665794580) (lf 1990819) (lf 1990819)) (lf 3293453)) (node (node (lf 1035927981061849222) (lf 138551351017536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 122608163618876) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 12751994942) (lf 7449976939) (lf 7449976939)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 16174817453) (lf 1144014372185554984) (lf 16174817453) (lf 16174817453)) (node (lf 121510330671253) (lf 81373255860236) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 134151828045866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927820697673220230) (lf 92368640737296) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1116998273120780456) (lf 9298059838636526469184) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321741) (lf 91268994875406) (lf 6510321741) (lf 6510321741)) (lf 2089211)) (node (node (lf 34636696870935) (lf 105563719991326) (lf 34636696870935) (lf 34636696870935)) (node (lf 565315) (lf 1004407179904008204) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 9932767252) (lf 15906676901) (lf 15906676901)) (lf 3473695)) (node (node (lf 15637749927) (lf 139651667968076) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 720652915320127496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 747687703466000420) (lf 68727060930605) (lf 68727060930605)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 139654620758136) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 6272631650169745866760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855504637150434525356) (lf 8560136017098110894116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722763) (lf 1080971124496269356) (lf 9597722763) (lf 9597722763)) (node (lf 4094058533) (lf 9371954888128416448552) (lf 4094058533) (lf 4094058533)) (node (lf 1777815) (lf 8560027917512914272268) (lf 1777815) (lf 1777815)) (node (lf 1135041812513980628) (lf 127555697705016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731940489) (lf 7379454313390888255504) (lf 9731940489) (lf 9731940489)) (node (lf 532541) (lf 9298239982621621616704) (lf 532541) (lf 532541)) (node (lf 1827023) (lf 134149948997646) (lf 1827023) (lf 1827023)) (lf 1139548160517701820)) (node (node (lf 123156108132496) (lf 139649252048936) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 122607895838776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 11141382182) (lf 66528037642343) (lf 66528037642343)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1135007172259708958) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 846751502105542664) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485263) (lf 93469628776486) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42334217707533) (lf 1144021520621748288) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091763) (lf 1008911881861857344) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 846753701128798220) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 134153036005436) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 8265006115321614434320) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 8855446073854818779212) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 90169885884436) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 15033876576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485861384) (lf 14161362986) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 846777895753318456) (lf 136904835899561) (lf 136904835899561)) (lf 3391821))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228210703) (lf 9371900839435329765406) (lf 4228210703) (lf 4228210703)) (node (lf 696403) (lf 6051171644292049518604) (lf 696403) (lf 696403)) (node (lf 1657386792662138960) (lf 8707709972986590625834) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 43432789811215) (lf 1144030866671910996) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705081) (lf 1135023666544738388) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413)) (node (lf 1121530463204868280) (lf 134155988795496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302683) (lf 8855364976076177129488) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 9372063014101892137072) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 7231970434992514236436) (lf 7047258181) (lf 7047258181)) (lf 3440913)) (node (node (lf 57727112241189) (lf 116561655005256) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 14161510460) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 13154648132) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174620817) (lf 8265006128515753967656) (lf 16174620817) (lf 16174620817)) (node (lf 8117540287063797563540) (lf 828750301762093068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389599349) (lf 9002857882564526833714) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 12685041835) (lf 8855355995265201438784) (lf 12685041835) (lf 12685041835)) (node (lf 8389369941) (lf 101164599672846) (lf 8389369941) (lf 8389369941)) (lf 68727732084797)) (node (node (lf 10551960982613777367054) (lf 116558836432926) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 1071979316256817164) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 747687708834709540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227941)) (node (node (lf 15637749925) (lf 136353267253326) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 76974940848136) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 765702101975515172) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 8855193846986918133790) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 8707601867903835865096) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 103365099356196) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 123158390030432) (lf 10403045515) (lf 10403045515)) (node (lf 7852154917) (lf 900819992575541292) (lf 7852154917) (lf 7852154917)) (node (lf 1827015) (lf 91268860657676) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 8707746011679214305340) (lf 8523800691) (lf 8523800691))) (node (node (lf 10134659219) (lf 9150341744470226436112) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 8265060189303468556360) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 801728704534691860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 303139) (lf 112161729380396) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1826976) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 882798996190953514) (lf 62129453998121) (lf 62129453998121)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 7822284265248361283614) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434513) (lf 103363220307976) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080995317913796814) (lf 8560136018197622521894) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112709673787531) (lf 1144024269602144328) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015777091751) (lf 918844287360794696) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 103363488743436) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466033208) (lf 13153992772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080563207) (lf 9371810759746200797200) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 9298113889528636407886) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 93468420816916) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 10847144904496058220550) (lf 17047142526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 14161428530) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1098979474886524984) (lf 132506789159081) (lf 132506789159081)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 13826023502) (lf 9597689991) (lf 9597689991)) (node (lf 7449600039) (lf 9150666011339979096094) (lf 7449600039) (lf 7449600039)) (node (lf 1728659) (lf 8781289767206029213708) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 107763548586026) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365067) (lf 1135030259721961539) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115288719529) (lf 1144037462869262432) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 747685508603494414) (lf 2056403) (lf 2056403)) (lf 8523833459)) (node (node (lf 4093812749) (lf 9298167898639304491024) (lf 4093812749) (lf 4093812749)) (node (lf 12953575609) (lf 950340894631034892) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 9002857866071852417044) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 31338833158153) (lf 138551887888456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 14161576004) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1071984265401319528) (lf 16846282987) (lf 16846282987)) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 107214598815774) (lf 92918464454791) (lf 92918464454791)) (node (lf 131952939434128) (lf 9371810772940340330536) (lf 131952939434128) (lf 131952939434128)) (node (lf 729171) (lf 87970326118412) (lf 729171) (lf 729171)) (node (lf 8389566549) (lf 129754318340146) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 123154966773776) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845873323) (lf 8855365002464456196160) (lf 16845873323) (lf 16845873323)) (node (lf 1024093) (lf 9002857862773317533710) (lf 1024093) (lf 1024093)) (lf 14020088513050675216444)) (node (node (lf 105014032031887) (lf 138549069316126) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 122606285127700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 846766900637040676) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 12416524425) (lf 131955623329876) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629901) (lf 720657313366704136) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 6789203550022498926628) (lf 139104127639757) (lf 139104127639757)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998050958) (lf 6936741458422261956616) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523735147) (lf 1062939679261327396) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624500363) (lf 900827140743299136) (lf 13624500363) (lf 13624500363)) (node (lf 7852236857) (lf 9150485875051465343020) (lf 7852236857) (lf 7852236857)) (node (lf 2023575) (lf 8707628891700623392780) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 1071960072789819452) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 864791193677463568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 9298113886230101524552) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1062937482922655764) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 115457101795695841518534718)) (node (node (lf 1368227) (lf 136350985551916) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 122606553006116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 1098971778305130538) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 1008913528579162128) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 8855337962174994251806) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 107761266884616) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 11140726822) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 1080976073842098252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010591510958326464662) (lf 1080976072969683020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 1044912086343876620) (lf 1007709) (lf 1007709)) (node (lf 136905775554745) (lf 134153572876356) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282224791) (lf 9150485859658302554128) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 9298167936022699835476) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 97866467393556) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 819747502366670982) (lf 116561118134336) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 1098994319904112696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 1062952876890751036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 12953428137) (lf 918834390816620584) (lf 12953428137) (lf 12953428137)) (node (lf 102762089264516544363790356) (lf 6789068428839538032652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 8707908131370195288106) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124972175) (lf 1144046259834699888) (lf 113810124972175) (lf 113810124972175)) (node (lf 105565532897448) (lf 7600959383852160712768) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056347) (lf 1071944681774759950) (lf 2056347) (lf 2056347)) (lf 16980599019)) (node (node (lf 1279072875734843404) (lf 9372062961325334003728) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 106115557171361) (lf 950360685840629772) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241477) (lf 1044916484390387732) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 11342766245) (lf 123158993305676) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 15839420524) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 15839002732) (lf 15772246187) (lf 15772246187)) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 954870333990141982) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 8265060171711282511912) (lf 1466419) (lf 1466419)) (node (lf 778263) (lf 1098966279404814348) (lf 778263) (lf 778263)) (node (lf 139104933028069) (lf 9002857885863061717048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023080250851336) (lf 139647641436176) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 855787295240175770) (lf 9150539929242110165056) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832804045) (lf 1044913185855504398) (lf 14832804045) (lf 14832804045)) (lf 139105067180221)) (node (node (lf 8191210140627843104910) (lf 105564391079976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 950367283447365652) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 1062939682751217700) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 8560118005452542083208) (lf 131956428636256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970472097464460) (lf 747685508200841224) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 6936804524210208047140) (lf 139104396091597) (lf 139104396091597)) (lf 3375473))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 138554572243056) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 1062937482117349384) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 7010609514903689986084) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812294115631236) (lf 1144021518340046878) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825623077) (lf 9371900844932887904296) (lf 3825623077) (lf 3825623077)) (node (lf 1827033) (lf 6936714439023520940044) (lf 1827033) (lf 1827033)) (node (lf 1135043461982863588) (lf 1098979471933440056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417992841) (lf 9371657637358869921808) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004372394033306) (lf 9298167925027583557696) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 129751902421006) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 123708011454623) (lf 131952670539816) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 14966489108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 828753601639153702) (lf 15503777959) (lf 15503777959)) (lf 3277113))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 954863187164561438) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434573) (lf 93467615510536) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 130852890460196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5167489035) (lf 1080971125838446656) (lf 5167489035) (lf 5167489035)) (node (lf 7852236837) (lf 9372062976718496792620) (lf 7852236837) (lf 7852236837)) (node (lf 8120901717) (lf 8707691942095406694412) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 8781713131959281877052) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558232961156) (lf 1144014370574942224) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 8265069198701746569292) (lf 138551351550124) (lf 138551351550124)) (node (lf 123709958062240) (lf 6936714443421567451156) (lf 123709958062240) (lf 123709958062240)) (lf 1148555359906676926)) (node (node (lf 88255274378863047984037892) (lf 13691699276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 1004406082405629994) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 1044932980823097394) (lf 136904835915945) (lf 136904835915945)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 1491011) (lf 11074183301) (lf 11074183301)) (node (lf 4228210727) (lf 8265096195010743402526) (lf 4228210727) (lf 4228210727)) (node (lf 62127843385361) (lf 129751499767816) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171752) (lf 7231970447087142141994) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918828891648401540) (lf 1135023662652096547) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653868811560468630) (lf 1008922876978135124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 8707908114877520871436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521802424) (lf 16375513168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 221203) (lf 9150503874056812068880) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 9372026976508780085344) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707691946493453205524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 1384489) (lf 139650862661696) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 1071979319478042684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255283307) (lf 107762877595716) (lf 8255283307) (lf 8255283307)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174653585) (lf 7379562412976084877352) (lf 16174653585) (lf 16174653585)) (node (lf 134705007206549) (lf 738678309214519308) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 6936804531906789441586) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 94567664025616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136352328261800) (lf 9371846814931498893376) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389402717) (lf 6936741461720796839950) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 10551960965571011592206) (lf 109961766567966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 950367282910494732) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 127553281785876) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 128105521160359) (lf 116562057658446) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939107644646129676) (lf 6936606350433440595976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 8560036937906308562980) (lf 62129722466349) (lf 62129722466349)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 139654889193596) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 6936714436824497684488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368015970476) (lf 8707709969688055742500) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403029131) (lf 1135014320024813612) (lf 10403029131) (lf 10403029131)) (node (lf 4094058517) (lf 9372026945722454507560) (lf 4094058517) (lf 4094058517)) (node (lf 1728711) (lf 8707601870102859120652) (lf 1728711) (lf 1728711)) (node (lf 1135043461982748884) (lf 129754720993336) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10805715085) (lf 7527028265980833103888) (lf 10805715085) (lf 10805715085)) (node (lf 8389140541) (lf 9372026958916594040896) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 738678309751390228) (lf 2089183) (lf 2089183)) (lf 9335178535360133824700)) (node (node (lf 123158188531870) (lf 12215222316) (lf 123158188531870) (lf 123158188531870)) (node (lf 1630279) (lf 129757338665068) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 801734202898137130) (lf 66528037642341) (lf 66528037642341)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 1144014371514466334) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 8560136001704948105224) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 8560090982201348735014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3020005381) (lf 918844288233209928) (lf 3020005381) (lf 3020005381)) (node (lf 101717107957927) (lf 1080969475899916352) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 8560136003903971360780) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 107764890763326) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14228299908) (lf 8855301925681393827856) (lf 14228299908) (lf 14228299908)) (node (lf 69823350956063) (lf 9150593979034708475980) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 8560036929110215540756) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 1026913085091496068) (lf 16107618416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 14966669354) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 101165807829048) (lf 128108474212521) (lf 128108474212521)) (lf 3457357))) (node (node (node (lf 1105927) (lf 13423108168) (lf 1105927) (lf 1105927)) (node (lf 7449600043) (lf 8855446048566051340318) (lf 7449600043) (lf 7449600043)) (node (lf 1745107) (lf 6272532573176966791180) (lf 1745107) (lf 1745107)) (node (lf 1657386792527921232) (lf 103365502009386) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5301739535) (lf 1080987068958376032) (lf 5301739535) (lf 5301739535)) (node (lf 8120639529) (lf 1080987068085960800) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 134149814779916) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 9150512881256066826256) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 950340894362599432) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 846758099175309332) (lf 7047258149) (lf 7047258149)) (lf 3457297)) (node (node (lf 31338833174537) (lf 123158724870216) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772278987) (lf 12617244732) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 129753110380624) (lf 16846266603) (lf 16846266603)) (lf 3359067))) (node (node (node (lf 9740205152082650513412) (lf 17046986878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174817425) (lf 8855301938875533361192) (lf 16174817425) (lf 16174817425)) (node (lf 9003002018649834406036) (lf 846764700271607820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131109) (lf 103366038880306) (lf 8121131109) (lf 8121131109))) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685041819) (lf 9150503900445091135552) (lf 12685041819) (lf 12685041819)) (node (lf 761941) (lf 7231970431693979353102) (lf 761941) (lf 761941)) (lf 68727329366077)) (node (node (lf 88521357615247) (lf 123155906297886) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 765702107344224292) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 101716168319113) (lf 138552290541646) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 720654014831771656) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623227781164) (lf 8560054952304818077732) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 9150341752166807830558) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 90169080578056) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 104464611000356) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476787339) (lf 138550680248444) (lf 11476787339) (lf 11476787339)) (node (lf 7852154901) (lf 1008906383632629804) (lf 7852154901) (lf 7852154901)) (node (lf 2023647) (lf 6936741460621285212172) (lf 2023647) (lf 2023647)) (node (lf 8523800679) (lf 107764756545596) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 9297915697060171284496) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 8855355999663247949896) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 828750302298963988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 950362886474530852) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 93469226434602) (lf 66527500509225) (lf 66527500509225)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 12684992653) (lf 8265006123018195828766) (lf 12684992653) (lf 12684992653)) (node (lf 53331750395977) (lf 104462731952136) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374734) (lf 103365233573926) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 112711552835723) (lf 927853686511222860) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 1144024268729729096) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 104463000387596) (lf 16711950553) (lf 16711950553)) (node (lf 113643491687329514818043960) (lf 8707908145663846449220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546515) (lf 7527172381168909221904) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 8855446074954330406990) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 6789203541226405904404) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 100616656707719) (lf 109964048269376) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874296258756) (lf 14966734898) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835670185) (lf 12349341752) (lf 136904835670185) (lf 136904835670185)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 14227767331) (lf 10134560903) (lf 10134560903)) (node (lf 7449403407) (lf 9372026940224896368670) (lf 7449403407) (lf 7449403407)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 1044928579018293290) (lf 16175177961) (lf 16175177961))) (node (node (lf 113809185431691) (lf 1135030264486920288) (lf 113809185431691) (lf 113809185431691)) (node (lf 136902151184567) (lf 1144050657008795768) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 846764700405825550) (lf 1728667) (lf 1728667)) (lf 8523833451)) (node (node (lf 1279055281267048460) (lf 9371954874934276915216) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 106115691389089) (lf 116009215295500) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 103364025614356) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 57728185999397) (lf 139651399532616) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 130849266360400) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1099005863165591656) (lf 16040943819) (lf 16040943819)) (lf 3408225))) (node (node (node (lf 110512261111943) (lf 878307491057238046) (lf 110512261111943) (lf 110512261111943)) (node (lf 131954281644176) (lf 7527172394363048755240) (lf 131954281644176) (lf 131954281644176)) (node (lf 729159) (lf 1044923083876270092) (lf 729159) (lf 729159)) (node (lf 139104933028083) (lf 134152364916786) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 131951059927056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12819259563) (lf 9298086860234290741312) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 103363622961166) (lf 15101305045) (lf 15101305045)) (lf 14020088513050138345532)) (node (node (lf 105014031999119) (lf 139648580960286) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 950349691261059092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 882795697656070180) (lf 16040927463) (lf 16040927463)) (lf 3227943)) (node (node (lf 15637881001) (lf 136353669906516) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464516) (lf 6789068426640514777096) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 6936777502612443775012) (lf 139104127639725) (lf 139104127639725)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 9150359766565317345310) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998018190) (lf 7231889363602151653384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 69826438291535) (lf 11006509092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7453250302387237781643) (lf 918841539252813888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825508373) (lf 8265060173910305767468) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002143725928598) (lf 93467883945996) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 12617121852) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 918834389206007824) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 8855446071655795523656) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1098966279941685268) (lf 123709958095064) (lf 123709958095064)) (lf 140204578824383)) (node (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1071979317867429924) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 11409817642) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1080971122617221136) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 9150485867354883948574) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 1044909887320621064) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 127554489745446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 1135019269370642508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 1117004869988712524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1062926485121794060) (lf 761883) (lf 761883)) (node (lf 136905641238713) (lf 1062977062656868432) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 9298059812248247402512) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 9371954912317672259668) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 6936804515414115024916) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 1035927981128999074) (lf 123158187999296) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1044953874296258696) (lf 14966784056) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150634525732254580904) (lf 1071960076145508412) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 11611218065) (lf 954863187835650088) (lf 11611218065) (lf 11611218065)) (node (lf 102762974726248130400632852) (lf 6936642381429482881036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 127554758180906) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955783) (lf 1135043458626453624) (lf 113810124955783) (lf 113810124955783)) (node (lf 1116998273120780456) (lf 8265042170506912530496) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956932425629850) (lf 10738581518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827)) (node (node (lf 10478164998019837231116) (lf 92369580261406) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12953559201) (lf 950362884863918092) (lf 12953559201) (lf 12953559201)) (node (lf 15638241445) (lf 1062930883168305172) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 92919941079177) (lf 131955086458956) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 15839518828) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 15973220462) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795))) (node (node (node (lf 900799099506311300) (lf 1008913529518686238) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388627) (lf 8855355982071061905448) (lf 12282388627) (lf 12282388627)) (node (lf 974919) (lf 10738565132) (lf 974919) (lf 974919)) (node (lf 139104933028053) (lf 103366441533496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080250834952) (lf 6198817656675055681552) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1126004373065187498) (lf 9298113881832055013440) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353237) (lf 1062927584633421838) (lf 16980353237) (lf 16980353237)) (lf 139104664527069)) (node (node (lf 8191210140627843072142) (lf 109962437656616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 1044951121959649300) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 1098968479770247204) (lf 16577847527) (lf 16577847527)) (lf 3244331)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 765699906710355976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 7010591500505180471332) (lf 139104396091565) (lf 139104396091565)) (lf 3408241))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 139654083887216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 1098966279136378888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167116) (lf 7231970443788607258660) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 100066833752104) (lf 1006739467) (lf 1006739467)) (node (lf 3825623061) (lf 8855446054063609479208) (lf 3825623061) (lf 3825623061)) (node (lf 1777863) (lf 7231862344203410636812) (lf 1777863) (lf 1777863)) (node (lf 1135043461982863572) (lf 12348686392) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956873) (lf 819747500822167568) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 9003083042754686468110) (lf 778271) (lf 778271)) (lf 1139548161054703804)) (node (node (lf 123708011454609) (lf 136350717116456) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 122606553661476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 1062940782262845478) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 1008906382693105694) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523155985) (lf 6936804508817045258248) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058063) (lf 134151425392676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3020038157) (lf 1116999922857476160) (lf 3020038157) (lf 3020038157)) (node (lf 7852236821) (lf 918839889314283584) (lf 7852236821) (lf 7852236821)) (node (lf 6510288969) (lf 101164465455116) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 129754989428796) (lf 16577781943) (lf 16577781943))) (node (node (lf 14228299922) (lf 7379562399781945344016) (lf 14228299922) (lf 14228299922)) (node (lf 1564735) (lf 8855365009061525962828) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 738671708118220820) (lf 843877) (lf 843877)) (lf 1148553160883421374)) (node (node (lf 774711505958748292) (lf 13825917006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877828) (lf 116009885892650) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 1098976176351641650) (lf 128108608430249) (lf 128108608430249)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 1597622) (lf 13221666949) (lf 13221666949)) (node (lf 2886000655) (lf 8855392005370522796062) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192721) (lf 134149546344456) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 846770193803214890) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 1135023662652096579) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1080980471016194132) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643)) (node (lf 9187586568371679461560) (lf 129757942218856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10671579283) (lf 9371864802941729341456) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702584) (lf 9298276029010826690656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 9002839851673342902292) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 31338833174565) (lf 112163608428616) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214411) (lf 1098994320172548156) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 1062957274937262148) (lf 7315742795) (lf 7315742795)) (lf 3473749))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 12953395345) (lf 7527136365566029725736) (lf 12953395345) (lf 12953395345)) (node (lf 134704470204565) (lf 747685508469276684) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131123) (lf 9002839868166017318962) (lf 8121131123) (lf 8121131123))) (node (node (lf 927828394321764486) (lf 12214992912) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819341491) (lf 7600977398250670227520) (lf 12819341491) (lf 12819341491)) (node (lf 794717) (lf 93468018163726) (lf 794717) (lf 794717)) (lf 2056427)) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 116007872626700) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 129752305074196) (lf 16443547813) (lf 16443547813)) (lf 3522847)) (node (node (lf 12416524453) (lf 123159127523406) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 7231754255613330292744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 91270471270436) (lf 68726792233005) (lf 68726792233005)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 7379454321087469649950) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 7231862342004387381256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 8781496945983028166692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 107215270101056) (lf 11476770955) (lf 11476770955)) (node (lf 7852236851) (lf 9298275998224501112872) (lf 7852236851) (lf 7852236851)) (node (lf 2023635) (lf 90169349013516) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 134152767569976) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 7600815242275805528080) (lf 10805715081) (lf 10805715081)) (node (lf 4362575917) (lf 9298276011418640646208) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 747685509006147604) (lf 1826975) (lf 1826975)) (lf 1139544861982818492)) (node (node (lf 1008911880453079184) (lf 105564659515436) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 134155385176180) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 828755800662409258) (lf 66528037642313) (lf 66528037642313)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 13087408144) (lf 2483134469) (lf 2483134469)) (node (lf 12684992677) (lf 7379562407478526738462) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192783) (lf 8707709954294892953608) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 6936804525309719674918) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5167751181) (lf 927851487487967304) (lf 5167751181) (lf 5167751181)) (node (lf 101717107957911) (lf 1116998272918945856) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 8707709956493916209164) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 12751339582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 9298167931624653324364) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 91269397528596) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 1026915284114751620) (lf 16644489336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 950367285460631602) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 1044936279357980728) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 13423370312) (lf 1006706695) (lf 1006706695)) (node (lf 7449436175) (lf 9298167906335885885470) (lf 7449436175) (lf 7449436175)) (node (lf 1728707) (lf 6936615359831718608908) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 882798990822244394) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789794827) (lf 1117015865977405536) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524816023593) (lf 1117015865104990304) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 720657313769357326) (lf 1826971) (lf 1826971)) (node (lf 8523849851) (lf 134156257230956) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269899) (lf 9150539902853831098384) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 950360685572194312) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 8707709960891962720276) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 57728185999399) (lf 131954818023496) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 14966816828) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1310800) (lf 15906726091) (lf 15906726091)) (lf 3391835))) (node (node (node (lf 9740205152083120300038) (lf 17047249022) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105564660367504) (lf 9150449844055423057960) (lf 105564660367504) (lf 105564660367504)) (node (lf 9002984002601856041108) (lf 855771899526365196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131093) (lf 104465550524466) (lf 8121131093) (lf 8121131093))) (node (node (lf 44531361898509) (lf 113259361976336) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845873331) (lf 9298077853035035983936) (lf 16845873331) (lf 16845873331)) (node (lf 8389369933) (lf 8560136005003482988558) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347548)) (node (node (lf 88521357582479) (lf 131951999451166) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 14161117196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 801730904363253796) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 128105521160357) (lf 139651802185806) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629957) (lf 6936615357632695353352) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 8707628904894762926116) (lf 139104396091627) (lf 139104396091627)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 9297915704756752678942) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998051014) (lf 6936723444023752441864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523751535) (lf 8560172045895129923620) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 138551552819324) (lf 13624270987) (lf 13624270987)) (node (lf 4094107685) (lf 1116992774689718316) (lf 4094107685) (lf 4094107685)) (node (lf 2023623) (lf 765688907835981836) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 1044938474622943292) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 9371702673355143708688) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 8265069196502723313736) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 846764700808478740) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544365527102)) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 1004406082002976804) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 1044928582776586282) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 900827137522073616) (lf 9463472261) (lf 9463472261)) (node (lf 15906349229) (lf 9150449838557864919070) (lf 15906349229) (lf 15906349229)) (node (lf 62127843418185) (lf 882780299124572168) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341966) (lf 107763280150566) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 112709673787525) (lf 954875284275494988) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669479) (lf 954875283403079756) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 882782498147827724) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 129755526299716) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282159251) (lf 8265042144118633463824) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 9372081009808703979598) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990887) (lf 801722102901522452) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 127005875314855) (lf 112163071557696) (lf 127005875314855) (lf 127005875314855)) (node (lf 972888033719779464) (lf 950367285863284792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150666052579048063176) (lf 103364831084604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (node (lf 7449600015) (lf 9372062969021915398174) (lf 7449600015) (lf 7449600015)) (node (lf 64327135043605) (lf 720657313635139596) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 1062942977796210730) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87420906365063) (lf 1144037463741677664) (lf 87420906365063) (lf 87420906365063)) (node (lf 136901614297257) (lf 1144052856032051324) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056395) (lf 87970460336142) (lf 2056395) (lf 2056395)) (lf 17114833147)) (node (node (lf 1279072873453092876) (lf 9372026932528314974224) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575585) (lf 950350790235832332) (lf 12953575585) (lf 12953575585)) (node (lf 15906709733) (lf 104463537258516) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 57727112224777) (lf 113263388508236) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1062977069569114216) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 15570567272) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 900827138461597726) (lf 92918464454789) (lf 92918464454789)) (node (lf 131954281611408) (lf 7822320299542938452008) (lf 131954281611408) (lf 131954281611408)) (node (lf 974937) (lf 1062937482385784844) (lf 974937) (lf 974937)) (node (lf 136905641320661) (lf 8560136028093227171896) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389073414974177288) (lf 136349106503696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12013887643) (lf 9371873836529263165504) (lf 12013887643) (lf 12013887643)) (node (lf 15101305037) (lf 882783597659455502) (lf 15101305037) (lf 15101305037)) (lf 14020088509751603462204)) (node (node (lf 8191075032088930599054) (lf 94569274638376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 950360686377500692) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 90170691551268) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 15637749897) (lf 138552693194836) (lf 15637749897) (lf 15637749897)) (node (lf 990904631520952460) (lf 81372987424776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091621) (lf 9002812838871671652388) (lf 139104396091621) (lf 139104396091621)) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 9371720695450234617886) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 765686708812726280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 8707908128071660404772) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 7852204069) (lf 9150539918246993887276) (lf 7852204069) (lf 7852204069)) (node (lf 1777753) (lf 8560090967907697573900) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 8707908141265799938108) (lf 17114783987) (lf 17114783987))) (node (node (lf 172037) (lf 1008906381753581584) (lf 172037) (lf 172037)) (node (lf 16980123837) (lf 9298167929425630068808) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764448) (lf 10738630676) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204310388927)) (node (node (lf 1466531) (lf 139649520484396) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 14161313828) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 828760198708920370) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1144021517400522768) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 9371864810638310735902) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 1062924286098538504) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 129753513033766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 1144026468625399884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 1135019268498227276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 1071933684510752780) (lf 1007691) (lf 1007691)) (node (lf 136905641107641) (lf 15570108496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 819742003734659206) (lf 7600977371862391160848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 9150666041026793046100) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 7010591491709087449108) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 1035920284480454790) (lf 131954281152576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296242312) (lf 950367286131720252) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579047833768) (lf 1098981673909780540) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 16174653609) (lf 1008906383364194344) (lf 16174653609) (lf 16174653609)) (node (lf 102762974726246480931749908) (lf 666609716033650700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 129753781469226) (lf 16577880243) (lf 16577880243))) (node (node (lf 711647915559436422) (lf 1144052856904466556) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136352328261814) (lf 8855337980866691924032) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 6936714440123032567822) (lf 1810525) (lf 1810525)) (lf 17114816755)) (node (node (lf 1279072875734794252) (lf 94568603549726) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953526433) (lf 1004406080392364044) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 1071938082557263892) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 12416524455) (lf 136353133035596) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 16376291444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 16375873652) (lf 1941613) (lf 1941613)) (lf 3539297))) (node (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308953267) (lf 9298077839840896450600) (lf 16308953267) (lf 16308953267)) (node (lf 581655) (lf 6125057699778824273932) (lf 581655) (lf 581655)) (node (lf 136905641205973) (lf 9002866893062316474424) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 819742003263946768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004373065187482) (lf 9371900858127027437632) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 16980353229) (lf 1071934784022380558) (lf 16980353229) (lf 16980353229)) (lf 139104664527037)) (node (node (lf 8191210140077751713934) (lf 112161460944936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 1062965520469164052) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 11007164452) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 10994736873683535806474) (lf 138553498501216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097415308) (lf 828750301493657608) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 8707691955289546227748) (lf 132507057627309) (lf 132507057627309)) (lf 3457393))))) (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 138555109113976) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 10738532360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 846766895268331556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885787659) (lf 918841537910636588) (lf 2885787659) (lf 2885787659)) (node (lf 7852204083) (lf 9150593959243499175976) (lf 7852204083) (lf 7852204083)) (node (lf 2023641) (lf 738667310071709708) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 8781695115361749106744) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10805715087) (lf 7084306408210998558736) (lf 10805715087) (lf 10805715087)) (node (lf 4362575917) (lf 9150666030031676768320) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423)) (lf 1139548161054572732)) (node (node (lf 105563922088080) (lf 138549740404776) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670170696942895236) (lf 122607493185586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1098969579281874982) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1116992773750194206) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 8560117987306438590472) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 6936741474914936373286) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5167521805) (lf 1135014321366990912) (lf 5167521805) (lf 5167521805)) (node (lf 7852040213) (lf 927847088569040960) (lf 7852040213) (lf 7852040213)) (node (lf 8120967257) (lf 7231970430594467725324) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 130854501072956) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 116558232961156) (lf 7527136352371890192400) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 9150539935839179931724) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 9002749779680795328532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 1026915284316102818) (lf 14228570196) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485877768) (lf 122606955659306) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 11946688562) (lf 136905372803301) (lf 136905372803301)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (node (lf 7449436199) (lf 9150539910550412492830) (lf 7449436199) (lf 7449436199)) (node (lf 101553901283135817486237712) (lf 720654015100207116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662171728) (lf 8560136020396645777450) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2080514063) (lf 1135023667417153620) (lf 2080514063) (lf 2080514063)) (node (lf 4362543145) (lf 1117009268035223636) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635)) (node (lf 1121531562716496056) (lf 130857453863016) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671579275) (lf 8265069165716397735952) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047702584) (lf 9372081019704308629600) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 22542605918217) (lf 113263120072776) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 12617146428) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 1098986071956291652) (lf 7315742763) (lf 7315742763)) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174817449) (lf 7600923341861002149928) (lf 16174817449) (lf 16174817449)) (node (lf 9003002018649834406084) (lf 765699906978791436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 101167015591986) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394254614662) (lf 105562780467216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819341483) (lf 8265060184905422045248) (lf 12819341483) (lf 12819341483)) (node (lf 6241820749) (lf 6936804512115580141582) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 10551960982613777399822) (lf 113260301500446) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 122604942393356) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 11342749833) (lf 131955220676686) (lf 11342749833) (lf 11342749833)) (node (lf 130305886871749) (lf 630578719991365640) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 6936741473815424745508) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 7822176178857304195102) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 8560027915313891016712) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 9002857874867945439268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624254603) (lf 112163273752652) (lf 13624254603) (lf 13624254603)) (node (lf 3422855189) (lf 9372080988917983051816) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 6936723446222775697420) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 104466221613116) (lf 8523817079) (lf 8523817079))) (node (node (lf 720655664502898824) (lf 8855193839290336739344) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723839311917) (lf 7600977402648716738632) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 765699907515662356) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 123158188531856) (lf 109962706092076) (lf 123158188531856) (lf 123158188531856)) (node (lf 13893181639) (lf 1728672) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 846770199171924010) (lf 66528037642281) (lf 66528037642281)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 100066498052112) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 7527136360068471586846) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412305) (lf 8781496930589865377800) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788374758) (lf 7231970444888118886438) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017446539126980612) (lf 1135017070347386952) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 1135012671428460608) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 8781496932788888633356) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 1062957271447371844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2080563219) (lf 9298023783451228373008) (lf 2080563219) (lf 2080563219)) (node (lf 12953575607) (lf 9371954907919625748556) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 6936741465019331723284) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 1368103) (lf 16912924796) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1062965522482430002) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1062950677867495480) (lf 136905372803241) (lf 136905372803241)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 13691805772) (lf 2617319431) (lf 2617319431)) (node (lf 4228177935) (lf 9371954882630858309662) (lf 4228177935) (lf 4228177935)) (node (lf 1990867) (lf 8707502790911056789516) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 8560172049193664806954) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301854223) (lf 1135030259721961507) (lf 5301854223) (lf 5301854223)) (node (lf 1405189058732695592) (lf 1135030263614505056) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1728715) (lf 738678309348737038) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 134156391448686) (lf 8389615723) (lf 8389615723))) (node (node (lf 4093861901) (lf 8855446040869469945872) (lf 4093861901) (lf 4093861901)) (node (lf 12953575613) (lf 1062965519663857672) (lf 12953575613) (lf 12953575613)) (node (lf 7315693605) (lf 8781496937186935144468) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 57727112241161) (lf 136352864600136) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 1062965523690389572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1062977066146562152) (lf 15906726059) (lf 15906726059)) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 100066498166814) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131954281644200) (lf 9298023796645367906344) (lf 131954281644200) (lf 131954281644200)) (node (lf 9003002017000365523092) (lf 882793497290637324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 1098976173398556722) (lf 8389566565) (lf 8389566565))) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684976283) (lf 8265069192104676802624) (lf 12684976283) (lf 12684976283)) (node (lf 761933) (lf 8707709957593427836942) (lf 761933) (lf 761933)) (lf 14020088513050675347516)) (node (node (lf 105014166282383) (lf 136350046027806) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 14966423564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 828752502127525924) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 128104447385737) (lf 123159530176596) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 639585919246123016) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 93469494558756) (lf 132507057873101) (lf 132507057873101)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 819749700784979998) (lf 59927477723173) (lf 59927477723173)) (node (lf 999912930287337614) (lf 91268592222216) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 1044925280483409956) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 139651064447102) (lf 11476885643) (lf 11476885643)) (node (lf 4094107669) (lf 1144014372453990444) (lf 4094107669) (lf 4094107669)) (node (lf 1630359) (lf 8560054939110678544396) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 1062952873400860732) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 8855211853688846254096) (lf 12013723795) (lf 12013723795)) (node (lf 1024061) (lf 8855365006862502707272) (lf 1024061) (lf 1024061)) (node (lf 1585320401457348688) (lf 1044923084413141012) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884494345342271550)) (node (node (lf 1351843) (lf 131952938975276) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 116009483239460) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 1062942981286101034) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 9298023791147809767454) (lf 15906218125) (lf 15906218125)) (node (lf 44535388905489) (lf 8707745983091911983112) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983758) (lf 1044926379995037734) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112711552868493) (lf 1008918479804039244) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841255) (lf 1008918478931624012) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 107761535320076) (lf 761931) (lf 761931)) (node (lf 13872496542763149099064) (lf 130855037943876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671546503) (lf 8855337954478412857360) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117047) (lf 8855446078252865290324) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892547) (lf 9002812830075578630164) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 127005875298439) (lf 113262583201856) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044945627757707400) (lf 1044951124375568440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579048063144) (lf 1044938478381236284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539279))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 1360147563424301070) (lf 9372080983420424912926) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 102762974726248130400632900) (lf 6124985642184786214924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 11409162282) (lf 16577896691) (lf 16577896691))) (node (node (lf 113809185431687) (lf 1135039060579942512) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184553) (lf 7527172407557188288576) (lf 136902151184553) (lf 136902151184553)) (node (lf 1663131) (lf 1044923084010487822) (lf 1663131) (lf 1663131)) (lf 16980599027)) (node (node (lf 1279072875734843412) (lf 9298275985030361579536) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 12953559225) (lf 950357387305697292) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 57728185999369) (lf 116561923440716) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 1099008065611399276) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 1099008062188847212) (lf 16846250155) (lf 16846250155)) (lf 3473761))) (node (node (node (lf 110512261177481) (lf 918841536971112478) (lf 110512261177481) (lf 110512261177481)) (node (lf 1080969475229286544) (lf 9371846801737359360040) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 729111) (lf 1071944681640542220) (lf 729111) (lf 729111)) (node (lf 139104664576213) (lf 8707709980683172020280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023080250851340) (lf 138548129792016) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16845791403) (lf 8265096213702441074752) (lf 16845791403) (lf 16845791403)) (node (lf 16980386013) (lf 107761669537806) (lf 16980386013) (lf 16980386013)) (lf 139105067245805)) (node (node (lf 8191210140627843104918) (lf 12215189544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 950362885400789012) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1044925284241702948) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 128105521160329) (lf 139652204838996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062962225558880396) (lf 738678308946083848) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 97867541135396) (lf 132507057823949) (lf 132507057823949)) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 864791194616987678) (lf 12684992683) (lf 12684992683)) (node (lf 44535523156041) (lf 8560054936911655288840) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 127554355527716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957195) (lf 1008913531800387648) (lf 1140957195) (lf 1140957195)) (node (lf 7852204053) (lf 8855446056262632734764) (lf 7852204053) (lf 7852204053)) (node (lf 6510288981) (lf 97865930522636) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 8781695117560772362300) (lf 16577880247) (lf 16577880247))) (node (node (lf 696341) (lf 1080963975791640592) (lf 696341) (lf 696341)) (node (lf 16980091053) (lf 9150666034429723279432) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764448) (lf 6567779561946705330196) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148555360443678942)) (node (node (lf 1351717) (lf 12886392896) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 14966620196) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 846774597218435122) (lf 136905372803303) (lf 136905372803303)) (lf 3408201))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 9150512888952648220702) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 9127460872) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 97867943788586) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401546) (lf 1008922877850550356) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076626847213796245654) (lf 954876382914707534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1098955282677628940) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 15838576720) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 8265060158517142978576) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9372081013107238862932) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 7231952420594004721684) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 136352327729216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 116011093852220) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 12617777212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (node (lf 12953428113) (lf 1116992774421282856) (lf 12953428113) (lf 12953428113)) (node (lf 134704738771093) (lf 8559955859918876213260) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 130853293113386) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136351858475176) (lf 9150485886046581620800) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321749) (lf 8707601871202370748430) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 1302559) (lf 12215107614) (lf 1302559) (lf 1302559)) (node (lf 869299194305118368) (lf 950363984375562252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 1098959680724140052) (lf 15906676933) (lf 15906676933)) (lf 3408159)) (node (node (lf 11342766217) (lf 138552156323916) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 16376389748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 6936723459416915230756) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 900812293645844612) (lf 1134996726899245086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 8855364989270316662824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 6272631652368769122316) (lf 974871) (lf 974871)) (node (lf 139104664461525) (lf 104465953177656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417992845) (lf 9150296708473952649232) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004373065121946) (lf 8855446067257749012544) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 794719) (lf 9530114062) (lf 794719) (lf 794719)) (lf 139104664395965)) (node (node (lf 106113677910161) (lf 116559507521576) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747289221) (lf 1098994317488193556) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 765703206855852070) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 11611234443) (lf 139653010145376) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 846764700003172360) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 9002839860469435924516) (lf 139104127590605) (lf 139104127590605)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p29780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136a80fc5790b71401618e9004a03b12247f4501b8bda1b6438150198ab6069a7f4c50d1fd1405e25284410a253fa61988ee088d713ec235475d8f0e1e3c41187db0eba1f647f48164a02b0cac281861506921e1c411875d1042059423f8716a02718543244f6d88963db23b2c7930ec940466d48dbd053a35c2807c4f50a39403626c8706a0170a8c6fb50098bbe3b32803c6990d2a150a7cccf9902c9401636d87069fcf1e1c3c788230fb61d743ec8165097614527cacf9510411b7e7f3875c8dbb1b7c36e85429fbb00f4090801701811d8e3b18fdd0691400e28586e1067e1c9a800c0d9082d3ffe22584f908d53ff6225846a9ff70dd42334ff9878a0fd27fbc78f1f42059a7fac5550c0d3fce22584669fe31f6c3ec40838b9219347bc4081810200140414fef89ee1c1a7f6c505018e05a27f5c0bf014e32c27f4c4770a293eae2248faa8c3f187c31185429f67140c7d94fe790461f427f2c50d066a04e40bb4fb38a2a1f44411875d10423eca40ac50310291d7e278875e8a3f141c28f4fe3828e03440ba4fe19dba0d1c7efc7d91fbb1f6c3c74fdb896a16b43634fd98fa23f5e41188209f7713ac2248edd0fa6205c3e08fba9fab1b6c7e9c4fd0bf21c227e8c3111f213f3e0a4850d1dc20bf4099813904fd3f3608f8fb69f970cec09c8ee08ebf0cac3af451f895e13cc28f4fc98e2620844118787068d3f1e30a8714902b138c7c88fb5102a11d440b87d30a293eb62838fac9f8b0e3c1dd4fc39e021bc27e0c81710293efe40c87c308b53ef63e387db103a1bc23cfc7c1102e1e7a7ddc11f08b51f0e40587c29f6f13ac7db4fb98966146a7dbc449093e116c2ce8edc9f6b140c3668f910e26205440b88248ebf140c3668f91102a205c3af88251f67059423f87129f631b8434b8faf8a160ccc3904fad89663e727d5c45b0f86202c3aa81569f5315cc38f4fa78de21454780cf0110293e9633186f09f4719cc33c85429f431f6c3b14f9f8d361b0a3a9c8170ea53e7627b851e9f371264361480d8fb21f6c4064f99868e3e5e3ae8f9590461e1a7c9c50b0d2e1c827c8c6cd0de13e3e3ae88230ea1183e283860e9f1b12bc36141a38066068a7c5c4f906ea11a27c4c3cd1de53e1e0468f229f0b160c2c0849a9f0717543174f818dc23dfe35187208d9306642c186c89efb00f40604f7b8aaa16da7bcc5550c113d1608080b8847f08fc7a24f778afe18ba061c26b017f02fc00380c29eeb12d424d4f2d8afe175479681c09ee7158c3414f718af207843f14a0d890a121c5064f6f8ae618ba7b6c4f308d53dae04982049ed30d841ed83729e8b00f40608f4506453d9e26d808b07d203027b2c00501b93d8e0ce865b04fd1e6e3e7879a9ec31dc43b34f5f87d60fc426d4f5d87220eea7adc6fd06453d6608a8f57807a04827aac35104e93d4e256849a9ea3011423281288d9301840df46c18d82121c3644f4f8b92181a7a6c14d0296008239ec8110e793d2e19b862e8e531ca40014f4982960bf27a3c17301b9200e40187f09e8b1c0437c808a87130d941f783888aa30d842a8845506e53b5e0cb8ed68fbf0fb41f384da8e1b149c3f6880f0fbd1c1638284c90e193d0e1b283889e83018424d4f3f8ae616e279ec5730b6d1fd60cb803f047206923f1c05b03791cbe39787f48ee3203c3b84773832e011c2b381aa8e571cac3b9477f8efe149c39787e29e77172c2e684da836f150c01081b70a8600843528f3982760b0279bc1970aca196c0d6800904fd3cbe0ec81971e6a06a4294852b1e5d3cd60028007037a14cc10247798b9e081239dc7790e753cce1b280470ace0e12798c365008e159c1c34779901e1de2797c1bd1e5b003c10243fd89120b021fbc3fd098e0fda795c7f30e831f3c3a04f2990061e62793c197008e159c0d44f258fe21da640187689e471754102460f89e612ac28e460b8c1614ac3074f218e8a3c7e411875c81cb157c38140e381c6003c0724f1d8cb61a1a4abc94d0ce2255a78dc09909b53c6634786b514770d2c404880b0f152836283871f09aa10522dfc5bf141a28ec2c78a388f471ffc3d14a138a0e12c428e4a1192c625b42c6896e8b7f16fc509858d142116fe2c8859314a116f62df85290b793c5e283844b0956126a78ac5070966147a77cc5071df13bd62848ef49e27023411080b89e230ebc1d5849a96c317543184b5f96be2d8424d45d78bae0812787c6e50dc6150a1decee702fa051c01043b7877a12141db4f0b818e3c2a786c5d30ba2136a785c0cb12cd16763e9859b902e1f02292c59d0a4a166a784c4eb08b20554783c7c310161d52782c4e502aa144c781c7531e03205c3e94eff86120b241a247b587820f7a398c7310f693bf625885071de6131c28d447988fe11e43894efb8a120e3c77cc3c5082d3bde2838ef5871e106a779c38f0a0e105a778c6e10e453bbe28384f50a353bb636d870a8c6b0f141f946338c6a14cc3194eeb8e263ba63b187db10511eee2ec84da85f71e5c40887ba85f30bec26c82f89dcf04cc0a2817c9dcb17c4771c5ff0a8517ce2f986010a853b860a481769dbf18fc31e8e9c9dbb13fc24f84df0a293b6e270843b07bd022e045808f09b53b6629e852b1daf010c0d64ed5822a09fa769c19103453216642802d00522f92642cc85004a3032768c03d0175) (ReplayFast.packedGroup 6 0x4102404c4ff1fcd1d7627f875c877b14341de47ff88923c223fbc4ff1e091d7e188875e8fdf0a9485947eb89fe405a0d1c55303451f862788fd08fb713fc81347cf8a9a3da228cc19b1e590dbe0cd8f3482cf14140b341fd89fe14620cac19503f90d861b0836e86e30d841b8437386c20dca203c501080d116e224845a88af112422b445d8892117228bc4ff0a2d1c4e281871282c714140b141698a0a05a238ac5030e291c4628187108e33140c38c440d8a021032205c50108151016280840488131404204474d8fb61d323acc7db0eb11e5e40887968f9b20443f747ab8ffe1eaa3a5c7ff0e951f2e40588088f4b205c3d247a9902e1ea2261c82309851e0641187808f0b1e143f5479d8f0a1e7239bc7cf0e6d1e0e3fb87828787203c1e14729901e1ca2293c7e10a4d130e3e584c28f4b1f3426143c38f4a0f0a289c56f0363064c0d8451189fe14420b2c50502c90ab627f8512822f196c08b82ad04fd3fee25684f91ff51c5e2818716a0df13ec8374fa98a163ea22a8c185207d00c601885509ed7066c7b547e383321f8a7c3c19b1f0d3c762b28f1c8baf066c2eb4ef18a163bc20d6c197035906ae0cb81aa87030d941c0438786ca0e1a330c44f0cc104662288118834f065c0d341a9832e06a20d2c197034906fe0cc81be838306640e0451d8a0e14720dec199037906ee0cc81ba837306640dc446f889611ba234c44b08d111b6225846c879f0da41e7438386ca0e0a1c2c3650709105e28484168a47141c291439986ce0e62102c19b040910662848418882b142420a441b8a12106a20ec50908391c9e28587268e3f142c38f47238a161c8a13fc19d04fd3b560ce8ed482f714340bd41758a1a05d20bbc50d02ed05e628681788e43142c39047258a161c92865c4b1201d417619d905ca1931b547c9504b866e412a7b8c1991ee13cbe10e8f2ea18f12c47774ee78a1a3b9a0bec50d02f943161c8849aa18710e42ef8ebea183058c25f8406a17f004409350bd878a0fe285dc4b5217316b435f506f889619fc8374fa98d423ea285bc6d5152d42d6284838f093542ce14f82a71bf13f8e2868fe2a1630cec09c82bc9f7f19c47df500f8a0e403a401c507096a148a3ccc5e710061e62857c671214d42b640e87ad8fb61eb27dfc44909e20c5c7df50ab8f8e20727dfc6f1023e3efa854d03d0d65429e27883172081145627f8514a14b13d41f950a3900e1ab2850c43f0c9140660cb9018a13f1e1c1a450018db21b5c2a147a190161e823c9c5f520011d6e3c9875aa13b13dc28d506b89ee1482800c5ed0a853ee627b90349043208c28188210e253e762838f9c9f671a3c40686b49dd73ecc23b84751dd5148628381810a410e9e03383a69eff14341c79000952f14341a08f7e8f8302d4010445988921162396c0a702b1119e396850709ee3ee43e0437988ce3fec1bc86088f832634835872d09ee146c24e84ab064e266477f8789102e1f0454b89929f2f14147cb50958ea61e223a4c5c9206d0e9e1d380f90f42202c3a450838f5e1d1254bc4eb21051cb6396899488d712bc235472d92ea41ac396898d212a2a5c84dd05713393eae2758faaa1331b1c2bb849aa12f1a5c3614a9789ca05041638309212a141436d8a971f260c943ae8344a12b13940a085052129423e08f8156a08b0a4c1468156952b142c8228a928e5b2a544ca400380061f3c3964a95a11e425c551850b208a2a5284bc4e520d626340a0850512ea4256195875d20a30b1c8284f2383363c8a849c67f0a85424679383b6a11f41ac4c689751fbf0b341938fdea11b046c0ab508b85961ad2841c449023e422a3a3c7530e8d41ae835908312b91f1e3ed87c6a11719b422d474f8f261d3a844c4f7210f12cc28dc5070a351ebe41187aea10b00dc03c5083a0fa0604136508180ce263a83fc035017141f627b903e8ef3066c3bc507b898212e40ab446b889611aa83cc4490946047c33684eb08b53fee2258ffaa0ef029c21280f69f17112c7c543a78b2612a4033838d08560e9a7c0c50d06763e02829c4ff20a51f663ec87db0f1e0d323fec7ff0ff93e6e2448f9aa0eb13f42fc8702a0e71a642cf86bea0e313f43814fdf89fe3f7a837c37908cd41b619d906ca0d741ac4ae446b8cf611aa835d06b131641b682e8fcb020e063a835c33b131541a627e87089fbf3f7c8134f998a0a3e627fbc505018e3fdc1a450679f821e22775c5031dd5419681e86b09f93140c7e45063866e41862858f80a0bf1b3482d505d8a1a04e40a4817ca0b70c5c3348fa6a0b30f1426d50578a16411282ac6770a85414e81387d90fb61e3c77f505186120d1a812c4ff09c61b34812504f823e13ac3368faa85770cbc2838f8085730ae424c82baa09b1d643ed881c9dd73bac0b2504b8d4640b6285902ca093132426582fca08f1124333845aa08b0cf47c04f9782ca3e5c1a550439f2a0d227e5c50d1f95410608f8faaa07f141c290503d8b36201a81dc68f1f693e9e27f84a709c63e9a81cc44906da115a81bc69d0d42150a7efcfdf069540d628384b10a3540ce1448d6e8f231e4c3c85031904e1ece3ff87b2a05f198c802502d8daa1c82815c495077140a627b9004a04f129c2728514a04b1c4c7ec85149dc3143419f8ee0a047163435a4fc78a060cb47e34511894a10fc2885021889e)) (q (ReplayFast.packedGroup 6 0x1a146ee4fbd9f7a116a39fc7690e7d47c62f286f2a3df122428e50bf800a42fa8f6c04323d715940d651d5894e47528f4c4b90a29475625189eea3a715dc2ba849aa387127c25089caa37b155c8e1500ba37a474c8058e6aa3a70a341488e10a37b38948de8ea8a3a347548e8828d23a5479e2b0823d035947566de91d51b4947961b68458a3c7203415651e18d1e26c28efc68f15a1477632e8ed4a3b7196c76a51d985fa175c17c51d7800e08128eac2891af5474e1518d6ca3a3367c1488d70845708ac3bc51bd851239ca8ccc2010a854606336866913e9449622285169f77129c3fb46ed89ca129c8be43a98752264a1f2d1b507650ea6376898d09d60f940c28183132e238c4ae81411f76266c7dc898f0942262c1d489990cda047c83c880b0f920c143ad81550db6029c8e850819f7213dc2fc91251fa53eee0a088e309d6262c1d49181133134962c98c40875312cc8df82d30d363bbc3318fdb0d8e26444c785870b5e0db421b84a112ea42041d443e58dda26348de8997063a0f9265fc2d30d363f6a1f2c3e50cc646647dd899487cb46644ca84eb0e0a17742fc89911dba1f4c3d48d2502fe238c05f843b014e0f941f084bf197e1fda692c4eb2332265438285f50bf2264476e87d30b361d4c4ae8141023e116c22c916d02aa0f5c1338125034e0a8c69251d19fa6264265fc455197d04ae27e85f907e5049609580090249473e25a8f34a39b454c20551bda33246f4899899aa39712d42d683b2a37b2674817d05713151bb63768992900b09f4344407b800e01ea376c98d237a060c0c286ed100a44bc34788e312ba0504817811f094613ac22d87c90b361d6c40381550d5a029c2c68991218e263a817c4f7205d44be8448998900b262c825899c8ddb26348de898b09d611240c181851336257428281410576267436691cb1332128c3478667225e13d4863898f0b1a1ab440288070986166c7e083bf08ae1bb41b585dd07e5472e2598eef225d46fe2598f9f85a63e7a293c6630a4d44be471899b0c72182c8978990a37b264c8de91bea3933ce476e51c7807e02e28e2c0930041470e2aa8704a37b26348de91991316470c8e28edd1329471627587d30b36471433191c0a38b04e4169869b066a0b043608f7120b9470e4c58189132a13ac76e87d30b36470434d898d05a618e433186c10d86122425a831d065e1c14160855504ca407a8e0c11f08b546f68de8993237f265476e87d30b3641e44cc51bd932646644c6899b1f6244cc4ce51bb898e146a8dcc08d040946de32986c0a36b00ec7a151b386d2136a7f6c32d1fd946c626f82aca35f189c20a51ad8b0e19228d5c49902f946a62ec80990409469e01f81aca34b1a3c35845ab8b4a16ac2a151a38aba1a1a8d0c6e105f9467e7eb8f68a29b03248a68408a33b16cc363519b835200140de51999326127c4ca51978f3a1dba8cac62b0c52150a1c2c55f0709464e0a08164a3230e6424d518f823e354a877c4e70f6a43bc22b518da07a1ab28c5c7511e3e1ebc8c4d15102c5461e08f8c60a30b14d434151838ac60e028c0c4a3215d45fe8b6917d9e0614528bdcff10a2945e632c8682a2ef022405c51758f961ac28b9c495077545c61c78414a1cf1d4c7e090e6a2df12f41f0516d8282055a8b5c041070545a61c690c0a2cf035c0105165870e157c1fc516380b607026d7c6ab1b5d458634b86c6a2bf1b7c156470d8e1a17a28aec6d522b71a5c38f515984fa19828abc0a7196945562b38f42a2a71ecc3eb515188fa101a8a7c4212181453625f8162a297172430451498962148a8a3c5af0d813cb61ba8f2ca0cb419422d514580820e128a1c0890179450626a83fa836b06d43528584a27f1a6c363513d818a05f289dc3e122731eac3ab512f817e177c8975137867e44c289ac011024144ce3668fbea2631b84390512f814e331a896c7b30ec144ae3668710a25311fc3585127807600d41fb512589aa0fe4891c3f300820e1a890c03d017144763d78fd72239447e83c866d20c93b9677283c707e54476202911b897a1c4288cc4c10e25445e1e586210829445636691138d1e1c42888c01702411e7e29a868087530ea43cf8456a21f024c79147318e622072886c68f0e25442e30e8716a2133c3420883cea20f0e3c20b510587920fd2812c68f2049440e1c68406a20300ec1c150ff878e136a87ec0890181203e09d880ea1f73e840b450f9890a146a87bc14902f943d62728515028243ce3e88f1f02c543c603b84b50b663f12877c7ab0f8920063988800a1db04cc01050eb8d1e43a63668712a1cf41ec37850b3a1660ee2872c56307091a2e1e284148d0b1a2c2968684a1c712cc29150e1897e101a86fc2ad0b3a116a86ec1330231436e82e818a8a4f177438240038006149a86ccfa11052435e30a8716a1ab1a8c3904f398fa6166c83c41b383663ce2867d0cf0d59434e27984ab0a35434602385670359433e23d83a4a19b1b5438f50c187821012859c4950d89410625e86f2a02f405c7f95027892a1b1a80bc04507093f9e06c83c5082d3f462598eee9ed31b347e34f358b5a3cb61c783b2902312bc4084f09806e00ec234405780ae126a782c37d1fe5208e1c783b4902f198c08d846c902313cc28d480f826a0082280c50121810de62258378874f10ac1d3480b89d6) (ReplayFast.packedGroup 6 0x2ad6239847d055a1b7c0b24a81885a184c413871108ea11ec15691530809209e41388290f663fc42028473055916a62d486c494b7173c2b082290c11247e113803f0181149e1149272818740b434e90c9063a247c3828527018614bc36a870909f61a1a52cc64f0c11247e48f8527018613f429d852f063a1b54391864f0c122536111923a923f149c061853b063a432456291a28e93129c0fe92510fad1ace27d84fd1e85149e0cd831d033a0be213cc55f0ac61c12072cf650175030e9008279063a40b4350869d0d1a121c36a87232192412c649852b237a03940618c99195a1d242f9825904be1c2438286310cc615941ff894d0d66149c52d811f123e29640538904923f327476a8c5e8d6738ac7188de31daa0a84695452789ee137448f86b3158e2aec566852712411ace54086b3198a3a8470f8ab5052a05448544a8195860b2c8b146b388721acc0e28e1e929b0c7438286630daa1c2427b84dd099640b434e90c920960bf476a8a8118fa163c4a681c91a52047c563494d98ae2afc4a6811f1a592afe0538b2b164e111455f4c7d87fe0c7436a87090e46412c48f4c5798fa315c1508c8e95032a0452d811f1a5234643208d609a33353414a8d4306ba3462540c90f150a2a0453d843b157f047c55f4cad89fa17fc3844749995a0c7491d8748995b324c36a902d063a14ac7244c998daa40b418e852b0d3a1c8c825864f04c232b2061c31d0daa32647e982610185326636a902d19260c7429586a10d3a12543918ee30e12131c64c8221063a1b549494ee38a561804771855d017e1c1c08084c7249b105c318521da43a37bc64d82151c95487690d820f0412323290dd28b1c21321e6438e07041632a2643c20f0412321a8afce45192a08546f44e498d3a412c90d924c9bdb31ec10a8d7c995b48743844c99a05a1a8424a86d50e46457c13592910c61324e18e902d0daa1c8c94a9036990732646568c93041a320a656c213250532666568e0b04163922645cc8b041e08546f64c8b9932082464552998686097c1d4529784263a5a900c31d0daa1c8c90092958b921754949d23b0e11480681690370daa40b424380e50e46412c0ae86a1037640a4132831d06be40b424c90c90e924804265817d03114a460808416a4db001c936528d82d6024406e51e38036003406050dfa0921c22565c56103512afe24f90de84f309e418e904925192ae63a787dc8d67129c8f186b2923f13f427b84fb1572247c5658527157d4a3e05380faa51b0c7436a87232192468c38485c9251a066c562cac520594a3613c831d05f14a2e658820b1c954a262b281a68a4f047c2935287a37a16da942cc670412318a48dc0ad014a246a941c2191bcd4a0601f81a4a4ef40a416f4749863a40b424386d50e4643248d1870901ca1d228afc31d205a123424386d52192142c05f84fd1a66468a69bd15f02c52b1624386d509f634dc072c4fb0cfe03947f94abf958a189c55f4d37a4ee006c69b527f8522359a93ecc7b1bb2084c6cd527b850635f293cd1e30d6949de27d86d5206e19fc93b8702a4eb079c0d2526d802e04a28b1c11f215134de243916324ea40dc00a926c9a67022c76380b89a3f34cc69b8df5053e347a69bc29d053634da699ce651a660a9c6f85277890e48f47f9855f24e9413e251904ea4eb007400f9036a4e715840d35271807a04a28b1c00b001a40da0aec57f22c5054e0a984bb02b949be937843b088a276a937c8f3087223aa936c12100420d94234526b894e1452934c4fb0bea19fc38152678812499625b82aca4c71c8c39286a10db949862d88fc4a4bf1384156525d8082496e04480baa4b3010c0238468a4af14dc29d8630a4ab14c4005854102421a0c7fe52538a5618c2928c7fd0c8d493e18c8158a49b0be417e814d0409492e0ce819b05f1492625e8404a48f196c922c55d0d0548f67f9923d1ff9490e2f98708a48305240c4523f9ffa3fcc08a923d808a048291dc4c909960bfa91cc3cd00413e2e2568f8aa46f029c6595235895a0eea919c5330b693b1e01e804108d101d62c68ec680e301d40388020a3cf00fc8f35231811203827d7c6e11f5d48be2cb922d8f0a1dba915c14902f148a624484970771035e1cb80d7082d489e3368ddca44b14e43435223828a04cc0bb5221a32e0d8286ec14521b9487e1988178a43304cc7f45029a43240a416889a8a43b132c82482ff243709fc00b8204a4331394814921923aa0b4428a87d30b3641e44d3521985ae0b444d64ee38b923b8a3fbc6030e11149e24f84eb0876029c15687f70fa612fc3d4859b07c2149c22d52178b2e01a490ac7370fd1484e0a284daa4231084907c3c10811483613f82fca3c3047c68e511f862636fa853c0091ec540a616b82d1058a40a41ac83530306257c4d6911f240205044d39181135e128c853511f935a47844d384a3223d482e2fd8708a413047c6a85207814e2782902c6db05f9480e3098716a40313dc8d151fb829609fa8d1d02d0daa1a7438391a30e1143b632f827ea0cb04dc876502985a20b5c4d682d1134e047c27584a320520b4416291fb23c241928fdc11f2052049416b86e106661c842438f9d23f547fe25184a9139140a63319029230147f619c8720a3f71a1468d51f989ea40fa854c4a32152116a8fbc5fb0e0947d629c8608a3e7))) (q (q (ReplayFast.packedGroup 6 0xf8e85683e29edb12ac7b6538f88f64302411c4b110454e36347930c87cb0e3c25883e51f2d4e2e2af855507654e2639e87349def03143088ef69e433c8407b4a0d8c4e283428d53878d461c7a9c2c6670de14e0e19690eaa70313b498a537f8daa482a989c423019e4c4a8c2c52923094df616489baa6f739e41508dfea6f314bc29f8682a6ef14bc29b85b6a6eb14bc29b85b4883b14dc1b3853b06d210729b9c05101b94dc65cf8b83051e2eca9b7c97f00ce23ba8aac04722a94db60408c06a50f3ea4943536b808606aa9b4c55d24e94d9e021933ca6cb14c429e8608a6c706e40dd805f1f094d860de805f05794d7e1a88dc0a6bb0e4c7a951f58a5a47d29adc58d1d794d6608a82fca08f128c82353578abe17343025355890e122415e53538a5614e434153518192101a9a1d34324894d3e0288078a1ab0cdc86a534d8a5614e4340534b8596260299dc22126753b162de8ec4a6931a8c39253478906136a98ec65b26394d162ae855f08dd4d0e29685390c094d061e084210c3a209c38b533f87260eea930c4ad24c1497e210925ea67b15840d6533b811a02f28b3c0d322cd4ce60ff82fea66f179418a86eea66b15940d553338aba1a02998c6d50e114cbe284838f1ea54cb6219843b11d14cae1998ef0a6530a846be43fd890e0ff2993c33306bd4c9674d8e5704223afa991c5e501520f82990c42115e14c7e1c783cca63b15943414f1b8a161b8478d82fea63745e4341827d05f948962959224926f10cc49b4379895a0de298cc4c102cd4c5e2c6858f12114c5618583471f321e242608fc1061619a43784f958d1e18541948f94a627185c9075311800a001c06e4f9789623f1278cc32b1f2e11dc78c530fa25a101a833d06706994c361958f9909823f22985c6f322df12e48b74f978d1e0cac1a58f970f0e130441053098cd24c1e2ef86eea60b3c7c7eb816709824432981c6690cda2bea980c367089a126a97fcccb0522327a97ec52b0a6616ea97dd273034e1594381494787760ed4438c5591e851ade21e84390846251a037d20f10021922036c06d000201ba357c6af08ea1ada437c86f10e2008243fc87f1102008297cc17902f6132c8f752f78d461a7413f52d18a3a1214244841709ae05d28f2c4e723c925ee2c7858d12f54a2e0cc928a9dc70864771472d89de1cb2811c4a520453fde1938ff6a4eb173c9684b17961e2c5a68cc42d1a31447614f911ca2db47544f943c389ca45b21b1c36307851d7e0a0875e8deb158c37a491f811a247a3e7c03924e9068e2599096832306440d1465f805e1f3a32ec65d0a7214d4318865f0e4d4b2625592c8a0df12b483752f5894642ba7dec11f1f793bae366832b1dd54bce3b18166a473106c20c839724713d4e2258f52a5e3109c1c68404a213136c04a9108a15f42bc2608fbea2ff052428686db09fa136a7dec4df093e45fa6a1c3c11a85222e443888b1176178c46b48c78cda19a446348898ce23ef2443c8870bbe179444448879172178444352ef895613cc7f952e986d214ec1b3853725d142961b2836921494bb61b283670a6e14bc25883b3076a01dc2db52eb815a20da974c62f08294b9e68f8d450506349a20ec62f08394b960f381a8a2bf185c30e88d8990f321c8af52e388fe0592970c00d00364b6c06052df833e320c10b8c8aa5bb198c250880a91671b6c38448ad9166108421988ac916722cc21388aaa5b70d941b4812aa5b30d941b484fd0bf20fea8d7c36906ce46ba8e5c36506ce472a96bc1e925754b562578468a5a704e416052d184461822967c89b06da2272966c8bd11620db446443cd81a60f3420b52cb993a18142e5871ea59313cc23446f588ca0e1a377c6ef09721bd2941c14125051b7e28b86df02cd442e3b2882b22154b1e1c383f2871301042af8388a58b24a4573843715b52e9e5d3820917814b0e5d582091799466e284850d000a001c0734b9b8af207642ad919a96d32da410a8b9a9483031c0658a408457023411552c180aa01e295fc53304093e561a58f950e2d4af600580c0959700fc56552bb8ab64ae601f81a8a56f015408752b59756082c5b752b38af206ea958c00f04094abe2bc82b103754ab610c8bdaa553156c95452ab8e7a02ba954c1ef007206a2953c7370ed94a96299860884ef194c13b4a8187821b3454052a38afe06ea950c05b03714a7e2e085e6a53b01540de529b80aa4a562bc81bca527209c38a528b837a00542a152838d9a3baa92dc1df00aa15fc0de5251809e06c255fc68f157d48be284850b0c6548062b68596a3631424285864d0c6505560a084e502a9468e24f91b094e70f5453951638afe1f8a88ec2970536383a859c4b500fd42a60148ed29ecb018402d84169e4b173c1118f6a9dc7153c7158e819e4a179a724c56d0a9648bc715c02d1da5378e3ce87389ab7187438a4d43871a109c2034d2d8c2e10b42044b1f894e129458f4d2b806a03f492d4b17962e2c4c2138b24961f10e45874d19884610a45884b0f885a10fc5874b17884210cc58b4c9d8b92181264ccd1d1afa0a6c6d94c939ab6386414d8e8098fb12bc27d867b1fe5189631283950829317e27c83c50bee0df41f94c57896a42ca595c5550aba1afa593c4a5084e0ab2562c4a503f92afe252838d084e18740fe911d0fa12aee4d98ffb1369) (ReplayFast.packedGroup 6 0x40f4357517d887e4eda71bc7d30ea6385e1898158987730ec70b81c71c6d0556272917d02a946368c6845a95b310b456c508b872a126a822c59321152aee02283b48f1713849a046b588724c822d2d3130fa1115e3c591f908ae033436d878b028226ec25384e50a2a1f4c3ea87d70ea6166c3e587fd20f226e482289bd0b4a163421f86b50d1e267c4e193870c2219222d2c84710920f444d98abb0b4a198c3d18978a08b033482246b58d6a1ab414c829f02ad411613493b29dcb002c00e81208f171e2c06689b5137613bc25385150fa23f5c77289c30d1e411419687170c2a09a44de5045819a26ec25384ef0a2a1f4c2cd8457208a41e44dc504592f226ec4e1868f094e13bc28a87d50f9641144d9859327621ad2822c4fb1376270c34784a709de14543ea87cb0fa61d4c0a086a9095a0b8c9d886b10cc6411491f8d9c9dcb03349cf45ab811603022d2c4fd00ee3fec1ba8677076e169477285aaa77b3ff423784ad1e654eee1e280d6a77310fc21c8ad6a76f109c57853b58abe3d0a9d9c6a905c636cc9d8c2cb12f14ebe1068d8e8f1741f422b42cd808604a2066c45720fa0b343c580cd0b1a0b246ea81f31b65033616680cd275b09a44fc46f5808a1bd29d4c43f03f94e4e2428416a1431634850508d871a2b143e887af229d3f7e8bd878e9ee713f405b860321793c6602181a4859b115c83e908d059a26047b98988859b42343c58593059a3f7c78c89fea6fb1e241a651f3980e35f40e38d88a11b1aa4164905705b636ca7cac7890ea641ea3c5c45720fa1e2a77fc2c91f291e2e22b91f3019a0c9c0a0937d1dfe2cc418487890f1627bc7cc87530f9613ec25688c30cc64e4c7fe908d13b14e7682b89a8a73719dc8ac53938cc619b47fd89eea6371f443ed51f39396268482990570656274a22bc00313821aa422b866708a647ca7ffc15118f52aae06b8f4c88af000c4dc860f00062aac4d989bb08ae26f421f8dcc88af000c4cf8457000605044dd84e3155626cc25488cf0fa61d4c9cd8fc10fa23f5c27c86a9273a3ffc9c9831707861bbc08d85dd1ffa11a413183f90ac60c8c26b931a9fff26ec3318fff02360f0c18c826313194e7600189bb155626cc25488cf0fa63f043e88fd70f5e138c243866927260c5c82d8f91097a1b2c4e187270c22189c97889b6a6870cb40b34aab88ae13e40018f8b1426046c4dd84a7119e1f4c3a993ac88af000c4da8aab2686000c4dc8003133e199c001939d08ae0db48a489b2a73b1efc7eb90572706270a9a1c60f1557000c354939d15564ea49a18ae6a753000c25388cf0fa63f044da831726112c2e2af855d1fe52aae9ce800315fe416c3668b0b20ae2aaa9ced3a900064e744dd53ad862e0f0a9cec003136a4e749d5d05b0d9a270a9d4c003133d4e5e1968dc0a687177c6ec9343272d1ede3db876502c54c4e3d79312a74f157c30353a5a0ae2aa289cd3a3261a44e48b753a389e20c642f2930d27434134379539b813a02dc9cd539fa0ae267a9cec4a7119e1f447eb87af27261a8c39286110c4e26dc21080cf241d4e6e0ac831913194e662c6859314d54e4e192833d21d6270a9c6c5330c0d4e0629e8606a3170c548c5531586ea0fd2051c66701454236277908c8fff029c1b687fea2cb45941fa530d89de02b40ac4f219e42059a795cf2b0bcd4c2e056898aa60b07fc180522781c6336a400c6171001462e2f086eea2f33b1c05d4f0986f63c247639259009145a682b89a28ec71d8c0b2513b941a189c26384c9082a125438f51298bbe13c4053843d02b21d5c3ad87ab103e4c2a867c2050605411e20f91689f57129c4674d4389d2411a001c0031a86231450589fd1ee70cac8294d438c1e231459889f4967f0dd41db4b398eba0d2258cc1eb0fe92b261be92ee800723140019057019a2b3a468c68509aa13248bc837d0aba0fca467c4e30a29200632488010815000e462800323f2415c55e48c5864e0c2c33482c9068e1e2c3e588c3262a12ec7cc48c388ee44a2335c4691ee63ff2332c0cf1a85186e193816689cf13b437984bd07b904c68268158825f03241e0918b02b1000e0018327061619a41649381068e1e2c23b93928007000c066c32720a5000e066860f000504760a08ff680070b2446788d106122b3c82b8b47000611dc9c640cd819a138425385150fba1e441938efe819b1aa43429397244e033458c88c5118612a4564861b000713bc0a0830905921a3c19590cf271a3bfc7e486650cd604bc09887870f121e2c3698fd70ea61f2c38b815702b21ad42b6811d0005028e21a84e68007028c0014b31894619b47d54807814e44ec39640cda732489c59c84ef1592033430dd057167d033618481410592230c462868f0656433c98683471f921994335812f02621e1c3c486d31fae201c98287530e2e2cc40ab861b019a047400152278d521a149134fab8282047c1848faaa7331aa434293978cd237723d1c2cb272d139e273836d0b1a1e8a22bc4a309ce115a862c6a521894e2e351833d0e4945d62af83808f4712a43d150cf86561a3c986834708ee45d43c54ef7871e12c41f283b30ac64e2c38548078d1e3f5c9828ef70e2d1e8e22b87c50b361e8c40390cea72f163c3574a3b94761ac21e7c5d9079d1ed621287b4a72b3c3c26d53938f9644a29c8c6110e49)) (q (ReplayFast.packedGroup 6 0xcbc76a54679e4a1c12061c33301854ce60108f4d267118863109170a11f13ac8475465a76616627b0c02924a23d84769542d83ca50b2a31c22d0f9d518601b81f1020a4d3aa2fc54f043238aa90fc183243d51763d78fd72182516e23d87108d5b1a3c356545985a61a6c15e431589e20c52a2bc4390a2d39fe1968e7f1d1e0a5414b8e1326d63552a2ac32f06bd514e0c4835ea8a30c64986544f866e3a3aa26c3511d1d4a4e30e83c12525414e1949052a04b129c8124fdf9fbe0d228bdc47522f5512e067818d19b551260a083110ec5511e87f8542a88b01840de54438d2e44daa20c6970e3d4466163834c88f31e1c23c875d1fae11d488c543f8c2a20222bac7070d821b0c2ba9000a7b33a94708820d1c9542062fc84f70e121c1484084d527b150f627b85fb28771b6c18f8708a13f0cac404909ea873155436054378af21f8aa1ad4351a2a36f414f8da8a86b50d468982991a3550d614b82a51b614dbe9b789c8a8670f541cf8360a3a716f42ab81170cb616dc8e984ad0d0d50c61038608856718f42018446837f122415981bea85f14cc2dc542d845a069aa15c087032b171c0ca46c98bfa0fda0dfc6c9037e017c24d4f7b8ca63dea13bc23504ed322e007800700f9320e007800700f131fe6418c8b0436084463f529f8c7a4a7aa14d25d1a560ed2a13cdbf069e3702987c4d902f92ad619c80c2828b05140ba4167819e0c9c0b38ab5261d5096a12829b051e399aa12cd47050634e2a11cd1d051e369aa10cc3107423a4aa0fc01b001a02f2a0ec011002e0382a0dc3db1dc548263389208a1e705048798516a4f3129c93c54198ea61f4c28b4d378282129c2728d368dbf050436f5417a7f22ae655c80f69f4b3e947b65415867e05248988ef10932443c0be406d8a920e84036880d9bc60d82356c4a70b1a144440686aca82700e4a08c55b035549a6228844b0251415627d926920aa1c0aa07c04d004a03ac034540d8a8e15bc1d186410b2d46ae21790e0a21341e408f87c90eb6054a784c00701c139e688491aa9cd3019c21b8c3e9ccb12b47844e0f8eb6207c7c84df59c1e37d473482951cc9383ea068e0f050639e2a06c281051237fa410c6cd065605041888763069211fc410540b894e07f2a04c7af1fae1eda9c7cfd70f5e18749c78710a80f173c2e582fea80b105420c839701b9500e791800f0379500634492d50d054ffe02a81db00fd4ff616589989a4334841498dfe9ae735ec68584551ae546467c291909fdf1b547f753fb859226b29fcc4e10876145a9fbc3c1084a032c204908320ed4fd627d86d50e054fce6b38e8d05363892968c11302414536225844f0d11446e1a184568f6f102c204847b22351c6606c92d10302131c2658417092e05d225bc42f0f6e1f448a684b682d305a40b3847d08fe12fc260840d20621c62933c42f27b611cc3e892668e3f1b8438f53f1804a151c1ed93ef87420d82114c22926793516074892515b6110c57f4d3b9a7635141518d20a7db13ec33d90049f6b11d47da53958b9e3daa9b0c4e50a294c8615c85350d3e4d82933c16902ce11dc99047b78f5e3c7c9ca44738ec2499c3d98473081512de28b81fd096e1eda870c4e30a2d1fae87087d10fd53c1633e84af1e0949de93b82dca5a306049684fd5863a3f528acc69f22b14d5e1f39356a3cb12848f24d33889634ca92ac01d24a93bae2718eea9f9f492c7e753a7a74e0fd29f5c3c70bb54d462579350a7d3196c34453e78fa23fb61968feca6a319ec7cf5027890a409a971c32d0c2a4b8a98cc57f1f053fb678f93191fd91fae064842f0fd607f425d84b708e6059c89693508f6f11dc3db5319818e4c628a6c4bb0a2d1ede06487b708111c9e064842f0fd6145c19287d10e4e3c7c3d7861122994f6e21790e0a683110456247eb885e145c87087d08a03033c9a04407885e032425287eb071a1f4420387af0a0120864108786a5c71f44404cf1f1fae1c5438b84c125c511e619587870f1e20247eb8ff123d211e218ac31527b53fb67eb8f1f065a11e47f653e58d321b1a5e1c7d10a2d2da65b48bc28fef1b6c3fb53e38aba1a229f0c6cd0de545f6196917ca7bf1144227827ea7bb1a5c84b86bf0b5e0b628bec6cd1ab643ec41484771fe2233a87dcd5b1052033c87d4ad995b245f456e4ad9887e2b629edc5e10de54f662b183f2a7af005400d836701ba105a870c7af1e3e03240b4816708fa43829c7c421271d4f5619689c2a7a30f2404d51b3889a46ca5dfc5fd07f124969e88925088a2b725d2cbbf04122e929e9cdef1c42084c64653d1888210fc49553cf89c63e429e6c5f907ed4f2e2278686a793180c3854f019e021bca3ecc2c90fb14f1e62f83670d154f162d883b2a7870f1420c4c5f889614241e2862518bd4f064f690598a1241628c4c7af1e3e130425e9188a77f0dfc23445f78a120f1431286350bee17bc81053b784c208129c3cefb0b6945369c3914ca7671e5c3f3514d885e45329cac0c9229a4e1e23e840aa4cb0f148b844078ec23c7c3d987d124ca101a9a0c71f0e421844192926702ce12ec25f82ad22a61022989c42f09c20ab43e88f1f0f5e4c4a62fcc5f272940862a18f0f20414c8625d82aca6270f040649188a4cf1d8478f87b30fa2499a978c7090e0e17d4343503d897a4bc2357c66d20f2) (ReplayFast.packedGroup 6 0x2fdc1ab80bd29951cce3998c6317ee02f401e80b922ee322c667824517f11cce021946317c202f488880b88b33008c1d08bfb18061664685946317e116666018d7d00460e845fd85dd0e661664a31829f17f91666a318c04817b0424600402380462fec0548d6b06d6177405e87f507ed02f610982070fea1664636834f04da02f4632856f048a311c0828be10056073c3ca40bd8b3231b405e8c47049a31dc2bf92b7037902f62c3836b254204141588be1076e31c405e8c688b33090c125824918ca31dc8b18c46817b075c53940238152084c6018207017a008c0158bf90b32318c5fb810922ee0914667459997f2084c0f3824517d502f605e856f0152084c103859903ca07646c18c65007e47ac6c3829f050e34346c087e9822a04822cccc030152084c05e85990ade2fe402681c30a9a5334a198d748b3335f42b7820703b231946338cd0817b1fa468781c30a9a02a410982071ad607646b48c6519a2166401f808902021f9c05e87971e8935ae6018d7c8fd3070c2a680a90426300c10382451ad61f9c3f487970e6e0d841e88bf9009a01a40748d7f03b202fc6314d7f817e31926b5c1c30a9a081c2cc8d7d1ad307940ec8d8318ca1aac01f91eb1b0d2fe66b48bf903b22fda6b4c1df03ce35a2687c1c30152084c60182450f2a2fac0f38d7c97d7081c5fb8be117d6319e01f8d848f2b1e5492887e48f2b15342cb85e31c9a49443ca4bfb815208446df4371840e4342054cc031ad6081c05490d11b2102a62ee8c031ad6533c68781c303ca07a46ca854703b235fc2b78bfb07420dac6c682070e6636647be86ab008602a42cc8c670fce1e5c1b84d0f980635ac1038d0f28d63652687cc031ad6081c78c94cf17f6300c6b582071e4e3644687928118ce4fc43ca8771034a002494481a71b3214b47be82931b1609fc1558d7f009e15bc0e781b09efb343c14f8d8c86e300ac1d083711c9a114c1e88129002e3df2a68c0390349533e6018d6b0f9f081c3e754cb83e209b280fc00f01713d161e883609baf078480f4dcf83e61aec1714d8581123d12601c20d1b351cce10392890aca47ac8d381c30046011c01c94cb180651ac0ec94cf1bae373c6c2856f009e01ac39992518ee24942a67c2131b2236546bf83a127e2013ca66c79d0e7201aaa65c1c3040e31d46378be128d607642a68c7318ca0e842b7804f00d61cd439c87970f0a0d842f18596a97f52fc6358c67042231d2a64cd6b1af208446b854c788aa37229d7d4c7042e4ebaa63cd97041236e27bcc6531ef153160f882e29807300c1098bfaa5cb00e497254c39b36082c6be546587ae03c4499427786ae07cc13b4dc59b8a35ac10a8d8e9b8b083c1058d708a8b14e434440a9840e47b476b85450ac202a26d7c0ad014a23aa054c20728d600940218daf034a070c0ec94650426373c6e28dd71b0a15bc02785990fce1fa43cb873706c202a403454659b2e36546c88d7f27e20e842b79464928702944a154c183ca1b026ebcdcf074237126d7c2071bae010c76b855b0ac206940f28dae9baf010c10382131b323b5c2ad81a51b2a07943558d8c9b5f375c6d78dcea97f52fc6cb820f1b7152fe10d82131b1d52f66ee8dd50d5636ca4a1c0ad128552ee29c860ca973081c05f54b782820c442728b38a96b3c9c23647b783023f2a3d9c32b10111d863b2882b0ec21ecc06486130f6d52cea418ee91f8d52c625891bb22e1467625a869b05aa4672a57c55306e2465e8cb8190a94f529c8f254ad8642482a991c44b095e0b4c24d82c10d8e15dc2d787e2a0cb419424d440b871a10ac205476387824c8a23fc1410ec60d2423f87870f123f5c3a9907b0e2547c6278831923e152ae27d844b08d619ec63e8703008a1f7c1c254a98316115aa53c7bf0f5e411aa52c6972261528e0c2860ea15b42b437954a189563bba76ac6770db63b5417e549f831e36faa4ec00f0175526e27a83f4a93316cca3a5497895a0ed2a4ac1831f39524e21591028f6b13bc05387b4a71f1b349c7549189f6136a775c1411dd5523e82687e0a91b3c7c8c9548b88ea1452a44c61d1bb5521e27e8603287552160659408826304c47c85483818e4d0aa40c2f905fe052c7b1434d85920d32a3fcab90a2d04be0a080a7084a04ba927c0a5249d51f6194878a911313a42508888a8f7156435f529389c210849495477a8ee4b447c5547986123ef2a3bc4d709960ddc05a83f4a8eb12d41dd54018aca4dac17c923b0cb61dcca0053ef8aca4daa0ccc19d03320ae2726c54927dd37860a486e1067e0bfa61dc1f30b71067e0cf8de1039e30ea0cfc19f03aa30ea67cccf917de0e8467a4c1d9c9a0e8460e54739c72094c67f4c8580563212a38cea71c96091c71953dfa7be136a1eec58f0c910e961ee863b0749200606588009183231c4604095812a0382967d2cf113116462c88938951b19c4546538d8a524e324abc9570cda23ba46dd303161a19c457c48c1918219c446d4f998656050436683111f9211fc7cc4f75886e2f9a76fc5b90b6e1a6c7ba4ea39d463b7c74a863b1d2d3a8e74c8e9f0c823a8aa37c10b020205d2a36ce7b1c220714719537b817e13f404552879d521aac7504d3b8daa4a1a3f7cd3b0fde4dea6f8c2a31be1398e1468df49be7398c143829d1be5398e6fc82911cc551ae0f49018a8d3)))) (q (q (q (ReplayFast.packedGroup 6 0x32f643b85df1101235e297853b0c0a005400d80df10a210bca6588d7218633fc064887c8f6b10bc67f43b990c22c9c1dc938f1a420cc40a4853f003e006c00a86db063a0bf49e2827e87732184593944310a220b4287800d0a76006c29b80bb229e0ee431687b5111e10bca6747b5801a006c05d842f117a2364053861719790ee64308b2728260d9463e882d28864e3c428842f06ce4adc92888bd23461f4c3ee87a90e9e1ed496684b50b5a0ee4032928ea56f13944168851085e145c3e892b72909504e4308b27271e3486a09889491af237469088d6a9a716cc03c54cf814e187465e54cb9172348445e538f90a220b4a219413111e225c21784e30a2e4e3c3e85489819e1874196847302d1059e0a08166a29f063c7e54a8189c22a02666d14f08f651f2593c861199a2c9c4164ccd90c20da422694c910ae127c666917f215e21a2a3acfcb1089333642894c910ae003400f8123164e143c00d801501be20fc0c480c9023e3332374c6e920f5492618483c2964f21442879489249251d459387d1299621b2a66c0cf2685532e30e832d101151d6a3a883ea9930d94006801f024252ae27c92d4a91314dc29d86e122b618c4a3a92db294a0c947d88869107e52dc424547590a214ec29b9475288618dc7e59489112d526e3098ec0a8eb05fc424944306ca143c9248369089a45fc428947507ee177459387d31f8221a4436831127c151d607f905d1089519e1b28369293537463188dd0a43f052490f5413803600549e2c0e120b94ebe0c291f8917f199c45f5349819e341a43dc00d00360f4405d883910a200540c480df1a1a21ea949c4f907e943368af8cd89177234c45d929311b9374630b8cd88f43235426fd0c713c10e9621691a30faa1e843e987a909be12941c683c106da0e948464cd79ba2335c30980c910793e768668f9ca6033884663820b1cb934260648d08a5cf06048fc4bab841a2eaa364c0b70d914336243925721994b8696491ed25dd428e3788fc121454b7e1b2836709624f126ffc365001a0da400d84f51dde431c255916507e617f405c4d2190a214ec29b86390c2618b47604d1f9bfe347c14382911a414b6692b915ca56f18744284c7fa5be31fa6f8cdf5256e37c46f952b79bea0a646f9487f8536367243cc365001a007c00d801510f231f443f524989ca13c427592489a1b032468652a19136061441b5283a5c24b62593cb270a2e213421691cb10b949461b288c918fa2372924c36511a631f445f523789ee46ca89ec69b227946ce36d91b2a42712bc34d93008007062c00151d9a0ae44dc5fd51b38a1a05248d951b5863a1b6c1b2800d0a7e007c297870702424b243435191830614726ffcd1f25ce0a141478dfea27b141c2599300a25f0b4c60141ef83de504a86fc49f215d426e9d794c897d705fc5f5501d8d364072819c365001a007c09092c8a03b143409c93009f1f0cb49414ab995720ab27bec6db21bd3d9e30b8af49e8b04fc89e4f41845a4a22790c31d0636182a4a2c0ad014a2512784c5571dbd3c0e25986be9da33a4c6ab8151196d39362b293e89ba7087497241eb83d64cd26d6d3350d7d368e0028f0887bf1eac1ef4d999fe243826cac8cf08ea43a26c8d1d9040a14e413f465d8cba09fa6c6c4fd20b12fae0a486db1fd20cc418e817906be0bf45f582fe9b07184ca2e4bfd8db652aa598c43d17f9263e4c5898f213528ee0928d46932f0e3421486132492444a4c7c99b1b062cc44cb88e3131e2634506832f1faa25744c880bf065a48da4c7cfb9131e12a43478329059228ec33690d313252cc627b906b0aa22574869898d1662264a4cbc9971b1a3bfc4c64d8d9b1a13dc2a84d8d8d1e238c4cb86151dfe2634506895d065a050438b8d8b9dd2520a6c3c141061240526c1d12f133536062598d7f8d3616bc16a86c698d3135c1f94bf78d3e09f415e4a9998d24fe23b0c0a727f23c0c0a9470d88621d82368c6470da21b4c3864a918686061a3b0c32b0ec11e9e3d383e08ec3184c3b080c902d128668a48bf7131a438c54c907d000628647e58a909ad7410c38a4bf7931e0d0c5fb4d69a03a148a68bc18121c5333e25990350b5a3f6c27986c1092a333a687c341269134360538c4699a349648f54ccf876651d42b191b498ef3d048c84bfd8282031c5fe416582820f0c7c7816498db11449094c699e061cb23ddc7bb0605103630e840c88b713a422d4c678992176a632c6990b3e1b1a62fcd9d206636a2602c0891da1300e18e9454980300ac7264bfd814e3c825fdc015003e04f4980445b8942116a158c2b125452fe601b812697ef452481a84f307512fc627c8c5e97d7045ca33458183764a8c2c0872494e7155c34085350b75296693992890e0928360c18fca8fd30f64771412f89de04ba3f2ca0d0c4e13248ad47958c3a4fda399c5c914b11666a0280e28a4b01047b341b18ab24512054c6410d560e8c0eb85248047300c6be802306e23722035c56f009e50343f287710361009e013806a804702a41098c03040e2fec01185991afa0794a3587f518e516666018d7d004602a41098207017a31cc6d6803f23d6374c2cc87e9050e368a2ccc207007e47ac6e98dad053e345a05ec20728d5008e5fd80a90426300c103802307360e841ce87330b3202f40f287f5034a00e45f040bd98c6) (ReplayFast.packedGroup 6 0x1e840648dd08f431374428883f1071199603a853b0a6e18b426e815f10a2006c00a80e722be1ed21acc07506b21994386c12d09ee1aa48da88488ccb14ec29b862d09ba057c096885100360054332911b01be20ec06490cc8ccb13741a1853b0a6e18b4287815f025a2144006801b002a115c06f8665218e02ec386883d1a1a1e82386c6130f6919961a184570d524dd466b858d11621c3441a43599f3a01d6280885d10a204b426e88810cca0d6429d85370c5a01d4309886c80eb20a446a815f0d52223c354937500ea22c2414c68f0656480c4148fa1019e05a21acc665110204b4428853b0a6e228c44f87b3115218b43098358911f4bb40c3435991461aa41ac889926ea01d21acc00d0036431c976889b01760d6441947b3a0ae2232332c7b30cca236443ed057135519963d9888109ba2144216887d20ae1994446487d90a210b426e866511511ece44084dd025a214443e870f11461f6c3e8915f0f65220e05280f6910314ec29b80c30c5a217443688510c2613740af801b002a4d2408380de90fb10b4a44483f885a199627280cf064e1b7a26ec4dd10b620fc00d8015108a3f2c332905c90f3126489b46658302038226ec83f0cca137243bd379024211ba437c42f084220da413c365001a007c090937908d9199600d801528ea05fc9e2884489bb20fc424850110da199443a812d10a2209c256931b06ca0d9c7eb886f10ee3f2c26e905c90ef101c44a486f8a1e063ca3a48278cca21d4096886f104e22ba43ac4fb236521be4288abf0259209e19490248ccb1404096885110da199434787db0fa23f5c3c5c61d06521c5a332c851025a1404332886d0a7e1aa429786810a7614dc44e88a70cce18dc30e8ece8ccb04b4253885106d211348bf878b1136199444e478b86d211348bf8501025a21443c58827239222d2413c12d0d1e51f4428478b86d211348bf84a7119222f4332cf3924bd140682b884489bb040c1da44078c3a44521d2c4f50aa237fa1acc0a7199105862588365001a0d9c00a914925be0ed40c28078825b058441f8861074a12cc283812d06b2101c454869723b1101e4308fb110da0d6609683a502c22184428853b003614dc00a870f080e13d426e85010cca037c3c583590c5a18740678cfc8f1713cc27b853f0a5e1a248df435990c2101c26e878b06b20e9427984f7099613244378355104d21be006801f024614fc297831b035a1a2413f8d1e904f14ec00d93b705fd0d6629f801f05a60d4c1ac87eb84fe41223c5c01b0cca00540b080df0e1e214430e88510f161ed60678cd88f1714ec29b86368ccb0e9443084dd0b4b0614871450189660d940068367002a438c0c285010766534c1da45018a024a8421588aa8a03109420f883489bb04b4424440790c2421c1d2412d825a059e422905710d904b643083a5025a4224434412d874a218442288510d9a0cac89e812d21f505860b0816709ba101c1a1914f1121137643084b3203a2112203c16710c20e9420384b3203a2232203c01b002a038490f416790c2345c203816102cd101e0c083a582c2216a0b3cfcb11210586430816702c2510c436416190c22c9c0b08167074a214421084e10c3a0ee4a3e878b064a101c062847ba8122f0a203d05d245605fc44643b98842138423a847b055a454c86043a5874a214421688ad239622e21d2c3a5288622f21d2c851077222e48e588ab080e0e9444d4407958a1f443d78fd70c3a0ca481e8d5a877321441d2889b0c261c3c19483b90a2e223c3e8905d018a50221dcc50f09ba12e427191b311750e960bf8fcb111d059e593886102ce0e941dc8851117210b4a449257117a4e2c44743b990c22c9c0b383b9080e495c9c589aa880f214421083a50772522446c43b990a2108427083a50b4a145a1d2c01f001a005400d886f0a7614dc43e885110ee0e94439863108424e2c4418a810c2621e48d187d10f5e33321d2c53b0a6e21f442884211f6218b4a4d888282cf2c9c4308851239622b40b383a50772510430e8882877321444308b27239622b40b394412396101c25283b924be1f443d786648773522445e43a587721404252908d29120e92280d1cb2882101ea4488b08773472c1dc4167a39622b4428861102ce0ee643b908d10e9059e8e581671156129445688510a7614dc1d2870f0c6d0e9645e86970dc214020b3d1cb115a214429d853702ce3ec431b41678c22423427083c12396059c44c4161964e2184428882d07720e943da80cb02c21844428842f080e1a5c898832524ce21dc440920f22a646aa203c61110a210bc25b88771102220c366882682c310bc0b088812882522446e416191ae0584a20888282c3138c2179441117a32f43f58897197e22c4252840702c24c4a65ec42f11520c9c3f548d7885e5224366842f10ee1874413c4e10782209ca2e87110fa211d415647b5874a005400d80df105a21441b2842f23961ed40648cf519aa0d9463e850f031a3ec4a4492cc8f6b1b9c1b2800d003621dc43c887506da02ec8ab43a590a220b4217836506ce235c37387b5019221dc43e887925b20e948d1888310ea1f5c30984b507661ff48d647b5802a006c06f88510f6a20b246bc0150036037c428882d085e14ec297860511ae1a5c37080cb19f632f443e88b909c21c9a65ec42f197a1fac25b83252721)) (q (ReplayFast.packedGroup 6 0x4c440b887dea06313e485e45b98ab607a42dc4f4780b23d1a812c55b03d216da76bc4fd07e919963328c708477158411d8ed6a03b1394a0c815287c312fc26090ad07c140268b691d5093e27ea801c4ab2479335e66b85bc9f931d4423b948c9f7f06f47d2c00522693e8670082851bed3e762de8ea09e73047c4dc4f1b800e444263bcc7705853c167c282c29e0743142a14ef7895e3bdc33e86be9e03090c6c44e8385a63a0c7cf4ef78ab2155c7f94ecf801201f275ac6970966068c741c5570d8d39be255866a9cc7010ca084e378ac215743f74df5a74e182a6f9c3c5224642f26f8cc77058137461a38fc922f61e3a6e3c125231d370e14c82971f6d357e26284d10e1134de5be8bd708aa2f3a690c19b089e11342e785610a853436225848b09024ed48ba803b0775342639d80ae9a0b4ecc2cb4cfd82064d3a0f6c1ed282133ee2258451059933d615482fe99b3152c0e4856f0b2d335e2ac83b499ab1314240851a999b042c0c74a9d8ce219a454e4cbd8c9e32de2e48630990b077c94d4b138dfa2c4a628c44b08a22fe261ec44b08a249c261ac481268d0bee1b082fb088d0ace07783d505652fee1cf83d7121616c44994bc39e664fbc7f94acb959642ac3f04b2782821b34a594b138aba4532588c5290a5618ba06ec441088a2c4a00ac01500360372565c4a120712b169f38edc957f2afc21e843912692afe499844516212a06263841491bb1fbc1728d1e91b31a143f748d591aa32dc75883d91d69235e1cf9464881f1424245840f09b5235646a8ebf07ae331a46ac3d507b63302465c09301b922fe21b8c348fdf1fbc45f911d1a460a746a848c995c20db457d48c7918e37cc6fa48c79cc637c245fc7ef223a0a5414c8d26917b0d54083816f030d1cae39587f08ae315c47b047bd804a03c403442b391620e7c79487bd056507f60fe84e31e0122ee0a491a091730e048c1947a916f0e8461e4479865611e20dfc499037d01b6015806c83231394879403380660642280c4ed0a0122d601994ae91631534a1947f789fa1fda1b9c55306e522be34b8f02915b0194642462187961882437c03927fd078e0f192ae90af0da443746e38dc6215a20ec41d000522ae974800283d700e40f54897845e4b5a11ec23d15950f3e04c83ce912b13e47824891a35e000a447c7e30a663daa0dbc199036d223627b8ef6910313e49e344a389464632037c42300dd1fde18e87f690ff12a4822487b829a3c6a437d3d70005217625293a890af1a7c9cd42c985924ec2428c4f92629213e27b920a909b010c090437380660dca388c7112062102a403c43b282d1eae27787ab097e12f49d0872c8f5713bc05383e1100e1eac260881b0de520fe08d8fa4907b0504927483b806a45da41cc6e322b120de94494b48323154c9108190906b01041c483ef246a0e12414c54f1da51cfe3da873f28bd1ed601683d901da02ba3d0c28f052638923b1c4f9277d151629585448e4f49fc69446df88422522353ce6f1abe0a1474146659b960f6c6e1462da65a23c421b89ca8c37153c8544501884a1d8a26eccc11d7e086470d44b7851e21fa1d2cddb1b9a18f46ec41678c1e13d486592c682c3139436f412d9dc2126480140df8662036491540c9861a0d2203ac49f1f7d000e428812d09ba01d40a080c900061f6c3e88f1f02c2037c4534161825a214426e80c900061f6c3e88f1f0282058406f888c82c3214409684dd0192000c3ed87d11e3e415c0b0917d115105860a080df819e186a001c07510d20324424812d09ba01d4001884520ae21b4463875e800704b426e80750192000c1b292ef0cc61d7c0b3400382be000c44f40c990a2137403a80c90a02216c434917d10d9033645f88d2819314fc03a852f025a1aa406490d30d01032603a886910a204b426e8075019a0e9400a815f00361aa40b092ed01be14bc33380c92656431c64e8d091076402441b40c9819204b426e80cd02be1aa425885070a7e14dc3538bfa819304b442884dd019a0e9400a815f00361aa40b092ed01be14ec29b82bb0c5a21b4333882d01923414309885c874b0d949778856819b01d40968851109a0d9497780cd118e213c1d286a926ea21742c68ec8819b0d9497791ff118e215c20f836506da43bc6e380a7030a20b203ac665019a01d426e812d10a212dc13592db113e226c25383c10842497c3e887af019e454469b44b789ba050425b8665019a04b442887a10e4e521c4c647a189ba050403a812d10a2030c7ea87a1094e139443782ad0fa21ed498993db065a22f23dacfd510de030ca44883c8f43003400d80751faa02ec061801509ba057c06f866510a214ec29b88b71072235406480a70c6e187462844b78cca033403a84dd02be04b442882070e1a4a0c25b887b116d12de25b8141094e13944378e3705591c9e44f889b1066129c989470d84d62122332c0cd0e1912de05292ea86b313dc073c187207d03364288075019a3ee496d90d3109a213c1b2841f1d620db442b40cd803613740af801501ce0d0c096885129520d0c0af944a80eb1b6c26e812d10a201d41ac8665018612dc46588a3019a139441d87270d4626aa25bc66501860d6403a84dd025a214422b87a1113e20cc25b8611271622323d0c66501860d6426e815f00ea04b429d8457002a006c06f88510a6e) (ReplayFast.packedGroup 6 0x291c4eb89ef101209ac47780a7035e269c82e80c5100d06be52389d713de06bc404826b11de4fe43e88f1f235a463c4b4480993de291c4eb89f11012269c7e5905d02fe0314477920b814e201a404c9ef035e20248d641af835e269a8dfc3170f57177c21e87aa835f46fc0d789eea37f269c8df89eea3df135426b82fc9c1f3f043a99451098247c2656c4c709aa1c1a59ed1ef1fd12b1e27883170cd2428a523ccd723f2335c0c1896919ae3f444f98cd7148e3bbc2438faf1faa0614477834304c20ea44fa89f709e220f418c86691c1d291e66b84f5148e421c4f94a47948e335ca43831d09ea1b6c38485f1195a141c4d386a9063a1b6c383832f0d0e113c13e8f0705f1291e9058cd7148e3f4459e4a47a416335c0c184f5158e421c5234ac7a416335c90b84f5210e2b1a910c3330dc21c8490fc4871ddd485e66b89f5057606144778b2713ed482e4d38cd7030625a44fa81410576061447791ff13ed480e0a091ffa9063ba49c151d98ae61b1a8eac6630f45435e6c590d699af0f4408e89ee8e8f335c1dd40fb82a61d1c07d480186aa3a3a1c6c58d071a20028e5c7210fc64c3a892c4e5224946ce19b94a48f1f0c2419483490f0e1e3c7eb8ff12916435a1a6c30906991f663ed83090fb12a3e18f8a8ea3570ca46ca50d98ab615943624d99864e3fda4bfc297054a469242acd991039214e30e842d28111dfe3e993608cdf14a440286c0823b269c337811c8d270c9ca5b411d8a1e41b44dc91ab12d2202408e89f08d231f447f688ee823b050427283270eba0c241a2811d12fe09a4477466f93ae269c86c91bf035f27d48d583171f9605fc477905d018a04e4197885310aa1394366905b13e61a6c16982c1035e472c4f8861523664384a3f87d10fa6029404f87811fae3f0412b912b1f221bcc2e381950d221a4c337877ea3973f6c4e493410fa63f047c88663228e1b042cf87e2a37f27d44b48f8f2357415c4fb4f8f89ca3e3a86cd1ab235a13944048fcb20ba46cc0bf80c50a2e23bc3ee874f11061fdc4c948098c2a25a419688090fa24d8423b847521b2464a3e0c0b10f8146d692784c1062946ce222842d11de037c4f151b1891e43da8d7c0a502a546b606189f6a3573f544f84e17814a385a8d0c32d287d21e643c8ee0a32f1b8473c4d69830635a28c7c141290539e60a4850d067e44dc73c8ef0a31b198c2c388aea3070c2488c4ff78eba32ae1848348991305041848ff68e2318743884bc3978632ac704821b191132ae10b821919552f0e6618e1d042a3a72207d25917864cd49de409589ea416202ec05d0916136c207809486e7465c1b9517d986238440ea8ea0a2f732c475282131c953a3606b83c522e9037e0bf80de85930b244d64e679d1a399c6fb829d1ce53d1e6ee82a71a393a367a38e0105223a3285dc5f50bf231f4803804521760e128bac005001e03028b6c04f0ade485a8afc485090e161288ec369223945661b38369082a000a8abc5350b3e1a1a8a8d30b134544f620a910f2352105a89ad1d70351448e35d85ba8daf13ec36b86770e0d38e676082471c7144761b38417000522ce18e88b29c070cb4701511180324af287dc4d50c4a4002879c017001203026bdc29f1af543be294852b0c6d43b62259490a1cf13ec2374ff3823e27da668ccd11fe53dbe2e4864d1edd3e86a128fa11a5143360528974a187005c00480b89ccb13ec73250c1806e0482856c59f1f4539f69f98dfb9bf60a7414f8d289bf7351c1538e009a7b39f469e82a71bf5429e2b291a68f3f14a43cf4dab86b63762392cfb1066616dc79e86a10e4936a6198835e9b43052417f4d9f8c662c441f24c5f8c2e4fda507d4731d812416507832f069e241412c828d18be36ac853943498bf0a34a3491db0a5a4dac6d0428d851a317c6cf90ad052a0a646b693ef1b49317e141828705020a146de8d7127de3452146cda91b3a317c145828d1a264fbc6d850ad9b3a367c14b8d109b5750d499a8daaa0230be487682fe9b5736ac6d48d71053634526d5cdab1ade0a846894dab852a0a5c6854da1a022368415182991add36866d882951af52a3e36d84fd27912a2640e875902a5285650a832d151d2a0e541890f0872242a541c445087629ea52ecd751b560a0c6d04a0f920a0c6c1af4905920a438c482860f26be096493b906314ba1a145078a83215a2a3a507c685065a2a248568fcb141d42b63388ddc95133f2c50a4a5d94ba0d5c1a889050c1e13dc383870904461804343865b05f12976482825926be183c93b906309b23f948608988920b4d7c12f826104b2241452e90c115162a248568914a1830cb44ad4a5da0ae3ec416f490584be098412c8fcb1356241452e90ad888a3732855c43d0bbe0f82846c7d327f136561a487870f1e3f5c7f88d94a08b0ca482190eaa07b13c421e80a70bbe0f843965039993e37dc1058e3e9e8f0a0c1438e249e0f08148d4814d09b51cfe10c873e9cf3123473c4345858e0d12769c4f121cd365e184811f211e327678391e491770cfc45d43618a9a00bc1b0471d8126038238dc54b03aa3b4a359c5292549198633986608b6b04049184173804631d46cb820b1af105c627c9058812315cc2e4862f0e3a1c6c8d8855902e205cc7a393110122136c3ef86b3193905c62ac8f11093616d4257838722ea))) (q (q (ReplayFast.packedGroup 6 0x1a6c184880b1b2e198c85c89d095970b147cc89ae91bb03ec233875706560b141848fb51fc227f23abc2c512e20c443ab44e792e6139c5054467869603ec0fe845306862b2c36d8c9d2112062c0928f350d363f6c233832b1df6198c82290751a1e1b0480c85a7070235cc14e88dd1a793bee1958efa88cf0d0c844818b1e6a1a6c7ed8453024a1b6c7e68663208a41d468786c108ce40642d383811ae606844ad4fcd9f9a25aa79ad1511351327636d89b10d363f6c4b9814122d2274c18492dd20e92b2e1a580fb03fa3cd45658edd0fa61d4c64e89711fef0c448d54acb83fa0d2c07d8f351fee1a6c82084b31fa2333c3618663159605043af89d11b2e277a565c4eb12e225945658962a08325ac816c82113f93fde0fe834b01f63cd44af8821135d3cd679a89ff205a295e86f8a569e6b3f446678973028245a264ec309213d322e77589ae9113029c64e4805863e09b23c5c21918d51d5e645937c8e970ca41a442c3a0861e2a07dcff721120d2c7fb8d171fa212cc28681fd08a6410434d8139067641746c080c50e9603ec81a85ad098a1afc86290b50fc60b0c402852b0aba18dc32a40fb86121d5c07d914711d2128489947578612277c4e286cd023e22223a5c30909d6282c4f088f9023e029c0a986710eaa1d5c3e1874b23ca117483b89d306d63cd44f650419fee345c8c7904081f723dc4e88987014e10dc033811f01f5463e7e889a3061226bc4729147823e19c4053948f02a5327664e8152a08b0b548a34ff7869641140fe8453231e467c09291510676047c7fb5151823e3b743e987530db63edc33190751a1e0c248a88152a33f0d0c83689a8a31f0d0c83689b0a0f70efc20c504583fa0d0c822918f061226bc4fe905d1f96047c76e818f0fa21f4c19480d91fae1d4c4f5907b1ab5463e86b9044a31b3cc41fb50459416437c4ff434ba08a42248c681fd0696281424f832909d60c247ef42fb8c3a0bea8c6c9f9069707f4275918d231e127c76e87d30fba1d4c3c8834b12e6047c924518fa23227fa8c6c1fd223246321a5c3290696370c7ef518d868627fc1848edd0fa21f4c3d787531362423c82e8fcb097e03140c78d2d01b227b23a2c4311106184ca048744a2d327846cb89d29ff313f47fc447f865611fa6f9c4f51be542be24d8f85288941160fe9045215e280c0fe9045215e282c88cc309023e3e52857d0af21af0ca47da50af862242bc64584a10f12274c88c919d13110c3618691af131d322e08f8c8a9f6b0c4427586711f6a44ca09dc13b101e3d34982509f8282423a829c3091f2b0ca47e48f950691375e2aa8dd6a08b26bc82083110d9a3f244d5504183fa26c280ac141202a27e2816c69314153fde1948d549ad7185419486cd1ad53f2630a83291ad5343e18f91f699234bdc45d4c8b8ce23b4a3ffc4a10ffd0c361868311131d28ee1218c9083fb415c0fe811f06860b749fd845314750d06687813906821a8c645857f23953f0e773827e9eeb041c4014c8b8d460d0496948c58ae6494c79e4803a26e0cfc24c90f6817700d464580ba8fcb45f44ba41fd83fa3dd425987e520ae0c241a194a5064a4f74331880a8fcb0d0c7e186e122b618447e887e50d2e44dc82b88c505b2200c13481869f871b848ad86111fa21f946679443118b258c4b388c512c93dd622981250d2e0d0c89b818b23c1233e7e188ce9df70c2440548c5823e529a405c141211e3f2440545358a6a231273cd4431453061c87149f3819634b24c9c4271399231629c86308f1b3bec4d0471f81b24f0a0fed44303fa1c7c1a187518316114c09291e08e3f12cc777916883fb07f482b895f21120504864832509d63fdc9ce46e98872191a0fec1fd0dd21c7c82b8a288e3f1a5c188896d12d6529438f83250c220d242ef87890f1a3f043fe9307231a190a374c4e720ae26ba273c327289211dc85741fd893e4d843ee879109ce25b421c81fc89cf0c9c65541fd893e4d843e98fc10ea625c44b683110bbe4c1c0fe8fc10f52177c273930683fb1ba40fe44e788aa139a348c9f31cf21d44404869113ee415c4d3469192d204bc46289f51326062c4f7911b0d221f6a4c9c969064e050427b943d0a36264c242830d213e4bcc308861d018a106c4f14eff8dce50f44c74e7993e61d444048e7913de04743ed87d10f5e414c4fb89a720ba4e2c06286110c4e48444f14e799cf227dc370833f22761c8443c8ef113c6121c0c086111dde23bc9fb89d69cf30ca473c89f520d650f44778993061a029406487870f123f5c3a9910d098212e40ac4e7986224112205c0cb0815291e19690d6901320244f849c98db613dc19f902d243e39e2404c75113e6269c82b8eff13ed1d4609789b88813191c3fc87fb0f5e3f0482084088de7178c4cd41af8de6467c409412f835e04bc50689a6825f06bc4048a4713ae25a413588ef014e099c1308993017e04bc4fa8fb913924dbc0408f74825f05042778319249e04bc3a889e31e3e44eca4189f69d8b0014a4e4809835e35a40d78a4713ae202427b896913e246b42a888ef16570cb45984809835e291c4fa896913e220244778b2713ee0aec4d3480992d227c44eb89f50bbe13bc40489f70d9a3da44128fc1062e1bca404c18513e2275c4fa85df1f6227cc8a4825f04ca25ec3058ec4900f1a5c59592ca835f) (ReplayFast.packedGroup 6 0x6ce06380cb147d032600980c903661a4204ac095072e3d320d9d0d303650d2630e840a86570ffc065922686531424352908a862310bc30e847a861318743ab42c387820e2a0d9c013081a06cc4fd896f1412139423c832b195506ce00989fb081a2824430885f0a1a0324348844b03660d0c0a4831109f61b6c26d83090586266418f83e31f960cec82e818f23de0bfc06a80d101b209ec01083cf06fe1b22161c32909ca004c430885f01921a441a48fdf0f0e1e2423a8fd70ea60b0c38989e909822fc498689dc8623004c2068a09065227ec2728a0706221b3440a8dd1135a0a1c14e829f067639b47098d5504f62132206d05707c7004c4d641b38366004c1f184e5199e25ba1f1c01313f50e6633f8eec8367004c1a181b3031e3f2c4d641b383660e64272801314121e3c500439980261b8454b89ac8367004c3a88acc802703240d980130966434c844847f081a1a6c1cc86c30cc60f8c4b44399873225a223fd0d313ee415c206d0d3134d0f8e3af89f487330b147cc89f4868f3c3c3dd854282cb3d345df4013802605941a38c7d06ca12bc33d907309f6406c2358ee521761b6c82a4347836603244b489ef09ca269c1a1818b024a415c18489f7065611e46df8dc11a3a0d1c17282851b4d059600981b301920e641f1840d08fe11ac272811b06120f0c3a987d302ca145223fc96d20ae0c24235811b1f2a25ca206c3e3081a415c235811b061211fc4ff440d88d6046c1848a4b20ae3e5452743e3881a27c41f1440d87c604742728a4508720c2428b87dd0f22415c3a58a4887c72cdc82b8b3b1b0e290a1ccc1b3002603241cc85db081a11ac08d83e306560c243ae43e389ca0f8c235811b13560c241e187530f121f4c8c191250a2e21745308923085a2acc8788ac0881b10341f18a2a8bb70f8c568840d88d6046c6ad43e398fa0d94235867b09f612bc34b90c922ba1b549fa8ef70d7e1c1c2e48fa905ca1984772854287332b0c4f88a22802706cc06480130732103464481b312e206cc009839907c6415c18491ab12e510361f19057081a23dc77588f8881b0f8c2ed905709ca0c2448189010d9a103440588fa881b240420689028bb71a4c1f1c96b20ae32244a9882112a10e660d9830912be05044d484e51021004e0d987e100262ce21a2c5db27d6131c80b8ffc864f000c28492128027004c1938269073213941a28eeb065611e48288986868b0e64272814106120d144c44399a05a27fa193c01306120c9c4b5897312e21394366880b12b50e2e20f9102864f004c1938bfd0cc625ac4b9897106120e2a193c95f1352322c4d8413d8bca02b49d191f1097e0f8a009d05706865104311862711221a5c28584af08964f7433a867d0c3e004c00e813d09360e647ed826905b10596193847702c92fa617c91fb05fd2ce60d98b3917d2139464e8ccf8282366264ec971061225b46b5897297d325ac184901513fd2ce60d9939d0efe27c60a084e51b3120461938b388eff415c4af475d878605943a9877e868b0c9c3ae83448eff11dc3bf480b858e0ca46e847e1819206cc3f0869392d21a4c4fa47e1819227ba0d9c80b211206ca1bcc46b20660de20d9c0c90366202c40887e091df507477347e1993a27c44fa88ef1fa2275c0538311134e36043f0808126de2fa46188233017d1f8634d83111fa212cc66785ad058a1afc33190670fc127c64fa8c9d06221b347e489f0993b2044a2189f6901706cc064880b1939356e82989aa9017202c1a1818f1f96269a206c40d17f932760d98343031e3f2c4d781b3193a3fdc1a1818f1a7b3f2c4d44d17814e4fe454c87d3097e1ea476d4c9d8366327266bcf85177d3276a218343031e3f2c4d84bbf8896225427c8f0f288d278e34c90071e1e43fa3abc421177e4842362d0590dca3c3c803908a8d1b0dec23643b9814e42ac89441b39a2e1d5c06481b307711036331838b865220520d9c80b0612327427284af089614340d9868d0d3604e419d905d093642bc06280d907160b041628329068e37443c384bd0d9a1ebc20689ea8d1b0ca46ca89ae836712bc286868d0d3604e419d905d05aa06cc06c89e28d1b0ca44d786cd102a3f2433189ab0b5e374416286c5092a1a3466b8fd921d1335e28a84a5134201dca4c4c9d8ea226a25fec69b05aa3e32405c8751015278e257844b0d36126c16a919d21320e621dcccd713ae27bc4d3905d01b2278c30e83b928f9202e23583799dca11ac33d84fb089614340a486db10161c1c381831f1e7642ec1bc4bbfa2a6145a59fc047076d2b2e1228e4a91bb091471946e98bbe1ba2405c50d02922ff23abd44313621d467e5810720b9139e2d68b3e83fb3cec30340fb891205d2064c80b0dce139c3a881fd01f6047c19491190eae0322405c0fb140e435c3a8430d89ea2efa064c98f061a425406444e789ce03ec47a44e78612047c3a8847f09cd1d5ea1e8a0089cf03ec0fe84e701f625ba273c7b7135907f618484e703fa0ca424f84eb1fbd07f63ab84e701f607f4a3c8a548eaf0c2427387511dba1f4c3a987d11fae0ca407d8343135a423c7e5905d0982063c6ad80d913d11d460fe80fb1411139e07d89fa88cf132c806434b85ce0ba415e40fb81f60d2c1a190890ea10d2e23382c5069603ec0fe84e70eae050419588dd09663f447cc89df1596)) (q (ReplayFast.packedGroup 6 0x49423c8fd1040e169405f8daf230d11e60978685024a047c6b384078ce2460450343d3a26625c21bcc4f3210e12ac279919112e2101c4b7413b88160de409d83d288b7222423c4379881602541bc845a889311242f085e315d9112658485e515d10de6103801312c20de44dc81251e7211247d683231aa5112600984490eb6207c3a6908913810de627983791e2a060400988e7014a081c1918fd11021116e22d809489bf004c05280ad124d116e0098961137e434c4dc8f3920f21f244cf875b1f961126009818102a60294473440b812a102c4ff88b10892116c1e78a0a88b722c422484b30a0a050427890d3025e3fcc338815b0eaa1d6c3e1881f08b64cdc26f89d28a0b029405688f913c20614807444991621124250d0d308bb0c7441e44499412282c33490d30d0a3fcc0928d66881727fc4588973141a26c21e7c31d0bd103ce91f923d026a516204ac095132a0f3c04a80f3063626a4197837d86fa27fa1e7c095071b004c4dd409581e60254373898f02760f3c190883d06420cbc74794870db613dc28384ab29460e34658832d240e23e21e7c3210db6521c27b8507107a12aca51838d1962268c05388e48277422409d438d8896102a09dc013137e050482790d31371025607985050892004c04a813b13360e3409783a92266128450c438d89660504a5188e313163e7c331840d103a1d643968fd1132104ee09d838c86fb0cb4747413b8a3e0c6c09d4095889202544cd885d1331025604a837d025e1a14092811f08ba281c8c0831b1aa10df6a5188f510ba23da04ac09502821e5409794a113be09845958a02812b05043ca812f11f60c6c197809504c2480c4ee9129140104ee1968800812b13c427984ab24aa209c2258507079e198c206881d0eb2055c08d8e6f1f161d8c32c865704fa0df409d80948f2b22343ca48fb935e05048ff89ac8a0b03cc224899d21a60e3222ec31b2411112645883d38282141400989c109e21b3486989b91e7211248998671094210344d98813103a431c26187590f8e26d40ad83d308b922c600989c2812b025424d488d8ce2423c444d04d0819220659389aa90bb0cb442e487d8c2a18745784839824a1b6c17e8ed5247d1ed678787b48fc305fc7e547b79f4a4212395ce7b0dc70d746df469f8896335a1c6c31b10790cee34f827d216103ce079833b071a004c4dd86e313290e36079833b12d626544ff89fb002626ec190883d06621b6c190814905fe080417e84fb295a27e41c68fe91fca48642448f63247d0e3630a81490a1a1b6c876844b06620bf442c885b02fe23c44d4905d027209f41c689cb20de12b4781438d88860e344f284111d310cee844833a8dc70c842f4d3ed10790cee373833b131d128e2f4872b0a250cee009833b12c20c844b984f7287a50ec4b686151d4e3dbc81a8a111d410cee19d83210fc10cee00989c3137e1a3c27b8507287a1b6c0a4831f137a185419d89b9024a3ce4275866d16ee128c6a784db0b0e163431989b3078a223219dc31f02921b6c0098847109213dc28384ab133e417409c87b706761b8c02e82ff05fa3c5c100923f0d4a424a079c0f3132a03cc009898d12ba28344c54795a09e281a254c4a90b1a2b1a3a6c671081b13c47c840f3907203cc00989bb13fe27f44b5831b0a1a41740a481391f9605fc478840d13f620f400989bb065e516413e82d30d360b04278885910b6112c257861f1f0a27e45df83b913b110364fe84f1002626ec3348f9110263f5c88a861504c227e2079c0f3065e283418d897112e6101c4b782d306be061413088df1fa21032203c4f10cd23e4440e87c720f203de869812e81e7004c4e189610f6e41740a4813911ce031407989bf0d3612cc0098fd1136a1e544db908721a613144dc8f39216a22244d940f38026270427888470a0e1aa433492f51f2226e4409881d089613cc2558fd70eb21d3488a84070c2218544db89bd110226d4053815301e603dc08d8065086e4b2433589b30d3e3c447e24839907226a243cc01315512176334883a907b371c097483b89e240ea41cc73b0636257c3f0c1831b7d1cee009899e832b1cec0ca47d99e4e0fda3c8c18d1b651abe2c786ae8c4702fc27c8d32869b001c3f043158d9a0c52064cf7510f1004e3c880130686188c0c5834d0192446c0098c8911e11e463118013069a25aa311c013068641b406487d9002626a21a6c6230fba1e441a680c8906f26841b689a29043362c88648158ab237ca324c4290b1a1922408c0bf1961202e4bd89828fc30f248b2438d88620e32009c0c921a6004c34890790f921e441a646498c2619243fc87af1fae265a3dad19905fd1e3e43e8a048f13019c4c44787838e3d823afd15924711d5e2949156856700ac15947518d363a0a39fc0850e7d1d2e78c883688ff086423f41bf891e06fa38dc1cf28191c4e014871a86c30f6c1b0469381fa20ea330c02b1161188e3ed80c880271aa4009461f8d364c8a2edc6bb23a508fe61e823e88ff02143da419f80ca067a23cc4f110791036278896d07722592205c08b22f10f8e3a9924e879f13cc2558507089648fc80188391592052c09a840a86fb13cc28392c91eda0f3c1be918526a60f8a205c3470d4a3c121f1c14d079240821e7c4f30956141c2258f6d1cde1d8c34f865b101e31da1c5d0d125c1) (ReplayFast.packedGroup 6 0x42fc03c495b804a01a2471cbc5177a11545bb46df873a1b7a414c54f1d02186a3f6c5572245076e122893319e501965658cf28097392c015c2491d1d00060008e11007e08bc47180011c2208bc4808e4b005630c492d8e33048a076a015c0011c2208bc01f83d1005638cc4808e4b048a3614679402b80ca15fc0ec9163037a3c9c679804b1d265084600802b0f3a1ce433880688003240472585c707a208344a98c3124b638cc0e4925b1c662404725820d0b8e151c74d86410bce1fb43f887710ed220a4000851292a7151c1e887130ede1cbc3a285e6928308742ea9134926f2404725874d1202392c499cdbf117a240e1218e8e9203175444648fb878a3d92478c25319e63c94a3845498ada30c41e883ef1d363a4ca10863f0a92341460048e38386069246fc1b111be1a4a458c8df0202023445848df80823612458ce9b1d4a3a4c330839f0f3a448439c80271aa506c661881b11d2500c60f38dd3043a15942b38ea91d2600c478c8d52911b08848dc4889806a3c4a42ecf710a01216e12a8e8e8d27094c67941db8d2633ca02ac03900aa076c03c41b1a84230049d981b090b3041c6df483980b61c72396c0bf045e081c054c0a91d351b7e1ea8032875f1cb406ec43b01b90ad629481bc837f1b7c4a041b18c764802054ce1118622f245e688391d26010405481c322fa071c0e881b1075e0eac7198e7b128e15e40df8f53056a4d8a054c0410a9e30c4014861b0eda1dbc39b872f0f0a216442d85290ab2158c7508ea90746190438d80a900d238cc73d804b0bd206f242dc041186245147a1839b095a01a4025804d009e33cc7198f711f8a16d242cc0e90876111499d87c78f8e179a41cce110a9e30c45e48bcd073e0f5433080330f36070c8be81c703a21fcc7198e7b253e15e475381bf0ca24acc0de82ab00c23c248054597a81e48542cb482783923364916945e903f158411892e49023087488747c78b8e392a396c7c7087224da042c087010a1cb472547c99d3603c41ec87c7928210fc49947b18abe45123d6c10d1b7d1e961268ea68f2b092c725478b81e23a6a3b1c2751eaa0d54a3689048eb73a4c3308e9a8eab392c0f381df048238cc695874d848a33ca3a2c6411d351cb67928cf28de722f46df467795ce2bdc1b68ada8ce303bc74d465984a63a9a32bd4211d41192e27b93308c93346458a8435164518b621a893e8bd3070c0f981f103ca07747508c311c2238cc2a590a9245a33622f2c8e71366019c4bc45a592c6019c4ad451f9d4e33cc1268e4a8a0b3ce46a94503917a33ca280c24d19e513b61058cb089d7192c2c78904895313b49f044699cf63844a3681d124b630c20acc15916821bcc596415982b22a7c2ef8a9a88bb3154637845518f1102e29685390c0d056e2758d430f921f0c3ad881902b613049c244058782184c21185030f4a1ec4412945b080904c62788130879f04849689358871b008c6dc437d9b721e2c6b841fd840e09ca0d7cca11bf2086473b41598bc21794594413d961607f209dd0d3024902560ac813d071a04ec205809506fa20f44d487e112d60cbc34d82d3095e4d444fe84f10d9a06bc10389810342380c86c81a686fb056409e838d0276102c04a831d13fa13c436689a90fc225ac1be812f22661d348e18813197e3f5c7e389f886fb1f844b5831d13fa1b3425783cf035f35fc1be81af13f10f3e25787e112d60cbc10389810e9606841968e1286fb17849d6415982b204ec1c6813d13521f844b5832f063a0df20acc38d027a05643f0813b081627ec4fe885d12d50ee629694ba827f20046df413d812a081c09f80bf027623c4052838d0a0a04ec09f89d9071a102c04a89fd0d9a0f3c4fd88f123e220743d6850113ca179427780a5027a0ee49d1836b13f20f848e7862c879f23c436691f1103a1eb428089e50f8e204c7eb80a5222a41e4308812f23e220743ac85e509de04f49d1815306d60f8408d862d22e212b42638468827f04ec478838d0816025409f815f031226a41e789fb05a6117460189fc88bb26a4169869b0282116c44686631f1a04ba1e7c8f102be062422e89fd063a36fa09fc13b12d604fc09d8d3c827f04ec4b5813f012a23c4052838d08160f3c4fe84a9025e047c544874c895304ec4b5813f112a13e4257844b0a1a216442d838d012a490419889e309522fc40ac813905a632fc6f844a993fa081c4fc81fd0bc236ac7524159827626a209fc095027623c4052838d13f604fc884812e827f04ec47889fb027e27f427e838d02b20c7436d833124323fa47e784890cee48f20acc44b027623c44fd813f13fa102c04a838d02b213f447886db1faa490482e905913f203143a289e482b30c7422584fd0db63f54920833120b227e44f28649139612b441c8f8a827f102c04a80a502760e34334840d103a1f1c83c812f0cd2103440e875910261ebc36684f10d1e216442d815902a604fc25f811b1f16272c25489f913522fc482e89e5018a524a1c6c13b071912861e28aab20b10de6196910b299904ee2058095027612841bc86571fa2169410380bf1b5e32c428f812f024a047c2f4451f86b6147a32bc14121a61e54097445d8cd2116a1bcc45d06f1141618e8cb088bb141422e45e9840e36bc05f8c608a0b081c25594a3292a0c7446f80a51dde20421bcc379025e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22408081f5186207a40098ea5038609744c69177224222c4020856e8eb738cc39ec9370cb1089e0468227238d1cd672292971951186e19789aa8b6f186c916871a8b2b08bc8e3456f93e227d4522839f0cc2378c013456b802624aa02bc05300ad071e01c93348357081c05c40ab925e019c5704065899631a2018c0651d4a38cc65880ab006206ac2b58e11038e097c4ba8f2714b202b42b785e107ee29f22b7ccb104be25d405683f714f5071e752856b1c2203a40098a6b14d215bc103821d1c96021c1228cf3020a30c474d8025038e0f6495587348adf263452c85e114dd15ae0098219005a517c4ba876d04be1cdc5358a69038e30c4082832999e60bee39f8e9a838f03a40278069087e3a6a0d5c031015601946588e331d4a1d6c01881ab015601946588e331d4a2f24708821912ea090413a8763120a3a3c1ae8e7b04a23a9c12785d5053a0a6c141883d19e60624a528ea91aa639ac257816d0c5e18cc19491da806302ac009806519623a94018826304d6263410c80ad1c221f6453240318c7206ac35480ab002601946588e331d4a15ac70881c7158e3a842b785470b2a1f9c3e6879700620bec48340318a8e029405380310f8d15ae31c86a90026086450c89751d4209842d68a69120e3a6c2208a62835702ac0098065196238cc75281ab0ad61dc439e8a6b0b6e30c4552878b8e8a3a8239eccb11d4a097c4ba82131206392a2dbc02501d2004c5358a6914da16dc36787350e7a1e5c1b08e931e4e081c10e8e4b010e1e1e05784391d351dc66588e331d4a1d6e3ad821d1c9609d456089048eb725d479380a5015a243c48585e10e9a41a4489456b835602ac0098065196238cc7528e110432517c4ba876d0e6e15ac074825f14da16dc54486cf809e256a2dbc01307364e647ce456b9c6602ac0328cb11d4a384410c897528be1d9c3b8876d0f3606ac2b58c3104ea1d8c4828e8f049e33cc74d83d919fa449c5418a788ad738442a78e33009e1e1c289856b1d4216dc2ac875a835702ac009806519623a940d58e110d9e098c135898d1e4e02b41fb8a648d9f3a940328cb1015606ac70886cf038e2b1c55980391cf64cd494341c78c7232c47198ea5186200940e38ea10a8e1e2c13089751e4e0294a10916c8f17004c3c58906838f32c40e38e9b008e03c474983f717f51b3e0098a6d1222098486641c78026156c74d81a901e2098448341ab8c72004c10c945f0a9e25d43b7826304c21cbc5348a6d120e029c77185eb0d9e416a055ce33015606ac0e38c31157e1eb444881c718622aac10e8e4b1b7e09d4560c24310012afe71981ab038e30c4a3687ad1565276608a90c0838f071c0e781cb1c223a8473d855b1b7e22440838cf304a63a9c4a08aca912336fc379c35d04e906ae0328e33157e06ac61887ad157e527c17dc26129a106ae0098cb11d4a073c0e58ea11cf6194474d8ea701e20f641298cf31b7e0d74083892703560fda055ce3301560bec7198abf0de630c43d68abf15ee38ca379c197039e3a84328855b11223a9c93182530de633ca055ce3301560bee17d89d915131eb461849d9838e073c7088ea113b23a9c6df81070d250bee71982fb186209d45448aa51d4207343954aa58ab627645614a89951209d217dc1cb159102ae0098065196238cc7528abf158203a4131826b131a3c9c05680ab1d260fdc2a68ae713c22bac55282fb1862043422b8fcb145d0bee34784e50c72073c0e58ea124f219441cf82fb1d4d2b0655f8e33158230c457bcac71d420734564cab31cf52b1e328855b1587374ca384ac18026073c0e58e7b1d3603c46df835d125a24c449484a71f661f6a55fce331c2251b40e381c918623a843288ea704a633cc0828ab39b7e0d740c74aaba5ca4aa42b286c095372ffc63580f11b6915f68d486331f06443c2be4903834e069429591d68e9b13248a0406580ca1d344808e331d4e2a6c11082708e9b240c7198e4b02021d3254bc01315fd240e0328e331c9609c411787631205019603289011c663a9c54b8a9b82021a4a54bc9011d4e3a940468221238e02e47088041006a3a4c61881c7009e3a6c15988b119e51b7e1a882d32419019636f822f007e36140328e328dbf51c43288ea51c66392c7088ea11d3608340e480010dbe25d41228e9304c649746794a898dc651b2530c05f1dbd293e82b92a2949712d40404a4992024caa2e9c5d30afe458c95181bd066e1a8c030872109aa174492645d38ae618cc3178b110ba6441c79f4a459a5e348c1068d4c8afb15f420b456788862afa0d5c567008e06ac12e81ac9447409ca4c49f793ee288c73a81c51c1127d64fa8e908c6f15fc92d85d50ca2070c51f92a3037a0ac4155905723de3d9431b4a0d941a3a72521cc0b185a083460c4a23944627da4f8c9f11d2d28fe51f8e091816075c6fc4a3f947e07440e98c2a947f39d40ea8c24944707340e48df8943315bc2a58595245a38aa508ccef189a086466e41b9837206ec00792be941b38241068e4693ef38c46ef81d31c5927d6702820d1c8527c6722820d1c0d103e255840e8f3f4d343cf86368b4b031c2d249ef801e001c03f49e59e6640c479849e38cea3e324ecc55b1e79272e28690648a33415c28c49a78ae6156c2dd499780724b02345c68b13071214777497b8d7e25ae34d82d892d3) (ReplayFast.packedGroup 6 0x6fc4a743298afe3d2c95142fb99c6082c66e41d783ae2f8a167c42508762bba15acb1716362ca420f8b3285632c3c32441f9a482136a0f1c081269e12d401d83b283af30641058c0a828b04cc0a241b18b9e06c203dc00f00f506c636d8f06815300e416740358aba50e2018cdc518d500ae01b8968800300c40008f2f1c220004018802b006a15fc054825904ce14647c140a99d4a000401a8901196200c42bf81e11d42070c0548f830bd20ca201ac03103c23a840e180011d4a3a9c2e0863b006a0ad412c8265036100d601881e11d423a94753863b0b82077c61881c30002004c0548aff006a32c410c8ee31c9226341e8839b04b61f2201acea70c76004c1108035235204046798e9b0832100c57840a98386004c134825d006a01844c6402b80620004009802b24b6458c2e189010b8a30c467982631962098431b80eb120d00ae01880011c223a9475385c1005617ac15880a91d4218ec0eb8a8b0c3a29fc0f18cb104323b8c4ba80a704be243a0f1c221111e46a420c41d784c209ac4ba81b1806a0182054c03100023a945e68bc91ee24acc67980a90af214ac44682fb196102a613081b112ea018610c8cb080573a9c01880131d4a00ac030863b0c2a3a845389057256501860098a6b0caa3a9c0098f71252a33cc0308e9b0836100c533402b806238442818e7b1d4e00ac8be86550f5a09d2015cf7103c6216c67940018002075c31c8ea5179a2f2401881d90e5a1e2a000c1d71d4a00c400081e10f1500067258ea51c22083401880a9005625d4482824104be20043ca8ea70afe07e40de8ea100023b12158ce110a8e00c2054ce4b1d4a384410681d70c72004c018898d048200ac53482b11d4e496c13a80b7015100ae72580310a023a9c8b18469005633ca280ce4b1d4a075c01882b18c76217475041d78062075c0ec81d705623a9472585c70062384410682b58386077c12c826504ce30c448b882907a23faa0ebc5d30562392c7528bcd179200c415a85010afe496c8b181bd18621cb467980051d4215bc0d2825f045e32c4075890f03ae0924a26456f840e084c658800122e914060188ea51c960ac42e982b51d4e140439586e303af2f345e48e7b0ade097c3968ea103ae265c618472d8ab61a4e2bc92b28adf39ec5cd8ea103ae30c49728aab0aca4a1c55045019d4e3a947258207042632c401f8d850a010ad62e3826104d63c9c5cd856f056a3a4c7508c3119624fc42a6821307b61e622e9ce4b1d4a384410682b100621cb4753925b22c61cf434985d322f91a4e1588e4b1d4a3844106872d1d4e00c492d873d1862171c4ba8a851052090412f86928e7b194413087e48e5b3a9410680310a8e1cae4ba8729920a186e12588008a8f1cac281c1d103a6140a158c031056207641588ea51c96171c00980311c2208344c6824103c2077c12e825b1d4230c457f89530e59140e750929b18610ac630d8e4b0062140c2bf925b22c606f40dd8cf300c2017c2a38e7b00570ac401545479862004c5e68bc90e7a29ac2a387288e7b30c400986511d423a6c0eb80ef0746241c53182632121140e2818e4a8e53075c75045039d4e36fc125824d0a063a3a30dcea51c96171c00980311c2208344c682410c3615fc39490570375186e0098e4b1d4a3844106898d0482186c01847299c22004c5e68bc90afe496c0de81bb18621ca48be8651162215e2394c98d14d620a413183d11d891a4e1e8872c8c373a9c1268cf302023dc432a82748bd7293c99545e9a0ae05722bcc579252a018453045c58afe293c7c145c38afe500a2b8c5290a564ac40de456f83b24b94294929c8a8f156c76f42cfa16636b215ac5952572003c15a41f983c23dc432885d283b7252430e8954836307841359295013f001480f406b840e0812018c06b1c663a94018809f1d42064c72587450386096413280351962099c0d88e1103b620447538251027d076e679824f0c363a3a0d8c219104e2a7c48b84411d3500d62a38f87017e3c4c75383d1008200d40d841939c66050e121813e813f01ac01882591c663a940e181e903ea3844618854f03b6392c04f8cb104320bec679910f0ae23a9a04fc04f1f0e3a9c458869280d73a9404f8ea11c66004c01881c3028632c403581e703e2384473d8219131a097412d874528be1dbc39782190a8e286454b856b0d56029c77185eb0b863e9a035ce33013e3a8475280311862070c0358e9a8287027c75080131d4a00c40a1810903ce00d47898e111c9608344c68755000251c20a1ce33028608bc01f8d850e79050e7508e331c2207e43a281430326392c48082211d4e094c679810104e5064e6188013041a171c122898d0bd2254c679825b24ba50820a1c547038609a412e80bf07a2000446f8ea6813f00c404f86a91d4a070c0f481f30ade384473d8cb128be1dac3c18013059d027e719819300263a945e38bcb0062070c0f481f51c2230c4027856f19620864a2f898d0eda097412d8737013e3a6c07887bd087e24a204fd45f0ece0864014801311422a5c583856b09ca129c05380f1013e0ab441487290fa217142e18143098515be719856f0c721cf4080875b1c960884139475b9c6624cc39ec73d19e515be04e8e33006207d4618804f00263a943ad8cf3020215bc54b856b0e5a139449b947f1a8a10bc9328af08adf)) (q (ReplayFast.packedGroup 6 0x108450289db081a1d840968d16884343843e9875302721434225869b06620b4c16084af1f0a0cec193819902921a7c23c903d13220c6c3da867d0b5242ba03ac69b066204e416982c103320cec82e814901be143447b88f9105a0c5c3668075025e12bc34f861f11d623cc93788550325102609c83350a1a12bc169869b1afe0ce631b82c083831a3c3568299204505ee80986150b161624368911282f3385c7a2888281bf037c0098409133d04b61b5881681bf09ac2048179067252940bf8ab502f604b406f922b0c220c2406289ab135e26b44d289a3062e15220bdc40902f20ce4a52817f24462ad4286817b029204b47708489091e07042108376838313e478681c12479109e213842d1325109e4f3843f138d10864d5842d134910267c0817886ef04bc15a859d23450c26184843908410c264ed842d13a905e6204873b081205e42728013108e21244e1905d1f96031406880d501b2040c07f89b70c3a0c2423d89b5084e26cc27389c1279a0ddc1ba8021024a09ec86e44e780261b3403a905b1372139c4df440984d605e215ac4e50a1e04bc80482b5238105e60bc873b002605e44de89c30c2a139482e80c501b21e6c4db417997d605fc27281490662097c3f080df243205e406280d10f320c1420447a5862e282a3cdc42d08f510264d7898b135626c44d285e10c2a10223cccd9120211e5e4e9913313a11e5621c88548f17331465286ab19951e269438e7a8f0f029418c81528f07032c21784e5014a51fa3b8c99908f2281a203c4231b05076e31c81da856b114c20342b185620ad22b3c0e90acd103e279840e8edf3a3404f476d866e4c9a186c12f06191dae34a89e28ecf0cdc8404763866e213a3aec3ef0f611d6e19b8fee8eab25d4133898c8d8b142436243458a560d12184c4e106111d1e0e7916c87c312ec1f046e58dca1eea02ec49100b9108621089e68e8b16cc511473d89ca02942228ab88e6326bc23c88e48e5b004c44f472b885e2b92394cc9b043237ba36ec01314651a3697187da8ce3062c6e04659954611e44ac46498eba287a1dec19b238a0ef2321c4e3119d18de22584af215d18c62f080ad087244e230dc4af0d7d17ae2f086428bd3110421d8ad68ba7383c84645c582be52a223cc4f108f10f8e2788fab07c61f4a2e1c4ad0d1915e61ad8ddc82f703647f3849702f5102621684088adf008c6ec4479a24a1f4c3a98fc123690cde2b783371f6215bc18e90d308f215be19b8013273d15269848731241d12fe24a84870e8d0f7e3e284bf07bd151e82e8fc28a33046c2358f388a03114c0098f3889533474a638ddc869305041a4912d299911a60098b0c8827004c5794403802628da1bcd0d511c90cde2878329860a0252186c01314610ade0098a2c84e71f041fb424f8a5648ca0edc87d1ecd04f6225813c8383461431841938bbe12a2059c3c901660c320abc83f02ad05761bc89b68123024420d4143925a2b7c21b8aea8123106424284c70a39021647a8067139d00ce7598e15041a393a012c78914ed000600080250096216413a4001804a012c1378c311d3600cc75083a319e619c402680250002081c1188e1122fa1c4c953854880670094025826f000215546798bcd1792088c725869311b9009601280e90096527a012c04b1862004c00081431e4a392c01281e103b23a84708802902ba24ac4948273040e08dc3898cb10eda02143a08786804b00040a18f251c6651c474d8c31009e050c0e1804b002600040198ea107462164495892904e610e410382371962021401280af2712256a019c0010b923c9472581c300262f242aa81e90ae63dbc7088631082610440ae8833125620c44948273206e1b7421f8439040e1c8401980911d250576009825b020213b44c64143809630c40098cf3028638cc0f08ea102ba3a9c74d863f0746100c56e8ef515e105760a18e3303b238440ee8e7b19e60004234815d1c960a74124829b05063aa47478d531cd60adc8ed415d844614620a1ccf30cb233cc0258001048a392c11189010afa09cc08788030315012e61880010286012c135864f04ce194c1308ea71d363a841d1819312ea057479285011c9638441058547196105767538cf301de100c0ae41938002012c329826104ce49cc8be415d92123bd4486404b82862f345e4800102ba064c725804b22c63dc42808ea71c2245f40e0872904e10706080825f1962082c4ba404b80022f245e6814302ba064c0258e4a8327173c111857124ea181c27e81b0809733cc3d2815d028600042e485c50652012a0aec1430002064c7928e4b02ba3a9c30d8dbe82bb00040ae8469066e41820c9cc3119e619c4679814303c23a8412c826503263a9c1268e4b23524cac74d84190c7e076a0c9ccf30286078412c8265000217242bf84690c621464725856f11f60924a2781c08287000471981430c9e093a0a1ce330326050a127c8f11d4d050e000824f1e4a050c725424f800233cc122824f1c9620041158223021e09c22a4c0010f7a01a46588029047a38422a3c549017d064e2a380011e4a064c72545479c6633cc12c8547049e09147478e4b066615f22b7ce9b1862000439980bf0abe32c474983b711ad151e32c8cf28a0715543998573270e32f2280c1d9096b08c493943378b9215fc317833702b911a62e48f76883f) (ReplayFast.packedGroup 6 0xcc451241fb83f640a416890d3135107ee168845903f60b4416b82c504ba26b424f84a704a9127e4d68669135d09569b087d10faa1f5c78f87cb0ffa26b44d588c304aa26ba23dcd1b1b7a054463c41fb85a207ec22cc05512bd108691f8f49247907ee81484fb0db652b406182d105ae0b14802866303f6129c4d641fba6c21f443ea81fb0f9646944d8441d9b7e4ca468e4015802a1072208c27d26410ad615a831b04be0ccc1e9c50f00aa514a15ac2b50a1e015412f81890636515219cc69b06710e6618c845a86ef19645a4436b9f16274a1a9c0751b7d0c9e92593388623202c4c242b59f1e26c2151c3f304560fd20c9c7950325095e6b682851add03ce25780f2838300447674155825e055408f80550a1e07020aac26b02a907ee0fd8ad282ab055409782571dba1f4415180c3239228248d08a00854705540978edd0fa6166c15a415584ae04bc24f811f1f7a437c0aa8fb7060a370c151809d0cc60c4409289af1a8e401438280751a520b5c1a9852724750c4612b812f1f7a0c4c16983112532300a188c12f04ae3ef476e90df1f621f443d291a11405095e0978257023e01547db866d12dd095e135831104ae0c7441e831300aa097c50b431184ae0c7428782d318064a6408683130001095e7d8812f04ae015452b4257825e127c02a83d284ab43d48c980c5019e095437490a1134a1e344d141fba34226aa0e0c125031234720bdc29d1a1505e61ab86e282a749ec6d340f9a62e164203acfff1a3901560098055133e015406f850f229d017643a84fb0be60e642a1405b80b61f8c94a866e80ab017419880550dc2037c03a80f9117637844d591fd0e46200c97b862700221c7207cc0df00aa017447280f90fb61f4c3a98ab509ca0c6c4c58e170982416c4d740f981be015419894a500ba01d44728ab50dc205245038a0121be04bc8fe8723064e189c4cc88ef0636324203ac14900ba01543708331294a2ad406f863900ea449422287d31f820ddc07c88bb02a605c40bc817b062e26ba0bdc9af2612268a0bcca07237e27720b8c44b02e1054e477865c81f30c6c398898a80eb01d402ed05700ab01744d880f900ba01541988153063a052436d82ff0a1a05e44d687db0fa6166c83c812f09f643b48d494ad135505e63739125088a1f443e987d50fae3f5c2cd87cb0ffa26b42539079025e43b48d482070c2a210c420911302f613040538a9912fe3eea07cc05d00e9036e6d78cb080bb0cc40a48153063a1b6c17f805501be143482e80c500ba28243ed87d10fa61ebc2cd9079025e112c27d90ed077e23e48d494ad140a34b490589ed20b2278202ec05d066205240a9831d0db60bfc82e80c500aa143427280db0fb61f4c2cd9079025e112c27d90ed235252b407c831113ce416490589da81f30cc40a48153063a1b6c17f850d00aa4174062805d01b61f6c3e9859b20f204bc87691a9040e1f5c3fe87dd0e9e1f447eb878103f61b9c22286152026444c1ee87492416095c07c858b0da6013c25140db863a1b6c17f81fb01b628047ea836a81b7139489284450c2a1f443ee87d728fe1e043a787fd014a095c07c90131332073c12c898480bb0cc40a9831d02921b6c17e827b20ba0bfc925805501be139447a87db0fa21f4c3ea859b0f9641e4097850d21da176427d844b094e20b404980c51e0e0174a5688f30c2a214c47680db20b21044010926f1d3225fc0e08d5d11d20114860949682a7054c4d8815300aa26bc82f89ac82a701540a480df20ba03140a988f90f4a282c50490df0fb6416c334812f0fa21f4c26084bd0d963b4c22587af1532046c4f084f91f1641644e9949313d9054e02a8153140e1f6c3e9859b056a1f6c3eb87fd0fa23f5c434886501be23dc82e80c50292139418889eb0842280c5f881788843129c433886311ee1114905873d02f5054e86f812f01be015482f88f510be218418b905d018a0524272815314020c444f48bf106d7482c4ee432790be21842e9878313ba2fc44f441538ee2111418d8e9a80ab0cc40a4801300aa0c749f686db025e049417f883d023e0c4c7db8d1d0cc60a8c1d48a8f0e0a34a46878a5a80ab01544d78055062e0c9c86f812f084226ac0a4826102a621ac436899d0ba61e0c4f08bf113d9054e86f812f062e0cc44c586cd0292037c2e980a5134653241b58663081a190c40e84a51fe21d648708153085e046c7c5884b17e2271a1b5c4af09f20dac00e923c884344943e98fc10fa21ebc3d5847908960cc40a480df09ca108443589e109f20dac33186f1097a1b2c4f993c088430cc406f840d0cc6262c18d924b13460dae257844b029213e444a94c9247a04cc36288ee864f015403a412d895e1dac6328bbe80eb037c472405586620524286813920ba0b4c34d80c5067606641608075025a21a402a84af0d3e05e690589de80ab01d4096869b066204e416982c1025e049424f811f1f6e198c02a8a03197e41146fd879710de261c0338bf480ab04bc24f84e5023e3f2c76e87d30b3611641b587d70ffa1f743a787531f6e198c0928075025a282c34d833102720b4c160905d018a037c009844502f20ea418d87ef01f2404c02a85870742315c3cb412d866204e482e850d062e437c097861f0a1a0b4c19d8139064e12bc198819902921a6c160869f01be49bc87087d31f82))) (q (q (ReplayFast.packedGroup 6 0x259a050c3190282138c27f86cd08b604c49e793a30c860284409881d08e211d42528fd71fe2130c89590e108020d8c3dc844681e7178418c832f236603cc27c8193147a18c4056843907c1064e18c819312c9095618c8141065e46cc27184ff140a1b349d189db09f203cc331840d0262190c409809d08e2129426182551399097e7eb86cd2256130c308907a84b30c247c5842684ab0efc428400f84be003a0fdc66d151904fe50287a3131104d691e923f026a0af207cd1a10f7d037606e83af126a18b44a740758d32476202ed0d30ecd003e02e800f21120174007813f065e176433c807504b21044130869b0db63ec407c832104aa490409c905d05fe0b0441c820104464c649458583150222ca09fc00f0db6017407c8321059613dc45990050ce60d5409f405d801e0c8415a805d09ee0cbc45985d921a609f202ec25500ba057c15d4199a002490a02ec2b504aa0c6c007904b13fe09844fc861504b21b6c19a832102920bfc10080750676417413089f9033204e42f9934b0b1e07ec097805d0d4a0b04a1b857f1d0d0c6e02a8254856b03e415a82cb0306289c07c818311fa003c27b80c3287a521ca1d8a2b135628842ee8615014e10f432387f90ff63f5c3d4916f22250b2e12a805513510aee4fd805512dd0ad600780c3056a50f4a4389ab11ca268c59589b0856b057c12ac18901f104fe1118be881f3003c09f912f00ea003c190813f1f5a0d7c15a80f904a90ad60078161027f003c19082b500ea1804007907d027e26a215ac2b5001e01d460142b581f201d4007826106421b6c15a84f714261c244828259010216f42df82310c3d0ad609f80f9144904fe02a80f9001e098419082b5027e2944253868f02aa1f6c27d87d50f961b6c4d5832f120a0b2c43f86b11472198c2568420827f0ad409f80f912de111430a940b0fae1ff41ee8904856b03e40078261056a294c82589aa856b04fc07c800f088a0ad48258a5502aa44943ea87d70f961ff427d83210636241215ac0f9001e0ad40618a54856b03e40078261064228ac48282590b1e34ec6ea413f801e0c8403a835f01f2128c19888fc81f30ce400782bb01f24fb409f82b500ea0c847d6835f064a09843fb912f13562cc455b413f864201d41af93ed064a3eb4130813f16862cc43fb8b2e827f04bc1af8325027e370c6d94339801e03e47d68339225e247219cc00f01f205869f6815481f3128c03a800f04c203e427b8a13120a09642de8081287608c430f89ab0b1e174a07cc2611356241407c82bb001e0ce4569816115990ce60a0833923be291c5684339864211140aa87db09f61f543eb87cb0ffa0c6e27585dd23aa3bb207cc075001e098418d84f71426241412c85bd010250ec118861f01f226aa18dc26113560aec490891d0d1a248a15dc0c3001d037606e8567163610dc594400f84b2003a15acac5025d072e2d193e480e72f745e884551701016e039933e801f003c4c3805b03960ce402a800f1301031e27c80f280b725dc007c31b00b6003c19782bb056a060c2878075018e12cc3a8849f012a39fc2c840c780b6003c13082bb018e0ad40c1850f093e0d044b88a07140605043478a468683016c00781cb8a1e0aec2a440c780b6003c15d850f0b15003e15a805b0306003c7d882610681003e15a805b030609841a082b500ea016c1aa82610306003c2c088e51f5e1a84995895f135a26ac063858f097e189c32c81cb03a238ec8128de48cb3305c62081c5204a304a313c08126e63bf44628d00897f3ebc6748e8926e616f425f8724868326bc472895f110226c202dc07506820ce402d833900aa2b3c19c83411f6218da1a0c33900aa189c5a2807500aa2b341a085488c4f0ce402a862713f918de02a85488c4f0ce403a805526960c5c73d4161818e11140b0433983120ad202dc33502721a6c160850d0672516402d905c8c3f387c74481d118810ad615a84a3865e0c6c2514601866a0d7a2edccbf26d90ad62ed8075056a098419b89b1135623944d78b271b52257a2edc0750eda0ad603a831b1b5226bc4d48075056a257a0b0c32d02c1128e03a835e801f0c6c19986e1001d116609284a88443105c20c83951f0507ee4fd86af13f101d6130845900ea0d7419785d9290e241418d86db05a607ec110844b09f619fca1d927504620be417f82ab099a176c1a9cd89094607246be4221865e176436d831b04fa1c2491d8221024a0d4a13ec60104461a1c13e82f88be701544c0407588b20d442ec831b0db65204111835d0bb21b6c061831b0e123df427d923b23b608840aa80750129176618d9005129a1c1224fc7a50129116622c8d69093d174e0428c068b3b12c44a3459b8a1e152222cc459093e0aec197850f06ba02543d293970b21162e2c580948b230c5c4b8458b862e23da25ec4bd124511661ae84588b13311461c845517e9116624f90e308b111ee4ab847a8a4f40dc89844e78a5a09fa25ec32d11f9127e25e849f0a4d12f602a849f0a4e12f4169849f135e26c47c7895e897b127c18d825f09ce12f22a4c317012912f625e8a0689cf139c293c095062e27f2273c4e712e2417c4b944e78fb61f4425e8a0b1fda23da25ec3170dc50f3e01b83ce864f0554543400f8036003c0038017064d127e82b849e89470d746ea449f9f6211660fd82de84ab) (ReplayFast.packedGroup 6 0x14fc00a86810673003c4438ecc81470054452889d1132028c451415b82b60f4429f80150a5e0cd434083650a763ae476183d51d9a183400792ce82b7000c0669159223a0f441b2852f10460f94695864d11a903360ad80cd0672004c8e4889c8673005400988a482b7033439641558a7e005429783350d02230476640cd801e0b4c19a815511a60c6400a88cd019a04bc29f852f0d02003400f8129035a41e408f87c31a4e056c40c82190ddd0cd600a833500260ce4466815511490ce6009833506720cec1a0872d10e622a43ed81410fa23c7c9a180c522390d0619c833b10ae09ac455433589ee0cd419cc341001e006c29d831d0db60ce21a0c055246e1cb219dc0c300261eca19cc2050662368219ac8570aa20c42190c3db13ad0c6e07f911c802b0c4400a853b0a6e45647d8862e802b004c38680150623004c4244015801e003429781ad00290c0e198923a802b0c0c29d800f0036081429780150c0e0c4200acfb10606005429d800f003608141b4844d0a5e0c448bf86088623003c006801b01720c4416943038a76003c00d8205001a02e4169852f0606099c0d4831185ea0c261ad81728607193c8ac42f58a76006c1028241848231fc16942eda84635f2169c2ed205e0bd4009898d06064fb416983a9225d0b4e1698013131a055454943038a92266a169c01305a60bd617682f51336152417a830321a6004c4cd83a90d0a2a746ee430385da2a5217ac2ed0dce263c4ca42ed80262634012898a85a7438c86983a882d33ba40b442cba7b20b2c71082111bdd0b2e10482171cb90ad66738ced0d5633c213ec01315cd098616082e5057d067e0cf8c3e84ab015404a42498dda4c320bdd2b5173d05e65cf92ad16dd05860b08c490436337a0b0c217042a313a098c131042e085463a413198c6086c6bc40bf82f6344a050c215041e37ba012d0630142099405f832f004a0c74007928924e63bb4481923a817f003c0b08975017e028416982c5004a1b6c135831d065e0d0c0bc83a909f604c438341799afa36fc20e8289079e369c15591f282c302fc1898178817f009436d80a104d60c74007850f017e300c12a815509f60c4c383897527fa04c6331826113321f543e58130817f0584012c0a104ca0094050826b001e266c28780bf24e6240c18982550add02fe01280a10fc20cbc287826b001e266c18982551b8235f40d08a148143418c1978025001e0d0c287815500aa112c0508189017e266c18e86db09f61c246018b9104ce194c93981b10eaa0be41558352817f0154287818901420554225800f04920c7436d8fd509f61c2405f8b9104ce49cc0d88030849301542878189223e01542878189004a0c14a138a0b065a25c209fc3db06e504c625391a5027d028600780a105a209c2050c32f07a60d5c0078025063a266c02a850f031205541978db304e202842438489095e0ff45fb834b03b215bc6be924504b1028618e832f001e0284a35913f026102865c88db3063a003c6be8c9905060a7478d8da70af244841758463027a064a042c0a518c500960aa802520c6021402a80a0810b01540424135812646a42eb84da810b02141338135063205e209ac08504d604d20b8c2f5235230d209ad063004a003c2878135017e062463d894520be250a09ac50f031213e4012832f0dce003c0b8848909321d2c09a9353082219ac9228f1b224208140b94171810a1b9c0128319065e0d7c1978bf709f2112ca138b9102e24d5415c866b1f0a3efa0b8c2e905d60bb46cd856f02e20924125864f01c6341a042c055010909863ed89988263434412f84c9099604c42368f1b109a3b6408a90ce82634d4c98e91eb23ae0c0a042c08504ca04c212fd0d119a104c6012813120c60282098c131063202142878255821a0d6c0004131863205e41978085004a003c1af8db304aa121c24484ad069604c42b792731af909563a586e71b6635f4098825f1ff6234412a425f8c1615bc0c9808d111a3f7406093530b8509565c8844b09f251dc09e84db235215ba098c5bd1baa074c18840c7801e09c2018cdc5250a00c2042d063004a0214050c00f0262286c82f8a1c810b00942878189001e0c641978dbf010a12b406382d11b6602846be90d103b2518ca35922904a9031e28781890632003c3a58d7d014205e46d940a1853a0a6c06340858a1e062400780a1010a0b446d9829d053e0a1c6be8d1d1b4e045442640858102301c33480851309096614e8ddc818f0c6476987d30fb60ddc9e7881d0eb20f0c3c388fe8143028426086cd06ee031c7d54255a0560b020c9cd7d1bb2086463d40f3853a35f2063c7d307c63f048c5895481430c643218fa7094a2c7c23c8938804b031c204800f20c60094098895c804b1a6c16980c71f1a198c00784af1afe4a24831850f014209ac65f82d3031236cc6be85db03a2009448a40a1863232fc31c86cd279e204c7eb864308ea129489589630c320282063c0552366003c0798131018e0952098cf8f1339031e8d980f302820cbc27183190bc218c4098918b27c2198c06389e08263050427184ff1026207478f8ff10eb24d8428890e1078611dc23884750236058c12c80c504be0dac4f040f392da003c4ae91b3095e138c2f080f30cc6462c40e881b1fe21ff4288897312c6185432385eb0dd210b42c389651e5a)) (q (ReplayFast.packedGroup 6 0x18661038df48c2b081c78c460d840e4062305c2072729182636482d28c0f081c7bc4605840e452a301c2071eb518061038d848bfb081c3994525840e14922fdc207251117de10391a68be750ec16945eb840e50522f1c2072351178610391ea8bb71d8c16945d9a6fe0b4a2ebc2072679174e10393668b87081c8fa45bf840e4d922c8c20725f5162e1038b9a8b0f081c95d4583840e443a2bfc2071e4515e610391768aeb081c9394567840e47b22a1c2071ed515061038f868a7f081c793436f840e0dba29ec2071e6d14ee1038ed8846308c416941ad840e06b211ac23505a508b611682d2847308e4169431f863e0b4a117c22f05a508ce11982d2846f08dc1694225844a0b4a10ec21d05a5088e11182d284030804169421f843e0b4a0d3c207034d06a610381a8834b081c0d2426d840e09b2137c20704dd09c6103827084c7098c169425d84ba0b4a29bc5fd05a514c6103860a8a5f081c30640c1840e0302296c2070c0d0c8e103832284b7096c16941ff83fe0b4a294c60305a5149e0068511a90e0b4a001c00305a502de05b82d289ff448461e926d09f2022a05cca97001e0b4c4d590570019006e00d8a96813f027c05c846f011a0bfa276c10920fd13ae056897c89c73b44630845519951086007831d14b10f76793927325020f7218ac41d13fe103420e89fd001e0b4c2108813062910867eb8f6913f10c564fe831513f1103620e840d149a1f84567440d801e1034169419988420052001c0030331130e0018526877b000c1de412d800604b2250c0030941130600189ca868f000c1a344bf80061f0225bc0032159129e00190fa894b000c80344a380061e4a038c00300e11226001916688f3000c2fb44718006203a237c0031e9911b6001919488bf000c800445b80063e8a226c0031e1d111e00185428043000c01044218842009482f89ae886309ac217c35701e5109e98093d3041a1ca2210c421083a2d1c0128ad48843003c169840d004a26c220fcc290c7e30aa20ec00f05a60c4ca51812f030a0cdc092811f1a29103618c8094881314c49c04401880238741048e588803085c1088dea87c70c6458e43e19d2a086c65c43dd8e9a4bea1eac00f237109ce001827287a7085c10d8c8087a33c8c12042c792ee0b1c4cf43cf8a7214b400786d70c190f0e0098a2e877f2b6456d8aef08522bfa05fc0bf077e0a6c6bd43bf9b620a9c6b74257877e12dc12b43bf9a22344c1418d0a817f02fc68d43af8aba4fa21d4c9251a8a24a21b4cbbb173e0a0c5d94259860a095211dc0f3046a0c8a0b2cdb304b235f2079c00f08160d6c07993e302ca434411d836886fb3c046e04369895204ba0b2c00f081603cc9f181251cf904f6712820b199503ce007840b02b213e40b280f3268a0da430390d10b9e0dda079c16502b213e400782d304760df409e845f06b636cc0798578827b2c2c09e86070b9e05ea1bec23b02ca0bbc1bbc35b001e056c169436b998a387c1058e5a86d313e4a55924508dd05968f3815907de13e4007840b02ca49142378121807a048408a8e6682cb05641f784f906b6003c9c6840b25aa2e44001803d00323e940b243678906124c3614365845e076495c4363a4460b9486e4353864a003c1a982d286870d0c10484ec868738441078c8c80c301847088c8d04363882030c34300c23a921a1c21706850d4ea13834f9afa08246cd4343842a331a098c13106f90d061498db0867735941428e7082b33c846d5831d001e0cdc0ac82d3004a26ac2f185e115790ce60f086928613003c18482d2866b2e5c5cc84da86370d5c73341bf863606fc19a8425085e2ca219ac41f06371adc18d842d086224fa18dc6b7127a111459141bf966606fc21d8b2486233904745821319490bd601b8aba8503008c6e542058416380200cc0130032211a0dbc5fb05a5056e6cd8d7d041631ea066ce3d048e3b2a042cd7d1b4e0a446ee401d8f421c9a00cc0cd063a000c066800f05a6150429e8197003a002c00c8531033a0d3c1ab81b71126021430389ab0bc239c474582831c410216001853d003a0d3c00580190a6215041ab81b706b6003c169819704d6099c4178885034202e404240cda496066c0cb819d06a2056c0668295050237da0adc197033a3844735828306a239ea0aac52924a5033600782d31c0239ec1048e40814700944d5401f80061c1401a84f7096615d2001c31100060094422400380060c4400dc0c3002b003c169800d86260252001c311001e000c00a8365001a007c00d91e309f221da00dc00306ca0da4949800f001a14ec297860d035a003c17a800f05a60d6c0c9400380260cd400d88a7001e0b4c0668337001a14ec29780030aa2061488e915909ea43f4887860d297d000e19a801b114e003c16980cd066e000c00683690a760d9c2978155014644f4306941f18fe099c0d4415580360cd4453800f019a14ec2978607214a222c0aa401b80360054348866710c1028ea3391f9063637fa00dc0cd0146056c8ac801b0c9e429200dc0cd066e14fc00a852f066a1a0429d801b1136003c16982050c1a3aa473082111d99056e0ad80a30a7e005429783350d0214ec44d86050671056e066852f066a14ec8529467046e181a051c52f07a2056c066801500060d9419d80a310460f940fa9376867714bc19a853b0c0a) (ReplayFast.packedGroup 6 0xd361e480e90b2a0b2a1a4c64f07f20fcc02090ef070d0b1e4c18ef88167032c209400b8016097405942a381ca30fc209842b030d05c6074816f80261792005c33701d205a4005857902d605bc86984f50a36431c8b284d523de05c417f400b82d205ac00580e91b45002e86980e909ea0a8c00582c7008211e2163c4f5217a193c34542a3878a13d42bc90c722c907ee0c191f882d303a427a8169078a431c0fd800f1dde434c2428ef926220a8a0fdc0e903f50a8e2bc9164830f004c570416980ba061c52080e901c605a40e084f500ba2cd481a8cff08562c820b4c05d030e29047e882a302d21a3c50342a3830e01744b8416980ba27ac196861d02d21c5a0c3c1c11fa2431c0c38a0913d2273c1a4896e830f03a40c390c701c607041518f0b056e03dc3338cff058e10ac4e9839912c50b1e4f6839912cd0ade4e189b713661b343478710830f47e40078186854747e40748a9083830704777848709ea488489b80e683f7061c8fc41e380c600820e0c01309ea15449cf411f821a0202059c1c101663f4402e833721a6049434286910626047c6918d51034207ea0e0c0b31fa2017400782e3066e434c09288d881671dcc0e085370166098c2ca83f683831dcc34986b683570e741d18c1b0412303209ac4f50bc60a8c09a808d008206aa09ac5e309ea0fe43408eef096212ac1a640e5986231143758c428127024c09a814321a6004c89d80e51fa204940e08f3903c5088e18b8aec83c70e3c6b081e30c6e24ba0f1c63715da10dc57041c1a1a6024c09a80e521c6049484384c7098a3f44259814300260cdc28391170cba105c0b6816f03c6126c824869b0d2a09fc12e800903820b6444683831e720b1c6a08d3f18b2235c5f940e58126050c869801301c9050e007818309790396092868511b63ce46b34093812613d407383c5001e3bbc242865c8127138c009807b030e438c1ac82b72276097404980e70a46131c9c94093830e183c4738093262203949b98f97070602ac11189b502861992271c07b030e12f62f1865d072f1214291407ba2760cdc283800f0bc652e4869865d025e121424b849509160e5c1c78523213a146c46584190afe001c936807b07060d54133835d0c9e412485782c10b32393432184bd014a138a2ccd4b900c10ade15b800f0bc619741cb88cb0ca2106215bc6510c76039c04984c70b31050e0a18437056e480c57140ab95c22bb4464892f14de02ac45f4135a13a41f42408485026a105c26a85e30bb504d627b850702d604d477f41e3a10e131c8b885ad071e3e5c2c1825d03c5190e7568eab1866235c659463b8836106424291ba8c2701545804609993e0a146304517840e52e2058c2ef016111b66da8c71042a35d21d4c00f08da415c1d4446da75626fa1d4c00f133d06460098337001e26ec007896104ba13fc1d48609046a0c146ea8dd91f7a18ec4dc8ddb0cea19ec30983371376198c00c830509ca13fc4b089c11f7a26e433e846d136e10b4067851703221f4423b91890c851b264b086138c26270a2d1cb8517120a0c5c341ff83fe00821d4c00f0b6616bc12d83a90b4616e430486bb14ba0cdc30481e1043e003c1728d9b1e0219c20a9c1531b651b160098f391a391ad619b818e8c273e3c4e04611824a1742304c337001e062a2fbc6fd003905de6f78d31054e398208bc11705d60b940bb43a9866e004c1d4437d86fa366a206c2471bc90a465d98b9f05222f7a00ec01d1bee103473945d19e8e35f2293ce1b1d860a9c6b0440d854e34e205cc40d125210f405c440d887610e449543f58c72004c1fa411d860a3ef408e43bf80260efa1fac6b5085a2b92139c0b90d6a2ba211ecb8516e20a3c5c341818466008c44682e90a5617dc17641759c7e0a44730413386e20fea06fcf41017a1b0206ac5eb1bc102c6372863080cb019406a80df01b20f147f380d71efe125c1ca82210c5e02c42e485d107ea132c27c81751e62042c1fb40df81aa019431940d581be4b9c03280a30026015458281330652035418b8ea682671844309871f15dd035697380df01aa015429340df97d6057c06f840c81a3004c0ed406584c609a429f813301a251bc11e806481a309ac06882690a7e0fdc40f810f0302051e009813780aa26ea099c2690a7e065c09b81330aea09ca058c0b1028e4f4206ac01300aa2c0a068c26901a21dcc30440d184d2034400480d50a7e04041fb40d58ac206a429b40d184d2034406a8197004212fc02386090d6f15d41fb46b386e20fca1fac50d18da065c01084bf008e0fd2358cc9f18c20a4c66546af891e18c227fc78f0e1e028e27f80a3002913fe00989bc840f081c27f409f840e027a276c20709d90f7610383dc87a3081c1e84409840e3d3a1dcc20707710b4e1038408826b081c09a4171840e05c212fc20704bd003e00782d28d5b081c8a146a5840e4e32281c2070a051a7e103907e816702cc169457d840e15f234cc207120515c610385708363081c0d841b9840e06e2041c2070105102e103840a8d27081c940468d840e4482311c2070c450e2e103838a8d03081c3bc467f840e44d22d5c2070b5519be10390f28cdb081c888466b840e1dba334c20722e91976103913c8cb3081c359464d840e4dea323c207214d18c61038f068c5b3dcc1694627840e430a30fc2071fe9)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2f1860b0db6099c32990f70842123c14686fb03f1057618e833102fe060c286800f02ba0d7479291b70bc61bec920905d056d05762e7800f064e50c20a1c15d028601640c2800f06fa250c2e781a700b2003c193852e86fb05741be84f7001e141c1a9838396da06c21bec15d066e173c02c800f0a5e15842ae837d06ba1fba1bec15d0b9e003c297855d0abe4bbc936868086a32e745cf84da82bb01640ae818881bb3e0c06e8cc0851b1e243c582151c0238940dcc6ab1c3d05762e7805906a6003c14685610aaa15742af83510372057418e80c304d60d74792810d014a1e243c58221076e08541588e1a86a3173c1468059064f0d7401a428d801e09aca1841b982ba09ac0618059063a157c2ae85550ac2003c0528f2504ca04342b883b70442401415884fb033e0c9a0aec00f04d614c2098c0070d01048e3f78115118d01661be85cf001e04c4297855d0ac20164174808480b30df400781310a621a0413385cf0a5e09ac02c856106a6320c6f6804a80b30df42e7800f026214bc2af855d0a620d4c02c860f025e09ac34090e3000e005c4a1812308b904c6007837d0b9e0574a18855d0abe04c427d8459025d04c61be813102bb0df42e7815d0132025c146831d04ce001c2fa83d306a20e0c0dc82f723a10e0e1a8837d0b9e0574003812f276a49b4254435186fa173c0ae8099012e0a3418e8267002e1bdc0dc86fb0dee0d44902865b01ee4bc20dcc19b001e0f3c87684a309261244327865306a2161490282ab03710a3618e837d04ce0d7c179828c86fb003c1c1835306fa00c21e9c1ad001d0e0e1be835306ed0df61be800f04ce15d21bec00f02b214c41a9921d084209946d78c7a86a7479c11583d3001e52e40858353001e0e0c1be43e38a8210621bec00f0cb252e4334835106ba099411581bd06f90f566078209183d0d4e1a9835e87a705641c182348733175c35941bf837e111422183e2837f0e6421f831912a1044e22881130fbd04ce2f18229026503760df8ef501b90f1e6c98db5041235d21dccd7718e608546db4399863224ea02bc05700f10e2e6ba8dcb042e36d20f1c48f091611440f1435993e20d3e1a78211042e37a21a7ce55041238621a4cc090422304217dccbb041e395206dc2fb01b50d0e1a18c97043639621a1c211041e330a0d7c349035d0c0e1a18e408287003c02c853109ee04c69b4900481b7312c62482091899029629885cd195a1574a1840a19de21c842bf848d10f501ee2008a0c80b3028419b805904d6002c00794b900f60294a5e86530261029603d80a100b2029432994bc814b028419b805900f609ac005800f2972452413386a9297a4bf42ad867f297d01ee050833704d6002c00794b904ce452430786a900f6108406d8359297d01ee050833704d6002c00794b90c1e1aa483e835900c1016620e80a10c1e01ec007833706a240fc91d868124da0d3c83e80590d52002c00794b90c1e0cdc23d407b866e002c050800f297252fc050860f2052003c34c80a10016003ca5c833702610166050807b01d20d4402c833706062cf202cc14300b101ee00580e901420cdc052807b207e1324265835105fd0296050914901d2183c814800b001e52e407480e3010202945f085a5188d0d3e050860f00160d3c354800f066e41f49a6835907160f54098438b801e09041c1c26b29710d661dc9332869f003c2fd838b20510c2627b8c35213902860508653030a002c00794b9066e018405082670c1a003a050c267001e028434c80a106120d740c2800b001e52e419b90d300c2173c340852f24da38da1a4c3d3194608546fe40db8aca103c9a6867e8143036c13381850016003ca5c80a1069215d464d834d8422331a1a4c21b041e15d472e40a1830a002c00794b9066e0282184c35d04ce0614005800f29720cdc7dc8421034e0c24050c0a1061f0d0c64d40a18142003a184c081297228fc2758cb0834f13dc0078507116633540d840db830a003c00594b9066e036a0b0c1611421016697c8fe900b21c72004c1a5034e002427342298d02001c11442c7869e36fa15bc6db27be4812157c32d1fda1f4493584bb09722082151cdbf1bb2085c6be41fb801652e20e6d15d212e01d4314845a83831384a2b40719fc6051403841b3839a144a0cec3090481061e301823482d30c74218415d80d6003a0abc2af23b904d60ce865b088d03de1ab86de816f193c281405d8366252c06788fe8017002c00980b68017002c0e084f51fa2017400793af1dde40d407b88f911ee23d424e88e909d2199c366868f0632428c2c9826711c102de00584f5026a02dc0e08fd100ba25844e189c1137e1b340a084f106320574875883b104a199c3a98fc102ae1a420aec96103824f5205bc1690a6e002c0e084f51fa2258447389c3137e02dc34790bd028205720b4c00b09ea04d629088e6801747e40b4805d03f6002c059c0131381002e05982a300160b1c86381691fa207040fd80e9066e04d40c3830f0a3d061e4df89b701960ada059c2a321a6002c16390c702d23f4402e81fb01d20cdc29b825d0caa02040b88a7301ca104c0c3842b01662fba151c4f521a6002c16390c702d23f4402e81c103f603a419b864f06921e7c1a6825d010205c4151434d878e13d428d90d30792135424083370a0e18c41a6918d07a1) (ReplayFast.packedGroup 6 0xc1440481411f7a413c58042b7866e28cc51a91c906190aa60c7856e851b0e8475e42619f7a2c02058c2e705d202c200fc0a709de1ffc8f2836d07bd000e27b84b3066e072c00f8673000504f609e8e608497004c224424398ca111a07cc0f920f1087601c8b3e83ff00fc35641f994860d2410b8209184103b666d80ed18f5078e167827c835f386c10a8cc0834f1a6c25986c68347131c6334185811a1a343f74183842a2db20b9c5e92589008e01181731716188a0c0c6b104263b3473882931ac9057e71f8d3105263982039c073126105767118e5f041633220a1c35b064504be291810b2971046604680c081433ebc351869d001e0cdc3708333265604642ea806b0142005c3f54119866e0ccc3708faf0d461a745f440d7841e366a024cfb1009239e203ac3370c9501262598eef025e0124844880680930cdc3258143025e12cc86990e30a36041c26384c922b60124883815c809312cc28d84c91f26456c871818521a63bbc00c812f0d2e22e403a80d70092079419e82d881af434c259851b0992456c315815e80930cdc871810b048212cc28d84cb098e041c086818521a62d8406b8417024a125c024818104de0b641548125023207fa0c0c06104b501d634b90d309663bbc28d84c922b6438c0858185025e0cdc75a86c700ea3cfc2dc825b048215fc0d7926d0026270418c84491a9a0a6c705415f828604bc0aec53502aa1a220a1c8af028610740d181f320ae0b620a1c1a3115e04bc0f9814309921bcc78a41439eaa3e4a097cfb1025e0374a2084b304d2050a0a4cd491a960f5c62d4143a0ae0b643289160825f510c7d880e91451037606e812f002a1b84009837911cd01ce039812f91ca009406ec01311cd027e009891880e71c3c194405d80e6112c02e409b83d209ba039c09b025e0524589844b02863cc4039409b971e04bc118819709a2026c32780dd007e042c04f835503f9037609782310452037204dc12f0462026c003803f0d0203760a4812f0462158406e844b02863cc4227848d09022ea40ae8687017a1b1a0aec8e3041e2d8c0c08b50813704bc40f82310ac2065c26984d10916123424081a903d207642c28d2105fe0d5445e809b0216063c77794b882930524097409b89a6133c04d41498ba608c2097c44b08a20b34097409b8136078a097c44b02863cc406e812f098a057c26881490e123932097c15d0292037422581431e62113c228848d091e08b409782e905ca09fc5d482c1042607645b18b510bf6060622a8b6a82bb052406e844b02863cc42278451091a123c67d8d371c9a09fc6af826103b23d020a8c647045d05265ec814909a613440a881d91e5e2ea4180822d0c2a3d04109815c82a3112c22882cd0292134c268818128c605442b28dd30601060626784c50896050c798814907f6134c2688181043a08b4180418181ba123424782bf0896050c79880bd03022ed45ac8b4d176e0f6c1d089c48303112c0a18f310302060c14288371759060e22581431e622de45bd8b4b07b60e8455841818896050c798883716c505260cb84d309a200fc1178c3d0292060409783011e5e023430081e28303037461e8149112e112c0a18f31091a123c5e78d3717aa2d3c2b283a106ca0afc4d041498f9e08ba097c33703020d6c66640dd81ba0794349822e81bb079425a80dd045a3d04a3186150c1a0524097844f08a2122c246848f0902057417482e504fe0aac5d48b5f04862d520a4c44b02863cc42278451179e05245a78d3717aa09fc15583a11742073c53a412f81ba079411681a5000e50b4295821300d62ea206ec1e5096a112c22880dd059a04ba06ec4d1098a159406e412f899e131422581431e62079425a83fb09a61344227845102a204bc13f821d19e9054626284d30896050c79884d1099e0fec09781508287050c3b9848b090207a40f383ba82ff0dc4116417d811a00820a8c21d060104be26884c50e16112c0a8817f025e05f44eb417f91c634dc10d8b5108aa2d8a0bec44b002602b457d831916b5057e0af88e282a32dfc5b581511789057e0af8b7f052e2ee20afc299054a2dd20aecb5116d60a4c5ab414996fa2f5c1498bae8287122c24083b5091612040f783b281bb1c248a6405d825e004c4dc4059801e01641ad80dd06a60c4c0a1850f00ba418c04a405d80ba01641a980dd06b6003c1898143030a246a0a1c00f0096207c90e405d82be193c007835301ba050c0af805906b60d741aa826b04ce0574210852f03520014003817d0b9a194c17c931d0f16501c0a4928d280a0174629417da80246da0afc05906aa003c0ae860501ba0d4c64d8cc9049632ca0a1c0dd00b20d4c0a1800e82bb003c2b080dd00b20d4c0a1c35b061d037602c8353001e173c0a1815f030605740d380dd0a6214bc2aa835d236e1e2c15d40dd80b20c740d38467018605740a1833102fe060c2868353001e0d74792817d091e03740fc828c81bb3c9432c80dc851b003c13384210d0249b43f741a782860cc428685cf001e157429786fb1e4a46c40d8415d80b20d742e7800f02ba14bc2ae85550ac201640a1817f06a600d44a1835b0519057602c814302fe173c1a9800f063a05744a181a714b650c42aa855d06ba0a320d3c059028605fc007815d12860d4c1ae81a683f313ec0d841a7863a0cc40bf81830a1a)) (q (ReplayFast.packedGroup 6 0x27411a946302b218e40ab8f7103ea23540178e5d1bde397c7148e571ca215342e0929f28361fc40e28f291c820d8432f94610736114c0bb87570fd900be11a809d11aa0fdc71c8235066e02bc06680870b8e00ba057ceb7048e38d2017c00f0a9a00bc2f387f10fe63ca43a083610cbe02bc1cd844108a6004c33b415983ea003c016827482af00740ab8c8502ea056472f82531c5105d600e8ce51a0e091c6704159a8c6003c0fa802d04ea18e40ac824d1d8105662e383d9049a388c2a78f2b08fd055e11a801d1cba3b2c1268d02805b055ca31802d041604346be402d82ae00b411a81051a060934765925b048a38f20abc02d28c6027400e8e5d046a04340ad4151803a37bc0ba8e6102ee045414e8e4117f253140ab861a805b518c04e801d0bba109c082826302a200b46f78ce51cae153c39f83d908fe1d0c397929f1cbe496c71481c9038a396c7208559076215cc61d402d821a00b41ec8dcc805b021ca31801d013a1774213819528c6007404e85dd084e043407480af005a35f20a8d463020a04340a8801d013a177421380e907a6366a0a8c01d1ca233dc12682451d6e496c71a41439d920a7c6b140df9496080a058ceb9053e355a00ec01d043d02665ef8351054e2e0a00ec0990162180c00e40b181320d5c11480df05d20c7468f80b101e5037e04c8f1b0d0102661748099003a050c18d409981be0bc417782e70bc602642f08565000e15fc0358ef10a72069c34186870dfe30d412f40998bc6037c17882ef05ce0ba400c81510dfe08ec61a8099011a223429585330a72489419383471d8e030478983f30216119411e409985ce037c0a8823b0dfe178c17882ef05d205e4876922500d649b49b882310131054619180df8162056418e835b06ae0ba40a981510266178427c800701bd02c6174835706b6099c2fd80b100d63c6c12b40b1863a14ac8a6854504ce17ec1ad835705e20ba42d1825708c602c20fbc0190ed612bc121407f83ee01fa0a1c01d06ae0074174835b050e0074147800e803b0b9c11d814305d20ae4143801d051e089215cc01d03ca0b8a0a1c01d044a050c147c53b057d050e00e82250d320dc4182828f04d2050c87382610bd60952147c01d044a0a3c26f801d044a0c8c147809d003a089427e8132851f007417882e905720a3c83891e70d610ae61b2801c851f0074174891f0d61007600e821e84b30cdc0c58084803b0ba4148801d05e20c8c092844b09f602c211dd4a5034d01e664f8c8d051e3182029cfa127d239f2015c037001e01e4040802b00a64d7434b81a684632ec45ce828f1701069e12c8043866e062c02181250d89046e19b818b023611ac1be85d082370cdc0c58d7d038612bc229823b1b9231f4191823503220dcc6ec808507b63d6463d4043895e114c19b818b060a069c08d8231038602540218d7d0476372463e8323046a0dcc45a8dd908660f6c80e40438086017c2f081908463069c0118e6327de1b044b5861a80470cdc15c802304620c3a011c02323b50ae619b818b02ca08c601182d8834f11ac00983370d9226ea04dc09b0461000e19b82d5034e46f4001427b890e45ca108c2171c35069e16a81a6827704ec86983130026005419b8504840725ec36041cb8aba02820b8c1cb08b5037e2a2806a8143173c29640158142143c00a40bf8e6a0bec10d82111929017e0f494c08047008c02f8357017e415c06f83230db60d5c19182bb034235f43fa87730c2a3d0425a8c7b0952372463e90710642376206fc0e9046a0c7c1318233043e08b40518d7d1bb2366c63d802d010e50ac3be8741015e177c05940bf80be0d5c0118337020e436a02fc023066e017c083835b21b5017e34d80df017e0cbc9aa82bd05721b1c02f929481bf0b9401194a5017e0c741358025062902fe06f8170804707441fc8fcb00460d5c19182350466087c11680bf1bb2366c63d8203285604943bd84531e52197c6e4823b88ca118491f808484070d5c0e883df05da35f415d8dcf055637540e48d88817f12bc35e86108047074401184af024a080c05f80df81be08b2101c12503a23d0464c402383a21a6c01186c283a30cdc1ad818e80473d0401180c702e33f2c19b830f1afa36cc64c82bb04f607448608c0680470fe434d86c70476155c7a090571fb6167c0408023001e01cc0b88c06804700642268323065e1044223868900460ba41a5820305720dbc238423b8ca608ea1fcc31d10090f7e19b818d0ba10f4e017808728560f6c68443cf8e023cea1bec32303210de67ab94aa86db45548658f3086830234882428786820a1c68d82851b490a1e143829f1a210d9619182248577004c4bc42b79836084c5f2426180260aea08ec30500260034130811d056d0d4e0f28614868336741a08d12869307c4136433d8bf20162198c6331d810ca6085856e8133053404584db0132109a193c44b27950c661b48bdb173e0ba45d5430f8316054a124c11505ca4bdc3904073802601ca08ec11d02820922130c26115f10c362868337031a2e345c2829d17110b3e36e843907850b3619b8b01075211a215dc2bb056d09860098337060a184c1308a34858b004c57c42c1866e0c14009864915510afe78d806a83db0b14353829f050e34d2093c04303da186c093418189b60d441538b8082bf06040af42bb866e) (ReplayFast.packedGroup 6 0x46004800f066e004c0088305274a0252008c0130012003c1d48011063e100a008c0110012003c01183370b8900460048013001e0c7c1664009803a00b4191803700a200240158011005e1bf42e9817b00fa399c14e82eb05ca2e7464683cf0476181c0dc8013015a2baa017c00900a200b419186db003a109c2b3870309f60492015c00900a20074015802d066e0024017818b00a200742e9815a805f002401b802d06460c1409284fb232e0952015c353084d004600e8311194a39042e982048013002402b800900a2008c008810f005a0c8c01582eb0dfa1c0436d802f00a6175c02e919b09b500be01180370b9a00bc2ba856104d250c2017c00900a200740ad4009805a0c8c00486fd00560b9411d8037004600bc73e803b04d20b8a01dc02d0646002437e8023006e00ac01786db0e020bac02985cd020e0b9411d94310b864d142a38260805f041c17283370aea09a42e1854703150026016802b05ca08ec02880370646008c0748011003a109c1b8810711aa00bc87389d70b1200ec004905720ba047201dc01d084e02f41b881c303ca0c44058806d028500be7a085e10dfe14f478e81e503b20ff492c402b80a200dc01683230db6008c074801d00be00ec21380651e8207941888609005600bc19d4065803a057a01dc3370e021bf42fb85910bae158413481e5017a041c2fe9431043a173420c82b10075017e01683230db6015c38086fd0bee16440f2828680af00742b7405180ae01440114057806e00b419b8057047e14340c58b9080af008c085802d0646479c37e85d080a7026402f84da806f00b419186db09fa00dc02991e707d61bf402b85f705d602647af805f83022f7202bc03700a600b419186fd23ce008c05a86db187a3d6496882911ebd014e011803700a300741944037804600b4191805100ae007401b84270bf2014a02bc4fd0db600647fc804524d21282029c02d0646007421386fd0db6008c02980c904920962029c02d003a028c31980d102b9014601b802d0646007421386fd00fa17e40bd84fd0db6004419b8dfb0bee0bac172818104760f141f38527077e0edc0f982e2806f00b41918371006e1bf41fb4037804600b4029832309fa0f740f283710db6017c38185ff0be2174c873805105ca00da029c0c900c9014619b818b050d00ee0f68e84806f00b401180190986019408e402d803a00b40b4802383a2008a017c17f003a08b41098e51017a396c9f8879d0e720e840e181d90d9e38a2015c011003a308c1098c428047008c008801d18f6366c603802b006e03ac66d802f02b635f411a8dd928561dec3b4945f0e2647cc7b88dd4805f00bc116403780e6415c04f402f804600ac00e83230ade0dc405e826d0dfa174c0f286c121ce12a4a5e82c480570074007831d0ade056c1ab84b504ce03ca011c023001e189c7ab802b06b6008a015c00f003a15bc8f383571931008e00e8337031e008c015823923ce15ba015c01d1b360cdc2e88c9905da045c1728671047602bc16e40239e361a341194011805608cca31802b0046004401d802f02120c8c27694b90632053436d808f0c9a13f4103835105362e02017c02b0212518c0158023002200dc191802f0dfa0c3201bd4630046004401b403ba8c600ac0118011003a2eec7208e01041a3a2c084802f006f061c73e402f86461be428b402ba8c600ac0088ca5191a0a6c1418c6113b2327a011c0110056007400c800f00462dbc6529463191a067414e828300b2332c81c86fd05d6491c1d7812d01e5008ea318023003a003c016c35b0add008e0088023024239f2011c059001e004400c855d0dfa03cc2f7805100a60da413585170d1a1364468812d24d900461ab802302120044172823b2989004601186b5163200441764023802200ac0f88357004607ac35882e504760b8a011c02b002201e41ab81f105ca32cc00e8c9b05b20aac51d4011802207c41ab82e280230d5c0118c51006e00bc0088f571f4a04940d38111095e1a5c35f849b075a01fa008c02b004607c416c869b13b24bfc64681ef01520044093402383d6008c16b8125034e08ec19f811a80470d5c35e86b918a200dc0178023021a015a011cc510d7a00ac35c81eb006e00b463d80fd1eae0514011402f8a16069a016cb9100ad00ae016803b001e00bc0f880870d6a53145c8802a810f021c00e803b28c600bc0f8800f005a0cdc0c68d9b05da0b9411d8dc105b602be1558f00810f00bc0f8802d0f6e00bc04383370076003c016818f022e518c176402f8076003c0169463005e1ad40a9402f8076003c0168337031e021c01d8235001e00bc0169463066e02bc64c8037022a3d44094879108a637546e48dd91afa074c09f40af810e3f2c7b191db06c5021e01d800f005e00b404381f101be0b8a043c03b001e00b4a3186b502c900eea31809d003a0ddc01d407d803a04f2029d24703ee4fa2028c0531f4207dc923403ba8c6007404e8427030e0274a31801d005a09b40ef84270076193c0ae802f02a2082c206403ba8c6007404e8427005e00b401d818702a2082c35a8d7c80770274a31801d005a109c02881f100750146136831d085d00be0169463013a0074017842703ea194c13b826d00770c74079402f805a003c0fa802f0ca209d2017c1f5005a055c028802f00760ec403e402f803a))) (q (q (ReplayFast.packedGroup 6 0x135c30c4023802209ac007857f079a2d82006c00f001a008c02c803109fa08ac01a402596a208545b94023802209ac051800f0572042c016890107490036008800f004a003401d810b00550036008800f04d6102c00685cf04561a0401180a9002e025c07b40258022003c06680fc801b00440cc801504d6003c35282651ef6010c006802503760b7c08e8292802300441ae8073018e023402b8011056a003c0c982710d02102c0e582d1002e09fc042407384ce015c007809f0d02182c06382b50c9e194c1438291190631ec6be8cdb1bb601cc603409f813e031e02b82b5001e08ac01d409f856a064c007408d801e015c02f82b5011a016404cc4fd006b00d404f8184811b003c02b805f056a064a02fc6db04560a0ca5c4057856a0044088800e80230ad40078011005e005400882b5001e00ac046869f01b5014e295942e80230054008403580ae00c2008c011028600d415a800f01620bcc02f4011806a0ad400780b10022014c04c9247056a003c2e782bf1cf902661aa82b502ae017e2e78059001e3e84733806b00be49b2029c01100b20ad42ff85f109fa401402983270db613f4018800f06aa05e4266863080a7016427e80532009015e0d8809f02f9014e02c85f1056a00c4007854305e6196c2a38188806b00d4115805306aa055a029c0150022016415a822b0062003c9238313025201fc14e8126806b003c15a822b01f900460b88059056a0044133800f018e00d4050805304220fbc36080230c4e0de42a24053818e05c4007801104ce00d405082b5016200440fa809902e201640078267018e008c01a80a11f620ad41f885b3014606fc02b924100a50846058800e82e300441088267018e3ec415a800f02e200bc015808d01461a7c3a281be84230ad40078099005e22240154171827a003c15a84dd050a023434682111925031e00882b5001e1b6c06382830575031e00780590be200c427e819b200a05c424084830361004600880c6804700d42964011856a003c011801100b200d42f78653067a006425286c7095e4fa40928fa0857752e40154011823a0ad40078099002200aa15cc02b001d0ad600a82a680471b043298022854f003c3e780db86260262004c00901b50a8e004921a853f002418140bf801202fa0a4c00902910a4e00489f6852300241dc428f80120e2a143c00908d907e600481f881cb00240724161801205820ebc00903ad01ee004807a850b00241ac40a580120292141c00920d109e6004865681ab002406a427780121762130c00907a1097e00483e084b3002420f425780120ad212ac00915350926004838c848700245e142418012500211fc00928e108f60048ea2847700245b442398012492a11ac009264908ce004827884630024643422d801248ea114c009191d08960048dde843f00245ca421380122d72103c00916b508160048e308407002438342018012329a0fbc00919d507ce0048e4283df002471741ed80121c220f5c0091d31077e0048c2e83ab002474f41d3801232ba0e8c0091d4d07260048dba838b00245c941b9801238320d3c0091bcd06760048e04832b002412041918012302a0c6c0091a5d062e0048ba2830f00245e0418580122f320c0c0091aa505fe0048d4a82fb00245e4417b80120bfa0bcc00905f905de0048e9482eb00246544169801231aa0b2c0091829057e0048cdc82b70024626415980120c020abc00905f1054e0048d8e82a30024713414d8012392a0a3c00917d905160048cd2828700241af413f801232c209ec0091d3504b60048ea08253002473d412780123aa2091c00919e504860048e8e823b0c4c007411b801236fa00ec009003a45ea08bce57041e3302088c35d01fb002416340f38316056a06fc10b0059034600485110bf20b2a025c0091b6900c6004804b0a220b2c90e85f9021647e41898030809700240258511059617e40fe408b80120f1a025c00901be005428884fd0db648741f580d10626012c5e4808b09d9037e00482cb0a21034600484cd25860d42000c009000100c600480310001033608580b180124872057c0091bc100c6084810d006102b60048fd28153002490e82f70396402a04fc009243a1a0404b85e309fa1b6c1a8821516de0e0a04cc009009502560048c30811f00246178c2917c617043f44087801238ca03fc0091c210196004820100ca22ea03ec0410d5901e62f1917080e7152c2b6863f03aa0e8c2cb406d873e0f5c406940e80cb155c09a406180123a9202fc46508c60d0202bc0090b9a173c2e5833500ae2e9c79d405780122e92029c00903d20f1a028c0091c363a6c1048e5680872a1c0128a5e806f0024165803704da0024015808d0d1a15043f781f30ca900f60048704806f00240308009006e0b2a01dc009054500de01b800906ba0a8a01bc0090309008e01186c0805f0024165402d8012426a011c009004616bc2c387ef007a048c00c85ad0b3e169c1b38f9b005a12bc7c684950d36129422686230ca2180408481bb068a018c0be402d801216bc01185870fde048c9384023804600ae0048060804716bc306401d803a397410d8c9a803b083c1a6401199061a7a004c0110012003c19b8146802300240078011008608ec19290570582002400783370022062c11d82e51b4e010c82b8293050a37746d9819105b1) (ReplayFast.packedGroup 6 0x9e079809f01ba04b404a8087027a03bc07883a3009e048c09f808903661dd43bb87370f0a009c38d818100c21a3411b40298a9600a43a3411182ca077c1298146811f023c0c840f381e6021a07fc107023503ce32881d104a6048c08d88bd04a20482072c0570471037e0a2824d02a5034e0d2823681870edc13c80a88183438c8a485bc805b13fc0548109020a043412d81f103ea0a440798193050e16342f18015015e105c1108697090a073401640bb8c1e0db205cc3a1015102ae81a80a8812702e40c48183088a063a040c1c7086e004c0c7406b802605ba01cc01302f900ce04080dd04c6020406e806b007200cc04985e30cba04341cb409382120652040c0810152024c32894b0812701ac01c800b0066434c04080a909620e3c1d983e50ac602ea040c39b01d200cc040825d007201ac0fd802a806700cc049813b04c5024620a8419090a041c28e4033a1a600e40358195001600cc8b58041071e1672033c0dd018602a2019c03900d6065400580330156036c27b909d20fa121408584152972194408840338066208c054803900d6065400586e700ce0a140fc94b9025e0e8c13484b314e601ea033c033104602a401c806b032a002c131825d01ba3b1403980670122421c2638625037a030432885570d7618ec0d18135180a3e82060c6e704f2067c21b830b0445024603986e7015202bc5398d248067208c054806b007a02ac072803304c6097406180dc806700e40358195006e0a14080810b07460e7c0488651006502ae411803900d6065400580130156037c13140aba972097405540398182002c01c84f322aa13dc0098148818300e427b913b0a1e030438c80d301fe438c05780570a92078a069c0c10072002c2638417090a04bc13140c1801652e41174039818200e40cb806b007a176c2b284a68073034c060803902ae097481f9035117a047c120816282af034c0494111a10e02bc12e8073207e40d4088811f1a4a02a2069c263018300e400581ff01a603040ff803902ae01ac1348105020e14fc7cb851d0152121413591170a8507fe03581570072002c0ff82670ca909ae13c80bf06860e741d182b7186d099e408801c801b00341a44173801a05ca079c00d01e5099600682ce8137003404d40b3801a02ca09bc00d026d092e006824a8447003411140ab801a02aa11cc00d078508b600682728173003405c4211801a0fd20fec00d04f9078e006840283b7003428041cb801a076a0e3c00d0ad506fe0068f388377003498141a5801a09b20d0c00d04e906660068ae4831f00345744189801a2b9a0c1c00d124d05f60068af482f700344db4179801a2bba0b8c00d15f905be00689b482d700344dd40e7801a267a01cc00d02ae421c81a80a90072098c12e80dd015e01cc2c9806701ce003482e808105c20b246134039801a055c00590351e6602a401c826d03ce0c4c13c403982d6002c81a8f330152055c843806b04d20694003803904f202bc0398593068615fc2f1841882d705ac02e800b0a0e00fc2d5822e82d713540b54157a10e40d40ab81e90ab616ec4d38577083505ae87c841682af055c81a855b210e01ac0f490d3207e16ec312811f01b629cc0b1c00d01ba02a4035800b00e605bc73480e500262bb2060c03f01810526006800b01663ce4092814882af041c81f406b801a193c31d8f2500d6041c45e822d0a36039c242816b082a13540bd406b8a4640fc2428a80802f173c035860b000e005c3af4149801a26d418b8148828300344b04103801a270a05dd0d300161954081856907ca05040ca81092972097405d4141828200dc12e80808283098c13489ef0afd040e869800b2202452477e81031a56024c0ca40d781ae31ea031c141001609a418980628297457c7ae41418a7e0504039414380560fb43ef8351030605f20a0c313034201fa093c497215d047600682a8822b0c1c03141118152019c06e40f7801a098c12e8eff031e03dc03140fd801a14640c7812518a903de07b8db3052a0a6414b8d7d1bba4fbc68e40f7801a01cc16c80f71afa0a241508da71a3a045415590c123e503de00682d905c601cc07b8d1d054a0a2c6ee8da70d76071c1558dd5180e073c6c440f7801a0b64171869b024a4fbc731861a81b7131c26a81ec815f004c05740d58d4604e485a40cd8e2e1c5423a91e881930504272847302c611dc23e91cd0559031e1c784b11de63bd47c484cf079618bc2bd85730982367c17a8e64815f00344df40658db607b202bc00d08ad0046009801120ae003402a8057139221e2008c0c900aa00440099137001a1a8c0248aad001a126419f90f70d46031406e80a900ca01cc1d3827522762a9a032c0dd015203543508049015e097486986910cce13fc22180c700ca3b0a063c44326b5004689b86a30021030e03380728153004c00689b2813f09a4039408d801a07f2042c00d031d01ce009800d12f1018e006818f0235016600681e308761caa02bc00d155d010e006826e8077042c01d402d839616a40504023801a004c9dc4015801a0efa008c00d10f1003e2e2800d802a0a9c00a8011001e0994135800d06661b8406191311de2415c2c08239090e126424a86a100462924084810102f6018c26b814b08de4a4425f8041196e0ed4158828480470044135800f004606540bd822d0b92)) (q (ReplayFast.packedGroup 6 0x13fc0449107004500be00e84f709fa131c015802f006e13fc044802322e2441c2fe8083020a08cc1db402f81ba52e40588f2501d900ae00e84f709fa131c15d803709fe02240119171220e4c7c0808260804702a4011843503f9007600e809d09fa00ac09e81af022e15847978f250bfa283a015c01d013a13743e7801d0002086c75f401d89fa330427d801d015245ac758802b005e014444b881f051a30fa017c22b005704f475f8235042e247c70d402982160a0200eccc109fa52e427d8037021200741c483b7112e155493a8050803b52e4084810b003a0edc44b828e803b52e4084800122aa010408c834e801b32d45f38cb9076e02e2004cc5f01b9001607b8005005219ec01b800d00561b6c3e780ad003a0c1c004400d8c8e017c0174005800a00a42fc81b70cf600dc08a80099b5e03f2002c029003217b425b8679094a19cc25185f9036e479c1158037034a17f406e8051000a3f6c81380a9036a11044d44005806e06940e180dd03ba00340028009060e05ca014c037007a06dc0d291b70ca607c40ee83130051012e27f805704c9011645b8eae80772d9410a8334806f098c01b8001021a046a01bc31304c5009e1898000801316840a54001804e002400088970185000600480011202016c32880370492042c0008651011900de2aa80688003009c0618001034a0784079808c80030024000805300750006004810b020200040f08111006e00240858001045607840808027008a012c0fb825303dd012e030810b0202012c1598144808b01340044037801200dc0298045011a013608581c8808b00dc029808d0012040408580de80030304000403780fe0184106814c8013007403d800902be00dc0d38045048a0892022c01d004e002402680c30aaa071410f8087067100de02685cf003a00240e2821f004e021c06180370c3d002601380c3001201342f185cf010e009c30f8ed70c0d00260438045009e025403d801d0012082c01381f30aa622b4036823080f70134792804f010e007404681072985013e027815b010e0234083816880d318140188408809f02540138201009a021c0618175073e02a42aa80c5040e084c02183390b6608a405b825303a501360438095004e00744568061011e030c26e8661073e1e7439c809b009e01ec0b0804d008a01a2027cf710086023411481c301d2013c034409b80c219843ce8739073e0864078809b02c23dc4021822503861b3a04dc54d008a01b2047c20104320672043c01d0056014e0138086803b009c00e8053010f194c061405b804e030a029c0270186026c00e40458386010a00ec02701860074022855b03d206944a0808703a2094c07f8122808b009c2c580c2806f016c0d8402780a601140d28037011e00ac0e181d903ca009a047c045011901ee07780f102b5014e022805300c60232029c0452971009e0138128808b00dc022806304d214fc0298041023200ba029c04504d214fc01b802a808b00dc27f80450082042c000860f0176014c2ac887107d2059a029c061047a2404142864100f5011601b802b006e0184022824b0002431ca508f30808b0dc401b804500ea0002022c037032a13fc2be806109ba18f40e98219037100de1b8855f013e0384a1880530142034c04784ff006e01141bd846b0152093c057858d06d500de04f80e100a6016c01b838481c3014c05080d30abe0dfc0d6803080a7038c05080d3013e023c2af85310d4a4d5c16984090a5a0dd41bf85cb0152048437a812d00a603842dc811f0462044c09390d30029049e244841881c304b409381d903ca000407081eb07460752070c4ff0c1e041c9e180e1015e0124097c013039503862c680e104ad0486069809f0a620dfc2af84090142023c090812d83ae077c0d481e904b213fa090c0d3013e14c41ba80a906fe157c35280a1011e04b42dc8120825b06b40934053815214fc029812784620e8c1b540a181a6157c04f927506ea0f9c050805b1e4a112c0d885070a1606c41108015030d034e04f808f0abe034c79883870702001c0228681024302a4118803103ae0e8c352840906d630ec0ae8dd7053e04840938151041608a2093c24705360632090c1a7048e089208fc2130316082c10f40d3813e034c1f6803681c7027c04640e184a60812069c0d3013f023c03186531a1a038404f9155016103863298029025a04fc0c2813d012a0e8c07880a901ba09ec2568269024e0eea047c3ef0eba023c06986531069034e298805b006d023e1c4844b0eba0fbc020855f09220e4c1c883ab071e023c29885bf00b6117c2d5408f8b6a00a40de8123027a025413480ef01b9022610881fd084601f6009817880f3160c03c405b89ee000201bd035000100a601b8029015204b404a83a3027900de0968095039e021a014c39b018618e401b80e904c609a429f812d00fe02540148086806f00140d280dd025a0254043813d01e204fc11780d300fe16dc0304005818618e412e8063000a02a47998037000e010402d86810545016e03084dd04c2090c1d1808e806f3ccc1c290e5006d0016061825d00c60374013808900fa095445e800524c212b41bd80e3283a016c0b683bd01c2193c11f40e1832a07941884005823e001400380e10066021208fd155276a3d0c2b18036813f04c49da408981ba025409e80ef0245) (q (ReplayFast.packedGroup 6 0x4c00080af001e037400282af20ae040a002c013001605aa000c00b002605ac010800b000a004c0818f8f0166000400d91a10fa244940e080dd0c5a01aa002c0170012004c005807d000a02cc7c78010800b0024005807d09ca004c000802100720cb4003919308ee14543e891a1014600140db80af0be613ec00640079e3e1d943e8882b24d603340578005000d002e00b9057004e434c001800b0012004c0bd8033014600cc84480af01f22022001c00300260502008d05702f9000e01190d300460054019871901ba005c00880a3003a000c05784f700021a4409281db003202a4221858d003e0f1429483f3102a356200fc0a908861a440ed801f00d5006601980a30e32037400c84b1071e431c063942900d6029c21e8c5c8007000400b80030341007600b8023002a004402a801c802304e400980490d4642dc00880af265e12c434881bb024a1a1406a81db16fd0056009817b001300540128009010900960128fcb002d009600a832b01b9005601b802909fe009400a80550efd00a6012803709fe10b430b83ff0661009600b9057004a02cc000803709fe185c00483ff002614440268330804b005c82b85488047004c09b40098012002e010859b0165002601180af001613dc0048073004a01d401485dd0c2e108c2c786450ff21ebc82380aa804b000477f8025001201cc01180af00160ffc00980a3000e163c03780cf02810096004800b1f7241ac06e80cb014e0092004c001001200a477f80a2805313dc000827709fd009e00981028013002c000825b0011000e00c8002804701241ff80230c7218cc00584230c2e143c84481eb17a602cc24f85df08460f0427786cd080a101c0a787a68047008c02480370145008e024800b002e004c06e80cb014e109401180a31b0200947dc80b321a6049418b81bf02fd009606e842500ce02a407a90830585008e62f800b80d6002c01080a307fe004c0e58633218e3b0421480a88017002c0354021a0ae005a00ec5490165006e00284fe802f004c0734015885a185c06780c8801b00048e48171055e098c06e4007825e028a000c007006e005c0008227297217e4005811c8003001c01b81a5002e079c0008015022e001c00b8037002a006c1b881a503d200840f3800100820034054821b0089006e00a8007006e069400b81e7187e07a479283710045005e0038037002a007400b86db003607b4013813c802f0344a5c8230800f023400b8007002a00a405f4017804a175c05e821d004a0dc440f80bd23ce001c00a801701510096003801500a1008e06e8041001a02a40758cf88043097c75d4007800e006e00e86db045607b2003c01d0056001c0998a5a800f007436d802b004600042f18681012e001c2e784ff0042006c016863121da00049348307037e0092016c50b04760c1c0e540278d02025c36d85e3003a0cd401d821516ce06c2011c5e30d02025c61a85cf1e4a010c046819b021a079c03b851d005a143435780708043005400e89010baa48bc36d863100ba1374917801d0db61754318805d00360554480803524e9006e046801b00421b6c0218015003a008c08381051e4a01e400084dd13ca07a4006821b1b95008e2f185090442105c20c8629091618c2010c5e302020f8a00dc08d003a006c01083c5016a0e640184021811a006c33581010a120074337866d0046017401f80210ebe16ac1e686d90daa0e5431740238036023408580150115006e02180150462079c08b8000802f000400b800d041e307200bc1771972083c7294015802a005c00d800b0119006e00b80270152005406e842b0886110400e801b0bf2018c31a807c802f009c054801501ba00f401380a9002a0374215843708860204019804a802b00540158037005e4da42df8659004e02a427f84350852008c025875b1f06005a017c0470056005401b80270152007427f802f086a10a401185550abe012c844804f0e3202bc08680e4809f00040278053073e38541048e4e80a70f54000404f83560002023c02b002a009c054801d0ac200be01b94310b9a17f427f802f086a10a4048804a802b0054015c01d00c9005636d8027003a00ac26984cd09ae00548fc90d30216459476b804700ad00560298037004e007402780b509420052027ced706e20262015c05900a600ac2848d8d27760f14228805d097e013c76b402b806e009c02c801521120c2486983c90056178c78e815880b300741014057836200c2015c6810061009e0158037008601dc0134053832e066c018402b805602340d285f900c616c409583f7076e0f2434f404f8dee050a026c22d085a108c0c4402b9f72013c015804d2972037400e80131b5e01642848621010a2d4c93e86db0c61013e01594b9003a3ee46d78b6d027e2dbc0d8808501ad013600980928097004c0cc402b803a40d401b84ff003a02240158107220e029406d402b806e00ac02184ff0112441c26b84d5099e0e3c284807721e2043c0578525009603ec1da402b806e13fc04480d90086012c87880ae803b131c27e84f7003a00ac01b84ff0112008c8838f7f071e041c082804b00865264057402b89f613f40159155003a13dc06e803d015201060d281e703d20eda01ec441086e07f2017c0370bfa13fc0449171004500ae00e84f709fa131c017802b010a042c0588f25006e) (ReplayFast.packedGroup 0 0x1800b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29780 : (runProg 6 (evenMask 217) (s29780,get4 s29780 0) p29780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1999,(R (R Z6773 u16 16) u104 104),Z1999,Z1999⟩,⟨Z2778,(R (R Z7452 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z192 u76 76),Z4248,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1308 26),Z5404,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2226 107),Z6936,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2993,(R Z7755 u104 104),Z2993,Z2993⟩⟩,⟨⟨(R u88 Z382 88),Z4782,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1517 93),Z5780,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7166 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3204⟩,⟨⟨Z812,(R (R Z4947 u12 12) u76 76),Z812,Z812⟩,⟨Z1778,(R (R Z6230 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R Z7309 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R Z5250 u27 27),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2051,Z6814,Z2051,Z2051⟩,⟨Z2816,(R (R Z7485 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u14 Z255 14),Z4575,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u26 Z1324 26),Z5503,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2244 43),Z6992,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R Z7790 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4846 u27 27),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1560,Z5816,Z1560,Z1560⟩,⟨(R (R Z2485 u104 104) u128 128),Z7192,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4993 u12 12) u27 27) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1853,Z6386,Z1853,Z1853⟩,⟨Z2662,(R (R Z7347 u16 16) u104 104),Z2662,Z2662⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4073 u12 12) u27 27) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z5296,Z1146,Z1146⟩,⟨Z2067,(R (R Z6877 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2852,(R (R Z7596 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z298 u78 78),Z4684,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1411,(R Z5692 u27 27),Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7841 u64 64) u104 104) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4879,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1617,Z5864,Z1617,Z1617⟩,⟨(R u113 Z2519 113),(R Z7251 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3378⟩,⟨⟨(R Z988 u87 87),(R (R Z5019 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),(R Z6580 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4112 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),(R Z5362 u27 27),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2199,(R (R Z6916 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2942,(R (R Z7632 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4735 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1464 u76 76),Z5759,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2331 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z736,(R (R Z4927 u12 12) u76 76),Z736,Z736⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6072,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩,⟨⟨(R u88 Z1022 88),(R (R Z5035 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1967,(R Z6715 u16 16),Z1967,Z1967⟩,⟨Z2749,(R Z7405 u104 104),Z2749,Z2749⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R (R Z5055 u12 12) u76 76),Z1100,Z1100⟩,⟨Z2020,Z6780,Z2020,Z2020⟩,⟨Z2783,Z7456,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z221 65),Z4356,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1312 26),Z5411,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2230 107),Z6941,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2997 u90 90),(R (R Z7762 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u88 Z391 88),Z4790,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 (R u14 Z1531 14) 26),Z5784,(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7172 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4951 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1782,(R Z6256 u16 16),Z1782,Z1782⟩,⟨Z2633,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5256 u27 27),Z1128,Z1128⟩,⟨Z2055,(R Z6850 u104 104),Z2055,Z2055⟩,⟨Z2827,(R (R Z7500 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z263,Z4588,Z263,Z263⟩,⟨Z1387,(R Z5667 u27 27),Z1387,Z1387⟩,⟨(R u43 Z2250 43),(R Z7003 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R (R Z7796 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4863,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u23 Z1581 23),Z5828,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z932,(R (R (R Z4997 u12 12) u27 27) u76 76),Z932,Z932⟩,⟨Z1863,(R (R Z6446 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2669,(R Z7353 u16 16),Z2669,Z2669⟩,Z3672⟩⟩,⟨⟨⟨Z87,(R (R Z4084 u12 12) u76 76),Z87,Z87⟩,⟨(R u23 Z1162 23),Z5302,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6886,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7601,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z309,Z4692,Z309,Z309⟩,⟨(R u26 Z1426 26),(R Z5696 u27 27),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2316 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3104 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4885,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5870,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z7258,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3394⟩,⟨⟨Z993,(R (R Z5023 u12 12) u76 76),Z993,Z993⟩,⟨(R u109 Z1925 109),(R (R Z6598 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨Z164,(R (R Z4116 u12 12) u76 76),Z164,Z164⟩,⟨(R u88 Z1246 88),Z5377,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2203,(R Z6922 u16 16),Z2203,Z2203⟩,⟨(R u26 Z2959 26),Z7703,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z353,(R (R Z4742 u12 12) u76 76),Z353,Z353⟩,⟨(R u93 Z1497 93),Z5764,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3165⟩,⟨⟨(R Z749 u16 16),(R (R Z4931 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6092,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z7293 u16 16),Z2574,Z2574⟩,Z3491⟩,⟨⟨(R u88 Z1028 88),(R (R Z5039 u12 12) u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1976,(R (R Z6730 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2759,(R Z7417 u104 104),Z2759,Z2759⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,Z5204,Z1104,Z1104⟩,⟨Z2038,Z6789,Z2038,Z2038⟩,⟨Z2787,(R (R Z7460 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),(R Z4496 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1316 26),(R Z5445 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2235 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),Z7778,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z434 65),Z4796,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u14 Z1535 14),Z5791,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R Z2456 u64 64),(R Z7177 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4958 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R Z7325 u16 16),Z2647,Z2647⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1134 88),Z5271,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2059,(R (R Z6855 u64 64) u128 128),Z2059,Z2059⟩,⟨(R Z2836 u87 87),Z7534,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z277,Z4620,Z277,Z277⟩,⟨Z1391,(R Z5672 u27 27),Z1391,Z1391⟩,⟨(R u107 Z2273 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3075 u64 64),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4867,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1601 93),Z5841,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2510 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5001 u12 12) u27 27) u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1879,(R (R Z6530 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2673,(R Z7360 u16 16),Z2673,Z2673⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4096 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1166 23),Z5307,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6898,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2873 88),(R (R Z7617 u64 64) u128 128),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z328,Z4703,Z328,Z328⟩,⟨Z1444,(R Z5701 u27 27),Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R Z7054 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u14 Z688 14),Z4896,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u88 Z1656 88),Z6034,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2530 49),Z7263,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩,⟨⟨Z1003,(R (R Z5027 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1943,(R (R Z6650 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7389 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩⟩,⟨⟨⟨Z173,(R Z4208 u27 27),Z173,Z173⟩,⟨(R u88 (R Z1250 u87 87) 88),Z5381,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u43 Z2210 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2965 26),(R (R Z7729 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z366,(R (R Z4746 u12 12) u76 76),Z366,Z366⟩,⟨(R u93 Z1501 93),Z5770,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7143,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z764,(R (R Z4935 u12 12) u76 76),Z764,Z764⟩,⟨Z1755,(R Z6172 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z7298 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨(R u88 Z1032 88),(R (R Z5043 u12 12) u76 76),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1989,(R Z6748 u16 16),Z1989,Z1989⟩,⟨Z2768,Z7434,Z2768,Z2768⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R Z2046 u104 104),Z6809,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u23 Z2802 23),(R Z7475 u104 104),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z239 65),Z4556,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1320 26),Z5478,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2240 107),Z6967,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R Z7784 u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z455,(R Z4839 u27 27),Z455,Z455⟩,⟨(R u14 Z1539 14),Z5805,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7184 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4963 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,(R Z6328 u104 104),Z1833,Z1833⟩,⟨Z2652,(R Z7330 u16 16),Z2652,Z2652⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5281,Z1138,Z1138⟩,⟨Z2063,(R (R Z6868 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2840,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4636,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1407,(R Z5683 u27 27),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R Z7022 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3082,(R (R Z7832 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u107 Z557 107),Z4873,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,Z5855,Z1608,Z1608⟩,⟨(R u113 Z2515 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨(R Z983 u87 87),(R (R Z5015 u12 12) u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,Z6562,Z1887,Z1887⟩,⟨Z2677,(R Z7366 u16 16),Z2677,Z2677⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4102 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1238 88),(R Z5355 u27 27),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2177,Z6907,Z2177,Z2177⟩,⟨(R u113 Z2924 113),Z7623,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z335,Z4720,Z335,Z335⟩,⟨(R (R Z1460 u76 76) u90 90),Z5754,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2327 109),(R Z7065 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4902,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1663,Z6062,Z1663,Z1663⟩,⟨(R u113 Z2551 113),(R Z7278 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3456⟩,⟨⟨(R u88 Z1016 88),(R (R Z5031 u12 12) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1959,(R (R Z6698 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4232,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1254,Z5392,Z1254,Z1254⟩,⟨(R u43 Z2221 43),(R Z6930 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2983,Z7739,Z2983,Z2983⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4750 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1513 93),Z5776,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2360 109),(R Z7158 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3193⟩,⟨⟨Z774,(R (R Z4942 u12 12) u76 76),Z774,Z774⟩,⟨Z1771,Z6206,Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z7303 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3517⟩,⟨⟨Z1039,(R (R Z5047 u12 12) u76 76),Z1039,Z1039⟩,⟨(R Z1993 u104 104),(R Z6765 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2774,Z7444,Z2774,Z2774⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2006,(R Z6775 u16 16),Z2006,Z2006⟩,⟨Z2780,Z7453,Z2780,Z2780⟩⟩,⟨⟨(R Z193 u76 76),Z4252,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1309 26),Z5407,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2227 107),Z6937,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2994 u90 90),(R Z7757 u104 104),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z384,Z4783,Z384,Z384⟩,⟨(R u93 Z1518 93),Z5781,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7169 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z813,(R (R Z4948 u12 12) u76 76),Z813,Z813⟩,⟨Z1779,(R (R Z6232 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z7310 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3585⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u88 Z1125 88),(R Z5252 u27 27),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2052,(R (R Z6817 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2818,(R (R Z7487 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z256 14),Z4576,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u26 Z1325 26),Z5507,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2245 43),Z6997,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),Z7791,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4848 u27 27),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5818,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R Z2486 u104 104) u128 128),Z7193,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3261 u128 128)⟩,⟨⟨Z906,(R (R (R Z4994 u12 12) u27 27) u76 76),Z906,Z906⟩,⟨Z1856,Z6416,Z1856,Z1856⟩,⟨Z2663,(R Z7348 u16 16),Z2663,Z2663⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4075 u12 12) u27 27) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1159 23),Z5298,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2068,(R (R Z6880 u64 64) u128 128),Z2068,Z2068⟩,⟨(R (R Z2862 u24 24) u64 64),Z7598,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4685,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1412,(R Z5693 u27 27),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z7027,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4880,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1625,Z5865,Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z7253,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3380⟩,⟨⟨Z989,(R (R Z5020 u12 12) u76 76),Z989,Z989⟩,⟨Z1913,Z6592,Z1913,Z1913⟩,⟨(R u49 Z2686 49),(R (R Z7377 u16 16) u104 104),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3710⟩⟩,⟨⟨⟨Z139,(R (R Z4113 u12 12) u76 76),Z139,Z139⟩,⟨(R u88 Z1243 88),Z5373,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2200,(R Z6917 u16 16),Z2200,Z2200⟩,⟨Z2946,Z7688,Z2946,Z2946⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4736 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5760,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2332 45),Z7098,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z4928 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6074,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩,⟨⟨Z1024,(R (R Z5036 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1968,Z6722,Z1968,Z1968⟩,⟨Z2750,Z7406,Z2750,Z2750⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R (R Z5056 u12 12) u76 76),Z1101,Z1101⟩,⟨Z2021,Z6784,Z2021,Z2021⟩,⟨Z2784,Z7457,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z225 65),Z4364,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1313 26),Z5414,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2232 107),Z6942,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2998 u90 90),(R (R Z7765 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u88 Z393 88),Z4791,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1532 26),Z5785,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3209⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4954 u12 12) u27 27) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1784,(R Z6280 u16 16),Z1784,Z1784⟩,⟨Z2639,(R Z7321 u16 16),Z2639,Z2639⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R Z5257 u27 27),Z1131,Z1131⟩,⟨Z2056,Z6851,Z2056,Z2056⟩,⟨Z2830,Z7517,Z2830,Z2830⟩⟩,⟨⟨(R u14 Z264 14),Z4592,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1388,(R Z5668 u27 27),Z1388,Z1388⟩,⟨(R u107 Z2269 107),Z7004,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R (R Z7802 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4864,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1582,Z5829,Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z7210,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4998 u12 12) u27 27) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1866,(R (R Z6448 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2670,(R (R Z7356 u16 16) u104 104),Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R (R Z4086 u12 12) u76 76),Z88,Z88⟩,⟨(R u23 Z1163 23),Z5303,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6888,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7604 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u23 Z310 23),Z4696,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1428 26),(R Z5698 u27 27),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2317 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R (R Z7850 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4886,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5962,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7259 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3395⟩,⟨⟨Z997,(R (R Z5024 u12 12) u76 76),Z997,Z997⟩,⟨(R u109 Z1930 109),(R (R Z6599 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R Z7384 u16 16) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4118 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1247 88),Z5378,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2204,(R Z6923 u16 16),Z2204,Z2204⟩,⟨(R u26 Z2961 26),(R (R Z7704 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z354,(R (R Z4743 u12 12) u76 76),Z354,Z354⟩,⟨(R u93 Z1498 93),Z5765,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7138,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3176⟩,⟨⟨Z752,(R (R Z4932 u12 12) u76 76),Z752,Z752⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨Z2575,(R Z7294 u16 16),Z2575,Z2575⟩,Z3493⟩,⟨⟨Z1029,(R (R Z5040 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1979,(R Z6732 u16 16),Z1979,Z1979⟩,⟨Z2760,Z7418,Z2760,Z2760⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5205,Z1105,Z1105⟩,⟨Z2041,(R (R Z6792 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2795,(R (R Z7467 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z232 65),(R Z4506 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1317 26),(R Z5449 u27 27),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2236 107),Z6962,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3016 43),(R (R Z7781 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4797,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u14 Z1536 14) 26),Z5792,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R Z2457 u16 16),(R Z7178 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4960 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z6314,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,(R (R Z7326 u16 16) u104 104),Z2648,Z2648⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1135 88),Z5272,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2060,(R (R Z6862 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2837 u87 87),(R (R Z7538 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z283,Z4624,Z283,Z283⟩,⟨Z1394,(R Z5679 u27 27),Z1394,Z1394⟩,⟨(R u107 Z2274 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3076,Z7823,Z3076,Z3076⟩⟩,⟨⟨(R u107 Z551 107),Z4868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1602 93),Z5843,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2511 113),Z7238,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩,⟨⟨Z970,(R (R Z5012 u12 12) u76 76),Z970,Z970⟩,⟨(R Z1884 u104 104),(R (R Z6532 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2674,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2674,Z2674⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4097 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1167 23),Z5309,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2155,(R (R Z6900 u64 64) u128 128),Z2155,Z2155⟩,⟨(R u88 Z2879 88),(R Z7618 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z330,Z4704,Z330,Z330⟩,⟨Z1446,(R Z5706 u27 27),Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R Z7059 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4897,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1657,(R Z6038 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2532 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨Z1004,(R (R Z5028 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1950,(R Z6661 u104 104),Z1950,Z1950⟩,⟨(R u113 Z2719 113),(R Z7390 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩,⟨⟨⟨Z177,Z4216,Z177,Z177⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5382,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨(R u43 Z2212 43),(R Z6927 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2973,(R (R Z7732 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4747 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1503 93),Z5772,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z767,(R (R Z4936 u12 12) u76 76),Z767,Z767⟩,⟨Z1756,Z6174,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R Z7300 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3501⟩,⟨⟨(R u88 Z1033 88),(R (R Z5044 u12 12) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1990 u104 104),Z6754,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2769,Z7435,Z2769,Z2769⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,Z5219,Z1115,Z1115⟩,⟨(R Z2047 u104 104),Z6811,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2804,(R (R (R Z7478 u64 64) u104 104) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z244,Z4560,Z244,Z244⟩,⟨(R u26 Z1321 26),Z5483,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2241 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z459,(R Z4841 u27 27),Z459,Z459⟩,⟨(R u93 Z1547 93),Z5807,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7186 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4964 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6340,Z1837,Z1837⟩,⟨Z2653,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2653,Z2653⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z5282,Z1139,Z1139⟩,⟨Z2064,(R Z6869 u104 104),Z2064,Z2064⟩,⟨Z2841,(R (R Z7560 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z295 u78 78),Z4644,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1408,(R Z5684 u27 27),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R Z7023 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3093,(R Z7833 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u107 Z558 107),Z4874,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1610 93),Z5856,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2516 113),Z7248,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨(R Z984 u87 87),(R (R Z5016 u12 12) u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1888 u104 104),(R (R Z6568 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2678,(R Z7367 u16 16),Z2678,Z2678⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4104 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1239 88),(R Z5357 u27 27),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2178,Z6908,Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z344,Z4724,Z344,Z344⟩,⟨(R Z1461 u90 90),Z5756,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2328 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 Z696 14),(R (R Z4921 u12 12) u76 76),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u88 Z1665 88),Z6066,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2552 113),(R Z7279 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨Z1018,(R (R Z5032 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1962,(R (R Z6700 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2731,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2731,Z2731⟩,Z3763⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4236,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1292 93),Z5393,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2222 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2984,(R (R Z7740 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4768,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1514 93),Z5777,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2361 109),(R Z7159 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3201⟩,⟨⟨Z775,(R (R Z4943 u12 12) u76 76),Z775,Z775⟩,⟨Z1772,Z6214,Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R Z7305 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3521⟩,⟨⟨Z1042,(R (R Z5048 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1994,(R Z6766 u16 16),Z1994,Z1994⟩,⟨Z2775,Z7445,Z2775,Z2775⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),(R (R Z5053 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,(R Z6777 u16 16),Z2017,Z2017⟩,⟨Z2781,Z7454,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R Z4266 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1310 26),Z5408,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2228 107),Z6939,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2995 u90 90),(R (R (R Z7758 u64 64) u104 104) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4787 u27 27),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1519,Z5782,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7170,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z823,(R (R Z4949 u12 12) u76 76),Z823,Z823⟩,⟨Z1780,(R Z6236 u16 16),Z1780,Z1780⟩,⟨Z2626,(R Z7316 u16 16),Z2626,Z2626⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R Z5253 u27 27),Z1126,Z1126⟩,⟨Z2053,Z6839,Z2053,Z2053⟩,⟨Z2819,(R (R Z7488 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u14 Z261 14),Z4580,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u26 Z1326 26),(R Z5664 u27 27),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2247 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R (R Z7793 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4859,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1572,Z5819,Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z7196 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4995 u12 12) u27 27) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1858,(R Z6426 u104 104),Z1858,Z1858⟩,⟨Z2664,(R Z7351 u16 16),Z2664,Z2664⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4076 u12 12) u27 27) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1160 23),Z5299,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2069,(R (R Z6883 u64 64) u128 128),Z2069,Z2069⟩,⟨(R Z2863 u24 24),(R Z7599 u104 104),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z300,Z4687,Z300,Z300⟩,⟨Z1413,(R Z5694 u27 27),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3102,(R (R Z7845 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u109 Z657 109),Z4882,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5866,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨Z2522,Z7255,Z2522,Z2522⟩,Z3392⟩,⟨⟨Z991,(R (R Z5021 u12 12) u76 76),Z991,Z991⟩,⟨(R u109 Z1918 109),Z6594,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),(R Z7379 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R Z4114 u12 12) u76 76),Z141,Z141⟩,⟨(R u88 Z1244 88),Z5374,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2201,(R Z6918 u16 16),Z2201,Z2201⟩,⟨(R u26 Z2950 26),Z7695,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4739 u12 12) u27 27) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1493 93),Z5761,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7106 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z747 u16 16),(R (R Z4929 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6078 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩,⟨⟨(R u88 Z1026 88),(R (R Z5037 u12 12) u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1969,Z6724,Z1969,Z1969⟩,⟨Z2754,(R (R Z7410 u64 64) u128 128),Z2754,Z2754⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨Z2022,Z6786,Z2022,Z2022⟩,⟨Z2785,Z7458,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),(R Z4476 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1314 26),Z5415,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2233 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R (R Z7768 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u88 Z396 88),Z4792,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u14 Z1533 14),Z5786,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7174 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z827 u78 78),(R (R Z4956 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6288 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R Z7322 u16 16),Z2645,Z2645⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3976 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),Z5268,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2057,Z6852,Z2057,Z2057⟩,⟨Z2834,Z7522,Z2834,Z2834⟩⟩,⟨⟨(R u14 Z267 14),Z4596,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1389,(R Z5669 u27 27),Z1389,Z1389⟩,⟨(R u107 Z2270 107),Z7005,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z512,Z4865,Z512,Z512⟩,⟨(R u23 Z1592 23),Z5830,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4999 u12 12) u27 27) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1873,Z6506,Z1873,Z1873⟩,⟨Z2671,(R Z7357 u16 16),Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4088 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1164 23),Z5305,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6892,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R Z7612 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z315,Z4700,Z315,Z315⟩,⟨Z1431,(R Z5699 u27 27),Z1431,Z1431⟩,⟨(R u109 Z2321 109),(R Z7037 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3108 45),(R (R Z7851 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4891,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5990,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z7261,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3397⟩,⟨⟨Z998,(R (R Z5025 u12 12) u76 76),Z998,Z998⟩,⟨(R u109 Z1931 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4120 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5379,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2205,(R Z6924 u16 16),Z2205,Z2205⟩,⟨(R u26 Z2962 26),(R (R Z7711 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z357,(R (R Z4744 u12 12) u76 76),Z357,Z357⟩,⟨(R u93 Z1499 93),Z5766,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z7140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z755,(R (R Z4933 u12 12) u76 76),Z755,Z755⟩,⟨Z1742,(R (R Z6098 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u49 Z2576 49),(R Z7296 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z1030,(R (R Z5041 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1986,Z6739,Z1986,Z1986⟩,⟨Z2762,Z7419,Z2762,Z2762⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,Z5206,Z1112,Z1112⟩,⟨(R Z2043 u104 104),Z6797,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u23 Z2796 23),Z7469,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4508 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1318 26),(R Z5451 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2238 107),(R Z6965 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R Z7782 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4798,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1537 26),Z5797,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7179 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4961 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z6316,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,(R Z7327 u16 16),Z2650,Z2650⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1136 88),Z5274,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2061,(R Z6863 u104 104),Z2061,Z2061⟩,⟨(R Z2838 u87 87),(R (R Z7551 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z286,Z4628,Z286,Z286⟩,⟨Z1395,(R Z5681 u27 27),Z1395,Z1395⟩,⟨(R u107 Z2276 107),(R Z7016 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3077 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4871,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1604,Z5852,Z1604,Z1604⟩,⟨(R u113 Z2512 113),(R Z7242 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨Z971,(R (R Z5013 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1885 u104 104),Z6542,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2675,(R (R Z7364 u16 16) u104 104),Z2675,Z2675⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4099 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1168 23),Z5311,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2175,(R Z6901 u16 16),Z2175,Z2175⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7619 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z331,Z4708,Z331,Z331⟩,⟨Z1448,(R Z5707 u27 27),Z1448,Z1448⟩,⟨(R u109 Z2325 109),(R (R Z7062 u16 16) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4900,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u88 Z1659 88),Z6046,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2549 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z1005,(R (R Z5029 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1955,Z6674,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩,⟨⟨⟨Z179,Z4220,Z179,Z179⟩,⟨(R u88 (R Z1252 u87 87) 88),Z5384,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u43 Z2213 43),(R Z6928 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2975,Z7736,Z2975,Z2975⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4748 u12 12) u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1509 93),Z5773,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2357 109),(R Z7152 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z772,(R (R Z4937 u12 12) u76 76),Z772,Z772⟩,⟨Z1768,Z6194,Z1768,Z1768⟩,⟨(R u113 Z2603 113),(R (R Z7301 u16 16) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩,⟨⟨(R u88 Z1034 88),(R (R Z5045 u12 12) u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1991 u104 104),(R (R Z6763 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2771,Z7442,Z2771,Z2771⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),Z5221,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2048,(R Z6812 u104 104),Z2048,Z2048⟩,⟨(R u23 Z2807 23),Z7479,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z247,Z4568,Z247,Z247⟩,⟨(R u26 Z1322 26),Z5496,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2242,Z6987,Z2242,Z2242⟩,⟨(R u107 Z3037 107),Z7787,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),(R Z4844 u27 27),(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u93 Z1549 93),Z5809,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R Z2483 u104 104),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4965 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,(R (R Z6346 u64 64) u128 128),Z1849,Z1849⟩,⟨Z2654,(R Z7343 u16 16),Z2654,Z2654⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5291,Z1140,Z1140⟩,⟨Z2065,(R Z6870 u104 104),Z2065,Z2065⟩,⟨Z2843,(R (R Z7563 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z296,Z4648,Z296,Z296⟩,⟨Z1409,(R Z5685 u27 27),Z1409,Z1409⟩,⟨(R u45 Z2309 45),(R Z7024 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3094,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z559 u76 76),Z4876,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1611 93),Z5857,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2517 113),Z7249,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3373⟩,⟨⟨(R Z985 u87 87),(R (R Z5017 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1889 u104 104),Z6574,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2679,(R Z7368 u16 16),Z2679,Z2679⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1240 88),(R Z5358 u27 27),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2180,(R Z6911 u104 104),Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4732,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5757,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2329,Z7073,Z2329,Z2329⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R Z4922 u12 12) u76 76),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨(R u88 Z1668 88),Z6068,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2553 113),(R Z7280 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3460⟩,⟨⟨(R u88 Z1020 88),(R (R Z5033 u12 12) u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1964,(R (R Z6710 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2734,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2734,Z2734⟩,Z3764⟩⟩,⟨⟨⟨Z190,Z4240,Z190,Z190⟩,⟨(R u93 Z1293 93),Z5395,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2223 43),Z6932,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2986,Z7746,Z2986,Z2986⟩⟩,⟨⟨Z380,(R Z4772 u27 27),Z380,Z380⟩,⟨(R u93 Z1515 93),Z5778,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2363 109),(R Z7160 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3202⟩,⟨⟨Z776,(R (R Z4944 u12 12) u76 76),Z776,Z776⟩,⟨Z1774,Z6218,Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3524⟩,⟨⟨(R Z1067 u29 29),(R (R Z5049 u12 12) u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1995 u104 104),(R Z6769 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2776,Z7449,Z2776,Z2776⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z5054 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2018,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2782,(R Z7455 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z200 1),Z4340,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1311 26),Z5409,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2229 107),(R Z6940 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u90 90),Z7760,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u88 Z387 88),Z4789,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u26 Z1530 26),Z5783,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7171 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4950 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1781,(R Z6252 u16 16),Z1781,Z1781⟩,⟨Z2628,(R Z7318 u16 16),Z2628,Z2628⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5255 u27 27),Z1127,Z1127⟩,⟨Z2054,Z6843,Z2054,Z2054⟩,⟨Z2821,Z7492,Z2821,Z2821⟩⟩,⟨⟨(R u14 Z262 14),Z4584,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u26 Z1327 26),(R Z5665 u27 27),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2248 43),Z7002,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3047,(R (R Z7795 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4860,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u23 Z1580 23),Z5825,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2505 49),Z7200,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4996 u12 12) u27 27) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1862,(R Z6428 u104 104),Z1862,Z1862⟩,⟨Z2665,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4082 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1161 23),Z5300,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2072,(R Z6885 u16 16),Z2072,Z2072⟩,⟨(R (R Z2864 u24 24) u64 64),Z7600,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u23 Z308 23),Z4688,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1424 26),(R Z5695 u27 27),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2315 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3103 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5868,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z992,(R (R Z5022 u12 12) u76 76),Z992,Z992⟩,⟨(R u109 Z1924 109),(R (R Z6597 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z7381 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3713⟩⟩,⟨⟨⟨Z160,(R (R Z4115 u12 12) u76 76),Z160,Z160⟩,⟨(R u88 Z1245 88),Z5375,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2202,(R Z6919 u16 16),Z2202,Z2202⟩,⟨Z2958,(R (R Z7696 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4741 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1494 93),Z5763,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z7128,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨(R Z748 u16 16),(R (R Z4930 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6080 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩,⟨⟨(R u88 Z1027 88),(R (R Z5038 u12 12) u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1975,(R Z6725 u104 104),Z1975,Z1975⟩,⟨Z2757,Z7414,Z2757,Z2757⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z5202,Z1103,Z1103⟩,⟨Z2035,Z6788,Z2035,Z2035⟩,⟨Z2786,Z7459,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z227 65),(R Z4484 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1315 26),Z5417,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z6950,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),(R (R Z7775 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z401 u104 104),Z4795,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1534,Z5789,Z1534,Z1534⟩,⟨Z2435,(R Z7175 u16 16),Z2435,Z2435⟩,Z3211⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4957 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1815 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z7323 u16 16),Z2646,Z2646⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4002 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),Z5269,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2058,Z6853,Z2058,Z2058⟩,⟨(R Z2835 u87 87),Z7532,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z270,Z4616,Z270,Z270⟩,⟨Z1390,(R Z5670 u27 27),Z1390,Z1390⟩,⟨(R u107 Z2271 107),Z7006,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z7819 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4866,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1599 93),Z5831,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2509 113),Z7218,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨Z936,(R (R (R Z5000 u12 12) u27 27) u76 76),Z936,Z936⟩,⟨Z1877,Z6518,Z1877,Z1877⟩,⟨Z2672,(R Z7358 u16 16),Z2672,Z2672⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4092 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1165 23),Z5306,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6897,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2870 88),Z7613,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u23 Z320 23),Z4701,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1438 u12 12) u27 27),(R Z5700 u27 27),(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R u109 Z2322 109),(R Z7053 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R (R Z7852 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u14 Z679 14),Z4894,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u88 Z1653 88),Z6014,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2529 49),Z7262,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨Z999,(R (R Z5026 u12 12) u76 76),Z999,Z999⟩,⟨Z1939,Z6638,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z7388 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4206 u27 27),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5380,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2206,(R Z6925 u16 16),Z2206,Z2206⟩,⟨(R u26 Z2964 26),(R Z7721 u104 104),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z360,(R (R Z4745 u12 12) u76 76),Z360,Z360⟩,⟨(R u93 Z1500 93),Z5769,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7141,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z758,(R (R Z4934 u12 12) u76 76),Z758,Z758⟩,⟨Z1754,(R (R Z6100 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z7297 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩,⟨⟨Z1031,(R (R Z5042 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1988,(R Z6742 u104 104),Z1988,Z1988⟩,⟨Z2763,(R (R Z7422 u64 64) u128 128),Z2763,Z2763⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5210 u27 27),Z1113,Z1113⟩,⟨(R Z2044 u104 104),(R (R Z6805 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u23 Z2797 23),(R Z7474 u104 104),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4512 u27 27),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1319 26),(R Z5453 u27 27),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2239 107),Z6966,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7783 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u14 Z1538 14) 26),Z5798,(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7183 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4962 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6326 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,(R Z7328 u16 16),Z2651,Z2651⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),Z5275,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2062,Z6865,Z2062,Z2062⟩,⟨(R Z2839 u87 87),(R Z7552 u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z289,Z4632,Z289,Z289⟩,⟨Z1397,(R Z5682 u27 27),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3078 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4872,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1605,Z5853,Z1605,Z1605⟩,⟨(R u113 Z2513 113),Z7246,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨Z982,(R (R Z5014 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1886 u104 104),Z6550,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2676,(R Z7365 u16 16),Z2676,Z2676⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4100 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5312,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2176,Z6903,Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z333,Z4716,Z333,Z333⟩,⟨Z1457,Z5753,Z1457,Z1457⟩,⟨(R u109 Z2326 109),(R Z7063 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4901,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R u88 Z1662 88),Z6058,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2550 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3455⟩,⟨⟨Z1009,(R (R Z5030 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1956,Z6694,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7393 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩⟩,⟨⟨⟨Z186,Z4224,Z186,Z186⟩,⟨(R u88 Z1253 88),Z5389,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u43 Z2214 43),(R Z6929 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2978,Z7737,Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4749 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1510 93),Z5774,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2358 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3189⟩,⟨⟨Z773,(R (R (R Z4940 u12 12) u27 27) u76 76),Z773,Z773⟩,⟨Z1770,Z6198,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R Z7302 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩,⟨⟨Z1035,(R (R Z5046 u12 12) u76 76),Z1035,Z1035⟩,⟨(R Z1992 u104 104),(R Z6764 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2772,(R (R Z7443 u64 64) u128 128),Z2772,Z2772⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R Z5248 u27 27),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2050,Z6813,Z2050,Z2050⟩,⟨Z2815,(R (R Z7482 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z249 14),Z4572,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u26 Z1323 26),Z5499,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2243 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),Z7788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R Z4845 u27 27),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u93 Z1554 93),Z5811,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2484 u128 128),Z7191,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨Z883,(R (R (R Z4992 u12 12) u27 27) u76 76),Z883,Z883⟩,⟨Z1850,(R (R Z6348 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2659,(R Z7344 u16 16),Z2659,Z2659⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4056 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z5295,Z1141,Z1141⟩,⟨Z2066,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2066,Z2066⟩,⟨Z2846,(R (R Z7587 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z297 u78 78),Z4676,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1410,(R Z5687 u27 27),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R Z7025 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7839 u64 64) u104 104) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z618,Z4878,Z618,Z618⟩,⟨(R u93 Z1614 93),Z5862,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2518 113),Z7250,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3375⟩,⟨⟨Z986,(R (R Z5018 u12 12) u76 76),Z986,Z986⟩,⟨Z1890,(R Z6578 u104 104),Z1890,Z1890⟩,⟨Z2680,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2680,Z2680⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4110 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1241 88),(R Z5360 u27 27),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2197,Z6912,Z2197,Z2197⟩,⟨(R u113 Z2937 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z348,(R (R Z4734 u12 12) u76 76),Z348,Z348⟩,⟨(R (R Z1463 u76 76) u90 90),Z5758,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2330 45),Z7078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,(R (R (R Z4925 u12 12) u27 27) u76 76),Z724,Z724⟩,⟨(R Z1674 u128 128),Z6070,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2554 113),(R Z7281 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3462⟩,⟨⟨(R u88 Z1021 88),(R (R Z5034 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1965,(R (R Z6712 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2748,Z7402,Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4246,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1304 u90 90),Z5399,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),Z6933,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2989,(R (R Z7747 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z381,Z4781,Z381,Z381⟩,⟨(R u93 Z1516 93),Z5779,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3203⟩,⟨⟨Z811,(R (R Z4946 u12 12) u76 76),Z811,Z811⟩,⟨Z1775,Z6226,Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R Z7307 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3525⟩,⟨⟨(R u93 Z1076 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R Z6770 u16 16),Z1996,Z1996⟩,⟨Z2777,Z7451,Z2777,Z2777⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29780 ok29780)
