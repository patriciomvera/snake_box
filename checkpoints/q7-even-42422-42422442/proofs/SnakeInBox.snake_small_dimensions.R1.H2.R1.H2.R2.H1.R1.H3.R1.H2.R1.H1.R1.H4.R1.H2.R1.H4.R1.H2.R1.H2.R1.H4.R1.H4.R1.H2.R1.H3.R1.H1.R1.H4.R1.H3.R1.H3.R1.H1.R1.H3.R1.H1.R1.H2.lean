import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s10948 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 62129453998121) (lf 112163608428616) (lf 77978150488493595035746308)) (node (lf 10671538318) (lf 17249050849) (lf 1153035862943596552) (lf 10671538318)) (node (lf 1646665) (lf 3285391) (lf 1646665) (lf 1646665)) (node (lf 2023641) (lf 1080980466318344216) (lf 2023641) (lf 2023641))) (node (node (lf 4899151881) (lf 16175194343) (lf 138552290541646) (lf 4899151881)) (node (lf 1958065) (lf 3277077) (lf 936856485370658884) (lf 1958065)) (node (lf 112713566560397) (lf 548888) (lf 112713566560397) (lf 112713566560397)) (node (lf 15101272265) (lf 131951999451166) (lf 15101272265) (lf 15101272265))) (node (node (lf 1225023082331226124) (lf 132507192107217) (lf 1080987063388209206) (lf 1225023082331226124)) (node (lf 1396180759362191382) (lf 3178813) (lf 140753059119208) (lf 1396180759362191382)) (node (lf 6510223437) (lf 131954482479158) (lf 6510223437) (lf 6510223437)) (node (lf 778319) (lf 15033172008) (lf 778319) (lf 778319))) (node (node (lf 10330573011789929414664) (lf 1693419988264583256) (lf 9298239993616737894484) (lf 10330573011789929414664)) (node (lf 565315) (lf 3440975) (lf 565315) (lf 565315)) (node (lf 1745107) (lf 15033171992) (lf 1745107) (lf 1745107)) (node (lf 15436906690) (lf 13422362678) (lf 15436906690) (lf 15436906690)))) (node (node (node (lf 13221568645) (lf 131957033566408) (lf 13422755912) (lf 13221568645)) (node (lf 15101075617) (lf 17248821441) (lf 91270203031590) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 3375481) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023575) (lf 1135039055815114776) (lf 2023575) (lf 2023575))) (node (node (lf 13422895238) (lf 1958119) (lf 138552693194836) (lf 13422895238)) (node (lf 4362477609) (lf 3473689) (lf 101166881407024) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 131954482479128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 761883) (lf 8855301933377975222302) (lf 761883) (lf 761883))) (node (node (lf 1243006692703223812) (lf 66528306159701) (lf 8855392024062220468288) (lf 1243006692703223812)) (node (lf 174826577117214) (lf 3375425) (lf 140753864425588) (lf 174826577117214)) (node (lf 7584096337) (lf 10603446296) (lf 7584096337) (lf 7584096337)) (node (lf 12986944728738600517712) (lf 131948911968296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10738630796) (lf 68727329366077) (lf 17181179999) (lf 10738630796)) (node (lf 46734412161093) (lf 3359063) (lf 46734412161093) (lf 46734412161093)) (node (lf 102762974726248130400632852) (lf 112155286749208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15638241445) (lf 15033172022) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13221798021) (lf 68727060930637) (lf 123158993305676) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 1157563658807279808) (lf 12349341756) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 3473785) (lf 5302231115) (lf 5302231115)) (node (lf 5973385241) (lf 86869471985694) (lf 5973385241) (lf 5973385241))) (node (node (lf 13691363460) (lf 62129722695761) (lf 16107110512) (lf 13691363460)) (node (lf 16107700401) (lf 3440927) (lf 140749837828144) (lf 16107700401)) (node (lf 1071971074416623758) (lf 131954482479144) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1720522) (lf 8855446048566051340318) (lf 1720522) (lf 1720522))) (node (node (lf 14295408773) (lf 16980549845) (lf 8855365006862502707272) (lf 14295408773)) (node (lf 175926223011888) (lf 3547567) (lf 1153055660864077932) (lf 175926223011888)) (node (lf 132505178595529) (lf 131948911853592) (lf 132505178595529) (lf 132505178595529)) (node (lf 141302345441441) (lf 1135017065582231592) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10738630796) (lf 17181941996) (lf 116012436029500) (lf 10738630796)) (node (lf 117111478853765) (lf 3375457) (lf 117111478853765) (lf 117111478853765)) (node (lf 1098995421161226388) (lf 1080969471201902616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547845) (lf 109964048269376) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 4765048839) (lf 1135039063399366860) (lf 116562057658446) (lf 4765048839)) (node (lf 57727112241161) (lf 3514795) (lf 127554087092286) (lf 57727112241161)) (node (lf 1679437) (lf 3391869) (lf 1679437) (lf 1679437)) (node (lf 5973286937) (lf 112160789856286) (lf 5973286937) (lf 5973286937))) (node (node (lf 13892837519) (lf 13577312605488510795824) (lf 1080973869248479286) (lf 13892837519)) (node (lf 12416491669) (lf 3227943) (lf 17181376574) (lf 12416491669)) (node (lf 5436465225) (lf 14228676692) (lf 5436465225) (lf 5436465225)) (node (lf 6241820749) (lf 13422362664) (lf 6241820749) (lf 6241820749))) (node (node (lf 3691241495) (lf 8121147507) (lf 8855365009061525962828) (lf 3691241495)) (node (lf 106115221553312) (lf 3424585) (lf 106115221553312) (lf 106115221553312)) (node (lf 132506252353737) (lf 13422362648) (lf 132506252353737) (lf 132506252353737)) (node (lf 140752589619360) (lf 1135030259721961512) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 10551960982613777399822) (lf 2097398) (lf 140748226887688) (lf 10551960982613777399822)) (node (lf 1630279) (lf 3490145) (lf 1630279) (lf 1630279)) (node (lf 974871) (lf 1135017065582231576) (lf 974871) (lf 974871)) (node (lf 7986864231) (lf 123158187999296) (lf 7986864231) (lf 7986864231))))) (node (node (node (node (lf 1106053) (lf 66527500509225) (lf 116561655005256) (lf 1106053)) (node (lf 12953329823) (lf 17249050817) (lf 1153049057083326472) (lf 12953329823)) (node (lf 57729259987013) (lf 3441009) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777815) (lf 1135023662652096536) (lf 1777815) (lf 1777815))) (node (node (lf 4899282953) (lf 16175194319) (lf 123159530176596) (lf 4899282953)) (node (lf 16040468623) (lf 3375385) (lf 140753058922600) (lf 16040468623)) (node (lf 130305886871693) (lf 1597464) (lf 130305886871693) (lf 130305886871693)) (node (lf 123159866671304) (lf 10604183582) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 1225023082331226120) (lf 132507057660081) (lf 1135030259721961526) (lf 1225023082331226120)) (node (lf 1573049) (lf 3195197) (lf 1071986466035187820) (lf 1573049)) (node (lf 7583965261) (lf 1080969471201902627) (lf 7583965261) (lf 7583965261)) (node (lf 778271) (lf 16107044904) (lf 778271) (lf 778271))) (node (node (lf 1261056275853262856) (lf 1693419988264484952) (lf 9298240000213807661152) (lf 1261056275853262856)) (node (lf 1614019) (lf 3457359) (lf 1614019) (lf 1614019)) (node (lf 1728707) (lf 16107044888) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 13690830902) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 10000375941) (lf 7449976939) (lf 138551887888456) (lf 10000375941)) (node (lf 123158188531870) (lf 141304224686305) (lf 101166882226224) (lf 123158188531870)) (node (lf 99135754527527676485861384) (lf 3408249) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6510288981) (lf 10603528222) (lf 6510288981) (lf 6510288981))) (node (node (lf 13422895236) (lf 1958095) (lf 131956428636256) (lf 13422895236)) (node (lf 7583703081) (lf 3490073) (lf 936849889374634032) (lf 7583703081)) (node (lf 1071971074416656582) (lf 13087522846) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 680011) (lf 8855337962174994251806) (lf 680011) (lf 680011))) (node (node (lf 1220741) (lf 68727597867093) (lf 8855446067257749012544) (lf 1220741)) (node (lf 1581121) (lf 3440961) (lf 1153049061109858372) (lf 1581121)) (node (lf 114912858317001) (lf 1080950779503951896) (lf 114912858317001) (lf 114912858317001)) (node (lf 1585320401457348696) (lf 1080969471201902632) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1310868) (lf 14020088513050675347548) (lf 101166881595440) (lf 1310868)) (node (lf 97926681079912863791333380) (lf 3424599) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1098997070630109380) (lf 116553870131224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443613413) (lf 16107044918) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 2617319431) (lf 139104396091621) (lf 131955086458956) (lf 2617319431)) (node (lf 15436406918) (lf 3252619) (lf 12349341758) (lf 15436406918)) (node (lf 7181279307) (lf 3506553) (lf 7181279307) (lf 7181279307)) (node (lf 8120967257) (lf 10603642910) (lf 8120967257) (lf 8120967257))) (node (node (lf 1171471) (lf 62129722695729) (lf 138554572243056) (lf 1171471)) (node (lf 1515669) (lf 3473695) (lf 8707800048277673082928) (lf 1515669)) (node (lf 1712209) (lf 1597494) (lf 1712209) (lf 1712209)) (node (lf 6510321749) (lf 1080950780041494558) (lf 6510321749) (lf 6510321749))) (node (node (lf 1237015) (lf 16443547861) (lf 8855392028460266979400) (lf 1237015)) (node (lf 141300197695665) (lf 3293509) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506252353743) (lf 138546786926616) (lf 132506252353743) (lf 132506252353743)) (node (lf 141302345375905) (lf 1008922871206674472) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1302559) (lf 16980541676) (lf 116012436029502) (lf 1302559)) (node (lf 8412670172896167502018) (lf 3408225) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 729159) (lf 927851479636181016) (lf 729159) (lf 729159)) (node (lf 15369543845) (lf 112163071557696) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 9597689991) (lf 131957302001868) (lf 123159127523406) (lf 9597689991)) (node (lf 57727649128485) (lf 3547567) (lf 129753110380606) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 3416479) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8120901657) (lf 113260301500446) (lf 8120901657) (lf 8120901657))) (node (node (lf 3288457229) (lf 13577312605488242360368) (lf 954875276826345526) (lf 3288457229)) (node (lf 16443187349) (lf 3359031) (lf 1044949475108126800) (lf 16443187349)) (node (lf 6510223439) (lf 15033983072) (lf 6510223439) (lf 6510223439)) (node (lf 8389369941) (lf 13690830888) (lf 8389369941) (lf 8389369941))) (node (node (lf 10671546503) (lf 8121147447) (lf 8855392030659290234956) (lf 10671546503)) (node (lf 140750441873568) (lf 3457353) (lf 140750441873568) (lf 140750441873568)) (node (lf 1080978823360118984) (lf 13690830872) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140752589553824) (lf 131949449314344) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 10551960982613777367054) (lf 2097390) (lf 8560081958509419560968) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 3514795) (lf 5302198343) (lf 5302198343)) (node (lf 103367511432038938879508502) (lf 954875276826345496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 6912794663) (lf 131954281152576) (lf 6912794663) (lf 6912794663))))) (node (node (node (node (lf 13020217476) (lf 131957033582820) (lf 123158724870216) (lf 13020217476)) (node (lf 15100813471) (lf 17248952545) (lf 1153055654153191432) (lf 15100813471)) (node (lf 57729796874311) (lf 3457393) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023635) (lf 1080987063388209176) (lf 2023635) (lf 2023635))) (node (node (lf 40134926082057) (lf 1974511) (lf 131955623329876) (lf 40134926082057)) (node (lf 1958031) (lf 3408153) (lf 140753864228980) (lf 1958031)) (node (lf 1062963875027697804) (lf 13086670872) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 761931) (lf 138549069316126) (lf 761931) (lf 761931))) (node (node (lf 1225023082331209736) (lf 132506789224625) (lf 1135039055815114806) (lf 1225023082331209736)) (node (lf 21207416893) (lf 3244349) (lf 1099008063799459948) (lf 21207416893)) (node (lf 6510223433) (lf 1080969471201927232) (lf 6510223433) (lf 6510223433)) (node (lf 1843297) (lf 983080) (lf 1843297) (lf 1843297))) (node (node (lf 2080595987) (lf 1693419988130267224) (lf 17181179987) (lf 2080595987)) (node (lf 1663171) (lf 3539279) (lf 1663171) (lf 1663171)) (node (lf 64327135043605) (lf 983064) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906709733) (lf 13825065014) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 11074117765) (lf 1941613) (lf 113263388508236) (lf 11074117765)) (node (lf 319523) (lf 141304224555201) (lf 96767761170480) (lf 319523)) (node (lf 128107132035209) (lf 3424633) (lf 128107132035209) (lf 128107132035209)) (node (lf 5973385289) (lf 900806791724859422) (lf 5973385289) (lf 5973385289))) (node (node (lf 1155085) (lf 1974385) (lf 15033368672) (lf 1155085)) (node (lf 7583834161) (lf 3522841) (lf 1044936280431722544) (lf 7583834161)) (node (lf 936862535504150670) (lf 327715) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1007691) (lf 900806794946347038) (lf 1007691) (lf 1007691))) (node (node (lf 14295408773) (lf 139104664461525) (lf 7600977402648716738632) (lf 14295408773)) (node (lf 35738356260913) (lf 3506497) (lf 1153055658179723332) (lf 35738356260913)) (node (lf 123709085573325) (lf 327704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1585320401457348688) (lf 954873077803057192) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1310860) (lf 140754468897004) (lf 116010826203184) (lf 1310860)) (node (lf 117111747322053) (lf 3539287) (lf 117111747322053) (lf 117111747322053)) (node (lf 972894631594852500) (lf 123151745204248) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 15906676933) (lf 983094) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 4764803079) (lf 139104396091597) (lf 13691191372) (lf 4764803079)) (node (lf 26940786663461) (lf 3260675) (lf 17181376672) (lf 26940786663461)) (node (lf 13893214411) (lf 3187075) (lf 13893214411) (lf 13893214411)) (node (lf 6510288921) (lf 105563719991326) (lf 6510288921) (lf 6510288921))) (node (node (lf 5301854223) (lf 62129722499121) (lf 16912449656) (lf 5301854223)) (node (lf 2007225) (lf 3490079) (lf 1153049059767681072) (lf 2007225)) (node (lf 5436465229) (lf 13087801408) (lf 5436465229) (lf 5436465229)) (node (lf 6510321741) (lf 442408) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080579607) (lf 138554908639444) (lf 9298167929425630068808) (lf 2080579607)) (node (lf 141300197695649) (lf 3293511) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709085556937) (lf 442392) (lf 123709085556937) (lf 123709085556937)) (node (lf 140752589619408) (lf 1080980466318344232) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10551960965571011592206) (lf 140754468897004) (lf 87970057535496) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 3440993) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974919) (lf 954873077803057176) (lf 974919) (lf 974919)) (node (lf 7047274567) (lf 113262583201856) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 11208302727) (lf 138554573168844) (lf 131955220676686) (lf 11208302727)) (node (lf 57727112224777) (lf 3457297) (lf 134151156957246) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 3383707) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15101272277) (lf 116558836432926) (lf 15101272277) (lf 15101272277))) (node (node (lf 3288457225) (lf 13577312604388730732592) (lf 1008922871206674486) (lf 3288457225)) (node (lf 134152767963284) (lf 3424567) (lf 1062963873617641552) (lf 134152767963284)) (node (lf 7583965263) (lf 16107724912) (lf 7583965263) (lf 7583965263)) (node (lf 8389369933) (lf 13825065000) (lf 8389369933) (lf 8389369933))) (node (node (lf 10330573011789929414664) (lf 2023655) (lf 9298239990318203011150) (lf 10330573011789929414664)) (node (lf 140750441808032) (lf 3391821) (lf 140750441808032) (lf 140750441808032)) (node (lf 1080987069898670284) (lf 13825064984) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 106994141370981130044981282) (lf 1135039055815114792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10738720918) (lf 2015470) (lf 1153018270757289992) (lf 10738720918)) (node (lf 98531217785703672605851654) (lf 3539297) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1777875) (lf 954876376337989656) (lf 1777875) (lf 1777875)) (node (lf 66528037642313) (lf 12885884992) (lf 66528037642313) (lf 66528037642313))))) (node (node (node (node (lf 4630683653) (lf 131957033582792) (lf 131954818023496) (lf 4630683653)) (node (lf 123708011454623) (lf 17248952513) (lf 90170691403812) (lf 123708011454623)) (node (lf 57729259970569) (lf 3482023) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728663) (lf 1135030259721961496) (lf 1728663) (lf 1728663))) (node (node (lf 109960357789828) (lf 16040911055) (lf 14228062292) (lf 109960357789828)) (node (lf 1450033) (lf 3424537) (lf 1153055656032239652) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 109964249595928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1007709) (lf 1080950779504148510) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 2007157) (lf 8855337980866691924032) (lf 1220629)) (node (lf 35738356211743) (lf 3211583) (lf 140753327554668) (lf 35738356211743)) (node (lf 7583965257) (lf 1080987068958376032) (lf 7583965257) (lf 7583965257)) (node (lf 12986944728738600517712) (lf 16912449576) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2080595979) (lf 2072701) (lf 17181597856) (lf 2080595979)) (node (lf 1613893) (lf 3391829) (lf 1613893) (lf 1613893)) (node (lf 102762974726248130400632900) (lf 16912449560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443580645) (lf 14227767350) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 13221601413) (lf 68727060930661) (lf 116561923440716) (lf 13221601413)) (node (lf 15302172804) (lf 141303419248833) (lf 1062946279820984368) (lf 15302172804)) (node (lf 1663051) (lf 3449251) (lf 1663051) (lf 1663051)) (node (lf 8120901717) (lf 1080950779504033822) (lf 8120901717) (lf 8120901717))) (node (node (lf 13758472325) (lf 62129856913457) (lf 138553498501216) (lf 13758472325)) (node (lf 16174817457) (lf 3359007) (lf 1062950678941237296) (lf 16174817457)) (node (lf 1071971074416656526) (lf 1597480) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 614427) (lf 8855392005370522796062) (lf 614427) (lf 614427))) (node (node (lf 1745045) (lf 16980549861) (lf 8855355999663247949896) (lf 1745045)) (node (lf 175926223028272) (lf 3522881) (lf 1153055660595642472) (lf 175926223028272)) (node (lf 123709085573321) (lf 109955994943512) (lf 123709085573321) (lf 123709085573321)) (node (lf 1585320401457315920) (lf 1080973869248479272) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1212556) (lf 17181942004) (lf 950373882396278832) (lf 1212556)) (node (lf 125908377215173) (lf 3318163) (lf 125908377215173) (lf 125908377215173)) (node (lf 1098997070630109332) (lf 131948911968280) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 15906676901) (lf 16912449590) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 4764852231) (lf 139104127590605) (lf 138552156323916) (lf 4764852231)) (node (lf 57727649128487) (lf 3482023) (lf 10737926204) (lf 57727649128487)) (node (lf 113263389532354) (lf 3219847) (lf 113263389532354) (lf 113263389532354)) (node (lf 8120901705) (lf 109961766567966) (lf 8120901705) (lf 8120901705))) (node (node (lf 10671480967) (lf 62129454063665) (lf 1080969471201902646) (lf 10671480967)) (node (lf 2007189) (lf 3162407) (lf 1153051258790969392) (lf 2007189)) (node (lf 53331750412361) (lf 13423370312) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389402717) (lf 12885426216) (lf 8389402717) (lf 8389402717))) (node (node (lf 3691192343) (lf 2023543) (lf 9298239987019668127816) (lf 3691192343)) (node (lf 141300197630113) (lf 3375433) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506252353741) (lf 12885426200) (lf 132506252353741) (lf 132506252353741)) (node (lf 123709555343520) (lf 1080987063388209192) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 10551960982613777399830) (lf 17181884654) (lf 936836692550746120) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 3473761) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 581655) (lf 1080973869248479256) (lf 581655) (lf 581655)) (node (lf 7047274535) (lf 116561118134336) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 2751668233) (lf 1957999) (lf 13825409102) (lf 2751668233)) (node (lf 57727649128457) (lf 3522833) (lf 17181179966) (lf 57727649128457)) (node (lf 114912724082829) (lf 286744) (lf 114912724082829) (lf 114912724082829)) (node (lf 14564368585) (lf 123155906297886) (lf 14564368585) (lf 14564368585))) (node (node (lf 5436219407) (lf 132507192107241) (lf 1080980466318344246) (lf 5436219407)) (node (lf 1396180759832092694) (lf 3506487) (lf 1062977067757174888) (lf 1396180759832092694)) (node (lf 5436448841) (lf 1597560) (lf 5436448841) (lf 5436448841)) (node (lf 794719) (lf 14227767336) (lf 794719) (lf 794719))) (node (node (lf 1261056275853262868) (lf 13872496543863466164312) (lf 8855446078252865290324) (lf 1261056275853262868)) (node (lf 1153027619828400288) (lf 3359055) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 696403) (lf 14227767320) (lf 696403) (lf 696403)) (node (lf 1892581) (lf 12885426230) (lf 1892581) (lf 1892581))) (node (node (lf 10738720910) (lf 17249050865) (lf 1044936277747367944) (lf 10738720910)) (node (lf 13893181639) (lf 3309923) (lf 13893181639) (lf 13893181639)) (node (lf 1777863) (lf 1008922871206674456) (lf 1777863) (lf 1777863)) (node (lf 66528037642281) (lf 138551351017536) (lf 66528037642281) (lf 66528037642281))))))
set_option maxRecDepth 524288 in
private def p10948 : Prog := (q (q (ReplayFast.packedGroup 6 0x5be14282ae821b0ff41ab801907f607fc0b780b1003e02ac156847d096a068408681d482df0ff400c83fb03fe0d5c058801f015605bc00181df08f505be0cd81a102de0c34189830f05f60c0c155824102aa075c1f98133047a08441264241810a0904031416f84ca05bc126c28107fd090602a8394847f007c00c416b842205aa03ac075035e049a0e5c057038f06540df806309fa071a0d1c19509b20a6c17e4137818604da0b7c24b07ee05840b7413780320d5c1fe83f90396060412683f1034604dc1ff81b7077904de00c83f107fa080c15384ad066a09dc111822107ea09b409b823f048212ea153c35700320fc401283fd040609fc0ef800308fd09360cf83df07ed072e00c835707fa0fe412683ff036e13041fb816102de00640ca81bf03960be417a82fb061e0c4c153834c8983065426c82f905ea0bec1878313054e1302126c24d07bf0fe40d98357032a06fc0e582f5061e0a9c00c801f00c6015c1ef416f848e013c0b744c184960d361308179078d09361a683f684430934110434d82c2013c1a644ad87fa00641f8820303be13020aac15503ad0ef60df84ad05f20bd417d830f06260a9c1de42db860e05d416d8108877b066c0128203077912e60df81ca8963096c13044a98336009410184a380c60eac13140778386015403b4311808e03b216fc31105bd0b6618782d8877b0ef4031446d84fe13ba0e8c22303a111ae12d82628783080c01180e9021505ae088811c81df05ac01580ef04350b060e182c0877b05e4131431d81d2132a16bc13303860abc0a98157077a0fc41fa83f305ae00d407d8111063a0f021dec2af02a60fc41de83f4889b015402f43c7803e018a1e2c0ff09e90f0e10382a885a3077c251429f85a20a7a156c01900060ab423e43c185be049a172c31d05bd0ab600f802306b104a615681c102520b4417243bf85160aba015c16100550ece0b083b2877b080c0cb802301f604e408443bb84fe0896112827a860b0c1c18243b780ae030404c806286330edc18c432f83360cba15bc2b704c101460288004877304540d84291844a0a421dbc31b06150ed614182788717057c1258168869b09440b7431580aa13da160c077089a033a15bc4e50615006615b83c700320f141da825b062a0e2c0e18059076e02241e0834d032606dc16081cb05f20bd417d830f06260a9c1308063048e092c01083b88533058414c43b7876a0c541c58059069a01ac160c3b5078a066c12d804705820cbe02f83ab09b90c5600c8083062a0f04196c07d0512060c0ec43158032020c15b83c7078a0ed412d81bf032606dc0e582f905f60c4c03582c109ba0d3215dc31d05750ba6185826085830adc1e383c50496013c1df42b780320cbc0fdc28304de09c40f580a3811e09e2048c31d05d205ea047c25d03c100661da83b70146006404280c30716031c25c81d3050a0f0c05880ad095611b409e814303620ef408a83ba80330ed41e2825b078206fc0c9834d0186015c00c83c7036e072c17c82f505f60c3c18982a709ba017c123824b008e0efc0b08171011e02f200cc3c10962099c1da834d00ae030c1e28193037e0edc12d832d09ae0c7415d82e904fe0f0c05880ad018211ac254817b03f6006404882b7062a0b0406244f984b602fa26bc057078a064c12d830905460bc426e83ad00be13641238021008e0ee61df80ed033e0ee2258c0c309610abe0ac81a103a9028e061849501460a1428440a387820ed41db80a307160f141a6819b018e070c02c806b09f2011c18e805f055e0a9c26b830f03520bd40e54509876e0f0c05880ad09150b3e16882ce85c70c1c17145078042018a279c25104dd12c61db827b09e6089405884b081470edc03e807f0312030c13e80a309e6122a282c28d03b1140e14081d88a03055c0ea42bd861e0af227fc05f09fb0bd427dc30f054d13e615184f789d2017a27ac223025503b60b0816e805703b40b5402985f60be2001c029000600aa279c0ad044a0f0a278c22903c113be1128276844308840f042e78322057c17344ed85f20bec16644eb842a09c2274c04700d512b60ca81ca88b3057c0c5816909ce1362173c16900be0b9c18d82a488a300d402142b585f60ad2227c2f905f60c4a226c2af063a0b221edc19f02d90ece076816c875b066c03143ab86260e4617d82aa83cb0794102438f83020742169c2ef05a5048e09181b0871b04840d842c5858a0312188c31d06110ae607281b08537018c149c29b055907ce14982b88023038c00881f301ed0a660cf816e811f00440f9808e852f06740eb41f7863a0aba09ac1f7052e113c09a8450852f050c09e844c83ef051c09f813908b1004e00981f7012108de1ee83db04960f5211ac1e704a90826067830d061e0b2a0e8c1d104ed0806100838d075a07fc1d5406186220c4c14b829905b60aac084817700c1081e18382da840308041c881fd071d080610082030765077e10481df040d04b60a68115025908c61188237046a12fa118c4ad046212ba273c2f309cb0c6c17344e381fe04540a5812c8263053c07f813089c305540ea44df8386066c02a807b00c60abc18e82a2842f085c0f044dd8336098226dc0c709ad13660df818b0366072a26bc05900ed046e0da8141023513560df8149032a073a269c1b5037e05040e3c195038d) (q (ReplayFast.packedGroup 6 0x39c023804f04ee11341c040e7828206f40c984b905ea13ec15382f3054205b412d82610496089c17c832901ce0e02113c3d50662039a0b6c16d06dd00460cf801082db015419740e782c2046403781b1005a043c08b811b01ce05c40b682530302089c13e432f861e0f22177c1f90712118c26982f105ea0aec15384fb088a064c12d8307076e0f72077c273033e03ba07ac44d09fa0b72038c2ef00e203d215ac281043506b60d684b683a7015415f82bb07220ad416483ad00f600f406741ad891e074c25941a7834e06b2171c19b05c50c66140827884d70c641354071809601c2196c0e90406132a148c279052209f2190c1d9030209e218fc06b00da002c018431b8342053c0eb4317837a03a40b3417f82fe075a188c19d009e03b2119c1ff03fa0d3a118c23104650c3e0cd83c68213066c0844175833605d2183c19b08d50b9e0cd82e6856f066c15b4301833a05b217fc08706590bee182823c81c7038c027816c85db124c066848a85d3013c035416381ca058c0d84277832609da046c0b300d5004e04680128137022c03540938136006200ec01d01250b8e02a84a284eb032c0454233897a12ac11984ba8473064c0e7823905ed07c60f681f104e90ace14f82fc856306740ec41c1832a051401081cf09fa0b9a07ec27101fa09ba089c2a709f60702015c19f00560ecc123804702250a5604680c084730c1411c41ab85660b8c15881c30355042e0cd81fd0042018c1e1810a835700d407d82950356049a11dc22b04f5017e0cd805e83bb066c10741c1833609b4174805e8227096c11d400f8016003c0b640fd8426070200ac1ab0222044c04881dd002a03f216ec19509710b560d982d485b3020c03541c98366062c0a081c8800b016c00242b7831e065c1ba418383b2060c03e416784960adc0b342d384b608fa15cc4ff09a50a1e02b805e8507092c176424182a6076a11fc18f049606ec176423b80ae0cba0abc15703b508860d081d881e305240e6404d81e20134120420b8496098202ec10d0112043402e81f983f20a0c13881eb076a061415c808e80bb043402e820b03f60d8a105c08304160e7c1ce83a5060203ac17f420b841607ec215420b847e10940fdc287044903ae110844f09b10176086808905f603ac02e8361080a0fa4010820b0859017608680eb00ba0bec11d81f9048e07ec213840307ce008408441fb83f6136202ec05d05f60d84211842f01d610141f48021085a097e125810883970624040405d81d60bec0e5805d06b20d7c1b381fd09b2092c17a82a704be05a612d835480bb03ac02e8429080606dc1de801880bb0434075808309b20bd415382d909f601740b4839680bb052402e420f8042082e0fe817483970d940868435084e06ec0e541fb85ea0a9c0fc8247041d03ae07581fb021905a60d9814900aa05a20fdc20b067607ea105c20b04770c8c0fd420b841608ec12cc33903f508ee26c82f5054e083e107826d066607ea107c33f03f5082e12381f9850609ba0e5c149039503ae075842302920b7400c41698032007c0e340eb85f603ac21784d907de10d417a82a708d607fc00c40eb85f60c1c1b0810109b20bcc272814903760c3c0b38169000e0bdc18282f5054e0c8418f8365003202ac0ff823b04be08f410581f904b2084410781dd05a603aa187c24b06c90c1e08682fb061e020c1cf8055060e10b400c830d803e0c34189839100c50c3e26c82f5054e043417d823f0602092c00c830d83fe0992183c24b0859072e0e580188603020c1d141cb803e071c0e5805505ff020c1c942fb85f60d7c0ca842285f706440c58360847f01540d1c23f03450be600f81ca85bb0d7c21483e70846007c0db81ca844f089c0f0412b806a0b7207bc0f700dd03fe07f812a835b06b408e42138426023a177c00f01e90b5616a81688243020401bc03700090176010805c80d305840d8816d00d2003c09080308253015401a812900bd0bb615b8168839313fc0e440f7801e03da03ac4fb00e905660ac81a103ad009e027806e8037006c01342e185c60aca10dc27104de07ac10d417585ce0eac235407585620b8403a410985ce0eac136405d832a07f4085810902ee05d402e816504bd0bae106823885d3091c18842e780ae018a16ec0fb024d0b5e00480f485ab139417984b884c707c407b406180c2098a161c115025505e60c8824b037605a417384e502f20ba2156c1af024d09de0d9824b0392139c0b4401182e2004405e4221849609b20e8c06309f60bd40e741c1844209da03ac1c100e903be0b080ee80c30664030418d831a07420a8c1b308b102660a883c4802702640094079838601e20e7c1bf039d03ae07080ea824f0704093416982be05a20b3c15f02cd07360df81cc80f7070c03d42ab862e0b0a14ec30705390a561878294854f0c3c18642a186360b7207ec2ef01f90a6e18082a083bb0bfc0ee417b85da05ea14ac2eb02f503f616a80fc80030a5400041c9837e0722015c19f005509b612d84dc849b070c26d424182c20f6a079c0e301e505c60b0817082db05840b6411781ca045a07ac0e301e903de07180f682ab06840aa413783421382086c10d026d074609f83c0821b0d5c00c83fd021a007c0b78003050a11e4142801f02de0fc4042839500aa0b5c25481d50902095c09c81d107e9) (ReplayFast.packedGroup 6 0x5c007404d809a03a4174805500d6011c0bc805f0876116c27d80c7059603b605680ce81d30da412d82e906f601ac073c047047d037e278827c81bb064c06c40db829a05fc16140d9836e12e206bc035032e096c0638059035601ea06ac28502ad02ee09e814706e501360e280028047016427c400f822e06c2001c00300460094007804d01760efc1938014809b003c02680bb82320ad2026c025001e0a0400b80bb04b609bc123804c81a3093c0f040bb864a0052026c04d06b9003e012800f06cd02760d0814f03a901360cb80bb05be0982007c00f009a009404e40a78412098204ec35f06c60d540c7814304b60272007c16f001d0136007804d0232029a066c0ad01a1029e02780a6801f0434012800f06b20adc06a80b501990356125835e819b03341c0836f04b60c5a066c0ad027e08440fe823d06060a9c0cb8264801f046400740bb827e04440954025823200940b782b5004a05bc086819b023202ec0a180ad0156087404d83ef042206b405083e704fa095c04e40bb821a00940b780ab07d5026e02782f8804b04640128163002a0ad2012c10d00aa04640078025015a019c1f0809b07cd009608c800f021a02d40cd8119017609f412b8025019a1112012c0550049033621c8317087d02ee11580a102b604d408b81b108de11cc0668470816b0a1411240ab80aa096c012c0c70049029e018806e813b06e4108824b050609840b28047061601bc150802d034d003e027806f033a003c04e409b828603a4085406780aa096c063807100cb0b2c067404980c60b8c16d82a8802f0a14111815304820e3c0ea4001802e0194033800105360122011c36100460154001807307d2096c06380bf057e0e4404d805e80e30af405f402583a602fa008c04f0021008e001810c802b09fc073401184a603b2001c0250022005400180a700460a340448505034208b411982d0804700940088015014e000c116808902320e0c144822106f201c40ef8022814f029c05a8089051a1252053c0890512088406a402383fa0c72001c089023202ec05380030a0a0a340d080ab00460e0406c837680470a3404480da800702241c4828f02b2076c1bc83530006091410180230905029e05d8089014e141414681a10006036c06b816d08f1036e0ed824304e1029e02a80bb014e022406d846107ba007c18782a9040e0a740c6845703420c6c0eb845d0266114206dc089051e056406ac00301ae035206cc35103be0cb206bc01f08f103561e8802108f102ee144808901b902e60018478815707c40794015804a02ac00a80b5070d005605580cb002a009405a83d903fe007c0ba8442816b023406a80b504dd02ae05c80ab019600541168119063e035c10d40b981b20044059c0cb00b902ae012842e8023004412383110022091c0558273004a032c00a8011048e0e1c0cd804f0532110c1078454815700441238119009e05c414c81bf01ed0046008808905d102760ce80ed04c60c02008c04f01960054012811900d600441c3819b00aa0c341ec401180220354279401184a20042012c02500c302241448320804b018404e824b01be0094108837f07a607fc02a81410552050c05582fa815f063c1c5409d81be00940598211045a099c08c80b7043a1312030c04f01bd0096023826701960054044804f01b60574030824b046e0e0421f825b0512076c1108133004a114a030c0af009e032c00a80bb01b6022408c80b90512088425381df00e2133c2668003090a027408383ce804b080c012806081b7032c00a8089051e0564027800301b6092c1af84790042007c1e640db81960054147808901761292057c04f0176032c00a80af0512132412584248177032c00a80890176036a057c0cb002a022414780ae823700d409340df81be046a06dc28901b505760c7819b0701046e0e381b504ce032c08c8015042201ac08d815d01aa078c10e84d082bb046c0658015042206d408c815d017a131c13381ef0431057608d806b0196005410881c7036a046406b81c9098a12bc12580ab07a5046e05a81c704ce046c06580150422131c0e38267023206d408d806b0196005410880d7046a08c40f6822b02b907b625784bf045e130a0f1c24b06fe0f4c0ff801f02ea10f20e4c2670439071e08c82f8837f07ac0f68170836b032c116801501bf022403540af815e037a0b2c26b04c1050618783d2823707ac12a40e784e2084c13c401583f6039c0e4844b06e200540da8447077a0f2a00ac0e70392112c0c98371086e00540238276802b015c12d8101032606d40df8343068a12e417882f305ea050413b82a1054e071c183826d03c6091c14c844902be09240b2809103ea0054037802d023507260e483470573020c100c2d9037b012c0de41c983920b6410080470326013c1c0827780ae0ae2100c04f087d072616c804b0402011c04181c9065206f20e4c057039108060418341037b001403e40e781ce0dc41d4844b09a60bd427d8193089a026e023809a81cf039c1d383b106960bbc0de8057033612e407582f5075e0a9c1838113033e0802073c0e7070a0bbc13b8047009e05e422f42778882046413b82f980de05840d881170062003c115818104f909de0cd845f04be007c1eb4227836208ac08b416d80420f3a008c01101d9039e17781bd032612e417a84fb0282))) (q (q (ReplayFast.packedGroup 6 0x6c086808905fe0a240128427073a076c1af8003081e053403a84188037004c211835f00760e7405a8425084e02b403383e680270f9c00d810d06be015c0ca804300120eec213842504b6036c17882f505fa0aec15384fb059e0c1c03180cd00260b12021c35f032a036417a84fb025e006200dc01b073a0ce415c401d8086006200dc427003a006c06b810c8037096400480dd05ea13ec1af801b07cd007604a804f00390256086811900120eec0328424812705841dc401383e6004a048c19f024d023e09e80e6800b0014040408780f2085c0688272810b096c053407180ae01c203fc005024101ee13f80fc8053031c01440658326036c27680ec803b006403c81fb003a126410281e900fd007603c807b091a07ec0328489013e007423a407f890e01ec246807903f607e40498499040a07940f3849b093a0024134849680f7127c069849280cb025404b848700ca126203cc22904ba09f2020c1490082135203bc1490479004e00980c080cb07a4102404d82c206c2014c0ad009a033c0d482cd005203c202cc22b00720442024c0cb0186042a021c01f008501161238108807f064c0544017802e00ee042807c804702140c1401780ee022403c8009009201ec0e2801706c6008c1ad800306c9008e14584ea802f043406381c50046000c01d83bf0516005c23681810a02103403a8400807707140228281026e101c010807509be037c20e4023804600ec21883bf081100ee02c80c700ca041c15182a503ee0a84055824d007600fc0d481af04e2083408e8415042a10c203dc1c507d60a2c1f6800309d60f8a024c10d038a01ec001807f06aa0f8c02483e1050204da03fc10d018e016405680e100e301c4165407b845a02b41f68059018e0d940328409050204dc15a406580420664032806280f3023c0044077801201dc1a48281038a0d94001811b06b501de0128101050202e2022c4310006104a011c28b086100261f78009004610d2004c0090869006e09a801880130d9c004842f00ae0704205801b085200ac0cf841709a6044c17a401b86ce00242178057034500260428367086a066c12d8057004a041c0ee8021052610cc0ba801b008a05ec07d842102a60022022c28508c9006e142846880130a5c08080f9020a040c23b84a105ae002400d812c8047008c1d2804500fe01e2022c367074a0154217804f05d210a426c82f509f60c3c00c402386ce0e94065804500ee008a022c10d00aa066c21780b30047008c022407986ce009403bc049016a10ca022c40b00aa01140fb807b006600d4210822b026210bc0ca8077089a013c274404588160b241788045085e135426980790866026420b404588160094022807f81120432022c0cf015a05bc2194025804a01f41cb8087021a1024048804480fb01f40c480a500fd009601281a1010e140c0aa80ff038a02c421a800301ee0e92058c1a102aa03fc08680ad045a08740eb8133042202c40d640ff821a1054022839901ef01f40c38189044e09f2012c08702b20554209802501ee0e82012c363004a10c207bc33d0245021e04381a1051203da043c359066e03fc043839681ff0a2402a8115081607142048003080203fc20382b1080604e612580f581ea006208ac1c50812000c2008505051a05f408a4075806a04e407d805500ea041a09ac195025f015c1e3409981321082095c4fd050d012602a819b03fa051c010804880e3096c038411984ce0462093c057022502a612582d4808702a402141258082073206fc0330456037a003c021000d048e04281bd00d5019627d80648237119c08a408f8656023a043c087040103fe1478156811f03fc140827103d6023c18c40df829a037a08cc04f00890456036812304e104460e5827c82170bb424841078332141a05cc021017101061598040814b029413e40ff850209ba06ac4e3006602b406a40f78112076207ac19b061903a60c7825e81ab010401680d480f300d409d80e9039e06a40d2817300f20b8408d40f3845609f2074c13b039a039c1784027804e01cc0e2827480ef0a8c27d81f705ea01da013c02700b901de16e81a900ed02360ca808c81cf0b940fb803500f601e40bb82ac81cb015403d400d801a00c2070c0c7019d037e08a812e81b705240e740bb815a0faa027c073038a013c04540b3828a00840e8404f809e026c059404f8166009e0b080270362094c07280ba804f0584013804f071a05c206ac11502960354092821f05d5035608a814b01fd026608a80988177023c06f40af842e09ca055c059018e01ea048c50303020c62046c1b701e9017e0c7820a809b031c02c82c0808b01140468492808b0004011c0c707dd001e0a2804480030134003802306da0004174837e8047015404880c700d6011c02f82a30576008a048c2e901d210f2003c0070326036417984e5036e0ba404880ab06d50246000835e800f064c06c82f509f60c52000c24b0376063c0af81c304b6031c02c84b102ce08fc18480e1000e07dc15d8091049a01ec14a8000815713a4057404d809a035402682e9017602ac0748055015a01ac023805f09f60b2c06780d7818e0f9a055c0e9015610fa05dc0e701b6055405d80d700d6011c0b4823e81af0dac1ba80d706f9039e1c0836f00d6096c07340db8456036a074c4e902f10136026828508ce) (ReplayFast.packedGroup 5 0x58c003810d008e0544123826f04e609fc106836506c6052405682390096087c01b8110800f0034002c00500060d92002c005000600040278007021a07e400b8008800f0d54000811900120eec0148362800b0d24001c001038a0064001808b000e043403c80050302095c005800900d60c7c05b8163015d002e02b8001032a036417882f5057613ec05f8287018e011c1d1806901d6004a002c001038a0064001808b021a09f405080488007001c000819500b2058c001800f014a09f40408005030e016c00a800b0026011c09584d8801f01640b18185010e003a001c019021a00040ca800901b20bd417e84fb0005002e037802f044d000e14f8002800f000400d800907760fac26a8019021a001c1f6806505fa0b3c066807301920b1c15580c4800f000400d800907760fac26a82f7060a0bf414f81490032043405d81c50726022c036806b005a002c0208007006a0f841f280d50061006e00c810d0002006c1c9811907d9006e000819501b20bf414f82f509f60064001810c8023099c00081c5052201e40c0825703c2017c00880128033032c000819500360064041805d072607e400483a301b2070417a8091072d006600e81f90032002200ec01b00fa0e8a00dc0cb0002006c02e80270135006e27481f90012023400040198002005e0358047007e0ba400940038032000409a801f00c6014c04080330072007409d83e4800300ac00080230006043401082850076010c00b801b04960e841f580c701d209b40128309007a07dc07240438002005c011801b049600ec021839300ae03d2021c0010046015400b81390035008e0008003021a0084142803b06ca0e8c21880ad00aa0fb406380cf05920aec04780bf083e095c07940218002008c0158001002e010c1d1801b049606ec1c982d304da011c185831300de0a841c8802d05ce00841cb81a1055e04dc04e81d507420e641cd813302d5010e000802b002e058c11d8279014606040c2800f04f600440ea81b1043e004c099810f023e0644037804702f204a420f402b800200ec1a48003021a00041aa80c7002e0d9400d824b04b6063c05380b5015a0d8a001c06100030d840008003073e0036041807c800710b4065800300ba010a001c42d00061044049841b00ea101401583e880030434000800d073d010e17481f900d6004c004804702f10036216833b05720fa403f804b00de00bc00680190186007c02280bc802b01340288117005e01ba000c00107d2031c1b0833b002a10b421580ed018e01c2000c07301960024216808b0001009600b819b0036092c042401b80260674071807900220782009c0130846)) (q (ReplayFast.packedGroup 2 0x1c08680030002058c002801300f60d941b18193015a036c17b8305001609cc106807701de08ca005c00504a2004a002c0050002136417a82a70316000c1b284b106a900160008005000e002c037802d03660434001824704de09cc13f820d06ca0d8c0a480ad024a08e4019821f0221002e0008003000a) (ReplayFast.packedGroup 0 0x60d940018323000a0024003800101ba0bd41538010800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10948 : (runProg 5 (evenMask 217) (s10948,get4 s10948 0) p10948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h28 h29 h64 h76 h78 h84 h87 h90 h93 h110 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u95 := (R u127 (R u93 (R u87 Z1613 87) 93) 127)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u89 := (R (R (R (R u93 (R Z1515 u77 77) 93) u94 94) u95 95) u125 125)
  have u85 := (R (R (R (R u93 (R Z1516 u77 77) 93) u94 94) u95 95) u125 125)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R u93 (R u87 (R u85 Z1070 85) 87) 93)
  have u69 := (R u93 (R u87 (R u85 Z1082 85) 87) 93)
  have u117 := (R u93 (R u87 (R u85 Z1083 85) 87) 93)
  have u25 := (R u89 Z1254 89)
  have u91 := (R u93 (R u90 (R u89 Z1281 89) 90) 93)
  have u73 := (R u93 (R u90 (R u89 Z1286 89) 90) 93)
  have u121 := (R u93 (R u90 (R u89 Z1287 89) 90) 93)
  have good : Claims4 f s10948 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2647,(R (R Z5473 u22 22) u86 86),(R u1 Z18 1)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u127 Z3293 127),(R Z6873 u64 64),(R (R (R Z776 u77 77) u95 95) u111 111)⟩,⟨Z1837,Z3823,Z1837,Z1837⟩,⟨(R u107 Z2229 107),(R Z5043 u76 76),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u8 Z159 8),(R u127 Z2818 127),(R (R Z5492 u22 22) u86 86),(R u8 Z159 8)⟩,⟨(R u87 (R u85 Z1178 85) 87),Z3417,(R Z7377 u16 16),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z1976,(R (R (R Z4063 u22 22) u76 76) u86 86),Z1976,Z1976⟩,⟨(R u107 Z2273 107),(R (R Z5218 u22 22) u86 86),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z2869,(R Z5698 u91 91),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1384 u25 25) u28 28),Z3598,(R (R Z7762 u28 28) u64 64),(R (R Z1384 u25 25) u28 28)⟩,⟨(R u8 Z2064 8),(R Z4500 u91 91),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5322 u22 22) u84 84) u86 86),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z3075 u28 28) u64 64),Z5858,(R Z589 u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3683,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z4961 u22 22) u76 76) u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R Z5445 u22 22) u86 86) u91 91),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2680 u84 84) u124 124),(R (R (R Z5478 u22 22) u86 86) u124 124),(R u65 Z65 65)⟩,⟨(R u78 Z819 78),(R u127 Z3300 127),(R (R Z7312 u16 16) u95 95),(R u78 Z819 78)⟩,⟨Z1862,Z3858,Z1862,Z1862⟩,⟨(R u107 Z2240 107),(R Z5052 u76 76),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R u127 (R u87 Z2831 87) 127),(R (R Z5497 u22 22) u86 86),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1218 8),Z3436,(R (R Z7643 u28 28) u94 94),(R u8 Z1218 8)⟩,⟨Z2020,(R Z4108 u76 76),Z2020,Z2020⟩,⟨(R u45 Z2301 45),Z5273,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z2949,Z5775,(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1598 u23 23) u29 29) u63 63),Z3614,(R (R Z7768 u28 28) u64 64),(R (R (R Z1598 u23 23) u29 29) u63 63)⟩,⟨(R u8 Z2069 8),(R (R (R Z4922 u22 22) u76 76) u86 86),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2457 u16 16),(R (R Z5359 u84 84) u91 91),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z3176,(R (R Z6291 u16 16) u64 64),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1742,Z3716,Z1742,Z1742⟩,⟨Z2178,(R (R Z4994 u76 76) u91 91),Z2178,Z2178⟩,⟨(R u113 Z2552 113),(R (R (R Z5449 u22 22) u86 86) u91 91),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2748,(R (R Z5483 u22 22) u86 86),(R u65 Z71 65)⟩,⟨(R Z959 u23 23),(R Z3316 u124 124),(R (R (R Z7353 u16 16) u28 28) u94 94),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),Z3862,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u43 Z2246 43),(R (R Z5205 u84 84) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z2852,(R (R (R Z5503 u22 22) u86 86) u124 124),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z3463,(R (R Z7651 u28 28) u64 64),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R Z2047 u111 111),(R Z4300 u84 84),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),Z5303,(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u90 Z505 90),(R u90 Z2991 90),Z5798,(R u90 Z505 90)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z3620,(R Z7851 u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2081,(R (R Z4948 u76 76) u84 84),Z2081,Z2081⟩,⟨Z2480,(R Z5388 u84 84),Z2480,Z2480⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z6578 u94 94),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1772,Z3758,Z1772,Z1772⟩,⟨(R Z2206 u110 110),(R Z5017 u76 76),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2556 113),(R (R Z5464 u22 22) u86 86),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2781 u117 117),(R (R Z5488 u22 22) u86 86),(R u1 Z104 1)⟩,⟨Z999,Z3337,(R (R Z7372 u16 16) u95 95),Z999⟩,⟨Z1943,Z3874,Z1943,Z1943⟩,⟨(R u43 Z2251 43),(R (R Z5214 u22 22) u86 86),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u87 Z346 87),(R Z2864 u64 64),(R Z5676 u91 91),(R u87 Z346 87)⟩,⟨(R u90 Z1347 90),Z3501,(R (R (R Z7747 u28 28) u64 64) u95 95),(R u90 Z1347 90)⟩,⟨(R u8 Z2056 8),(R (R Z4348 u22 22) u86 86),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u45 Z2334 45),(R (R (R Z5318 u22 22) u84 84) u86 86),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u43 Z531 43),(R u43 Z3002 43),Z5819,(R u43 Z531 43)⟩,⟨(R (R Z1672 u94 94) u95 95),Z3654,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨Z2092,(R (R (R Z4957 u22 22) u76 76) u86 86),Z2092,Z2092⟩,⟨(R (R Z2484 u110 110) u111 111),(R Z5410 u84 84),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩⟩,⟨⟨(R Z748 u16 16),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R (R Z6778 u16 16) u64 64),(R Z748 u16 16)⟩,⟨Z1784,Z3762,Z1784,Z1784⟩,⟨(R u43 Z2224 43),(R Z5027 u76 76),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2586 49),(R (R Z5468 u22 22) u86 86),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2648,(R (R Z5475 u22 22) u86 86),(R u65 Z19 65)⟩,⟨(R u78 Z806 78),(R u127 Z3294 127),(R Z6877 u64 64),(R u78 Z806 78)⟩,⟨Z1840,Z3828,Z1840,Z1840⟩,⟨(R u107 Z2230 107),(R Z5045 u76 76),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u8 Z160 8),(R u127 Z2821 127),(R (R Z5494 u22 22) u86 86),(R u8 Z160 8)⟩,⟨(R u87 Z1184 87),Z3432,(R (R Z7391 u16 16) u64 64),(R u87 Z1184 87)⟩,⟨Z1979,(R (R (R Z4064 u22 22) u76 76) u86 86),Z1979,Z1979⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R (R Z5219 u22 22) u86 86) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z2882,(R Z5700 u91 91),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u91 91) u124 124),Z3599,(R Z7763 u28 28),(R (R (R (R Z1464 u76 76) u84 84) u91 91) u124 124)⟩,⟨(R u8 Z2065 8),Z4573,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5323 u22 22) u84 84) u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z3077 u28 28) u64 64),Z5864,(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3684,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z4962 u22 22) u76 76) u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2524 49),(R (R (R Z5446 u22 22) u86 86) u91 91),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2682 49),(R (R Z5479 u22 22) u86 86),(R u65 Z66 65)⟩,⟨(R (R Z828 u72 72) u76 76),Z3304,(R (R Z7333 u16 16) u28 28),(R (R Z828 u72 72) u76 76)⟩,⟨Z1863,Z3859,Z1863,Z1863⟩,⟨(R u43 Z2243 43),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u127 (R u87 Z2833 87) 127),(R (R Z5499 u22 22) u86 86),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1220 8),Z3437,(R Z7646 u28 28),(R u8 Z1220 8)⟩,⟨(R Z2043 u111 111),(R (R Z4196 u22 22) u86 86),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u45 Z2306 45),Z5281,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z2958,Z5779,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1625,Z3616,(R Z7826 u64 64),Z1625⟩,⟨Z2076,(R Z4933 u76 76),Z2076,Z2076⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5378 u84 84),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R Z3179 u64 64),(R Z6453 u28 28),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1754,Z3719,Z1754,Z1754⟩,⟨(R Z2202 u110 110),(R (R Z4996 u76 76) u91 91),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2553 113),(R (R (R Z5450 u22 22) u86 86) u91 91),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2771,(R (R Z5484 u22 22) u86 86),(R u1 Z91 1)⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z3322,(R (R (R Z7354 u16 16) u28 28) u95 95),(R (R (R Z986 u81 81) u84 84) u91 91)⟩,⟨(R u45 Z1898 45),Z3863,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u43 Z2248 43),(R (R (R Z5210 u22 22) u86 86) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z300,Z2853,(R (R Z5504 u22 22) u86 86),Z300⟩,⟨(R u90 (R u89 Z1336 89) 90),Z3464,Z7674,(R u90 (R u89 Z1336 89) 90)⟩,⟨Z2049,(R (R (R Z4324 u22 22) u86 86) u91 91),Z2049,Z2049⟩,⟨(R u45 Z2330 45),(R Z5307 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z512,(R u90 Z2992 90),Z5803,Z512⟩,⟨Z1669,Z3639,Z1669,Z1669⟩,⟨Z2083,(R (R Z4950 u76 76) u84 84),Z2083,Z2083⟩,⟨Z2481,(R Z5403 u84 84),Z2481,Z2481⟩⟩,⟨⟨Z724,(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z6606 u95 95),Z724⟩,⟨Z1778,Z3759,Z1778,Z1778⟩,⟨(R u43 Z2212 43),(R Z5022 u76 76),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2558 113),(R (R Z5465 u22 22) u86 86),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2783 u86 86) u117 117),(R (R Z5489 u22 22) u86 86),(R u65 Z115 65)⟩,⟨Z1002,Z3339,(R (R Z7373 u16 16) u95 95),Z1002⟩,⟨Z1965,Z3875,Z1965,Z1965⟩,⟨(R u43 Z2252 43),(R (R Z5215 u22 22) u86 86),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u8 Z356 8),(R Z2865 u64 64),(R Z5681 u91 91),(R u8 Z356 8)⟩,⟨(R u90 Z1349 90),Z3572,(R Z7754 u28 28),(R u90 Z1349 90)⟩,⟨(R u8 Z2058 8),(R (R Z4352 u22 22) u86 86),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u45 Z2335 45),(R (R (R Z5319 u22 22) u84 84) u86 86),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u107 Z556 107),(R u43 Z3009 43),Z5824,(R u107 Z556 107)⟩,⟨(R (R Z1674 u94 94) u95 95),Z3656,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R Z2098 u72 72),(R (R (R Z4958 u22 22) u76 76) u86 86),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2485 u110 110) u111 111),(R (R Z5412 u84 84) u124 124),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩⟩,⟨⟨(R Z749 u16 16),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z6824,(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),Z3763,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2225 43),(R Z5030 u76 76),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2591 49),(R (R Z5469 u22 22) u86 86),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R Z2676 u84 84) u124 124),(R (R Z5476 u22 22) u86 86),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u78 Z807 78),(R u127 Z3298 127),(R Z6883 u64 64),(R u78 Z807 78)⟩,⟨Z1843,Z3829,Z1843,Z1843⟩,⟨(R u107 Z2233 107),(R Z5047 u76 76),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z161,(R u127 (R u87 Z2822 87) 127),(R (R Z5495 u22 22) u86 86),Z161⟩,⟨(R u87 (R u85 Z1190 85) 87),Z3433,(R (R Z7397 u16 16) u64 64),(R u87 (R u85 Z1190 85) 87)⟩,⟨(R Z1993 u110 110),(R (R Z4076 u76 76) u91 91),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u45 Z2299 45),(R (R Z5220 u22 22) u86 86),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z2885,(R Z5703 u91 91),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z3601,(R Z7764 u28 28),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u8 Z2067 8),Z4575,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2435,(R (R (R (R Z5324 u22 22) u84 84) u86 86) u124 124),Z2435,Z2435⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z3078 u28 28) u64 64),(R (R Z6289 u16 16) u64 64),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3688,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2175,(R (R (R (R Z4963 u22 22) u76 76) u86 86) u124 124),Z2175,Z2175⟩,⟨(R u113 Z2549 113),(R (R (R Z5447 u22 22) u86 86) u91 91),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2734,(R (R Z5481 u22 22) u86 86),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3306,(R (R Z7335 u16 16) u95 95),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,Z3860,Z1882,Z1882⟩,⟨(R u43 Z2244 43),(R Z5199 u84 84),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z247,Z2840,(R (R (R Z5500 u22 22) u86 86) u124 124),Z247⟩,⟨(R u8 Z1221 8),Z3439,(R Z7647 u28 28),(R u8 Z1221 8)⟩,⟨(R Z2044 u111 111),(R (R (R Z4253 u22 22) u84 84) u86 86),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u45 Z2309 45),(R Z5282 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u78 Z503 78),Z2989,Z5789,(R u78 Z503 78)⟩,⟨Z1627,Z3618,(R Z7832 u64 64),Z1627⟩,⟨Z2077,(R (R (R (R Z4937 u22 22) u76 76) u84 84) u86 86),Z2077,Z2077⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5384 u84 84),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R Z3205 u110 110) u125 125),(R Z6454 u28 28),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1768,Z3724,Z1768,Z1768⟩,⟨(R Z2203 u110 110),(R (R Z4997 u76 76) u91 91),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z5451 u22 22) u86 86) u91 91) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2774,(R (R (R Z5485 u22 22) u86 86) u124 124),(R u1 Z92 1)⟩,⟨Z990,Z3323,(R (R (R Z7361 u16 16) u28 28) u64 64),Z990⟩,⟨(R u109 Z1918 109),Z3866,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u43 Z2249 43),(R (R Z5212 u22 22) u86 86),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u8 Z309 8),Z2856,(R (R (R Z5506 u22 22) u86 86) u124 124),(R u8 Z309 8)⟩,⟨(R u90 (R u89 Z1337 89) 90),Z3465,(R Z7681 u64 64),(R u90 (R u89 Z1337 89) 90)⟩,⟨(R u8 Z2053 8),(R (R Z4332 u22 22) u86 86),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u45 Z2331 45),(R (R (R (R Z5315 u22 22) u84 84) u86 86) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z2993 u121 121) u124 124),Z5809,(R u43 Z519 43)⟩,⟨Z1670,Z3649,Z1670,Z1670⟩,⟨Z2086,(R (R (R (R Z4954 u22 22) u76 76) u86 86) u91 91),Z2086,Z2086⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z5404 u84 84),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3210 u94 94) u110 110),(R (R Z6771 u16 16) u95 95),(R Z746 u16 16)⟩,⟨Z1779,Z3760,Z1779,Z1779⟩,⟨(R u43 Z2222 43),(R Z5023 u76 76),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2578 49),(R (R Z5466 u22 22) u86 86),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2784 u86 86) u117 117),(R (R Z5490 u22 22) u86 86),(R u65 Z117 65)⟩,⟨Z1005,Z3395,(R (R Z7375 u16 16) u95 95),Z1005⟩,⟨Z1967,Z3881,Z1967,Z1967⟩,⟨(R u107 Z2269 107),(R (R Z5216 u22 22) u86 86),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u8 Z359 8),(R Z2866 u64 64),(R Z5693 u91 91),(R u8 Z359 8)⟩,⟨(R (R u90 Z1359 90) u94 94),Z3575,(R Z7755 u28 28),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2059 8),(R (R Z4356 u22 22) u86 86),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u45 Z2337 45),(R (R (R Z5320 u22 22) u84 84) u86 86),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z587 u16 16),(R u127 (R u107 Z3042 107) 127),Z5848,(R Z587 u16 16)⟩,⟨(R (R Z1675 u94 94) u95 95),Z3672,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R Z2099 u72 72),(R (R (R Z4959 u22 22) u76 76) u86 86),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u49 Z2505 49),(R Z5413 u84 84),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z6828 u64 64),(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨Z1807,Z3764,Z1807,Z1807⟩,⟨(R u107 Z2226 107),(R Z5036 u76 76),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2645,(R (R (R Z5470 u22 22) u86 86) u124 124),Z2645,Z2645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z2679 u84 84) u124 124),(R (R Z5477 u22 22) u86 86),(R u1 Z44 1)⟩,⟨Z813,(R u127 Z3299 127),(R (R Z7299 u16 16) u95 95),Z813⟩,⟨Z1853,Z3830,Z1853,Z1853⟩,⟨(R u107 Z2234 107),(R Z5049 u76 76),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u127 Z2830 127),(R (R (R Z5496 u22 22) u86 86) u124 124),(R (R Z189 u72 72) u76 76)⟩,⟨Z1201,Z3434,(R Z7488 u64 64),Z1201⟩,⟨Z2018,(R Z4088 u76 76),Z2018,Z2018⟩,⟨(R u45 Z2300 45),(R Z5254 u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z459,Z2946,Z5757,Z459⟩,⟨Z1578,Z3608,(R (R Z7765 u28 28) u64 64),Z1578⟩,⟨(R u8 Z2068 8),Z4696,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2456 u64 64),(R (R (R Z5325 u22 22) u84 84) u86 86),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z3158,(R (R Z6290 u16 16) u64 64),(R u45 Z633 45)⟩,⟨Z1731,Z3708,Z1731,Z1731⟩,⟨Z2176,(R (R (R Z4964 u22 22) u76 76) u86 86),Z2176,Z2176⟩,⟨(R u113 Z2550 113),(R (R (R Z5448 u22 22) u86 86) u91 91),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2745,(R (R Z5482 u22 22) u86 86),(R u65 Z68 65)⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),Z3310,(R Z7339 u16 16),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z1890,Z3861,Z1890,Z1890⟩,⟨(R u43 Z2245 43),(R Z5204 u84 84),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u78 Z291 78),Z2847,(R (R Z5501 u22 22) u86 86),(R u78 Z291 78)⟩,⟨(R u87 Z1236 87),Z3460,(R Z7648 u28 28),(R u87 Z1236 87)⟩,⟨(R Z2046 u111 111),(R (R (R Z4256 u22 22) u84 84) u86 86),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u45 Z2310 45),Z5299,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u90 Z2990 90),Z5792,(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z3619,(R Z7848 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2080,(R (R Z4943 u76 76) u84 84),Z2080,Z2080⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5386 u84 84),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R Z3207 u94 94) u110 110) u125 125),Z6470,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1771,Z3756,Z1771,Z1771⟩,⟨(R Z2204 u110 110),(R (R Z4998 u76 76) u91 91),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2555 113),(R (R (R Z5452 u22 22) u86 86) u91 91),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2777,(R (R Z5486 u22 22) u86 86),(R u1 Z101 1)⟩,⟨Z996,Z3335,(R (R (R Z7362 u16 16) u94 94) u95 95),Z996⟩,⟨(R (R Z1939 u69 69) u117 117),Z3868,(R (R Z1939 u69 69) u117 117),(R (R Z1939 u69 69) u117 117)⟩,⟨(R u43 Z2250 43),(R (R Z5213 u22 22) u86 86),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u87 Z343 87),Z2859,(R Z5668 u91 91),(R u87 Z343 87)⟩,⟨(R u90 (R u89 Z1343 89) 90),Z3498,(R Z7684 u64 64),(R u90 (R u89 Z1343 89) 90)⟩,⟨Z2054,(R (R Z4336 u22 22) u86 86),Z2054,Z2054⟩,⟨(R u45 Z2332 45),(R (R (R Z5317 u22 22) u84 84) u86 86),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u43 Z522 43),Z2999,Z5812,(R u43 Z522 43)⟩,⟨Z1671,Z3652,Z1671,Z1671⟩,⟨Z2089,(R (R (R Z4956 u22 22) u76 76) u86 86),Z2089,Z2089⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z5408 u84 84),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨(R Z747 u16 16),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z6773 u16 16),(R Z747 u16 16)⟩,⟨Z1780,Z3761,Z1780,Z1780⟩,⟨(R u43 Z2223 43),(R Z5025 u76 76),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2579 49),(R (R Z5467 u22 22) u86 86),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z2787,(R (R (R Z5491 u22 22) u86 86) u124 124),(R u8 Z158 8)⟩,⟨Z1008,Z3399,(R (R (R Z7376 u16 16) u64 64) u95 95),Z1008⟩,⟨Z1973,(R (R (R Z4061 u22 22) u76 76) u86 86),Z1973,Z1973⟩,⟨(R u107 Z2270 107),(R (R Z5217 u22 22) u86 86),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u8 Z363 8),Z2867,(R Z5694 u91 91),(R u8 Z363 8)⟩,⟨(R (R Z1383 u25 25) u28 28),Z3578,(R Z7759 u28 28),(R (R Z1383 u25 25) u28 28)⟩,⟨(R u8 Z2062 8),(R (R (R Z4360 u22 22) u86 86) u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5321 u22 22) u84 84) u86 86),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z3073 u64 64),Z5853,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1677 u94 94),Z3680,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z4960 u22 22) u76 76) u86 86),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2506 113),(R (R (R Z5444 u22 22) u86 86) u91 91),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u127 Z3292 127),(R Z6843 u28 28),(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨(R u107 Z1815 107),Z3773,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u107 Z2228 107),(R Z5042 u76 76),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2646,(R (R Z5471 u22 22) u86 86),Z2646,Z2646⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10948 ok10948)
