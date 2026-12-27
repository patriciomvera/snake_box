import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s29901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495538143256) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 7600761203478323494936) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 7231799291609604079624) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 135247849914406) (lf 2056315) (lf 2056315))) (node (node (lf 1946296331) (lf 878297596123529256) (lf 1946296331) (lf 1946296331)) (node (lf 135802505322647) (lf 6862999530218191224862) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 78072305188878) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 129749620686918) (lf 3416479) (lf 3416479))) (node (node (lf 17044108140551) (lf 954862087988478004) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228309039) (lf 88520215904270) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 882786895523250196) (lf 1925349) (lf 1925349)) (lf 3375413)) (node (node (lf 12819095695) (lf 1144027565989544014) (lf 12819095695) (lf 12819095695)) (node (lf 99135754527527676485861384) (lf 134151224066090) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139653681889454) (lf 6979731492) (lf 139653681889454) (lf 139653681889454)) (lf 3441009))) (node (node (node (lf 565253) (lf 1080953530968047640) (lf 565253) (lf 565253)) (node (lf 3288702993) (lf 7527046284777389129752) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970819895490) (lf 1125974681820889096) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2072701) (lf 6979895338) (lf 2072701) (lf 2072701))) (node (node (lf 81604190059559036492267526) (lf 981877088682983464) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8120639529) (lf 7822338313941447966760) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868874) (lf 8707745986390446866446) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490065) (lf 1108015258624950376) (lf 3490065) (lf 3490065))) (node (node (lf 117658348617879) (lf 954863187500105782) (lf 117658348617879) (lf 117658348617879)) (node (lf 516129) (lf 945837291111456788) (lf 516129) (lf 516129)) (node (lf 860199) (lf 82466727837718) (lf 860199) (lf 860199)) (lf 3178821)) (node (node (lf 1315079681447600132) (lf 1144050655733727352) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8634004080183119200394) (lf 1098986069003108385) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007157) (lf 137447141326884) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 4764917767) (lf 954870333855924252) (lf 4764917767) (lf 4764917767)) (node (lf 1378133375436881971) (lf 8855148809891132719132) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 117112082825364) (lf 1062924286098227208) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153060609204256956) (lf 1126029657402867754) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1140973577) (lf 927836092177694764) (lf 1140973577) (lf 1140973577)) (node (lf 94905178124558541550665770) (lf 9371756731943835041836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376054863) (lf 675621312663830548) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 101715094446217) (lf 1080966176089964602) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450145) (lf 10805100580) (lf 1450145) (lf 1450145)) (node (lf 1925323) (lf 1107967979624480790) (lf 1925323) (lf 1925323)) (lf 3162451)) (node (node (lf 26940786647049) (lf 6198817656675055681552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027697860) (lf 1098989370558283850) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298276040563618513076) (lf 111055640805414) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 734170311808974864))) (node (node (node (lf 110512261243017) (lf 900809546275553310) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 8043537107742221467678) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804653068499) (lf 9002920909869565952008) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056893) (lf 135247849914418) (lf 1056893) (lf 1056893))) (node (node (lf 46732801155093) (lf 927837191689322542) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 74769341095944) (lf 12685107381) (lf 12685107381)) (node (lf 17114587295) (lf 81370840088596) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 119859250970780) (lf 927853684363739212) (lf 119859250970780) (lf 119859250970780)) (node (lf 8412670172895966150788) (lf 17247551526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127393965) (lf 2818883620) (lf 139104127393965) (lf 139104127393965)) (lf 3318163)) (node (node (lf 1342104577746755594) (lf 7379472327789397770256) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14966972559) (lf 9002650693891923230728) (lf 14966972559) (lf 14966972559)) (node (lf 140204310192311) (lf 1107993268392067110) (lf 140204310192311) (lf 140204310192311)) (lf 927831143100301328)))) (node (node (node (node (lf 1335429) (lf 878300893584719896) (lf 1335429) (lf 1335429)) (node (lf 34637770743823) (lf 6198817661073102192664) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174948553) (lf 9002686722688942260232) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 1126035154961088550) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5167751197) (lf 878301994170105896) (lf 5167751197) (lf 5167751197)) (node (lf 135252279746710) (lf 7379517371482252951582) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626072694859) (lf 78072305205262) (lf 67626072694859) (lf 67626072694859)) (node (lf 3547567) (lf 1108015258624950342) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 981883685752750132) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 945844441963970574) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1098959680724058132) (lf 1990891) (lf 1990891)) (lf 3522871)) (node (node (lf 1318945) (lf 1144030864524427348) (lf 1318945) (lf 1318945)) (node (lf 13960290440) (lf 129753177489458) (lf 13960290440) (lf 13960290440)) (node (lf 111225898279994892218925104) (lf 909834881834975268) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539313))) (node (node (node (lf 10000343173) (lf 734173611149213724) (lf 10000343173) (lf 10000343173)) (node (lf 7583703057) (lf 8043555118842196099096) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 909801896485896200) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419772) (lf 137447141326890) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87420906365067) (lf 1144006675268616232) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639129) (lf 7527055302971760164908) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 1107963581578133518) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 9224480056511715786868) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 1080963977066709046) (lf 13745439023113) (lf 13745439023113)) (node (lf 401441) (lf 88520752939030) (lf 401441) (lf 401441)) (node (lf 8121098345) (lf 1107967979624382486) (lf 8121098345) (lf 8121098345)) (lf 3424585)) (node (node (lf 3691323431) (lf 6198790635077291409424) (lf 3691323431) (lf 3691323431)) (node (lf 44535388921925) (lf 111055641034785) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727329169461) (lf 1098993765584617508) (lf 68727329169461) (lf 68727329169461)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 1134996726765027356) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 1062924286098292744) (lf 65426915254355) (lf 65426915254355)) (node (lf 115457138711704186634616894) (lf 1062957271447273522) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 82209907429036952849072136) (lf 981879287706239020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845889723) (lf 9298113870836938735660) (lf 16845889723) (lf 16845889723)) (node (lf 6375989279) (lf 81366410887188) (lf 6375989279) (lf 6375989279)) (lf 3359007)) (node (node (lf 828750302635262088) (lf 918844288233209928) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1728707) (lf 10805379108) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 909809593067552790) (lf 68727060930605) (lf 68727060930605)) (lf 3342675)) (node (node (lf 89464347826477860678565896) (lf 6862900443329807499280) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129756332400836) (lf 1098993765584617505) (lf 129756332400836) (lf 129756332400836)) (node (lf 9298276040562678857908) (lf 107756703334438) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878288798419763216))) (node (node (node (lf 900812294652502148) (lf 927831144039825438) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 7379472335485979164702) (lf 1499191) (lf 1499191)) (node (lf 135254830145746) (lf 1107960283043528712) (lf 135254830145746) (lf 135254830145746)) (node (lf 2105597) (lf 909834881834991684) (lf 2105597) (lf 2105597))) (node (node (lf 99516339658901) (lf 1116988376039227438) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 88519813251080) (lf 12685058221) (lf 12685058221)) (node (lf 778321) (lf 882786895388819476) (lf 778321) (lf 778321)) (lf 3195179)) (node (node (lf 10478164998020239958036) (lf 981896879892283468) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4899528711) (lf 10805379110) (lf 4899528711) (lf 4899528711)) (node (lf 9298240007368015970476) (lf 6979633188) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440993)) (node (node (lf 3288703019) (lf 7527055287578597376016) (lf 3288703019) (lf 3288703019)) (node (lf 5436465225) (lf 666607514057605128) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 129749620408358) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 981874338628845584)))) (node (node (node (node (lf 106663500660868) (lf 878304192119652376) (lf 106663500660868) (lf 106663500660868)) (node (lf 12819226767) (lf 6862900447727854010392) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 74770146426888) (lf 1728595) (lf 1728595)) (node (lf 139105067032763) (lf 135247849472042) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1171471) (lf 900827139132686376) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 9297996769550045495326) (lf 3825655861) (lf 3825655861)) (node (lf 138003676356819) (lf 909805195020812302) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326221) (lf 1062960569982451786) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044749778950) (lf 1135006073083625524) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325087) (lf 1125988427059118094) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 9076897043945958047764) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 270353) (lf 1135024764781297750) (lf 270353) (lf 270353)) (node (lf 1486230763086635018) (lf 107762944622660) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 132507057660081) (lf 1098986069003108388) (lf 132507057660081) (lf 132507057660081)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 16174686383) (lf 7822320290746845429784) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 1098953083654029320) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245805) (lf 1107996566926999594) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 113810124972175) (lf 878300894926897196) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 7527082324569524437036) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 9076743918260092289038) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 48932092846101) (lf 900822190994817082) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564857) (lf 10804838436) (lf 1564857) (lf 1564857)) (node (lf 66528037642313) (lf 945838390623158294) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 3691307015) (lf 6862873421732043227152) (lf 3691307015) (lf 3691307015)) (node (lf 5167996997) (lf 10805379142) (lf 5167996997) (lf 5167996997)) (node (lf 139104664576213) (lf 135247849914404) (lf 139104664576213) (lf 139104664576213)) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 774708756708950046) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412517) (lf 7527109337371195686940) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 882780300735184904) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578889951) (lf 134148203790386) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 114910844559497) (lf 1144008874291871788) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124077) (lf 8855355999663247949896) (lf 4094124077) (lf 4094124077)) (node (lf 14967070927) (lf 945837291111481364) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 12550643851) (lf 963880282359513160) (lf 12550643851) (lf 12550643851)) (node (lf 1459212463588810756) (lf 137447141048353) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1639371844329504812) (lf 1125982378402562070) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424599)) (node (node (lf 12349415560) (lf 8043492064049366286352) (lf 12349415560) (lf 12349415560)) (node (lf 52232104534031) (lf 639585916427550728) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121147447) (lf 134148203626534) (lf 8121147447) (lf 8121147447)) (lf 783715955024183312))) (node (node (node (lf 352267) (lf 981874339568369694) (lf 352267) (lf 352267)) (node (lf 65425170161715) (lf 7895981169550786134046) (lf 65425170161715) (lf 65425170161715)) (node (lf 135254830145686) (lf 666610812995141646) (lf 135254830145686) (lf 135254830145686)) (node (lf 3195139) (lf 909834883848290372) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 878301994975412276) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 74773770280968) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 81370840121364) (lf 729121) (lf 729121)) (lf 3326251)) (node (node (lf 10551816850933027094542) (lf 1135019267223158860) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 48933166964805) (lf 135250735710246) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114734767) (lf 4697964580) (lf 17114734767) (lf 17114734767)) (lf 3539297)) (node (node (lf 7315234859) (lf 5829873772398985314328) (lf 7315234859) (lf 7315234859)) (node (lf 7583965261) (lf 666607516339306504) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 111057654333478) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1144003925214478352)))) (node (node (node (node (lf 2483101701) (lf 927831143637172248) (lf 2483101701) (lf 2483101701)) (node (lf 3288719401) (lf 8855148807692109463576) (lf 3288719401) (lf 3288719401)) (node (lf 185823505596499) (lf 74773770305544) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372081034555501134042) (lf 107759119401002) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 43432789811215) (lf 954855490918711336) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639465) (lf 7527046293573482151976) (lf 3825639465) (lf 3825639465)) (node (lf 138003407855819) (lf 1107963581577904142) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 9224480033421971603530) (lf 3293455) (lf 3293455))) (node (node (lf 118208171548823) (lf 900819991971561526) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325175) (lf 882786895388745748) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 909809593067274262) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 1319057) (lf 1117024659922944112) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 945863684692525124) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 6979895332) (lf 16443662547) (lf 16443662547)) (lf 3473785))) (node (node (node (lf 1543626759) (lf 900809546141335580) (lf 1543626759) (lf 1543626759)) (node (lf 11879653521) (lf 7379409283991684235292) (lf 11879653521) (lf 11879653521)) (node (lf 117112149942421) (lf 74771488653320) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606975724) (lf 1108000964973576234) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 927828394321764490) (lf 900814494413422636) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 8043591158634331406380) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376087639) (lf 9224434964440348983310) (lf 6376087639) (lf 6376087639)) (lf 3490073)) (node (node (lf 84628054252200188107194376) (lf 954865386523361338) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 8657453092) (lf 1548465) (lf 1548465)) (node (lf 1941739) (lf 82468070113302) (lf 1941739) (lf 1941739)) (lf 3359055)) (node (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315497029) (lf 134151224066118) (lf 7315497029) (lf 7315497029)) (node (lf 136905641074869) (lf 1108019656671526948) (lf 136905641074869) (lf 136905641074869)) (lf 3441023))) (node (node (node (lf 110511187370117) (lf 878300893987373086) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337380) (lf 6862945487022662680606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1062924286098456584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783967) (lf 1107996566926999602) (lf 17114783967) (lf 17114783967))) (node (node (lf 936845490254913672) (lf 837765199141748782) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107765) (lf 111061479989322) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1107966880112738324) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 14698143883) (lf 1117002669690388552) (lf 14698143883) (lf 14698143883)) (node (lf 8412670172896167502018) (lf 3355754529) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091597) (lf 1062931982680129558) (lf 139104396091597) (lf 139104396091597)) (lf 3391835)) (node (node (lf 25841543503883) (lf 7527028265980833103888) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912858300559) (lf 639585918575034376) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775538359) (lf 945863679390810150) (lf 136905775538359) (lf 136905775538359)) (lf 900809545336029200))) (node (node (node (lf 5033517067) (lf 1135014319085289502) (lf 5033517067) (lf 5033517067)) (node (lf 65424633159703) (lf 7379481342685233922078) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 78067876003854) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 9003074065242245660740) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519273109) (lf 900827139937992756) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228341815) (lf 88520215789582) (lf 4228341815) (lf 4228341815)) (node (lf 2105567) (lf 945837291111596052) (lf 2105567) (lf 2105567)) (lf 3227955)) (node (node (lf 86441664369572614550765582) (lf 981897979403911246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 111061479538730) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114456239) (lf 107756703334436) (lf 17114456239) (lf 17114456239)) (lf 3342701)) (node (node (lf 15839133869) (lf 6641530511643681980440) (lf 15839133869) (lf 15839133869)) (node (lf 7583965201) (lf 675614713312362504) (lf 7583965201) (lf 7583965201)) (node (lf 140754200477940) (lf 1098993765584617510) (lf 140754200477940) (lf 140754200477940)) (lf 878288798956634136))))) (node (node (node (node (node (lf 90117) (lf 783715955561054232) (lf 90117) (lf 90117)) (node (lf 26941189349415) (lf 7895909108658213191704) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432137) (lf 675614715594063880) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 137447141605414) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3020136465) (lf 810740302842593320) (lf 3020136465) (lf 3020136465)) (node (lf 104465954168982) (lf 7379508364282998194206) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973286937) (lf 1062927584633061390) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 134148204068934) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 954870335466537012) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 882794047180668942) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 882786897804951572) (lf 1990885) (lf 1990885)) (lf 3391797)) (node (node (lf 14966579343) (lf 963886879429279828) (lf 14966579343) (lf 14966579343)) (node (lf 114912455598217) (lf 107762944606258) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 129749620244516) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 1116982327987077144) (lf 2483200005) (lf 2483200005)) (node (lf 7583703085) (lf 7600833261072361553944) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954113218) (lf 74770146443272) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727732084845) (lf 129749620408362) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 81605370651179753903570950) (lf 1080956280485314600) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8120639513) (lf 8043699242826365239336) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 945833992576876558) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 1126029657402867816) (lf 3522833) (lf 3522833))) (node (node (lf 117659959230615) (lf 963870386754863158) (lf 117659959230615) (lf 117659959230615)) (node (lf 1056831) (lf 1098959680723755028) (lf 1056831) (lf 1056831)) (node (lf 974919) (lf 82468070014998) (lf 974919) (lf 974919)) (lf 3227973)) (node (node (lf 30239724216359) (lf 1144052854756982908) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 1098986072023400516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867093) (lf 111057654333476) (lf 68727597867093) (lf 68727597867093)) (lf 3277179))) (node (node (node (lf 4765048839) (lf 963859940924637212) (lf 4765048839) (lf 4765048839)) (node (lf 168228903354419) (lf 9150296715071022415900) (lf 168228903354419) (lf 168228903354419)) (node (lf 134154714497172) (lf 882780298319118344) (lf 134154714497172) (lf 134154714497172)) (node (lf 2089087) (lf 1108019656671526954) (lf 2089087) (lf 2089087))) (node (node (lf 3288473615) (lf 954857689941966892) (lf 3288473615) (lf 3288473615)) (node (lf 11585104751533025091634) (lf 8855256905078282829868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523604055) (lf 9002686729286012026900) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 720660063086346376) (lf 1116994973108994106) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9445588753034933305504) (lf 111061479538724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846250187) (lf 882787995034877974) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362968260804) (lf 1107996569813041226) (lf 114362968260804) (lf 114362968260804)) (node (lf 9298276040563618382004) (lf 6979665958) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 878285499884830736))) (node (node (node (lf 756688309946753156) (lf 900827138461597726) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1098981675520925844) (lf 9297915704756752678942) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631447) (lf 945830695518486536) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056889) (lf 1099008059235991602) (lf 1056889) (lf 1056889))) (node (node (lf 46732801187861) (lf 954858789453594670) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 88519813152776) (lf 12685107373) (lf 12685107373)) (node (lf 9371950412022486253726) (lf 1098959680723795988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424553)) (node (node (lf 119859250954378) (lf 954875282128011340) (lf 119859250954378) (lf 119859250954378)) (node (lf 47834058006599) (lf 111061479538726) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298240007368016167116) (lf 3355754532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342687)) (node (node (lf 1342104577880973322) (lf 7527046280379342618640) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 999913480378728590) (lf 9076437670186895654920) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050661371822294) (lf 111055641034790) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 954852740864573456)))) (node (node (node (node (lf 1597573) (lf 819744752580083736) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 6346391613663047041048) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399313) (lf 9076473698983914684424) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 4698030122) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 9887652997286160580612) (lf 837761900606865448) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 1107989974287310998) (lf 7379535385880762466334) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12765570287955625001034) (lf 1107963581577871374) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 1126029657402867782) (lf 3178765) (lf 3178765))) (node (node (lf 30238650327047) (lf 981891933230809140) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 88520216346638) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 9002956945263654748180) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 270367) (lf 981902377450422358) (lf 270367) (lf 270367)) (node (lf 114362699776136) (lf 135247849472033) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175177937) (lf 945863679390810148) (lf 16175177937) (lf 16175177937)) (lf 3178869))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 6715425574329711493144) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 945830694041731080) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 111057654333482) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96216999387275) (lf 1144021519011135528) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622839) (lf 6715425585324827770924) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 1125977980356050958) (lf 6241820749) (lf 6241820749)) (lf 3326229)) (node (node (lf 31337759301653) (lf 1116992774085738550) (lf 31337759301653) (lf 31337759301653)) (node (lf 1056817) (lf 82470351675414) (lf 1056817) (lf 1056817)) (node (lf 7584161865) (lf 82466727870486) (lf 7584161865) (lf 7584161865)) (lf 3457353)) (node (node (lf 2751782919) (lf 6346364587667236257808) (lf 2751782919) (lf 2751782919)) (node (lf 59928820162635) (lf 111061479538758) (lf 59928820162635) (lf 59928820162635)) (node (lf 1675405039931916340) (lf 1108000964973576228) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 1144003926019784732) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 7379472334386467536924) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 1098953083654127624) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577273406) (lf 1107993268392067122) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97316511015049) (lf 1080958479508570156) (lf 97316511015049) (lf 97316511015049)) (node (lf 137451705696443) (lf 9298276000423524368428) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523603999) (lf 81367216193556) (lf 8523603999) (lf 8523603999)) (lf 3408159)) (node (node (lf 10671595659) (lf 927851485340483656) (lf 10671595659) (lf 10671595659)) (node (lf 1613893) (lf 129749620129825) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 82470351978518) (lf 62129722466349) (lf 62129722466349)) (lf 3391829)) (node (node (lf 101166882300040) (lf 7526983229984559317008) (lf 101166882300040) (lf 101166882300040)) (node (lf 1695823) (lf 1108019657409740916) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 4698030118) (lf 2023543) (lf 2023543)) (lf 756694357259911184))) (node (node (node (lf 900812294652559497) (lf 954852741804097566) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772796967) (lf 7527046288075924013086) (lf 31339772796967) (lf 31339772796967)) (node (lf 122060220809366) (lf 1125974681821446152) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105593) (lf 107759119417412) (lf 2105593) (lf 2105593))) (node (node (lf 117108525703317) (lf 1135002774548742190) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 882794046778015752) (lf 12685058205) (lf 12685058205)) (node (lf 1056863) (lf 81368558419988) (lf 1056863) (lf 1056863)) (lf 3244331)) (node (node (lf 12684861589) (lf 981896882039767116) (lf 12684861589) (lf 12684861589)) (node (lf 5839052807) (lf 8657895462) (lf 5839052807) (lf 5839052807)) (node (lf 9298226494919463764140) (lf 129749620146212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761)) (node (node (lf 3020251173) (lf 7527109330774125920272) (lf 3020251173) (lf 3020251173)) (node (lf 7583965263) (lf 666607514191822856) (lf 7583965263) (lf 7583965263)) (node (lf 1144050111280234678) (lf 134148203790374) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1080953530431176720)))) (node (node (node (node (lf 1089541) (lf 900809545872900120) (lf 1089541) (lf 1089541)) (node (lf 104465417232526) (lf 7379409281792660979736) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 882780298319003656) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204578857147) (lf 107756837699626) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 25839664226311) (lf 918826693899681832) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825655849) (lf 7896107270340352737310) (lf 3825655849) (lf 3825655849)) (node (lf 14967070931) (lf 945833992576647182) (lf 14967070931) (lf 14967070931)) (node (lf 3211535) (lf 1107996566927245386) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044238889312262) (lf 1144013272338382900) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325179) (lf 81366276644884) (lf 17114325179) (lf 17114325179)) (node (lf 1089999767986520226) (lf 82465922514966) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3375425)) (node (node (lf 1319071) (lf 1144031964036055126) (lf 1319071) (lf 1319071)) (node (lf 1486237360156401674) (lf 107760797139012) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1153054011597390000) (lf 1107993268392067108) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3408249))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 1543577607) (lf 1543577607)) (node (lf 11879686313) (lf 6198817663272125448220) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 1107960283042988040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067245757) (lf 115455700910122) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 113811198713999) (lf 819749701120606252) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 7600869300864496861228) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 1062927584633618446) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 84626873552489231146975240) (lf 900827140340645946) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564849) (lf 10804871204) (lf 1564849) (lf 1564849)) (node (lf 66528037642281) (lf 1098960780235456534) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 10846928735012546469894) (lf 7526956208386795044880) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7315497035) (lf 17247830086) (lf 7315497035) (lf 7315497035)) (node (lf 139104933028069) (lf 137447141605412) (lf 139104933028069) (lf 139104933028069)) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 878296495940796446) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987412501) (lf 7822320292945868685340) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 9076680864566774104072) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578889919) (lf 135247849635890) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 792721505079378056) (lf 1144021519279570988) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4094124061) (lf 9150503904843137646664) (lf 4094124061) (lf 4094124061)) (node (lf 17114587355) (lf 81370840072212) (lf 17114587355) (lf 17114587355)) (lf 3522847)) (node (node (lf 14698127499) (lf 963880284506996808) (lf 14698127499) (lf 14698127499)) (node (lf 1459212463857246212) (lf 2818883617) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1639378441399271468) (lf 9002920917566147346454) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473751)) (node (node (lf 101166882300040) (lf 9297870661063897497616) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322848423588720623630) (lf 639585916695986184) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528440148023) (lf 135247849472038) (lf 66528440148023) (lf 66528440148023)) (lf 810737552788455440))) (node (node (node (lf 614411) (lf 1080953531370700830) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 8855211861385427648542) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 666610814874189838) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 1062957271447568452) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 837768497676632116) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091037) (lf 88519813693448) (lf 16980091037) (lf 16980091037)) (node (lf 663585) (lf 1062930883167993876) (lf 663585) (lf 663585)) (lf 3359023)) (node (node (lf 10551960966121102950414) (lf 1144026466477916236) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 57729259987013) (lf 10804936746) (lf 57729259987013) (lf 57729259987013)) (node (lf 16174932143) (lf 6979665956) (lf 16174932143) (lf 16174932143)) (lf 3178861)) (node (node (lf 7315234853) (lf 6198808653873847435288) (lf 7315234853) (lf 7315234853)) (node (lf 5436448785) (lf 666607518621007880) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 1062960569982205990) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 734172511369134104)))) (node (node (node (node (lf 4630585349) (lf 954852741401444376) (lf 4630585349) (lf 4630585349)) (node (lf 3288719377) (lf 9297870665461944008728) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 1062924286098178056) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134010) (lf 1062957271447273514) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 43433863553039) (lf 954870334661230632) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 7527172394363048755240) (lf 3825639449) (lf 3825639449)) (node (lf 14698569931) (lf 78070023602190) (lf 14698569931) (lf 14698569931)) (node (lf 3375377) (lf 1098993765584797778) (lf 3375377) (lf 3375377))) (node (node (lf 118209782161559) (lf 900827140072210486) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 882794047583322132) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156740) (lf 82470351699990) (lf 134156258156740) (lf 134156258156740)) (lf 3506497)) (node (node (lf 29140078370853) (lf 1135039058432458864) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314800843) (lf 107762944901188) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 129749620408356) (lf 16846348531) (lf 16846348531)) (lf 3506553))) (node (node (node (lf 2617368583) (lf 918823944650850332) (lf 2617368583) (lf 2617368583)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319253) (lf 909801896485928968) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513900345131196) (lf 129749620686890) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 927837190414786698) (lf 900827139401121836) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 8855247897879028072492) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 675621310382129172) (lf 6376087631) (lf 6376087631)) (lf 3522841)) (node (node (lf 84122774184073) (lf 963872585778118714) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548449) (lf 107756703219745) (lf 1548449) (lf 1548449)) (node (lf 16846266603) (lf 909809593067388950) (lf 16846266603) (lf 16846266603)) (lf 3408207)) (node (node (lf 22542605918217) (lf 7379400270195359711248) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323595) (lf 945866983227408458) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664461525) (lf 1126035154961088548) (lf 139104664461525) (lf 139104664461525)) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 819744752982736926) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337364) (lf 7379454321087469649950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1098953083654291464) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783935) (lf 1108000964973576242) (lf 17114783935) (lf 17114783935))) (node (node (lf 1220629) (lf 900815593925050414) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 725157614459142152) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 882786895388786708) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 14698373279) (lf 1135017068199903304) (lf 14698373279) (lf 14698373279)) (node (lf 7822338331541218279556) (lf 107762944606246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091565) (lf 1107967979624923158) (lf 139104396091565) (lf 139104396091565)) (lf 3440987)) (node (node (lf 32438613270539) (lf 8043537100045640073232) (lf 32438613270539) (lf 32438613270539)) (node (lf 14027448463) (lf 7453124191697502322696) (lf 14027448463) (lf 14027448463)) (node (lf 140204444672215) (lf 107759119400998) (lf 140204444672215) (lf 140204444672215)) (lf 900827137522073616))) (node (node (node (lf 1171595) (lf 1144003926154002462) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 7527055295275178770462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 78068144439310) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 111057654333510) (lf 3318163) (lf 3318163))) (node (node (lf 954862087250813060) (lf 918833290969448500) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341807) (lf 78073982910478) (lf 4228341807) (lf 4228341807)) (node (lf 1826977) (lf 81370840186900) (lf 1826977) (lf 1826977)) (lf 3277107)) (node (node (lf 10671546511) (lf 1080977171206242382) (lf 10671546511) (lf 10671546511)) (node (lf 57729259970569) (lf 115459526115370) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654084772046) (lf 4698030116) (lf 139654084772046) (lf 139654084772046)) (lf 3285391)) (node (node (lf 129754989985965) (lf 6862891440528599253016) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027448525) (lf 675614713446580232) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315284664) (lf 1108000964973576230) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 756694357796782104))))) (node (node (node (node (node (lf 141837671120900) (lf 878297595049787416) (lf 141837671120900) (lf 141837671120900)) (node (lf 26941189349391) (lf 8043483061248158040088) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948557) (lf 675614717875765256) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 1108015258624950310) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5167620113) (lf 878300894658461736) (lf 5167620113) (lf 5167620113)) (node (lf 135252682408119) (lf 7600869293167915466782) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901657) (lf 1107963581577854990) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 135247849914438) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 963869287243235380) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 88520216068110) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 81370840350740) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 14966841503) (lf 1117009266760155220) (lf 14966841503) (lf 14966841503)) (node (lf 13960290500) (lf 10805100594) (lf 13960290500) (lf 13960290500)) (node (lf 13577380161132188794928) (lf 135247849472036) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1134996726496591896) (lf 4630683653) (lf 4630683653)) (node (lf 3288670225) (lf 7822194189957278826520) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 882780298319020040) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 134148203790378) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 81605370723237347941498886) (lf 1116985077504344104) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 8043735271623384268840) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 78072305467406) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 1126035154961088616) (lf 3178773) (lf 3178773))) (node (node (lf 117659959279767) (lf 981884785264377910) (lf 117659959279767) (lf 117659959279767)) (node (lf 499745) (lf 82465788272662) (lf 499745) (lf 499745)) (node (lf 974887) (lf 945838390623125526) (lf 974887) (lf 974887)) (lf 3293509)) (node (node (lf 25841275035655) (lf 5756068777307456864272) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058124478159274122) (lf 1107993268392067105) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 1062960569982205988) (lf 68727597867061) (lf 68727597867061)) (lf 3375485))) (node (node (node (lf 1122313) (lf 1080953531236483100) (lf 1122313) (lf 1122313)) (node (lf 168229171789875) (lf 9371657643955939688476) (lf 168229171789875) (lf 168229171789875)) (node (lf 134154714382484) (lf 74771488718856) (lf 134154714382484) (lf 134154714382484)) (node (lf 14093889002893577470046) (lf 107756837699634) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 5435957263) (lf 954870334929666092) (lf 5435957263) (lf 5435957263)) (node (lf 11585104751533025091626) (lf 7527109346167288709164) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6376054815) (lf 9076473705580984451092) (lf 6376054815) (lf 6376054815)) (lf 3490077)) (node (node (lf 828750302635278484) (lf 1144016570873266234) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1614019) (lf 115454224138273) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 7453367393773962166294) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 89462576903014139050622984) (lf 6420178585559972954128) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129756332400842) (lf 1126010968322555978) (lf 129756332400842) (lf 129756332400842)) (node (lf 9150688575524852891828) (lf 129749620178982) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 734172510832263184))) (node (node (node (lf 900803498022609028) (lf 918823944785068062) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134152768102548) (lf 6420241643651337650206) (lf 134152768102548) (lf 134152768102548)) (node (lf 135804116164759) (lf 1062924286098735112) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056881) (lf 1108019656671526962) (lf 1056881) (lf 1056881))) (node (node (lf 10182981059645284720644) (lf 963865988708352046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107357) (lf 74775448043528) (lf 12685107357) (lf 12685107357)) (node (lf 778333) (lf 1107966880112754708) (lf 778333) (lf 778333)) (lf 3522857)) (node (node (lf 119859250970762) (lf 954875284275494988) (lf 119859250970762) (lf 119859250970762)) (node (lf 43435608825863) (lf 115459526115366) (lf 43435608825863) (lf 43435608825863)) (node (lf 9298240007368016167084) (lf 107756703236132) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375457)) (node (node (lf 1417261) (lf 7600833256674315042832) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9224011622776840503304) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822262) (lf 115454224416806) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 954870333050617872)))) (node (node (node (node (lf 1335435) (lf 878301993096364056) (lf 1335435) (lf 1335435)) (node (lf 11142112670088899641358) (lf 6420178589958019465240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948497) (lf 74769341120520) (lf 16174948497) (lf 16174948497)) (node (lf 140204713140443) (lf 111055640870954) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9887797121270329458692) (lf 878304193193394216) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 135252682399894) (lf 7527109338470707314718) (lf 135252682399894) (lf 135252682399894)) (node (lf 12765696389844770185298) (lf 78068681359374) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3244301) (lf 1126034055449444422) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 1080962877555081268) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 1062938032275816462) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 1098959680724336660) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 270365) (lf 1080981569252753494) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 135250735710258) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 107759119400996) (lf 16175177905) (lf 16175177905)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 756694358065217564) (lf 13221666949) (lf 13221666949)) (node (lf 11879702697) (lf 7896017195049270280216) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 74773770321928) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672121417788) (lf 1062960569982205994) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113809185431691) (lf 783720904101576748) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622761) (lf 6862999537914772619308) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 8707773007988211138574) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 48929945346069) (lf 1135007172595253302) (lf 48929945346069) (lf 48929945346069)) (node (lf 96718788214909369626001440) (lf 1107967979624341526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7584161833) (lf 82468070047766) (lf 7584161833) (lf 7584161833)) (lf 3490121)) (node (node (lf 3691372583) (lf 6420151563962208682000) (lf 3691372583) (lf 3691372583)) (node (lf 51132458688581) (lf 115459526115398) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407238955171892) (lf 129749620686884) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 756694358199435294) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661834789) (lf 7527055294175667142684) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254295) (lf 1107960283043086344) (lf 65426915254295) (lf 65426915254295)) (node (lf 14093889002893308837950) (lf 6979895346) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 114908697059465) (lf 1116987276527599660) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 105785658223678075989245982) (lf 882786895388770324) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440927)) (node (node (lf 12550660253) (lf 954873083104755784) (lf 12550660253) (lf 12550660253)) (node (lf 46734412161093) (lf 134148203511841) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 1062931982679851030) (lf 68726792233005) (lf 68726792233005)) (lf 3424597)) (node (node (lf 12349472937) (lf 7822131135164449013776) (lf 12349472937) (lf 12349472937)) (node (lf 44535523139599) (lf 5534662808028219293704) (lf 44535523139599) (lf 44535523139599)) (node (lf 69827109511255) (lf 111055640870950) (lf 69827109511255) (lf 69827109511255)) (lf 878294295977984016))) (node (node (node (lf 1138699) (lf 954870333990141982) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 7600833264370896437278) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951382) (lf 9224434961141814099976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105585) (lf 1062957271447289924) (lf 2105585) (lf 2105585))) (node (node (lf 117108257235077) (lf 1144009973803499566) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091061) (lf 88519813414920) (lf 16980091061) (lf 16980091061)) (node (lf 778273) (lf 909808493555695636) (lf 778273) (lf 778273)) (lf 3260715)) (node (node (lf 103364831715476) (lf 1080976071694614604) (lf 103364831715476) (lf 103364831715476)) (node (lf 1646665) (lf 17247830054) (lf 1646665) (lf 1646665)) (node (lf 9298240007367613317292) (lf 135247849373732) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490145)) (node (node (lf 59926403964965) (lf 7600977371862391160848) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465169) (lf 666607514997129224) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 135247849635878) (lf 2039929) (lf 2039929)) (lf 1116982327450206224)))) (node (node (node (node (lf 73733) (lf 900827138058944536) (lf 73733) (lf 73733)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 185823237144659) (lf 74771488604168) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578660539) (lf 909834881834975274) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 43431850270727) (lf 918841537642201128) (lf 43431850270727) (lf 43431850270727)) (node (lf 3825655833) (lf 7600977379558972555294) (lf 3825655833) (lf 3825655833)) (node (lf 14967070923) (lf 78072305238030) (lf 14967070923) (lf 14967070923)) (node (lf 3244303) (lf 9003074068540780544074) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279848181766) (lf 1144021519816441908) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292335) (lf 88520618459156) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 82466190950422) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 1319069) (lf 1080983768276009050) (lf 1319069) (lf 1319069)) (node (lf 1486237360290619402) (lf 909834887673495620) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577896691) (lf 111055641034788) (lf 16577896691) (lf 16577896691)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 11879686289) (lf 6346391615862070296604) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 1125974681820905480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067180221) (lf 1062964968028782634) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 113811198828687) (lf 837764099630121004) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 7822230229749414133804) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 1098956382189453326) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 84628054252200188107210772) (lf 918836589504331834) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564833) (lf 3355738145) (lf 1564833) (lf 1564833)) (node (lf 62129453998121) (lf 1107967979624415254) (lf 62129453998121) (lf 62129453998121)) (lf 3293515)) (node (node (lf 1384489) (lf 5829873768000938803216) (lf 1384489) (lf 1384489)) (node (lf 5436448837) (lf 129749620408353) (lf 5436448837) (lf 5436448837)) (node (lf 139104933028053) (lf 1099008059235991588) (lf 139104933028053) (lf 139104933028053)) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 783715955963707422) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 6346436652957855711262) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907527) (lf 945830694041993224) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114816735) (lf 111057654333490) (lf 17114816735) (lf 17114816735))) (node (node (lf 936845490254913678) (lf 810743601377476654) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107771) (lf 10805583914) (lf 8389107771) (lf 8389107771)) (node (lf 14967070879) (lf 1062930883167944724) (lf 14967070879) (lf 14967070879)) (lf 3178789)) (node (node (lf 14698373277) (lf 981894680869027912) (lf 14698373277) (lf 14698373277)) (node (lf 117111747322053) (lf 10804871206) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104396091627) (lf 9076707893861119770646) (lf 139104396091627) (lf 139104396091627)) (lf 3490135)) (node (node (lf 101166882300040) (lf 6346436645261274316816) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322848423588720590862) (lf 639585917232857096) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8523800631) (lf 107756837699622) (lf 8523800631) (lf 8523800631)) (lf 819744752043212816))) (node (node (node (lf 2885804043) (lf 1116982328389730334) (lf 2885804043) (lf 2885804043)) (node (lf 65424633258023) (lf 9297933719155262193694) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 675618011981463566) (lf 5973401673) (lf 5973401673)) (node (lf 3252619) (lf 1107993268392362052) (lf 3252619) (lf 3252619))) (node (node (lf 810733705035423876) (lf 878304193998700596) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9298010295745849426076) (lf 725160913396727822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 106390194915959185433296928) (lf 1098959680723828756) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162419)) (node (node (lf 10551960982613844549654) (lf 954876381639639118) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 40136939708425) (lf 107762944606250) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114685647) (lf 134148203560996) (lf 17114685647) (lf 17114685647)) (lf 3244397)) (node (node (lf 12617908397) (lf 6346382606463792283672) (lf 12617908397) (lf 12617908397)) (node (lf 7583965257) (lf 9002677715489687502856) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 1107996566926999590) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 878287699444989976)))) (node (node (node (node (lf 172037) (lf 963859940656201752) (lf 172037) (lf 172037)) (node (lf 7583703087) (lf 6641602569237720039448) (lf 7583703087) (lf 7583703087)) (node (lf 981902380739748034) (lf 1098953083654012936) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298289549712696230074) (lf 1098986069003108394) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 43433863536647) (lf 963862690173468712) (lf 43433863536647) (lf 43433863536647)) (node (lf 8120639541) (lf 7896107275837910876200) (lf 8120639541) (lf 8120639541)) (node (lf 16846119123) (lf 1062927584633176078) (lf 16846119123) (lf 16846119123)) (node (lf 3440913) (lf 1108000964973756498) (lf 3440913) (lf 3440913))) (node (node (lf 118209782210711) (lf 918834390481076278) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 88520618721300) (lf 17114325167) (lf 17114325167)) (node (lf 974953) (lf 1107967979624366102) (lf 974953) (lf 974953)) (lf 3522881)) (node (node (lf 1315075283132653572) (lf 1144046257687216240) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8634058124478226456770) (lf 1062957271447273505) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 134148203790372) (lf 16577880275) (lf 16577880275)) (lf 3539321))) (node (node (node (lf 4764852231) (lf 927831143905607708) (lf 4764852231) (lf 4764852231)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 134704470204565) (lf 945830694041763848) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975676) (lf 134148204068906) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 927837191354318991) (lf 918828892922937388) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638576115755) (lf 9150395803058917769260) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523604059) (lf 675621310516346900) (lf 8523604059) (lf 8523604059)) (lf 3375389)) (node (node (lf 101715094462613) (lf 981886984287633466) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515697) (lf 107762944606244) (lf 1515697) (lf 1515697)) (node (lf 15906726091) (lf 945838390623223830) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 57727112241189) (lf 7600761199080276983824) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 111061479784522) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 107756703268902) (lf 139104664330421) (lf 139104664330421)) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 837759151492251678) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 7600815249972386922526) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 1125974681821167624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 129749620686898) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29139004497941) (lf 900827139535339566) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 74769206878216) (lf 8389107757) (lf 8389107757)) (node (lf 17114587343) (lf 81368558387220) (lf 17114587343) (lf 17114587343)) (lf 3326245)) (node (node (lf 102265185861770) (lf 1144024267454660680) (lf 102265185861770) (lf 102265185861770)) (node (lf 8412634141899923931268) (lf 10805100582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057627309) (lf 9076897045045469675542) (lf 132507057627309) (lf 132507057627309)) (lf 3490139)) (node (node (lf 10994520702001000833034) (lf 6420241635954756255760) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972619) (lf 639585920856735752) (lf 14966972619) (lf 14966972619)) (node (lf 140204444672183) (lf 1062957271447273510) (lf 140204444672183) (lf 140204444672183)) (lf 918823943845543952))) (node (node (node (lf 13624270987) (lf 774711505823563816) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 882783596853886990) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 1126010965704917062) (lf 3326211) (lf 3326211))) (node (node (lf 954862087519248516) (lf 918841538447507508) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228341791) (lf 88520215805966) (lf 4228341791) (lf 4228341791)) (node (lf 1712289) (lf 1062930883168059412) (lf 1712289) (lf 1712289)) (lf 3309875)) (node (node (lf 12819095703) (lf 1117005968225271886) (lf 12819095703) (lf 12819095703)) (node (lf 99135164195684672269221896) (lf 6979665953) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139654084772014) (lf 111055640870948) (lf 139654084772014) (lf 139654084772014)) (lf 3375473)) (node (node (lf 15839232173) (lf 7379400274593406222360) (lf 15839232173) (lf 15839232173)) (node (lf 14027448521) (lf 675614713715015688) (lf 14027448521) (lf 14027448521)) (node (lf 140754200477880) (lf 129749620686886) (lf 140754200477880) (lf 140754200477880)) (lf 878294296514854936))))) (node (node (node (node (node (lf 1138821) (lf 810737553325326360) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 8855139800492854706200) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 8707538817509052563464) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 1108019656671526950) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5167751185) (lf 819747502097350696) (lf 5167751185) (lf 5167751185)) (node (lf 1107989974287310998) (lf 7896017198347805163550) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 78070023503886) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 137447141605446) (lf 3514795) (lf 3514795))) (node (node (lf 30238247673863) (lf 963877534721294388) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228243487) (lf 909815644944941070) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1062930883168223252) (lf 1876131) (lf 1876131)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 1135023665269669972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490487432) (lf 111061479538738) (lf 13490487432) (lf 13490487432)) (node (lf 13577380161131920359472) (lf 107756837699620) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 1144003925751349272) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 7895981166252251250712) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 74771488620552) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658419804) (lf 135247849635882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 81605370723245044522893318) (lf 1134999476013858856) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416639145) (lf 6641611587432091074604) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 1062927584633339918) (lf 8389369947) (lf 8389369947)) (node (lf 3227925) (lf 9224471044914414518380) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 981891933365026870) (lf 1253401) (lf 1253401)) (node (lf 466977) (lf 88520752676886) (lf 466977) (lf 466977)) (node (lf 581671) (lf 82470351716374) (lf 581671) (lf 581671)) (lf 3342661)) (node (node (lf 3154452519) (lf 5829855753602429288464) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 1126007669787672644) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 115455700910116) (lf 66528305913909) (lf 66528305913909)) (lf 3391869))) (node (node (node (lf 40133315338247) (lf 1116982328255512604) (lf 40133315338247) (lf 40133315338247)) (node (lf 168229171806259) (lf 6420241642551826022428) (lf 168229171806259) (lf 168229171806259)) (node (lf 1761367) (lf 74773770420232) (lf 1761367) (lf 1761367)) (node (lf 14093889002893577470014) (lf 107759119401010) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 3288473609) (lf 963864889196724268) (lf 3288473609) (lf 3288473609)) (node (lf 16845873339) (lf 9150539918246993887276) (lf 16845873339) (lf 16845873339)) (node (lf 8523604047) (lf 9224047658170929299476) (lf 8523604047) (lf 8523604047)) (lf 3522845)) (node (node (lf 828750302635278472) (lf 918844286085726280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1663171) (lf 6979616801) (lf 1663171) (lf 1663171)) (node (lf 68727060930637) (lf 9076680872263355498518) (lf 68727060930637) (lf 68727060930637)) (lf 3293523)) (node (node (lf 89464347826477860678582280) (lf 6641539514444890226704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129756131049668) (lf 115455700910113) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298262528114529304756) (lf 135247849406502) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 734173610343907344))) (node (node (node (lf 900812294115631236) (lf 918841536971112478) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134153036538004) (lf 6641602572536254922782) (lf 134153036538004) (lf 134153036538004)) (node (lf 135804653068439) (lf 1098953083654569992) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105599) (lf 1126035154961088562) (lf 2105599) (lf 2105599))) (node (node (lf 10182981059645553156100) (lf 1080959579020197934) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091067) (lf 88519813185544) (lf 16980091067) (lf 16980091067)) (node (lf 778329) (lf 81367216242708) (lf 778329) (lf 778329)) (lf 3162411)) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 5839069255) (lf 6979633185) (lf 5839069255) (lf 5839069255)) (node (lf 8855504637150434525356) (lf 4697931812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408225)) (node (node (lf 26941055131685) (lf 7895981161854204739600) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 5534689829625983565832) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 6979895334) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 963859940119330832)))) (node (node (node (node (lf 1597579) (lf 837759151089598488) (lf 1597579) (lf 1597579)) (node (lf 11879702671) (lf 6641539518842936737816) (lf 11879702671) (lf 11879702671)) (node (lf 8855378520966094717072) (lf 74769609555976) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204713140411) (lf 134148203626538) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 9887797121271134765060) (lf 900812295390167080) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 1515577) (lf 7822257243650597011486) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185290) (lf 78070023536654) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3293453) (lf 1126035154961088582) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856673923078) (lf 1116991674574110772) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325103) (lf 1098966829294845966) (lf 12819325103) (lf 12819325103)) (node (lf 1990851) (lf 9003074038853966594068) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 270361) (lf 1117010366271782998) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 107756837699617) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174948529) (lf 1062957271447273508) (lf 16174948529) (lf 16174948529)) (lf 3342709))) (node (node (node (lf 107762072748165) (lf 878294296783290396) (lf 107762072748165) (lf 107762072748165)) (node (lf 11879702673) (lf 7527172385566955733016) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045637) (lf 1062924286098194440) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792886373586534460) (lf 1098989367538040874) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622745) (lf 7379508371979579588652) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 9076707889463073259534) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 31337759285257) (lf 1144014371850010678) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 2550431777) (lf 1564861) (lf 1564861)) (node (lf 7047028777) (lf 909809593067323414) (lf 7047028777) (lf 7047028777)) (lf 3539273)) (node (node (lf 3154436103) (lf 6641512492847125954576) (lf 3154436103) (lf 3154436103)) (node (lf 59928551710789) (lf 6979895329) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028083) (lf 134148204068900) (lf 139104933028083) (lf 139104933028083)) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 878294296917508126) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 7600842270470639566876) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 882780298453483528) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114816759) (lf 129749620408370) (lf 17114816759) (lf 17114816759))) (node (node (lf 114910844559503) (lf 1135001675037114412) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124085) (lf 7896107283534492270646) (lf 4094124085) (lf 4094124085)) (node (lf 14967070935) (lf 81368558370836) (lf 14967070935) (lf 14967070935)) (lf 3473695)) (node (node (lf 14698143901) (lf 954873085252239432) (lf 14698143901) (lf 14698143901)) (node (lf 1459208065542299652) (lf 135247849357345) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1639378441600868396) (lf 1107967979624644630) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3359063)) (node (node (lf 11812544648) (lf 7895918111459421437968) (lf 11812544648) (lf 11812544648)) (node (lf 43435743043599) (lf 639585916293333000) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 6979731494) (lf 69827109511223) (lf 69827109511223)) (lf 774708755769425936))) (node (node (node (lf 122891) (lf 963859941058854942) (lf 122891) (lf 122891)) (node (lf 34638307680279) (lf 7822194193255813709854) (lf 34638307680279) (lf 34638307680279)) (node (lf 135254360342678) (lf 9076897037348888281096) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162371) (lf 1126007667170000964) (lf 3162371) (lf 3162371))) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 909815644542287880) (lf 12684992669) (lf 12684992669)) (node (lf 761889) (lf 945837291111530516) (lf 761889) (lf 761889)) (lf 3309867)) (node (node (lf 1302559) (lf 1117004868713644108) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 134151224066086) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175161551) (lf 137447141064740) (lf 16175161551) (lf 16175161551)) (lf 3514795)) (node (node (lf 4094009387) (lf 7896125277042280857616) (lf 4094009387) (lf 4094009387)) (node (lf 5436448841) (lf 7231790284410349322248) (lf 5436448841) (lf 5436448841)) (node (lf 66528440393833) (lf 137447141326886) (lf 66528440393833) (lf 66528440393833)) (lf 1134996725959720976)))) (node (node (node (node (lf 1409359877) (lf 918823944382414872) (lf 1409359877) (lf 1409359877)) (node (lf 3288719405) (lf 7895918115857467949080) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 909801896485879816) (lf 185823505580115) (lf 185823505580115)) (node (lf 138004481663163) (lf 945863679390810154) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 25840603766799) (lf 927833893154439208) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 6641602578033813061672) (lf 8120639543) (lf 8120639543)) (node (lf 16846151899) (lf 1062927584633110542) (lf 16846151899) (lf 16846151899)) (node (lf 3260687) (lf 9076897073632771997770) (lf 3260687) (lf 3260687))) (node (node (lf 100615985504407) (lf 837769597188259894) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 88520618491924) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 82468069998614) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 1319065) (lf 1144034163059310682) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 945863679390810145) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 115454224416804) (lf 16846332147) (lf 16846332147)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 4764803079) (lf 4764803079)) (node (lf 16174686381) (lf 6420178592157042720796) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 74770146476040) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527037) (lf 1098993765584617514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 783713206245908618) (lf 878304193461829676) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 7896017206044386557996) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1107963581578412046) (lf 1826911) (lf 1826911)) (lf 3473689)) (node (node (lf 84628054252200188107210760) (lf 927843788759089210) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 10804936740) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 1125982378402332694) (lf 66527500509225) (lf 66527500509225)) (lf 3342667)) (node (node (lf 26940786663461) (lf 6198808649475800924176) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241755205) (lf 129753177489478) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028021) (lf 1126029657402867748) (lf 139104933028021) (lf 139104933028021)) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 810737553727979550) (lf 92919001325701) (lf 92919001325701)) (node (lf 93089501971846011145191444) (lf 6420223629252828135454) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 74773770584072) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114816703) (lf 1062960569982206002) (lf 17114816703) (lf 17114816703))) (node (node (lf 7674638256168252850312) (lf 819750800632234030) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 10805583942) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 1098959680723779604) (lf 14967038159) (lf 14967038159)) (lf 3227941)) (node (node (lf 12550660235) (lf 1080973872671359048) (lf 12550660235) (lf 12550660235)) (node (lf 117111747289221) (lf 17247322150) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104396091621) (lf 9076743922658138800150) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 32438747504683) (lf 6420223621556246741008) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448523) (lf 7231763262812585050120) (lf 14027448523) (lf 14027448523)) (node (lf 69826975031351) (lf 909834881834975270) (lf 69826975031351) (lf 69826975031351)) (lf 837759150552727568))) (node (node (node (lf 5033287691) (lf 1134996726899245086) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258007) (lf 6641611579735509680158) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 675618014128947214) (lf 8120901719) (lf 8120901719)) (node (lf 3260675) (lf 1126007667170279492) (lf 3260675) (lf 3260675))) (node (node (lf 954848893111279748) (lf 900818892459933748) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564735) (lf 78067741761550) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 81368558485524) (lf 1827025) (lf 1827025)) (lf 3195187)) (node (node (lf 10551960982613844549646) (lf 963883580894396494) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57730333745223) (lf 10805100586) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114685615) (lf 135247849406500) (lf 17114685615) (lf 17114685615)) (lf 3309933)) (node (node (lf 129754989985965) (lf 6420169582758764707864) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436416017) (lf 9076464691784659927048) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 115455700910118) (lf 136905775554745) (lf 136905775554745)) (lf 734173610880778264)))) (node (node (node (node (lf 303109) (lf 981874339165716504) (lf 303109) (lf 303109)) (node (lf 3288703017) (lf 7379472332187444281368) (lf 3288703017) (lf 3288703017)) (node (lf 1089988771796639938) (lf 1107960283042971656) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372076526007534436538) (lf 111055641034794) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 43433863667727) (lf 963877533915988008) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825541145) (lf 9150485872852442087464) (lf 3825541145) (lf 3825541145)) (node (lf 16846119115) (lf 882783596988366862) (lf 16846119115) (lf 16846119115)) (node (lf 3457297) (lf 1099008059235991656) (lf 3457297) (lf 3457297))) (node (node (lf 100066162573463) (lf 927841589735833654) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325151) (lf 909815645347594260) (lf 17114325151) (lf 17114325151)) (node (lf 860231) (lf 82466190966806) (lf 860231) (lf 860231)) (lf 3547567)) (node (node (lf 1315079681179164676) (lf 1135043456478969976) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8043708269824413548682) (lf 1062957275004371012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 135247849635876) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 954852741669879836) (lf 2617434119) (lf 2617434119)) (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154714497220) (lf 74773770354696) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153060609606910140) (lf 135247849914410) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 927837191354310794) (lf 918841537910636588) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 67623924949035) (lf 9297969755648862617644) (lf 67623924949035) (lf 67623924949035)) (node (lf 6376087583) (lf 675621311321653268) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 101715094462601) (lf 981891933633462330) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515681) (lf 4697915425) (lf 1515681) (lf 1515681)) (node (lf 2056427) (lf 1098960780235522070) (lf 2056427) (lf 2056427)) (lf 3457359)) (node (node (lf 57727112241161) (lf 7895909104260166680592) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 1062960573539254346) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298276040563618513108) (lf 4697964582) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 878304192522305566) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524820) (lf 7895963155152276619294) (lf 103366442524820) (lf 103366442524820)) (node (lf 103367511432038939215052822) (lf 909801898499457032) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056895) (lf 134148204068914) (lf 1056895) (lf 1056895))) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 88519813136392) (lf 8389107741) (lf 8389107741)) (node (lf 14966972575) (lf 945837291111497748) (lf 14966972575) (lf 14966972575)) (lf 3211559)) (node (node (lf 119857371906186) (lf 1144024269602144328) (lf 119857371906186) (lf 119857371906186)) (node (lf 8412670170696942895236) (lf 8657616934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590605) (lf 9224480004834669281302) (lf 139104127590605) (lf 139104127590605)) (lf 3539291)) (node (node (lf 1342097980676988938) (lf 6641602564839673528336) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 13893197967) (lf 8707502788712033533960) (lf 13893197967) (lf 13893197967)) (node (lf 136905775308983) (lf 1098986069003108390) (lf 136905775308983) (lf 136905775308983)) (lf 918841536031588368))) (node (node (node (lf 1663115) (lf 783718705078321192) (lf 1663115) (lf 1663115)) (node (lf 135802102669463) (lf 6715425577628246376478) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 78070023487502) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 115455700910150) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 927840490224205876) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 88520215838734) (lf 8523341883) (lf 8523341883)) (node (lf 140752388227232) (lf 1098959680723894292) (lf 140752388227232) (lf 140752388227232)) (lf 3326259)) (node (node (lf 14966579351) (lf 1135020366734786638) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527527676485877768) (lf 129753177489450) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957100495022) (lf 115454224252964) (lf 131957100495022) (lf 131957100495022)) (lf 3408241)) (node (node (lf 129754989985965) (lf 7526974227183351070744) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948559) (lf 675614714251886600) (lf 16174948559) (lf 16174948559)) (node (lf 140754200461496) (lf 134148204068902) (lf 140754200461496) (lf 140754200461496)) (lf 774708756306296856))))))
set_option maxRecDepth 524288 in
private def p29901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1612387c71f0e1d1b1e38f86c68eab1dbc3ae472d8ede1d52388c76f0e591b463b786d08cfb1c4433e46ff8e221bfa355c7110d551a4638886908d1f1d84347473f8f0a1cfa3a8c7970ea11d363cb874c8e531e5c39447598f521d62386c7a90e191d5e3da87568d531dec35447698f221dd2346c7910d191d9e3cf878a89eb1dc427a47658ed613d23b1c76909e91c6e3b384f48e331d9427a44cd8ec61332196c71b065919be38c832c800b19bc002467d8cfa0012338c671000905ce0c5817282eb062c0ba4177831605da0b8c18b02e103260c880c882f3062c0bc4f6d87ea3de27b5c4db1edd0e5e26883968cd319a47b54f638cd23dca7b0c1991ed93cf61a28f629e0b0b8c7824f37868a3d820b4c4a902d13c063328f369d570d1479e466b88063c0206cc19901b1034e0cc80d281af066406b435d868a0d7206ac19901a90e861a383a0830f064c0c3435b868a0d6a1b0c34506c1107e1a4841e883b0d2420e46678cca3aaa1acc34506b110861a4842088470d24211439d868e0e721d2c347074905260cb81488287065c0a14145832e05121cfc347073d0e8e1a383a28c8319a432045fd8cd617f22fdc66b0bf517e633585f88cbb199c32e463f8cd218fa31ec6690c7918ee334863a8c7319a431c4f7583323dd27b2c1971ec91c5e0e3832d0e2e1b8e3cb86e29f17148c28e8de69f13091c37d81e08f2b0ecc1c8471d865a13d43ca871c8e271c4c1964f87865a1c7c38e4ee3848e078c37dcee30df53e160bd80b89f0705ec7934ee180f63b827c0c77d0de71ed437946778cee00127bfc41b0b7d3b1e24382bb1d8d1a663b086988ea71cfc3c287528f471dec3d14f7d82f60492770c17b017d3ae603c8ee093db0074046472f93d227b404f89ca8d2b029c0028eb90d291aee09c837f0e5e1aea7bdc5b10b76144a7bcc665044e14d42c44f7789b211a27bac40d047a035a7b9c2f30c7d0e5e1fd83969ee3100c27f45878cca161a7b7c1970232061a7b6c40b01a93dae2de863c82db06540b64f6985be18b27b3c6c90d613d9608d82a902893d8e28b835c9ec3145c1b04f5f89ae3bf279fc5390b011a7e27a869f02f105a60c682d302d11b4e0ba848d1e7e1b4a67bc25104aa33da7aec599069210ec2104f5b805a00421afc35b06be145c1e246a38d461cbe38f872e9eb31e1c350c76f0d413d5e0c782a3090a04d47a285f48d0f12d416f86869eab1ebc362c76f0d893d4e2ca85129ea3146428946898d121b4a7a7c53305421d3c2c44681831a1a027a6c18d02d13d2e19681370e2e1ad63cb86b49e931c5c1964f199e320cb2384c6b50f2e1a7213ec79d04fa1a243844f47842615f2383c7b50e0d3d163cd86b98ede1ae27a1c07d00213d0608d81469e6b169479a469f8d921d92342c6850d3d3cfe344875e8d0f18bc3d786870d8a05a2364c7b50d913cf601683609d8b105476282428e0b1c1412d4f3b8052004279cc0f30b7d3cbe1a98f2f033d1e0e1a78f2f033915b634287828ad315b428085688e571e642e4c7850e55170e2e485030b851b9634486e48d7f01fc008468182721acc34086bf02d13cde11483f90b113cd616c862e9e671e4c3d3c7a90f4d3cc601383530e4e1b740d04f2f8db61c963b087248e0b1c143cb87aa9e5b1a2435d4f2b80ee0e42794c2bf1d8d3c9e03d81649e4b0b2c0b24f2388321d1600287450ef619da790c17b02bd3c7e1d881eb0182278a78ec07b00213c6e33384dd09fd3c6634187169e2f05440084ef389ea3bcc21a4f158cbe128c3048f1189ea3c443244f1389ea3b5c788c7a10ec9054e0a980109e07065478147038d021c0c12e41d3845a074a787c19505ca0c341a14f0d85ae3bba785c31505053c2619e8f078662084a782c22b03f53c0e26884fe9ddb134477e466d8cda3bb227cc4f909f60d0a780c3550785164e33685929dff166c76e4397872e0f8a2ffc66b0bfd1c5638a832c9dfb0ff427f4efb868a0d7a3d9c7b306593be61398ce49def166c2f14ef5857e091a3cac6890ee11a0e341879484af0be412b4ef38ece1d2e3d4874a8edb1a1c3b684f49b57367c2288daa9ddf0cb476b87b38e261e863da87b28d5b1e843564257859e0a4411f832d1dde095a778c7a90e053bbe38187a90e293bb620485929dd714ec2b54ee984660ba40fa4ee78f2e1c12772c59b0a252d5e201835507152d565aa8b5706853b8e3bd86ec9dc30e4475aceb503c13b7e28b8512828f065c0a3470b8f6a1c2a76ec53f0a253b6e32785ea9db3193c29f857a8c9b197c263864c9daf197c3264ed58f521afa3b9c6650b0e1d3e19687830f0a1c623a3c7b50e9d1ce63da87388cf7105c3a385ad0cf61e32378c79f0ee51abe3bd86ae8ce719cc002467f8cfe1bc2769c6ef0cf3001433d86788d271e8434947338f221cca375c027034119d6375819d0cea1b5a36ec67f0db93b4636a86e69d9f1c843a04eaf800a3abc0d046a58f3e1a92766c2451d8a105a765c7610e8d3b263bd87449d8f10641238ec58e8e1d8437e4ec38dea1b563cf86d49d830944122468b8f3e1a2a75fc77b0df53af61c98ebb800a1ccc75cc7910ce53ade03c83929d673acc1a74eb58dde1cd63b087349d671cc4390c79f0e413ac60028eaf8daa1e7c3374ead8f221baa36fc7a10dbd090615d82409d570fd411385350b0d) (ReplayFast.packedGroup 6 0xbc411581f4814f029c0f150d387460fec1d250d18a76165c318861ca19f00ac1ad4eb580e207c41d98eb4a19b109407e50cb83f222f2790c0071e414326270865ca18f150c7f14fc987f641a47e450c58856105a861c5410749430680984d1074542e685c90b4a17b07cc78550b9a1720f7c85e50bf832a065c50e80df149142f60cc819300da02e485c50bb888e04825b8c5270a462dc25b7c52716dd41be215906ea17301c40378afea16f06640c980b896cb149c5b24f1580063c541224bbd8a422ef285ac07100e62de2859cb650a4e2eb2858cf4d02ea1b2435e50af8d6a3d22856c4cb061605da855c2df0c5542a60df8b48a14f064c0ca815ca123064c84850a5800e428e0c9819505760572848c19502bd2bb61bd837315d907f6200909083f307e419c81fca14301a4031840b0685427e11483f90b0d1c261518485026e1c2406443ad812e0c1c0bc43a987520eb43b141d3854e074a84ec2a30be1426e2708186a13300ec0188c269d9f105476783508cd30bb43344ee58a863b9284bc54107be0e8284ac4510829424e2d28d3ea12308bc05980d4a11f0dcc1a7508d885241ba845c4d30c2a1972844c3190cb9421e2bd8581210b08c42c95083899e3d7a840c3b1069d41fe1548282a0fb39341ba8e46a0f717fc2f2507989a2135c21145d9855640442ff85d91f8141de18b811d09b6061a83ac4df09c21602839c23305c6099a837d06f06a541c603a867ca0df3b3c20b506d85960572835c02d01ed41a626b8342a0cf193c2f1506589320e8a831c57b016615f2830c2ab0bfd3f7e2ef8fdea0af152482b505f883611b282ec4650b3a107a82dc2b50bfd1c5617c82910e29416608b8144a0af088c2c2505589b20c642f0865ca0270ef48094a4b85e2158431f49e1856e05224ddc9bb010a02244f049bb9496021c4dd5053847a0362828c02902d93de60f88ff11ef240527d0c31d0af53e76157814696c32d847d0449196c212427b8cb611f393d7e5b08f709e1f2d847af4eed96c23bb2781cb611e053bf65b08f0e89ff2d8477e434396c213fa133cb6106850996133833704c9413e0f89014a09b229c451854910f93c46265830b1e21412e185864a9edf09a42238f6ea09312740af504782aa186a5d9c099012e2eca822c50d0a22410e30c815b0c35410615184850be640fe2c3903d8ada1e6281dc5871eb2032281cc27304853e1603d8f848d471a8c1bf5037804e0d3a81acebf048540ce03c8eb59d6a3ada818ced7205f1ef43688174814b01d40524fc38ed2154234cc6990db5029e7e180a6a05b05b40ae502b82ea1a2427a5029804e0d4a813c0351da5409639a8eb68f07009c3c150239d9e10525d9c0791765408624e86189f8314542894bb39f820e425b6c5390a252d865b08bb30a4e2db280fced303c52d86290851f16c1407620d843ea03715b4361501980f20e427cac06f1f293d460378f509fcf0d2c0138fe69eaf07ac7ab50178ada1eea80ac07103bd3e2603882bf1f11404e29e83a0a0230aac2fe500f862a40361548284a01702fc05c9009845e0362803c035007e300a802c2d50c561e9c38a5003875e0d4c1c984251fb9400676981e09fff12747e44ffd80f6058a3c8c3af0f213fee20285929ff311a40904ff78852338a7fac7b30c953fce39983929f6315fc11e80ba8f3f00947d8879e9fe307c40464fc19f821cda7f7c353084a10827f6c3af06a53fae1238fe99d7e19da7f3cfe70036005c6664fe7982600945f44fe59d6206727f1c61f0c320b9c3204fe185da19027efc2ab0bf53f7624384209fb712742cf84208df71b5c75681e0851b078437d824485130a3419882889fb3121c1d38eb69faf10dc77d46d3897e1b4a7eac487084210947e9cfb106a53f4628c843706c13f3e13a8bfe8923124427f4fcd8a320d727e5c437083d3f262cf84229f8f3ec41a74fc58066005c33b47b58a7e1ed27e1c6990ddd1a4634887269f8319fc0ef4fbf85461c727c7c1bb1f1d3e067c0820c9f7b00dc5fd4fbb80323e327dcc6d106593ede39f87649f6b1c3438a4fb3827600a40344fb18e4200127d7c2851f5b0aa40904f8b8a4a3e2a7d5c1ed034104a610381de822704a400b803302263ea635786769f4f19e437e82429f4b19f439b83909f4705ec05b4f9d858e3e727d0c5970a7e187c30e86570c660d0a7cfc25304853e7616483429f370bcc0b64f998f261e9c3154f978ece1bd27cac0c101193e4e22784531a2d1e7e1d7842b0f3d3e460e18f8f803206727c6c0330cf13de634786ee9ee7093c0118f349edf10b41298ec49ed3077c3738f578daa3c2a3c8c42b0f213d4601880c1002a19cc346808c9e9f094479ac2431e2b3b0c0d04f0b803e06723dac3450b2e3d423d4c76d0f791e7e01283528f2f07c41d985528f23009420a878b9d9e0d4a3c2c581090e0f2c1ca477b803e06823bac43d0a323aaa35dc4830d751b4e0c586d28ee3089c7a7476f85fe3c521afc34506bd1dae1538f0a8d0f063434347618cc63d5a3aec6611ed11c7e3318f348beb198c2fa45f38cc617ca324c65f0c91192e32f864a8c8b197c32246478cbe191a2f8c6630be118a633086288b1319942c44139831e04e209ac18f026904ce0c78132826f063c09b462b8cc218aa317c6610c5d189e33086268c5b198431645858cca)) (q (ReplayFast.packedGroup 6 0x22c80a81e10496093410c81a705f62d7c38b51fd807e379a8fdc2071dc547e661391f78a42315a8fac5211d2547ce3188618a3e3379c28e8deca3df148471f51ed8a423a128f5c029184d3ac67588f8ea2471d243939122a3d3135c2f54f43868e3d0a775c6311dd531de01d8c76a3cf148c28f8e3ea333150c8cc51618a8645828f2c0731c3d043e0c5818f021d478e1dc8dfca3c3147c70151b38a423a1a3d1c5411ea51e2e1ef878a8c173afc3d182452366182a8efc5231a45477631885628717102c1c550bfa17e2ad274ec5211d39476e1538284a3b314846d851d780d201948eac23903991e2e215802507420e941d384870f15474e31885c6a3a300ec838478b8f1643128e7ce310a4a37028cbc43f232d3e3600d8f8ca39b14846b951a9807e46a28e5c2b3028d47261d881eb20653fae03c82bf1fd5471e3a3845ea38b01e41ca51c39e3217c28e0c27304ee37ea094c0750251308615f8c2099cb339467051bf9dae46f60bc91bb8d121efa8c8c021232146e62908e2aa36f11042e251b58e6e3ada8d9c6210492171a8d8c51d1a9d46be1298d9c825300ec09451ad8576091a719c5211c6546ae2908cfaa35309cc7f551a78a423602672c51d19c91cae2f9872b06fd46960f681dea34714847104cef886233ba8d0c3370289067e0e1819ea33f3a0428a8e82a33b14846cc519b866607da7f9cff306a5041e07281070485466624f83a2a32f065c19d8195067e098407c51959bd214847404e558a4239528c9c5211cf504a633c8128a3230ee40378fd2a31f3f0c1a94fe5807e3f928c6c2130afd448e8918352a317462c6cc5123a246105a8c5c5211acd462601c9070a30f10b420b5185804a10c47e94fe5837a3f9269bcd371db634d28c1c51f1a4d460628f8dfca2ff0afc0f14dffa2063d1409b474d9bfa14546ff44338e9a10ca8bec68f0db545ee0398fd286d710a41b5517983e20782348c691011d45de00f807103d63aba8bac36d00d145ce28a8ea2a0cb086438b4e6384aa398a767c42b06d619f4832436b86d60da4767517180c63d840344cf5885633d23d7c7550f5d45be01e8fd2a2db01bc33e4ec39d8609128b5c42d212945a633381c722cf1b943c4508f8772423a8b2c1f31b8933d62148cf48d2701bc33c40a38d26028a8b1c5270a3e37fa8b0c49f0749067e011824f033d457e152825ea29b00dc8a6515d849e2fca8adc6ef03c104a63778128a2b3149c28f8ddaa2af008c1278f149f57008c1278faaa2ab09cc12351538a3e373a811d023205145462809086a29f0dcc60c4d639b0206fc6b1514d80822ffa3c1c06500c60db40da87829e5f009c215824f1e5d452e12980e4a293149c8a3c51f1ad13f0e7e18722a28b08bc13351438c4218627f9cff30e4545061d78bdea27f0b8413051218342154c3b486d6a23b44748908c86a27b149c6514fe99fd2091289dc3751f8d44e61868266a26f061c8365069874a434c8344acd8c9e186253fc31b0b0128ae5668a7f020a28aa516d137150e040c5165137821a04245075135888a107a899c31b030d44c60cb819501e944be1b48678a06b067c81a86d89f2f3e5c2d6512d8c9e1792895c51f1969419601283518e921c9c20a836706a1126624c90651f920e92894c6d50dea3b0281cc25120713c5615f81ed1da23c52893c2691db54476293911ca24b08c41095123890e0e9c1d151218a42329288fd11d190d1d163a28416a23b147c6444fbf831e3efa83dc18f20f543fe23f90fe9e97063c7a550af832242ba053c075014d3de60388f789e23062c78846bb831e1aea3b8c6630ee11dbe25e876ea2170be488551018322440286dc3e921b51c5616787149fe301c47f84b61a1de2d8288ac3fb2229437e00f90dea1830ef48604f95802a3e52343c6610d0d440e2429102a15712d485550d98a7a43620e8c519005a10f477d41cf83a20cf40e75099807a426284ec485213941661549058a0bf133c82f50658a86419276dc59b1db5419e2cd90668ebb12d43ae50c9863e432284dc31f2135446e15b85fea0a710348295119856e0512845c3132115445e20080d4a22b0ff41ae835b0a32110a889c333067a0a0a888c4810a6217ca887c22b0425443610e8586a2170b3c148866ea21308b4883c3150425441619e833904bd184e877833b066a184c1655103854617ca880c2d104423e1a87fc0df027210d43a586b2a1fb172c2fe50f78c1243da7a5c48505463d2a87dc5570a2543c61fc90f0a1f314e47e050f785fe192287ac64f0c3d43ce2ac857aa1870f7c86150f1845216127dfc4851f7d29460418a50a1df064c0ca81609da73b4c80a50ed894e181c24750af853e42ba0fdc193067613f41a083c503f629aa80dd01b1e9943ae06d8f4c8a5314a43b950e98f3617d2825c4cb20953e667cc85f4a1cf176c2fe50e58ada427a857c049044a1c1e857813884f71c4c383827aa1c71d8c870c75108b941ee08182951f7205e26c8c64f20f5335e8708cd708563642870c429085a333286fc1eb033904a603a8128947306340c8818b136a017451c408b831a0644038808a95e30abc077814895c3437c57881bd15c1437e0dd81c316cd437617980eb02d92d3e5c58251169d436e23a84c109e943661de83a29e2b07b478a81e0a1af0784768ced103413f062ca8fc0a1ab) (ReplayFast.packedGroup 6 0xfc0874805935a26ac0eb89b090031eac02b831703120bbc3fc8b7d05de41423fcc33d03e91eae02b8697862e0aa4277c11705050d7e0e386e50f390d6e0f881eb169507f63ff81d71005054e40081d7100904564078811002102860c78a291446289c5108a1f071e0d8c5d440578316063c02b87f90fee2d4c0508151141607c408a835b02d60b9417982eb1422286c50781d7141a07f4504819b16962c4c0a9884f166a2d4412990d1169907f60fe910886b72d4c02b818b031e02840a88a0b022a1fe43fb8f1716a6015c0c5818f0142054450581150322269c3fc87f7031228440eb8a0d10f20a9c8ba8a131ec207f60a98f2682a30bbc0fa41158316063c0c889a700a6282402a8a13000e062402281f120a20b941758a1102ca283c0eb819b141a06940fe8a19142a10349078a1706c62cfa050c1910316063c02b89a716a60ce411a822f141628340eb8a1120a2062c0c780570ff21fdc78b40578552015c09d869716a6015c050816b10da217c0c482a910f20174075802903163bf453c835f06b605942038f03017e0352050c05701d2062c0c889c7022a274c07589cd0b521f243e3813b02d600a406d81511e2e02844e18325846607d20a8cb5309de0c9c1928191031627040a889c303e2066c5d7862e82a30aa43d5411580ae04ec0b582a90322062c0a8811513861eae0fa869786660a0a08ac19100ae062c0a887c90f8e00a478b80a18322015c075818b139a03a44e387c90f8e04ec0148b53031e09a44e481d703b627143b589c103362c94433815300f6274457b803901421a5c3578115088e104c20e8b44834b0ca419385351eda459c0e4415180ae03ac0b5802905522d4c0c4818b00ba21b442f8879034a05441af8a78834b0624154805d02762d4c1ad8407068606940b28495861a0a0a0d2c4970c7a12540e881a486bf062c0a8807f06be2a340d287aa90f30c548a2435fa19e101c1af485f80ba016c07584f309e2062c0228a8f00fe01ec5908a5514d229bc539853510be0e0438887870ccd217e1a5834d14d6069620383c280af3e6c02b805d00a206947b2818b02da0ce4177885314e229d4534807b01aa2c8488b840714e615a45368a6b0a8e0d8c5da41a585523fdc02b805d00b601447b282a916a6062c022816d05ca06945418a871502075c53b81fd139e2a123d5ca7b069a29f20d2c1f103160b940d2887710f2298c548815303362c4c5a58b3504a60afc5a690d116a1069617281f109de0ca41938325031609a452b885d10be29640a9819b16262d2c59a801d04a601c45a6862f21a21eac5a886e31dea071477186fd034a19e252bc2e5065e07c427783250642075c427862d0f4a1c2c1618a5703362c4c5a58b5104a614ec5a682850a2a165c2e085dd0c35295e0c58a5b14ae297c0fe8a5d139f0d8c0f58b3e909f062c15f8607166a066c426884f02a6298202bcf6516a606440c589cf167627140b6833905de0b9417982eb138627244e38bc7179200ac02b844113823ffc0cd8b51057e2cd25e4c18b03220c543e487c71e3a084a5e3c18b0322271c4e987c90f8e13bc19289cd0b522f240a989d10c0e2f1c3d7c7af0c552f260c58191138e274c4e685a90056015c0f88a8d1382066c5898b4b169a10ac28a8b450b32171a5e3c4ef09da181c209848c96772d4c0c8818b02da0bbc17289c303ae2722547c18b0052214c4338a8b85de21b611a81f490cf06440c587c70f9200421adc18b00a201741ad8a8d10c621b41a6886510ce0042436c86d10d60042431c86110c6004253cca8b03ae29e2546c1eb167529f654781d714f929ee53d81d715192ebe3d58ee704b9214e428885300212e8642e885f00212e5e79985f49647101c1e24b21881a48ba58ccb19172e2c842188bc896332c8c58c842d17412c8e214842b16452cae5d78b2b08a22f1a7fbc2eb04bd1a9e34686a68d2700ec3494fa98e4e00ec8b64b7d85de099c119823500c5043e7d4810e96a72d4c2908b7c9e83063c0c68191031627c402889b49bf30aa47a04df3860e05da6efc2a5227128b600a8128945728b45154dd989a60d0a077c0ef0289375e6f983b91bad337e66f8dd91bbe10b466d4cdf9bf23fdc66f4df9886210ac6fc5231859e0a64389522f847a0352916c599084148ae18a823104cd48a62b3856305e218f2830d06720c23b6a566c53f1599489e2df82ed04bd48469088efaa44b25c4865854912d9488e03983b10725488609082a9050a0c340b2521f862e0a128afc2e122bd48762e085bf0bce0bac15280f304bd486e15b85fca4330b2c188815ea42f1bfc073824502ce0aec0b152158bb617ea909c4d90c3d48461b090830841483e2678342a41b23dc47f83631209482e32c85e4a413057426a8162a40f36fc902c51f1b8533be2148ceea40707ac0945201857e3b3235fc3470d7d022e0108521011547fe86983c88117149c045507b860641ea847c021211d43fe25790fe9e23197c7884ee5868e3b9224cc543093146661f5910ca18314f48604fcb8b323f2a8b0c07f23313e3603f916096bf065c0ca80f71629022e0458d988dc30aec0b2408b81162d7c13981bb00663e348d486db0dc23e3c0d981d71c4147f615d816f02c9022e0458b5f80e2388238bc4950749022e8fe8e211b32001436a86731d5a1a340f5917721be))) (q (q (ReplayFast.packedGroup 6 0x149c5af89ad162901ae7918679090e1bf48d690ee805f1afc5b787911056064c0cb811f0242177c2f081ff0b4203fc19f819909fa0d0419a81970a02141428385190a2a0e142c981cd00d60e7c0178f1d1e8d07fe8598193032e047c090844704d226c4006800f1dfd00be0cc819700d6065419d84fd068200bc1e481ff01b626ec5698a2f15a22a6c3b0c5330ec11e4627d8193032e3fe235fc79104d21afa3c8c193032e047a35fc6bf175a064c0cb90bb13611afe4338b1d10be2eb427d8193032e0034007882b0242111c23486bf17561e445db853b1f811afe00686be8f2326f43c88b90937b003c00685191dfd1afe00386be93732c6c1278b3c9363064c0ca815d1d8e057a433cbad0326065c08f812104d2111c4d8842510ce1054124874922621bfc85282469363064c0ca819701ee03e4003824904861bf47658419135f121c0af485f975a06540cb885f232e00b407b89ada262109412488678326065c08f812104d2111c762485f963a2eb45dc884f8326065c08f8f6f024120ae0c9819506760cd435182cb00fe0572402c007214d07ee27e83c507aa06641d983910e6e20140f889e3176607ea402cb17003a19f2400cbc1163e46145ca46df8332064c36f8801100a02244e1809f13b920160cc8193032a26e404f89b49003064c0ca80870132021451a46df9002021436f4801833206544f2808913791fe62ce859b0d451fd63fa8acf020a2a223fac10902062a4a3ddc4fb0326065425086e980f6057a1cfc6e9073e2e423d5c52317191e0e28f8b0a8e7b149c59446e9873e2e6c1bc8aea8dbf064c0ca8a4f012e28f20d9c6e90dbe06ca372cbbd16c51a8e27d833b066a0b2c25090ee8d2f01ec05b45d98326065419d8335209241b22b7c0090016144a2b4c0351d6113ce2288f2289e313f41e144ef8b362b321eac341067607d21cfcaed15e60dd45d84329806e44ea193c199032e1e0a13ec27d0be50c861d88ff285170ccc19884090bfa17fc12dd0f90b2507f6263865f04523bba0edc5e70cb9076615780e90289071e30790c8834b0a4411f825a82b311047e68442823703ac0a240ad8902013429b86a3019102ae1fd83c281530e3c25280a18e3601563ac848e80a7014c154805500af0c5c27740558152015c0c68191031626d47a0882b10520154055801080ab063402b818b00a606444da805b146602a406680cb105228e44158f41012213cc276804502b229040e3873d00aa06942e580a1023602b2050c829105602441ea80ac80ab0aa402a80a1147e28f40e4c36307a906960c5818d00ae02a47a08191136a20a441581a5015b02b451e41a5838e1cf43dc8057031a062c0298191136a016c51980a91472024427984f1064e0c842768045034a1e642f98a431dae0f5452285dd023506962e4837f034a0d8c76b8a3f0bc229120e3c18b031a015c022805301523d0451c8191136a016c51984f309e20c9c3418729039228f40e381a5148a172c2ee8a430a6e17ca0e4c18d031620a44158191136a02b60568010814320a441585370141071e394868300ae06340c58053032226d402d8a33015228e404882a909e613c4193832109da01140d285cb1dae1eec39f83d506c628fc02a85df0be6290a0d2c11b06fe14dc8088a4282370d8c51f811b051105660c6818b146e0ca419385350392069c0e340a980a6015c5a9818d0322062c02280a9136a28e402d8b211466290429a8159147a445c11a8a35034a072637187810ccd0696194832703d607220acc5350316063427984f102b22914333831905521e1c388837f06c628fc08d85e10515056629a84f306520c9c19084ed0b0e1df43c487a10dca3b5c29281c682af08c4883415389e60ca419084ed021f161c80b864a81531a5c02940a19486164c2b785d880ab14dc52185df0bf9014e5a98057014206340c7818b13e241dc50180530fe606444d287f5002201544fa823501aa445c7b08407140227f44ff836300fe05645d4838f140901560c7818d00ae1fcc3fa818b13e22d4c05090771406014c0088191134a02a420580d5045e0152054c18f031a015c3f987f5031627c45a980a120ee280c029801100d2442402ac9f703ae055c4fd4053831a063c0c889a509e613c4022805300aa2c844f989fd140e02a44fa81f103d60692054cb21140e14d411a81f9222e15145008f6d06c61e1c388837e814306340c78057031627c40bd818d031e015c0c589f1062e0a0c0c6818f00ae0a944fc80a113ea0a9c4f9819b032226940c589f1015e27dc5a981d901521fcc3fa8269021e0042050c0a1066e1fe2050c057031a063c0c589f1062e0a0a02bc7ab00ae0c5c5a9818f0312028415282eb04ce05340ed82350296054c05082eb20a1076e0ed87ab00ae0bac0c7819116a6053418b8189054a099c0fe8b7d1009076e17582a50052097a050c057062e076c050817b0505028640087ab00ae2d4c0c7819120ee213c19c82e505e6441c402814b029e2c8406a8f61222e101c1cf856906b60282427c05703b620043d5831716a6063c0c4814d04ce052c8288153822a054c11781fd845a018a0edc8010f56015c5a98269067a0cdc15381db20a245c20edc14d02f6076c05780a9031e414408a815382a607f400841db831e06444d789a9135626c4031819b03b6043e0098b2f164a) (ReplayFast.packedGroup 6 0x26aa050c199032a065c3cf89f5010e2692035c3d501422e540fd824110022dd40398b8310560c9c0cc8263174626a44e28b9f07661e7c4f18103020204145d9806b16060d5c5cc426381422e0c4158195032e168413180f51636111412990be84c7168419f833b0492098c8cb849d21de0aec1464241814226f45ba41fb81422e0c5ca882b067e0cec1ea8b3d03f62bac0148b1b04be26e41208b9f138a111485f81eb16e909061d981f3156107ee0508b9507aa2cf40098073064e2e0c0198fbb000a1b6c34581fb173e0ecc0f98f0b0f3e012404641fb814220ac4e28ba304a245dc5ba40a1804220ac8b080a081f3010479140a181420c9c1ea880103f61e7c08090b50cf21bf40818193032a065c7e9842501f203dc1248007100a057c12085d883f70f5405090b51056064c0ca819707620ee41ca8bbf138a465c824849d000e2e1c87780f5057609247f440a1a16a20ac3008327031207ec1d883b9076a0edc56c8b1f177e0f541ca8801138a19f42228bc10e923f6c2188bbb082a4314262844b014107ee415832703f60f543cf880102020414081867d0e6e064c0ca807b2092217c03585d902bd217e85b83cb16f640645dd4801938e26fa3cfc195032e26cc4ff41fb9056217c0fd8b1f064e00e41ea8b17136e1cdc3cf41fb864e20ac42f8039230a19f439b83d503f627145c0879f100107ee1ea8327007219cc75680050d1607ec5bc8bbf03e2077c7f88097137d07ee1ea8327007219f439b81fb16fe1e7e80c8eb70796121c1cb90ef04020aec80f41fb864e00e433e87271fda1e7c0fd8425079e3f6c5d6485f95ea2724583832707aa2bfc42f89b315f204040f589be936706640cb8a21010626ca42fc67d230a1cdc5878eb7138a121c58690ef03e20aec42f49c9864e064c0ca8197147627fc0808005230a1a2c587808f03ca271457f81f11619271e0cc8193032a271c51d80831395271e0cc8193032a022404389b4938b1454775439583320f54193819716f22d0c0f589bf02020e524e1c07d212d0e564dd89aa817b06640c9867d203e1cdc1008395079602f24dfc199032606545358a35010a270a4dec1eb1679217e1938193032e07845108a6b10be1bba37dc07103d61bec86f49bb832a065c4fa80851441269e0cc8193032e027c04d89a6936f462419349b187623ada4d7c327007e01045ae49ad832606544d7485f820219e2415c82b06760cd416590ef2172121c193873d06ae26a442f8b8316e62e1c58083b100723aec75b485f87aa43bc85c8487064e217c5ba8b7915fe0ec401c8ebc90bf0c9c877848710be2e9c5e28b11076246248da485f8332065415f885f16062c1c1d88ac514a227aa42fc2bf064e42e427d84fd007219e437781e30402217a4d4c021003e2cf2433cfbb22b5213e0f581de8f5700f433c47958a760d1476f47918a2a2db239ec193032a01fc374c84f02bd1a8e0c981950d451b960c9819500f60572351c49b0d450c9e01783268d2f037451841719ece05c2193c73d164d082e0398794825f007c5a0402f805e04bc0c981950dd106ce01a81eb037606cc0ee412f8f2242d401790ef05760c9c0978adb15f22bfc00a81eb15fa409c0f0412f864e0f5401780ff067e06640c98189032a0cec1a08335032e084c0e5869715aa2d545738b33037603044ed89b7135227044eb89d509520b6c25f8217041642c40ba812f1f711a5e1a0833f064e072c19a82130dca1e4485a83d5005e43bc15d81990d2e2cc456f820701821eac4eb46978332064c0ca81eb03c21b9c36a869715c6081c4ee8a65148e02145d9469783d6066434b8f91040e2da2193c327067e06641a081970056073403146e58f221b92193c79107aa00bc87782bb033213f41a083350786084c1938867072e0f2c4dd89ad16f22d8c57789b1168526b61d889ac937706645ba8b5b15d62cf44d8c2070d2d26b61a0833f039606644d68b3115be2ccc10380c113d126b619f819906760d0419a89ad16aa2b9c0dd80c113b126b60f58eb890cf0d0419f81cb09fa0f0c1ea8adb15f22bf457f8b07160607ac0dd83b115310c9e3c8802f032606544338af915fe2c1c58181eb07620c9c003815e90cf1e441a08335042613f41e183d509f6217e1f183968f5706ec8544791805e1cbe0c981950d4701fc0af4697818207ac4ee4617937e279c04489ee872f06640c981950dbe1cbc1cb8aa9010629321cbc09701362a52017c193032e00bc3d58120805f213c351802f0f222e0c5c383d516e6121c59b8397100a0aec308861703d63ad48198b89074e145c2b54397805e2cdc19f833b003e07ac1cb83a707662e2428b853b1e6e15ac31882612262110a1cbd0b9090e00bc0cc81931d6e1cc439b868b0cfe02340ef82010d2e42e42438eb70e6e19fc0ef819316022ecc04d8a6b072e29b2427c49b093e20aa3c8c02f06962dcc0cc84fd07aa2e1c1e183b10f22176403d8b01166e07ac78f832715d11eae01784650f562e122eccb8716e6121c0c981950bb11e460178b73090e2e1c0c98195000e17660ae82bb23922cda1abc07b0bb100be017833f03260cd40cb83570241185e19d83350c2e0b2a35fc195032e10e4835439f877a3cf21abc11f08ca0a120ffc357084100be0178b650d7d00be01786bf109e064c0cb811f04d2048422389b1000e)) (q (ReplayFast.packedGroup 6 0x43fc4164a3789b6047c2374a35866e28d4201812f055617e4320863d0ca217ac2ac84d70af528d62d785f90b3618f2519c2bd099628ca504c2a71411273611d89cc94670afc518c17523761922517c4c50996264a511c5a7053a17c250fc0e904bd285650a84d109be135c50f8a23024a27ea511c00d24420a22510c30d2019287e50a84df09a2284450f85271442288c7294a21840e32a250fc3e1142b28540c18a1f142a003405f8a0113f6287c0068a15017e280414482011442024425b8a1100f209cc42d8ee305fa0aec15f81770da21ef4324892f1453134c0b24a1f942a003426784db017e080450f8a231441289e00681649447284403c800d04e61b847714a1f801a285426d80bf040202e411784d9099e284403c85110a1a287c30f861905760c3c17381e309f21bb42bd8ebf13f6288c1348527048e394a511c4db023e04fc8294a218a4e394a50fc4db099e003450dc1650c270034187861294330c3c0b24a178a1a160250aca110a4e32a4103803b1b3e01e44fc4a13a24a15ea508d1ef240d283e2868a0d82422804092858114170aa4504c3190509281e1d883b6940b08b41094a038a221434879861894030484807812493ff144420f84cf084127ee69485211ab527e60f5801f1da527d6022804913e927de02281bb13eb073c44149f381c603843f949d793ae22ba4c3c99f130e169c48849f18a22141c13282af244d27be6648ccd17d2334c1bd81bf111d27ae45188a50a62223a4f4c233039525f64be836312b1279e17382ca93cb094c6c149e381061f4a4eeccd71b1636a42188cd093b73d547a649d98a8a07cc1d990ca93af230c071883093ab33bc70b842d19d1274e67a8e1c93a308cc4e7c2e303e9273615981cc939715740fc49b7936e093c12a8e5e936f26dc686471f853a1c7c2d28b9693930ce419b81cc938f0bc42ad89bf846e07da4dec9bd049e398a4deccfd04a2343a4ddc00d243126e61f3838f07a526de1288cfa936b0b8c40049b3837606f461f49af801a0b8490c49ad9c920ec472b472f8e5e36da4d5c00d02b926a62a68686934f06f47cc46c5865a1b147a649a5907e0d3441d494980c2072a43cc083010a22f242fc8a70fde266c004895b00ce0134415c53518c92016286857e9003141c286880103f110ce25c841308e610cc3b148018ac608dc0fa47f98376222a3ddc4bb07ce02a23cfc78303d638b41d88e1a8f07363c1d88da48e7b1804165472f83d63902374ccc319c609cc67f46e5985a31a413a8c468dbf014c5708b2f037e2b7235fc2a10a6617ca21cc229019100be0168439005d1a8e268812e80d7048403581248ceb05ec090461789124722309c15f05ca0b2a2ecc13b024113fe74a82511b4913f627e8c11183a094c5f444fd89fa312c12a8bec89fb09441278bf489f7319c60c8251188d13c62cd853f21e9126626b835d09230fec097444b8b3210dc01743d58cea0782017c02f083d0f361fe84091db10ede4a389490a2500be0179210872f00bc43c4395805e48aa1abc02f20d10d0e0178dd8868300bc907433f805e377a19dc02f09310cd601790a0864f00bc8414267805e3f22104c02f20e507be017849083d300bc7b84199805e3d7a0cbc02f1e1d06560178eec832700bc78d4189805e13fa097c02f068504b60178266820301f486140bd80fa4302050c07b0306402a035c2a9029100be85c812f064e06540cb80a1000e01ec1db810101ee109433e8749017a425405e812d025e028403d83b7217201ac08086bf0cfa1cdc01783a716122dec1e79018817b028403d83b7217204bc08086790dfa065c0ca800701ea09240c980bd090e058415d8245170904b609780a100f60edc85c807f00d6040435f867d0e92065c0ca800701ee10941938bbb212a2eaa080c0a100fe04040968bab014201fc035802f09fa0f1428b800d068a06243fc8b6c8313028403f8101025a148c5e1412d825a028403d8aff025e0edc85c867d0e6e00bc1d38391079e2dda096c12f014201ec1db90b90cfa1cdc33c86ef005e0e9c0c981951d6e40642438161057607840f181ef03d607a457c84bb064e06640c98189032a0f341e78209013e026c4d389b5025604b42548ad70e390406035802f09fa028403f83c50a2e01ec1db800d074e42e41a2812f0326065458b8b1f15ea41c433c87370dde3adc80c84870796058429c82bb03c6144c10086130b0103e68be8f948143428c01780f9025e0c9c0508041217219f439b83a72122121c1c98327008242e409786790dde2de41ca81e081f3064c0ca86e8814326b405e402f867e00bc3c18b04805f0cfc01784fb06760d0408086a30e5e11ac24381f5017a42e40978327100202841ab810501f22d92080c4fb09fa0d0419a83d507c6084c1cb40a1864e200405081050332065430b40a18332065c3cf810101410ede1938041076d0cfe0c9819500f60cfc0af43578f3e021c4dd433f86ae13ec4e18487017a00bc19f83350f7611ac1418edb16e102f639e80bc876f00e458240bd825e0c9c27d84fd06820cd405e8bab07c62c1401c80770cfa1cdc1c983d504261b7a1cac1eb168502f637282bb217204bc5d589af017a2dda131c517077a404c003835c84830f3c795412f803e2d2428f812e80d71cf403541fb891241ba035c4f11056458403541018112) (ReplayFast.packedGroup 6 0xad415882ab04ae0e2c52b8a4d110e1f2c02587af0dca29741278a5917d52976621837318892966127827517ed295e47788830d7629e43d78a4f14e230b2527c1bd184a0dcc6134a4d8d7629e43d7824f17e624460de8bea8f5f30548a78c12871718bc15a82b10556246444788f70d760e2c498823f07872974608438b856223dc15a888f0c5e0cdc19e833105960e2c2da8631129a07dc527438b8c0223dc2d085110a0e171c4ad844105b2104424e8955094e1ebc2464257831e034c31785f70b42002415a82b105560adc1478337067a0cc406d80fb01ea10ec2da88eb14ae1aec1e1891911ee252c4ad87d90cc20fb41128257126205340fa811f08de0e2a12bca5f04ad0f0e09783c30a2214340fa8a6d0feb125c30e43c3801203d41658f8d029a055430081f50786047c3fa891108de28fc5264a57831e221c4418897111e229c3e5848307d2198416c804b02721acc35a8ef10ec60694253888b02aa2282475c00901f610ec06d85a107ca13dc234812303ea0e2a415c897111e0d8c44e46bb8092013c3ec438b90561aec47b920d07151aee3588919117225443ec819b021201245fc46b18906013c09c86b31de20e2c528819b05ae09721c5c04f182a309c0de86ba81a718bc2fb80090a0e143415a82b105560adc19b833d06621ac407d80f5087610f42da838b11d6036427b840d080e11a42b1812303ee034c415c883111e29545268a5681a71434283856303ee29b452c80d3123a2464459892913de152c4154a5991ee22bc47d920d121a013c2a58c5881a714442868a590c3a05340694a59829e034e0698a3f0fea024452688b912b6218416b821f0cc241ea475c80b0ff6204c53b80d88d6318bc2fb85110012003428682b505620aac15b8337066223ac3588a5914e6204c40588070ff629d42da8a77025e29e411f811505963ffc2498a7b89b2186253cca6514d2297253bc8250a0e143420684071042205c2b185470a6a3a8472e82751bf929d6358881313fe206c097840d080e208440b8535069a376c62881bb1b1929ce19b833d03ea29ca23fc47f09062532539c8eb0c5e1ac452c85f70a22143415a82b105560adc19b833114da3ffc24e8fdb0b6a186426c812f08e2103408f817b1e1215fa488c18f11fe23dc1f484831212244433080a911f529b61658a6d11de220c47988f7009e296c52e8a6f037a29c613a8c6894df481c15f8c3494db2984443888f111608fc535ca69188631141b98c4694d341f41bc837b1c8929966088d7b06f23602530ca61116a245c498819b009e3044531cc1f04ea3032530ca6113de013c11f88b90336358a530ca5b033622cc52fc23f14bb308c0de8c4694b7303c6108c1094b300242838fd6947721fc0cd88ac947309cc13a8cc493df221c027891891d718bc4758407067a03624bac4cf02bd23ae31785f70b4214440048507056a0ac415582b7051e0cdc19888eb06ba05642e38a3913de048c4ba880b100e204c40b881b103a20641a683631476350c1398e4493df136c23449758a0e00241ae812312ea29644f788f694b3295c52a804f23f125d6283800906ba48344f7897502da291252ac88702122272528c8c106c6231a4f7c919111e25444a68109147a038452889ee947305b451c4a4f917203840cd89ee949b293c1b18897149a2302527c89d118e2936027819b17f11fd62378a3f14ae1fd251fca591246040c4374a39823e11bc5278a3f147218441654a3f823e11bc283800906ba29543fa8a57145629645268a3e94b30414084885a94af350c6a5837b18051fd623787f5111e254451e8d170376300a52ac46f0a0e00241ae920d148a290c4ba89ef0fea223c4a88a3d14a306ec5f34a4f801a057a523c23f197d25d65268363112e25845238974949b22744c18967148f013c1a690fe948b20e442183631079290e07080dd107d28fe283800906ba20e44d2883f13e6340251cc009001a202c4038817103620743fb81150fe612ac4f98303021a0b4c85848eb8c5e1ac620583888c5f17dc2d08009056a0ac415582b7051e0cdc19e804500c601a4205812f096e28e42da8a3f070a0d5421b843d146e048c5218a450c5e264441288a7021211e451e813703461ac447586c91e1202bc0488877060605e2317c00900d20cdc19e82d9148e18bc40b81f502da1ffc04487f2948f0cdc19e896703ea05b44638089108518be0c78045051e0cdc19e810908f204dc35986b50f4e18bc25884b502da20ea317c6610ec618bc2a2866d148e25841f5896c948f0f9c1f8897a948b202c48e892d1246247c0c784b107ce198416c84790e361e9c31785450a8e153433681f71585290e288800d0a1a0cdc19884d109be137452140b381663c22521c6191e4928fe004806900c6102c097828f1106244451f83849483135c26c8580947f1984403818f11de12dc0228355086e23ec51b84b1024624140848479026e1ad451e876303460f9c1f888d511fe15cc4864a3d9a4634a42278d249477359466d824f1b9128e615b82b505560ac42fb800901f601a4031840b025e27fc02285a1051e0cdc19e81f502da0e141a58a39146e048c51d898312422404461881b107e042406e819b197528ee0918a3b21fe20d441888331086066c4f98109197528ee40387ff103a27cc0cd8cd91f26334251cc8990ff6)))) (q (q (q (ReplayFast.packedGroup 6 0x19442ed84db071222a4426888f060a040c02587cb01ae02448df4651825e144400685eb08ff194426984e11e4909760978511032647a43fd8887025e064c26f84d71152047c51f889d0bae07066a08d1d04a23572069c5110a1a0ad415582b7066e0cc42fb80d30382190c12e88870ff611fc40f812f09a2137c26b88a10846047c4268a3f113a175c69a8d411aae28cc209888b11320b2c2da8618903f10041fe86b38f9618be025888e88ff0ad415b825d0382034c31785f705561acc097840108fd1ace3fd888709be135c08f8a3f113a175c605447f84ba0ad40698337067a0f461fd81f50717224c3e5808710f909760e0864301a618bc2fb85a10a220024283850d056a0ac415582b7051e0cdc19e833107161acc27b840107fa0ffc1fd83d10d76097423f866d023e1c1c54180fb01ea16d42b181f7029e053430c8a608e0f1aec48c89290a6a30640cd81f5116511fe07f847084bb10041fe86bb0786141c00483fb06ba0ffc27b812308fe19b4127824d147e061c05a86b7124611e412e46b784ee09cc61946b3825e137c26b811f0d66202c3fb881d021a1ac2359c12f09ae137c51f86b10cda0e244f7466d8cda3012358c4eb0dca19b65fc81bd17f513ae12b84eb1a2613b60e18d2689d706ec275438b91de201c1c5812f09be135c08f8a2b120a175c6948d1d13ee302a1c5c40107fa0ffc35d88f709da24320e0c0d30c5e17dc15a82b105560adc14781c10cda10041fe83ff07a20e2c35d88f7121a13b4477466d8a2204bc0c984d109be135c413892f023e108c51f8993071228f44ae804f078609d460544ed8a6a1b921c5c62f051e0adc15582b1056a17dc06981c108020ff41e886bb0786141c00483fb06ba11fc126838b12ba24bc52786e488ff307c60687af04ea24621e8c0d307f6100415b8a77102d0e2e2fb80d30af2141c1fe800907f60d741ff84010c5e1684155828f0d760e2c12e80db1506293448c438b8a0e034c1fe800907f60d7420085f709ce11e4241847f12a20e2c21d8f7684bb1aec09c86b30d6e3bc42b6825d07a22464333892887a31aec3728a4f037a1f6446d8ae5060242ba0e0c0090a0e221c3fd88831152063c0c9857908020ff41ff83fb10fe1f2c44788a306ba0c0410d848300961ebc33286e514ba093c126870681a717dc2888507056a0ac419880d3096e070444b84c7098212ec454889d103e22820e0c0d3096e17dc288850705620cc40e088ff098e130425d8913120a207c48441c186620a3c15b82ab05620ad42d085f70c5e034c0e084b7025e13b433684c707a119b61e18009123e08fc541893701ea05540a68979097e21a21e8c62f05560ad42fb80d3096e04bc198828f056e0ac42d081c109da0f0c27484e7001a143419b833d09761ac420584030cda295c1d0822501b604e435b81f50d0a032404883d101363c2451d8c168d63034c25d84c105560ad42fb84b7025e0cc414782b70562168431781c109da002419b833d0d62209454180fb087a23aa412c5110a0e24944978923103f1974234860d0836171a358c62f05560ad42fb80d3096e04bc198828f056e0ac42d081c109da0f0c0048507081a101c1ae86b11506246449487af0a6a4572358c0d3096e04bc203840d06620a3c15b82ab05620ad42d085f70c5e070427480090a0e143419b833d01b603ec2da843b0ac611a40fb86b112a113b6027804904ae13b426384bb0cda102c4f7895d12aa08fc84589308cdb1f543f887e9047e422c3eb44ed9296102c3f044eb837e09d46d842579ac606ec0e18dce838313b427584e5096e0024006880b100e1fec40c84c70976209c40f865d211618343008115104a08fc17c82cf078618ac6b187b103823e1a069c2b7066e0cf412b80d30cd9298e026881281a70adc12b80d30f8229dc40b82b50ff60ac440382ab101618bc2fb85110a0e066c53e85c716ae204c0268a6314c929f615b82570562034c3e08009066e16d407d8a7c950729641e14a81999206fc6694a7d82da020c3f94a77856e1f0419b833d010e19b60fa87fe84af034c31782b5066e0cf412b866d0f9607d443e8a77010e224a53bc403071119b653b825701a60ac41558337067a0cc402487d50fa6144428381f50f9e066c6b1823f0fae0b2c7c6866d0fba100c33591d3078919b63e783a7138a19b43f5854b1b5a06fc6b54a7784ae034c317800905620adc52b80fb087a0e1a49ec925121208fc49e4a71837a305a52fc38f21d9295e31785f7056a0ac41558337067a295c2da8a5f110e220c44c8a5901c22fb252fc3c314be2964538892101c22fcc0de8be894bf0f0c52f890117d6037c0b6883294af1444283800d0a1a171c52b8437070a100c20483a10ac607dc0b68a77078629f452f88fb18520ecc6174a7d94b21f5443c883494ef1434283856314e7229c44988a310fa151c3cf4a5794ae221c44186e514b214846114a5994e209d452c8c1e94e330341278bea94af0f0c1c48a7109ee30cc6138c0d17d630ac234824f089e241212bc0d30c5e17dc0048507056a0ac415582571df610f45398919111e1aec52b86e514e229d60de8c1094e729cc027804b0f9529ce52b8a71189a148c6224a7194be29b452c824f110e06f45f94a6d8a4e305252fc8ef11061b9413a81bd183d295e6198523184d095e069862f0bee) (ReplayFast.packedGroup 6 0x2ab417e81750d121b241f282f31492063416684b32162036c04289df081a102c2008abb155e2acc33290db0e322adc2408483157a28742da8a8708ca110a028c68905e20bb407188b1084a289417989d701b60cdc0a4805d00a22abc23d8ac509ea199455d8f1d16412b1617882ed06720fbc1fa8ac395622aec2ac8ffa95532ab417e833702ea03fc0a24a9b810a2a6606a89de944b289450e80df1569289607180dd14492a5604b821b01912a4e0818295026d288e23e8a228d3f062c1f680990d3d2a4620984b921c51a7e264869e951f0adc0a34a8d8622061a02cc059028d2a267908f1c950f0adc2fd4a858bae19220e4c4c103912a0e0c784850ed910e61fc843894ef29dc0f581f31c4529de6cd81f11ae129962ce846108451c1e1fd8f0284bb0b84099c30f0259034e155851101a604cc12e84dd09ae17ac2fc425d8266062415882ab14ca23bc15b880b0266097400482b5066e0cf4034812f08020ffc3834a658266097406980090a0e0ad415882ab056e04bc1f2840107fa0ffc1fd85f914aa0d745308a650fa6243453b853511ed29de1128c2d14ae068c46a4a65878600241e884fd04e603ec336843f08ca048a531c8071042204c29a84fa94c31aec53187c088ff09dc77c426f8d6e0f0a099c26f025e11fc12e81330786298413780d305620aac15b8a07071219b413983d1184e201c906810309b6215a099ca6108fe09bc12e80d30a22002415a82b105560adc19b833d00c617e409785cb096e29f42c185930cb23cfc2f58f09015e118404881f514ee04cc40c8981118221a432f82d7043e41ea099c28f026628d40c7810314c928d641387ff0fee197c182864d05ae087c0c587b28267024409784b7051e28d40c7813314cb21ec428865f060a2992099c30302f21b3436886b50f7a04cc32680db01c2110c4c44a77900e23fc4898857060a193408191bc94c311fc137825d01a6002415a82b105560adc40588ef031e298453b83d094c30adc155880b031e0ac4477826f04ba034c00482b514c229de03185f9025e29dc53ec50d0cb215ea53bc5cb123e0a3c19b833d0b26196479f892f1e1202bc32f885b03ea0c2c4598a658c9a0b5c10f87b294c30aac15888ef08fe034c29084fa90c7218c7e78c0a94bb089c10f88ca940f047c26d812290c71adc13c8c4c88ff09bc12e82b7008a04bc23f88630f8201341c4881290c709bc097847f008a09741c486ba88ff11fc2c180d30a1a15ec32c85f888ff0cf4137804501ae024412e80d30012003415a82ab056e17e41c485cb140e28d402789ef12ae164c23f8f3f12ba02bc182864d13ea218a51ac0911016208423f882703060c1432687f713eb1ef436890ac88ff00342708571017d09be12e82b1056e09bc51a880713ea013c3e9840b11ed09be15b82b514aa097406980090a0e003428682b108fe23fc53088f704de1034203890d07420d7447d853518a2315c62f834d241a0e3c480901d121109be15b82b1056a295423f880714c223dc24188ff055623bc1f2825d01a60a3c3e98a5d044a3c2404880c90bf20f0c34d869d0d42172c3d086b50f0e04dc333826f121a19342b8891294c30adc15882b514aa11fc40382ab11de0974069850d081215ec2fc85db02462414084866c94bb1f4c47f800d11aa02ec0d1809b17a1295e7848091207529560048063081601a251aca3508160adc15582b504ba27dc0698009001a0cdc19885f904ae0f3411f82cb0fae012408a4a35856e0aac15a825d13ee034c19b83310bf2095c11f8a35009e1aec498840d1db20b2a51ac009001a204c08a804d05961f042068ed8940f2064027894a93ef202c4f7804908161f5223fc2b7055611fc09180d307a209742888337066217e427d83c30cda17ac32781bd04e60b2c52d891688ff11fc06985db0bf10f461e88c228ca305ec08f447f81a6097428880090a0e003428684fb07860f440de857b080a10241d0835d182e1ebc5038c1287a330c41288c0c84bb034c12e85f884f713642bd425d85620ad444182b701a60aac19b833d04f6097420083d084f70ad4004800d056e0cdc19889f704f601a4205812f08fe27dc15b8009056a09ec034840b025e225c15888830ff60aac44380d30a22003428688a90bd6119c26d84cf070a21341d288a1020619441c78893146a0d54453861901f6226430180e1198d19466a98d1904a234ea13dc9f704f60ac415a888301a60aac15b833d0ca2176c06c850d149b10342bd49f7856a225c13d82b11106034c0048507001a143415582b700c613f427d80fb0ca2176c515897909b604bc20284090742224c1ae888f087e1ebc52e841b04a222841c78c6092f31f2c0048063112e1fec443800d023e213405c810301322f32328c7fb024629545fc8bff04a2302213dc2b5056e1fec0c782b111060aac443828f066e0cc4328881f112e25e42e589f70816100c20487cb1126228c11486651456176c44e8a5508f22934445823f05f20b3c13d4a4d8596185430087bb114128ae286857a93ef1fec40f889709ee063c44385110012141c447848300961f2c20684071146224c1ae866514d208fc44582cb0c021eec450861502b612742f5811f08d525e606985f891d709d4412cd39089e34f2328c0d30bf20adc15582b5025e12dc02287fb110e0cdc19e83310b96)) (q (ReplayFast.packedGroup 6 0x2ad405482f105da0bcc524805109522ae4272812b14ce0d5626a812e80a30144097432b89ea1b1c7a643278f263b547a6416185fe130c2e68f12818b04640a240819cde0afc709405f8aae164a028c2f105da014455782f314920b9c556833900be2ac406280810cbe2b042708160818b0bc4176833708f6120455a80a9957a02562da85fe81030fbc25b818d153613d404886890c9a299c26a84e109be2ae45608ab30c1202a202fc2ed05e20b9c55682f3149212dc0288aaf031a0b341d3805f13be020453382fd012a1efc062832709ea0fa4559819309a22b0434f8ab8864f0bb417882e705e6197c560816189a60582062c4b705e20b9c1768aad066e11ec2408475156a2af455b8ac5099e13642e58ab915821824324409586721a24326809101a9020625b818d09aa138426f84db15722b045598ab70c12197c17f83e921b611d43b6870f0d8e1ef416182c51e9a2a14038824313da1a2c37a405f85da0bc41738aad05e6292425b8051155e063419b82cd07ee017c0408a1d0906025453384d509c2137c26d8ab915822acc55b86090cbe0bfc1b187630eda1ca43de837f0a3a192204ac4b705fa025404c8ab30326135c5608ab70cbe0414815409582ee1b3c36486850e320cac0644081859a0bcc17882ed14920b9c5568051155e02047a680db066e017c1fb84b7031a0ce40628a67155202541f886ce818b12dc26a84e109b6416455c8ac1156e2aac304865f05fe11d43d48a84812b0fdc25b818d01322aa455986c90326135c5608ab70cbe11d438c408187ee2ab452484b7031a1af436384410f42112453380991566064c26b8ac1156e197c23a84f480bf2ab452484b7008a012c50e8147029203fc06d8f4d0d7a1e84364844914ce0bf40ba405185e60bc41768a4905ce0cdc166805f13be16b47a680db010a2ac40288045029228941aa84450c6e0f22028c2cd05da0bc41738aad05e629240c6805f13be04bc2d68f4d010202145588095096e014456084e10326299c55982fd02ee0fb4367868508722a5455d8571154d014616682ed05e20b9c55682f31492063402f89df025e16b47a68081010a2ac404a84b70cbe031426a84d1064e299c5598ab7215a01441f686c9157a1c642398479156a28742da911a818b0bb417882e7155a0bcc524805f13be04bc0428ab1096e2ae430480c50d022adc26d8160818b0bc417382ed155a0bfc3aa87bd0c95025600e812f096e03142268a6709aa138426f84db15722b045598ab705fe182404a86810ebe1d5438787bd05862a147d3444d825e12dc17e80991566065c0c984d1156e2b0455c865f0c121a043af87570eaa1a2438c87bd02ea11343244681891a123c209838d0cd62ad22d6caad025e12dc35e87a10d921d5c220844914ce0bf404c81751566065c0c984d1156e2b0455c86090c92114c2464449896e13542708ab915820bfc34f44418d7a1d5c36487a10d8e2ab452484b7031a1a8c55b864d14ce135427084df15722b04559865f05fe182432483ed091a112427a43f18d0a10e455d85590b25017e17682f10b5a28741798a4905ce0b3419c812f1ec20364048804500be2a5c14f844101b60fc4512444194921a047a684790d7a2adc36486a287e30bc4176833901b2017c54b80451ec204bc2d68a1d05ce0bcc19b832f07e21e342228355156217fc55e8663090a110454b829f012212dc524818d0e3213d43648f2d0d4604dc55b80ff02120a0c555478d886e0e12220c3e707c22aca1f8c29f025e12dc17882ed0672110422183550b4218dc2da8ab10b262af455d86630a6612141f88a8321d11a8e25b8aad09b6299c326c2fd02ed16b619c805d01b10fae7a6808501b628944ef805d029104ae17882ed0186014455982f3149212a43518ab881870bc417382ed155a0bf41798a4909ee030c2598ab10332101c20283fb155e277c55d8ab30a6202640bb90e50d9d030e1f282f105ce0bb41798a490cc6063419b82cd0c420fac06186cb0d923b5438c8f4d0902121406d8aaf143a100c0a289d71561030e1f28aad05fa198c0c6817701863b5438d848108ee2abc55b819708162acc04c89de81872ab417e817702ea00e41f283eb084a198c1668f4d00de036c00e8aa90cf228743c68fbf090a04ac54180c30f36277c206840b15762abc29885ad0be90fae331818d059a2ad423e871b09ea3b543448f4d01b62aa4512405185e20bb41f58ab70c9a014435e87a105e20b9c1768aad05fa0d040978ab909b22b0434fc6090c95014617682f105ce2ab417e82f31492198c0c68337059a3d3406d8a99156a289423e8145155203fc028869f13bd2a6617682f107d62adc1738aad05fa0bcc5248663066e0b341a0812f157213645608a99090a28740a280ff08c62b3254cc2f105ce0bb4556860905fa0bcc52483391532192a1f5c2f105ce0bb455682fd05e62924331818d067211dc56986c90c9a1c641f583e71585193617882ed05e629242548ab90c9a04ba54cc18d0f7a1b443b6817707da024454c464d85e20b9c1768aad05fa0ce426784d3156e2b042e6864d0f7a1b44569c1770122026454c4ad18b9a1922566c1750d92198c0c690b101b611045668719090212145578a1d06aa0524558805d159f02144ef4acd87d20f9c557835515612b162da85fa93af03fc17882e705da) (ReplayFast.packedGroup 6 0x1c34161470f99be06ec4ee46f5843e0b5c19646c7852a042409a46c1861e082219fc2e1067d1a8e26884908d3f135c09746898a4e388a340cf8b18a519361978339042518e61dc81f10aa517260b2815f0b770b940b645b184a2007c0f58f348b5b08b478381ca8b130a94142832f04c109fe069827f0bcd160e034806308160e122bbc15f151a058a2bac4871fe5155e2438fee89eb0ce419e82608917446c2f3447f893e193c86344598a06126c22c842288b710ec7ed44598a02126c03f8356889b033405c444983ae35ca220c4c315a10fc62618a8487db1b240ba43eb84760a9c096439b8c9e14fc2be43998cc20bf4802438180ba051a0e4c3e903910df62d3805886bf14cc1af86be864f132c04f91be850f0acc0e5421d80960a54241813683ab28e423f8cbc82d30c7432e41618ac643542b3413185ce04b2087c349068e134c25040eda13e3d6421c40c5804245ea061c5990876107a054c47b069a3bca02cc29d0be9014617882ed05ce0bcc19b82cd155a29240c6805107ca016455a84af015203144ef840d081610042038abb155e2acc5588665069a03b406d8a25028a0524061804500b61d9454b85c90a6a0e02076c2f105da014406289df00b22ad42068abb0cca0b3419b82e7155a0bcc52480a9095e0f940c6832b05e20bb402880c513be1004559840b155e103455d82f31492016455a84af09ee0cdc166832f098e130425d8ac1156e2ae430690e720aa197455e8aab0b960a5c1939110818b014417682f105e629240628aaf080603b2062c2cd05e60bb417882e700a201640628a49156a12bc1f28f4d0d8615b40878abb045214ac2c3410f85e60bc41768a49021e0142095c2290a621dca062ca49018a2aec087c40501db021455840c5944a0cdc06d8149008a051407f82cd155a02a455a84af07ca063433280851562100c1fd8aaf1566030c38c87650d921d1c2e48aa914ce046455b836306fa10ac22d40c38982132455b811914cd02a655a84af09ce11ec23e8473155e2af455b840321ce2ac456082ff07d61af43d090fd1dad016617982f105da2924028805915761014558840d159d016602883e505e60bc41768a49031a0b9c55683370cca016455c84a90152101c20183fb13be2abc55984bb01862adc86d847506c61b1c3b181690e52036c062837d06fe0d2c29884450b6a2af2062c0450096052450e40c385e20bb402c8ab900a202a41fd8ab30976100c557840713be0bcc52484a90cca0f940c680c3157a1204298876d0f0e427a061c2f105ce0bb455682f31492016455c80c302d2036c02880a907f62acc25d840713be12a433283e5031a0cdc16685b5158a439c22185cb1582119417f814503fa3c4c0988a1c81870bc417680591572014405483fb156612ec2018aaf05e62924254866507ca06341738aad066e1af476a87a10e36120455e8ac521ce172c87b8ac081530bc417682f31492016455c8051156202a425d821c81530bc41768ab105e629240958abd159e0cbc17682f105ce2ab41798a4900a20f9433280591572030c53380c501522b04254818d115e22c42058401155e2acc2408531071e1db438c87870eae46642458aa7082215dc7bd8442818b12a40c688af1162036c0b48ed50e3611dc2428ab7143a03b478e8f6a81530bc417382ed155a0bcc5248059157212a419b82ff0c1212f40548abd0b6a2b142e586490f6e3b543ac8169091a036c2088442815312f417882e705da2ab430482ff05e62924254866500a20f940c68337065e030c53380a901b6192c3de876d150611dc50e80c5156d02a625e860905fe12a41f2818d02d2043c76a86490e36172c2e784851556287408b828680b3199402882f305e20bb452482e7155a04ac55e80590c02183456082ff01522ac42598161156e0754263821d9566100456741d585e20b9c1768aad05fe01441798a490186299c08786490b96173c82f811d1555043e25983e5031a1ef43b680850902277c2058aae81530f94203840307f6277c5578ab3045214c4263810e80b30bc4176812b157a014427b83e5065e0164203840307f6277c5578ab30452120429880a90c7215141dd858909421df4208841b0e8e2adc1b184c108b2172c2e6865d158102a6028805909ee18dc05484a1086e0f1a054c2f105da016445788b107323dea02cc2f105da04ac55e805109ee22bc1798a4911620cdc1978ab1096602a42d885bb03aa106c250807f043a2b041cd84e7090212140618aaf143a299c08c805900210e6e20d805109ee11a417882e705da2ab417f82f314922ac4259866500a20f940c685cb07da0e6c55984c71e250fb617882ed116222bc7bd421d8f4619720eac2f105da2af4332805109ee0f941798a49031a22bc1738aad11620b341978ab708ee058456081db0cba3d4c2ba857715662a9c26082fb043a030c27a8fbf14ce1b1c50e90eb20b1058623b866500a20f9417982f105da29240c682e702c22ab2054c2f305e20bb45248ab102562af42c1805109ee0f940c682e7155a0cdc1668339065e18e42a283ed0cba2b0417f8771152e02a4524851703aa111401480f500b62b3a1f6cab109662af42c185cb0a7248a428b8445087e036c20d8ab708ee3d3436086830d7e073454b412b866e0252054c5390acd014617682f105e6292419b8051095e))) (q (q (ReplayFast.packedGroup 6 0x195430f84d10b011cb61d4805300ae42142ad8571025e16560058345084e486c2ca858301f61c0c3d98809101a070c5274703869228da213c50f001e109c2f5465b921624fc11f89268893014c00583a9068a0e14287800f07a2160c03382b72236486c11e8aa10cb617ac097842789b61cb21e8c34514d50ea60298345070a015c005893311f2112448d823f0752446c82d85831122095c27d8a7507a10ea60298345070a015c47c89330892246c11f82cf0b6a253c3f285a1068a0e1447c891b05220d2428785050a160d1c44882570e06164c2ac855b076e22ec097819b096e35e459a82591afe35f459c84271dce0ea2381c891001608c411e88dd00ce068c611444980a60d141c2805711f224cc167800b055640442ff80950bba177c4a7895f12a60bfc23987e5112220443818237046208f445d88dd00ce066c0eb84491ac206fc607470380a6015c47c87e511220a642ef89530bba257c26185a10b960aac2c98aa10ab60a0445d8ed72232066c3db80db0e0520461a283851122257c32f850b102a038485787db047a035455082110b020f84097480d8246227c44687fd111203840848a4687830d1448887af07821ff2404c345118a1b8c44d47e584760ad23d9c809110a013c4838345024623c40848a4f18091cf60058069068a13f42db8a690782203411f88108b6f0d241a2894f152e22421e0c34514d2013c446823f11110eb64208965010a1f9202fc65f1e25014e029805785da16da029c05f01a6144400480530bfa025409780fb0cb20eb426d80570bd50eb606980090bfa04bc04a80fd0cb20bcc25b80fb0bfe168406d850d0e7a0e141d68901122623dc42b865f031602a447d855907820f74843473d8012141c2868eab1df615647fd8389210e18fc199813b032e0a0c76d43ad825e034c2fe865905e6025425b85ff070a1cf42b984d709a20f741d686d38ab20f021d6c5110bd60bcc2e580d3038a271c00487b30b2618fc11e91130c02019c07f86d3075a25e448488c912d2021c3f44979929a1b8c46143ad8f6e1b2c322887b11da0eb43f8490989461d642468413118e20664b380870fcd1b4e4548899113a2a7c450884d10fe0c2420986d28f67034c006858d1dfa059239ec511001a274c79f858d072a2a842f5830f0e5b133c0b243279476066c42888d111820c1c193405380be014c06985fd0cb204ba371c19b1221014e02f80530a2227f437185eb024e034c28685ff025e1cb41188a3922251cb6288812f0bd600342868aa1062a0c3437ac3170b0213440b246bb8d7616ca371c0d3001a17fc09784d709b6133c4e9858d1542286479f40df81ba037c48046b3824e1acc4bc405380be27f4371911b223204bc23380528dc7017c40380d3038a1fec14c89fd0b96271c28886e30dea17ac405812f09ae136c51a88188deb209c2e585df0f66130c40e46e380be1b8c503812e8dc727f406985df00a617fa0e2c23b0399014e28889fd0bd6172c4e380d30b6a04bc25b87b301fe0a04550823d0462014c3e989051202244c40388d508e641641848857075a0c9c36688ff0ea2134422e84131211014e5508231047608f410a80ff025e12dc4e3800d00a6234445488ed0fe2209c16b819b0532064482c80b710f60c1c1d680970d922bec38940538cbe2a8411d823d042a03fc09784b7138e014c51d88ad11ca21fc47187d110060b5c2398299032241640a48855008a0c2c1968f490e5a1b8c22f85270389014e32f8aa1047a0ce410a80ff025e12dc4e3830914a641640a4805315460a6437a8f0d10a20eb43e746f58532197c36486d124621ef437a86490e7a22d2551c23b047a0ce443e87cb010605b44164aa18b2618dc0964a53825e143451cd07502411ece06991190506444c40388270ffe0bdc18a8317039a197c16b88030fee1fec10b818b1dae0a643d949fd81a617f24eaca39197d274e286908692231c743d7837b06ea366238ecc131b1a06fc6b2469783362fa434b8a5301c227f234bc0e30d2d16ce5f9891117d102a61f784ab015116be32f8ff48b2b16d42fc42b5856a07322aac65f0612130c38e425b93aa274c71b405f8b5e096c2cd805f067216542aa86408b2b096c2d785b31dfd017e12d85af00be3bfa12dc5af04b6165431e83370bfd2a5e4ee89b7037a337a546ccd11a16094467c425b84b62a342aac55521f52a362c983390c75096e2d785b304b6144c19c85550c7d16be54b8aa10bf616bc28985550b260ce429f8a8c95432a5c19e85930aaa144c2d785f8953f2a7c25284ab15492a7e55184a315412a6e1a68a9a8273013c09c4a9b8986197c18285d7174a3c4a54cc65f0986175c7894a978b66017c19e85fa951b18f431f85af0f212a16308863e8b6f0ac42db826095070c2c3244093808e086c04980c894cf13dc2354a6588c23b64524c405025d17be2f781bd0bf2073c54f4a258a4e481a50ec373111d27b62cb851523a5277e2cb853b23e50f6621b922c817b02f403e812f07b2404a4ebc07d067522c61fe840b01711ea609d811e8b772a242dd8f828f37126c0804793892629920a5c14b01e919c633886ad0221055e29f8ed902ae16023c6c48924011d8e12e831b02b9000e001875f857e0a323aac59f06923b723a3cfe7003a00545f740a380de00c406080a30ce11ca6167823f0e2a) (ReplayFast.packedGroup 6 0x34c2ff46f581b617641c388b912b626a441c462790ca28bc3e4436d8c4e3bdc069836d0bfd196e23d847513050dde1ed812e86db3bdc069850d0a22186c2f5830d136a0a0c07f85cb0b420db4004850706ba143428886190c3618044e2865b145e1f2437a84751322231c2a68e6d06ee39ca3e4c97306161f0e817904a8deb1f240aa87b28cb70024283836d06ba214443b886f10f621942a6847509862e7432d46279dee14442f580d30a1a186c18685ff0b42172c3008627025a073477e833f059a0b8c4e286f50f661f0c3e48851011220a23e4c3ef031628bc78888d11346153432d47c386e211d453b88c68f6712c425988488deb21944b9889311f622f40c58a2f06160a64329c21f0b5d189e77b85110bd6034c286861b061a0a0c09085ff0b420024283836d0c32180424b8155025e163c2b1839b03f208bc116806713c2036c31386590fb9189e1b683b910be1bd43438a2f0f8a210c25886610ca6189a3d7c04d0f9d196645e8083107517de332866313310ba6004850706c20ac44d2834d1186020c3f142b192220ac40e181bb1bb50ac63968c508457165c31889ed0a2a16fc15885f705d21964115473d863a0c3c30d472d949e1eba38dc18b03222702387c30d050908ae318851513da165c2df82b1045617f2329c7a701c516ce530866c845727b42cb85150c6216fc15885f70a7608ac174812d0ca60b2430d43858b660e14540422b8bee08ac1cd4433894610ca381c16f088e28fc086880a8deb21dc34388288da7132c8de86468d2f17ac90d465b8cc20fbc258871b0f4e189a071c19108ea038a32cc53b0c62165c11b812d0cae19560f4861a8c8b114c13c89228c6f0b8412f45f7938a14ec28a86310aca10142fb89df0bf3195409745f7938a14ec28a86310aca101424b812e8b6f29242b24595809e164e38e8c51037a30922c1d103090a3d1409a455b83e23e522aacf970489143e0f88c828a1709447cb8ec08a0b177484444678b3a108a077c2af01dd112e693851f1a45112629a916880bf04ec02f4427869216745b643d1800e0f0628c844a875b1a2c390808f06a6059c86643858376070c67042b79b52094c6bf42ab838626da087c7b90ea2117a071c3f70e3503661b180991951017e003806480a716a40718686801f130c02f400b801e0b9c0298347068a1b4c00580570ab60d241c287e50cb604bc087863d0b42036403383c1056e03ec7cd83ad05560f44213901087a30f4444287cd11121ff44178291009643fa213c00f05ce043c31e85f70c7e0c342c68aa087a30d1448883d1149e31421e8c04d009e1f0a15bc2b7084e486a1e0c00b00ce0b9c31e83450692196c1e885f70782109e547814908ce03f40a6812505020b2a1e0c00b00ce0d141e043d18016019c1a283490cb6486c1e0c0fb1f360aac213872d12210aae00580fb00ce23e445d88910fb61a5c024881481b31f940298345001608f4155921b0b060362155c23d025e003c173810f0c7a18fc029850f0bee1964550830d061e17ac26b8f3e821f04bc25b8053068a0d2432d87e5070a003c1a386d30016015c2ad850b0c021954308810f0c6242142c9908720ea085419e823d09ae17f403385cb05560f04404894e8783002c033850f0a0a142c22483c111760edc44888dd0fb6257c4a982d7053206441f984730aa90f0623d83d107820fbc1fb87de889312ac251896a87a30d1445586e311a50f0632f86451e221ef43e483a983221db2155c8f9120623f448a885908f60fbc2558f10821f003c308812f0caa12dc02983450692196c3f28385068e1b4c00580570ab617e488d85ff0b96160c07d82ab075223e448188fd122a23c458c847b07de12ac08743a986920d142db8809152e2c6423d8895153e22ac44483ef021f0c1402f400f825e1c3c0298347068a1b4c1a4865b0c6e1f942ad838500ae002c1d48067047a164c318800f1c8e363470c8e77057e22dc47a819b1119003e38787e500a6002c1a283850752019c11e83c10bfa1964550800f0a16043c18a86f487530f042fe870f0b42014c1a383450da60d2432d86370fca142c1d4850f00ae0f4422482690bba1c0c39e85950f5d1cf625b83450e7a147c627473d868a070c1bc889b110a22545c78b93049e02a2381cc511b1a38647388e6b003200dc03c86790dfa3bd473b84970c3d11260298347068a1b4c1a4865b0c6e1f940878ddb0a4e39aa1e0c70f00a60d1c1a286d30692196c31b87e50752015c00582b7055617dc1e0858301f61c0c224810f0f66093c681470f80a60d1c1a286d30692196c31b87e5070a015c005911b0bfe160c07d82ab0e7a043c48188850e1e314232dc5b5087d18de3f283a900a60d141c2800b00ae156c213872d078217fc31b823d00ce24421e0c2b705560f0231bc593025e18c431b805300ae0ea43f2855b0e5a003c28585fd1542196432d83950de9196e3f2805300ae0d2428783470892043c2f58da31b4e36cc26784890cb5156e11b855b0b251cb6213872d0336240c1a688fc8e5b23141a688be884f226c1a68894821f014c02b83a9025e043c1e0921b0cb2109a2cac34506f20dec6c343c180160d142c1891107822212087c12f00a6003c285872d021e41d40b2410f80a604bc02b83a90e5a20344088f630ab6043c2ca4811801e4822406c50f0a16)) (q (ReplayFast.packedGroup 6 0x10d422081570fee28fc23c82950d8e04dc6948d1d01b606ec127884d10ae0ab431b4157821e21ec0ab886b061210d4220886f0c020a2442d830507e21efc2eb865f01de215c1d48273073637b21d4c28910b60a445968d291a3a09347c38d350406079c0db885510a2213415986c0873721bc144885b0bae09cc2288d6d0752093c12881d508760e6a220c86f0512216c2eb8d411ca611447ff83a8886b21bc300887b021e0c24144885b060a0fc43df85d702ae21ac32f851100120034286861b174210d451f87f701de215c1678291047e2e2c6e98e111b0a3e1c10a81e7036e214442689c7050e016c43982290f8d10d6006800917420a2442d8d41047e215c1b6c5bd04ca03cc0ae430982ae21ac43d865f10de130c087851100120034286860101fe2804092812110aa09a415483090e1e186c30f8ba1158a121c43a85cd08ee11043dc87bf0d061d4422e836d1c22075c42883c9938e15f21b6c4170e921bfc121829d059e17c45a782511f0e35b41018d7682af21ec437810f0a221434212841f06da055c30f887108260ea414483b59f5a1c3a1d4c86f024a216c2eb8e5b1bf609cc6ab436d90f621bc08785110a1a180430d887706da034c387812510b60c142eb83f10f6e1ee43d386b5075216842d4913f10ad0ea6387885b10ee11cc21285110a0e0e6c2e382e12156097c41480db01d21b1c3fb436d90ee109443785110a0e16fc43a85a30b9a0db41cd8a2102490e6e7328e0705123574139885a86db04843fb8289147e35720abc511084a107c437847310f6197c261810f00120034300861117420bfc0ab88750b9a11043db87b90f7a1d2c34186b51446215c1b681210fee0a2451f909d0546355c216813486db0bb421289f1055e036c074826110521684318818d095e1db421a83e5076a0d2c1e4886482af21ec437810f02ae175c42d8289243604820abc05710ae003400486111742043c0ab812510b608fc6a08a3f24361fda0abc60110f621bc261800d001218445d082ff0c921ef4239865f021e0a241d48a0e821f1444004800d0c02172c2f58ef701a60db4087815710de21ec261865f073621ac239848d0c222e8417f86490f7a0ea626886a3025e21941f2840109560ea43e3448d88e621ec26185110a1a180430f8871061a128c2098283091a03fc870875a8737055c43d886f0986043c1b68ef701a614442f585cb001a14342da839b0c3e119c18684430506057c0758120873716d432f805710ae0024283800d0c02184426886a317420624097886506ba0bfc16783ff0802111432488730f8e1efc11481911f0e021414d882901d61fda0abc10f06da3bdc06985110bd6172c3008157062a0a0c07f84e5073613a43ef898889cb0c5414180ff0a22143430083e5025e134430f82e7072e0e543ef899d07f21fc21cdc5110bd63bdc0698157062a0a0c07f818b06da172c28686010736187c17383950fbe264c4cb899d07d711cc251866515210e6e2888ef70bd6034c0ab8315050603fc517818b021e0db42e586010c221344351812f07fe1f7c3f28993128a2674255847305fa19948154157821e0db40ab8ef6864f11cc32d895082af0e6c1ff800a821f3bdc1b680d30a2217ac286810f0c3e0b9c2c083951db1043e28885eb0a1a043c18a858082a7235443f84e5044e087c47389c71159043e1b686111dee015c06985110bd6172c300828301fe043c0a98a2f07d6055c19344e591b248c443f43278b9600344a289811226212c45482f31db2271c1ca88d111da02fc193809f03ae31ea1f5c15306da3bdc28885eb0c02139442582f307d5139628885eb01a60a0c07f85cb0fbd054e77b836d00ae034c28885eb0b9600240068601174221bc43d882910ae0bfc26182f30c9204b43d08153109a0fae1f58ed882a7085432f82ff2462064436f81530f8e08f4439410f8a2217ac77b80d30506048407f836d0c22015c2e580090c02059c08784e501fa13a6069809489cb00344f0805d0fb5043e087899310f625144c0895d098a0bf41b1847502ea0fa622f87510d99043e27283e9021e1f7c43043e98fbe21ba087c009001a11d43ef8ba110d20bfc1b1810f0c910db677b80d30a2217ac2e5850d0c02186c30c830d050603fc1b686a30e3205543fe84e509d20fa44ad899110ee25fc23a8363021e2a0a274c829108613945228839150611d408744e589ca13a21f4c7190a1a144430c836d0d46172c30084b50ffa0fa4274c4e90986131c313895087d33bdc28685110c3618642f5830d01a60a0c1b686a30ffa12d40c687190cbe03fc2e5860107d2055e1858a830f7a1b440bc809102ad0fa6437886907d221823fec49703311c6628685110c323bdc2f580d30c360c34141836d01fe172c4c9887b134613140c587fc87d311d41b183e90e311ff633086a31302125c0aa8199025e212c4ae83e5096a11d41b18719a38e1c623f2c86512e61f7e517830b146115362a5854d13351f364de8cd513ca36d2371c8a312ae232c371890c8deb1004033462792ee21a44c084751e210db61b6850d0a2240821b6c6011dee1434288861b0bd60c34069828301fe18644da836d0c4e1f242d086f50f991f6e05c81568deb0024283849702aa04bc1e6835d0dea05623e6c5a1061a0a0c09085110012141c1b085c705c2457c50f86f48f93) (ReplayFast.packedGroup 6 0x262c25f860f1322129c3008205131e034c1418923147e0c0c40e826b120a0b64148819884d700341708a1f02bd08160f7810f10de042c1898615131612fc3078991094e18040ba8923147e0c0c14b881d04d6066416682d905be241450f8842833319840c5862b0f4a1ec43648f8702ee08540488205033109ae330818b055e0acc482889d05b218ac3d287b10d923e1c0bb8219043e0244472910f118d07be087810b062618544c5860f1322129c28885070c02481c0f7826b131e0adc491911305060a9c19f828f0552227448285c1103a0b646ba8485134d0ade903851104d209cc13c85e71c2109ae90385110a0e00340698283124628fc139881d1c1e44640af820383b203ac2e341efa40e043c085860f132214442d08179124628fc1398279103a122c70841798512444c2ee833f02af263c2d28904821f042c30a860f1322144421182bb001a18040ab8d311a5634540af81790b42043a0bcc5110a0e34cc0bc89230512177490e41799a56481c13482751a6d055e085886f02ea248c0ab8d210a4e34e20bac64f0511055e18182690c2a262c30783130c02055c225826b02ea05e4482864f038105e6288913f04ca034c15782ad01b6179c4c7881d113a34740de858282eb12fc4c884a7057616840bc8175048a1b2c37c87a70eb23ab4315848f05ba01e40f041798b422644330818b0a22141c12482d90b8218ac06987a50f621b247c38179042a080c0488199825a1934472415784ea477a087c2511d82241437e913f1d96034c20a85a3131d042e087810b0332055c4c982890baa248a0abc1570332264c1858a2f0c0203fc3e1419982160664292920683af23b42e688e88333042c087819905120db44fe83088333055c517810f0a22143430080ff1402049409082a90e1e0a1430d82f7065e0ccc0cc863103ee1f0c4a288ed03ae23420ccc10f024a0484154828506660bdc3878a0101fe042c0ab8a2f03162a1c2c483ab0332072c15b865f0b9a250c47481ef11490ade0c5894511da2684454866303df08641f692308333042c0878121150e04942c483ab05520a14197850d0a221c3c30d86410c3e06642ec81ef056e113c162c2c5049e094468442c5a35e333a0f7c5d9058a07ba15bca8d056e093c54643ab9226173448742c58a220024283913500d60e0c125c3bf06b9066608585230332042c0ab810f058a092a1b6c5cd0ba624ba184c9a10bae24aa125c2891a72092c381892f0b9a486c49542c58332042c08785110a1a2804092812105521c3c142861b065e0ccc7058d7b058a23b42e688e9150e18c472781f703da22b2162cdcb1c1614341038c9b0b0209361f083768333042c08785110a1a06641268a01024a048447282a90e1e186c49d8e0b03ae0f24463424d8512248c125cd3904f2372a123c0db0b4216d42dc80eb13222414421829105b21c1485541998a46042e087810b02a7394c2938dd28217055c08781530332042c1d482bb0a22107c517860105120c24497892315061ef436890ad048e114471382c91bd9091e71c82c91bf5042e0ab8a2f0c02043c0cc82bb04d204944fd810d13262a0c3de86d104e635b4903810b0606062c856801f00ea19dc80f8ebf040a0db412241d5942a35520ccc10f02a6055c0cc8269024a00340ae81d5127604344fd41d5847e27ec081810d103a2414074911913e10666126810f033247d46fa4199821e054c28685110c3e0754162815703320ed48ec8a2f0a1a144430f848700f20fa437e824705fa090c16787770dde186c310818b0c02092c12883ab083208ac0fc81eb1d12234402184f30fbd10660c58bcb03d6405409482031f7237ca1d5c07903da14848d285530a9e080c1d5877287d33b2c33c8419082e00fc01d804308e60fa40b943b5821e075428881530a1a187c243861b0c4235b42d88e07045638143cb83b3204a1dda0ccc4970012141c00f80211b260d840cc8efa858b144420f8e9d1bf509362868511093e187a0eac10f1421054e0ab8a2f021e1444286860103aa093430d82c5024a24bc4918a830f7a1efc3d086d11422245c1da870301de23bc167830b0cbe062c8568091086a0a3c1598f091f0e08140a94435801a05141f8c0eb02b90ed65198d34858b1434288824d0c3e121c30d81d5084a055c0878601051203fc500812105520a1456282f7145e062c3ef8175132623b44a289a10d961b34364866308ee1c34341875108ba105c3a486ff04860b3c14e8713058a17c410182511ad90936087824d07530ed4092424d857607540ab8a2f0316043c3008289125e248c32f830b15061ef43df86d106121c0c07788ef215a093450882c980ea47ea126c091240e35b4125824d05923e1c10a82050426235a1b6c24b049a16ba184c2890fbe24ba0eac157021e09a4181812503aa264c0868d2904d60db415d8993084a28bc0ba8fff0d961b346ab87a70d060ea42d083f10b6a0c244d043f18a221434300861913460554855884a87533474288850d1aba0704766850b090e450a1b6c511001a143430d8945047e0db4489439b81e609920eaca2f0c022a0c3db8ed503aa1f7a184c4770be107562128103021a09cc40e8d6d01de24141278251049a0754703843b087a03ac8e08de11086408c2598f4c82af043c300886f10f60c24144885b060a175c1f887b90d6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ba14ec50d08020f242bf422f8bfa144400485070a1a08bc2998531053a27ac0e781cd046604ec11688b9220a15fc47b83fb222a251c2b391b70a961f3214ec50d07fa100c2bf8213221e08b41c5422f8bfa17dc14283e50012141c286822f0faa064484f87810ada1a0c180857f07f60ff41ae891d1232112414e82a111de221c0e781cd02764412224c4770bea17cc2d0843f124212ac1a6876508aa39aa180c47704261934887822d1166221c15086bf0bea168413088ef0336369c2278d98845f11dc14b85d3196e380471f85f3040e1e642b6909f0b0e1f4410a8212844f17dc06c909b0246248c4c7898d052e089c44e81cf039a08cc09d806100b6085411688c7220a25443f388e5120a14c40c8909f06020b5c3a74227852e26341f2850d0a66089c2c3822f0afe23941fe8401034625443f3843d809a1122117c77f0f4e1e2406c831f0426443c11788c70fce10f449d845d85f2440221ec0d90c02183c0a68991108615243ae4205840a036418f8285019e073409682790ae202bc21e43d38e7e15b41e983b321e111462998e011b6206ec076444d937212947db443d812217f406c8fff02f60af421e82d5110d10f6004824714aa019c0a2840305aa05ac48e87d5058f021441a42bd931e22744c687e7048e14cc02280ec84f30f6c006850d017610342bf40cf87b60034067420581b20c7c00680ff21360f6c2fe8205025a033e10780cf0175081606c8fff063e0a143008339059a0b1c0e682bd124624ec4c7889d052e0be43318205087a09e413b82c316b23ed221ec419086b37b428f8e00883309cc6c281bd1cc10af607f839906be28446d583b504e624ac48b88870cc611dc15082bd037a06dc2f98b2b1e310ed672984511cb50d7e07f864508ae0bf46cb8e7f037a221a06cc0d901a610f42fe430791ae043442a42f7801a08b40e5844d0425027e04f885501361f1a04fc09f01321f4210cc0d30389079e069810f838a042e004840d0812019a06cc10b0c9e10d420c81e7076a0bdc087810b05120adc10c82b3028e018402d8307021a24643ea835f07fe036448f435f923224ac49481cd0a6208b47008cb71c7e081c46b430790b621d443081c510e614c42458e0084330a24220845d008a0c1c42d8875052e11dc2468855034608641af8e0110e614dc2048860891b0a5c18e82130ae20854439853306be122e1398e60860f0114086892b08ee122c18388d7063a084c2bc8571045e247c49487d50a6602640764307808a080418382cd0012143432b812d0b1e03442bf83fd00cd0c1e10c83070542198c0c583e50cde3e1c342879d152a1afc3ea840d1251122e19e8337055e3c24245445d851211040a3833d066e0abc784845d021a122e46b88ef03ea22cc0cd8d6d190a081c6bb445d90b6215413781a31ada070c70044358832079c1da82f7021e042c0048507001a1434458843520ce0f6c10785710512284405c82b7019a101c0a381cf06ba058419b81f708821174086886108a6214222ec9191166114e0f589108883221c086884c887b193c0854435801a02dc20080be8833042c0f383b50c9e27ea0f3c1e70215105623b847512b10fb6298871e876b042c2e583b5024a282c09043b59ffe0ed21f4c5070a1a0fec1ff8562876b172c1da810e879308bc10943b58a4a0e621d5c375111d0e6651e83991bda11446fd439988a6115c6f242fd84ea09e441242f78bf2042a16cca15195d0b5651e88eb13f50aae00491d6848f19b41558246856f1c0c51f87f6855706ec276429590aa041440142478cda344c0df8d1a83df141c28885c500123bec0f789dd122225320f7c3850a0e14442e280091df607bc47b82ab09f907be28385110b8a29e4158824f1202243c218842b0a6e3a6a087c10b021e079e092831902420aa432782848333481c0e7889d02eb26cc60781bf1ae5055e0ab81bf038631e20abcc8103763222087c10b0c9e05d4087893b10de062c085800d0c020a244918157131e289c3068991033207bc11f8905048e05741758a1f04be098440e80f30b420a544c1822b13f612b40fc82750732231c0f38d12848f481c13a8d3483df18040878157131e042c513860d033235042928d20833324ec4c882d50512248c43785110a0e040c40e8a872232168406d8199048e260c2e384ad03b218ac4ed8842833321bc14489230206207449d800d047e24140ec815c82af05d4087810b001a06640ab81798c1a05920abc5ed0512248c49d85110a0e26440bc89050b8208fc2d2815682f317b40068178833317b40ba810f02160034513860d03de05e44c885ed0a22141c0cc890483df0a24491893b001a08fc482817982ba144428382eb04be3ce4130417590de043c49d82fd0216144419e833701a6263c0bc881d02ea241415282ad124628fc2f3889d040a07bc168826b83ea231a102c219044e23942b8898c83df198c2758f4a82eb042c0ba824902f22074069898f021e24ec08585110a0e248c51f823f144e18344c881998b82424a0bcc0d3131e043c49d810b0a22141c15482af1246179c482823f144e18344c885c10b4a34fc0abcdd104f23992087c10b0c1e2644087819902f228fc40e81ef01a60abc0ab41ef821e042c3078991033205e451f881d0b4244fc48285a52236263a0ccc1ef021e21bc08583130c2a) (ReplayFast.packedGroup 6 0x38c46041c783f2071c4bf41cb8472016c0e540e39172130407142059062291453b41c79322233c0e3895a815b144413f405981b20c7c0068205066e0af412c820501a6016419b833d015a07d446640ad840a034c02c89990582036418f82bd010e25bc1108403213e25641af866713d501667ff8205058202b416a837d04d6036413c83db0ada034c2fb831f057a016419b833d07ca10641d381910a0e14340b081f50c820b0c25887650982021c460426b866e0cf4043826a883311dc242847d103a260c2218085010e03ac0fa883086fb0b541d380ad0f021a0c06c831f057a016410280d3067a0024283850d2136084c7ff857f07fa0d741af843f00ce1064132837d03de11dc44e4419801204f409182a501f50df613281ef110627ac1be889885ab02b4160820501b20c7c15e8337067a088416a81f511790b563c386a10efa1ce41f2850d07f6100c2bf8f0901220b541af845d11390d7e004841885ab0cdc19e8225019201340fa88b884431dfc3d387870d421df439c82c101b20c7c15e8059040a034c19b83e50a22141c286860103ca088416a83fb080615fc78480910192020c02281cf08aa15943068423091605ec1af448b92a2013444e435f8512073c1af845d912e0724447445581b21444286864114ee2914228c14f029a187216ac1e50a0e14344b685670c8225c42a482dd0eba18b441d84a7029e25a2056c2c101b20c7c15e8059040a0cdc19e80ad131a427c87885310a8a25440fb86410806231c2a68966815b0b0406c831f057a01641028337067a0b5405681f5119622f484f84030a6222e2056c33707ca0884056909f21e2415c29885450c8225c4201895a815b0f94004850d12da0fec201857f12f6255c7848363012202b4451841985660e6e03281ce85ab0b0410280d9063e0af402c8337067a021c16a854503ee1904174c8cb0a8e233a16ad0f103ea232a160c20501b20c7c15e8059066e0cf430087e7058207d43e742c181a61fb43f5833707ca141c28681e504460b043f786410a8a159c2c283fb08061df42bf87e10fb21ce4784809103910b062a482dd20ae1dfc3d386290eba16942d187c50fa60e6c3f142bd881a0ba202cc205066e003402c825987fe101420485710b1626fc05d822f04b2231c043896684b3096445c88c1115a294404d8f8b19510966283850d0a2229dc04383b706c62582117c7e70f9e1f843ec81c786c629da02cc5a1040a034c1478337067a0f9428882bd0c1a18c421181f700b21f9c3f587ed0f9e11dc11181c70a661f2c15382b30faa048c3e0810905a9071e81f85f480b30af4318860d01b2071c2d08205066e0cf40fb85110846034c06c831f0c020b0402c82a5055e0ab40918a552136024420c40598c020cdc19e81f70582064406985f7051e016422a847708a208bc4948941119624342e982cf05f208848e1422f85820a3c069845508ee06442fb83e5045208bc2e985f10f321e742b6858721e214c412c88af08ba23ca12cc2290322096445a82cf05f23e1a12cc2590a9624d42018930845f034c2fb8009124a221c15981cf00ca0ff4201822f0f76247222ac5f7125626644a188cd04b2243a228c45112522504465890d047e174c0cd8d8480b30cdc19e81f7054e0aa452a80591146232c48688210336012422a4059851203fc15482a7066e0cf40fb80d3051e08a42458451121e23340cd805888a311dc29984510be9122e069833d07ca143445288a10ff611dc25c848b07161c241fd80912319122e0c880d30bee0f94286848a80b30a9c1548a550322143406985f707ca016445288a10ff611dc25c84550917207c025857f112e223c78484030122113444944559f16307a02cc059104601245368c0c80b311dc299805908a340f484f42c18322034c2fb828f07ca263c4c6893b118e08a41688451120a096449182a70552227452a881d0a66066c0248c1884b30b44114819105f208fc88587150ada3bc438690f104b207b4160445181a6263c14782a5055a248c44e82f90a661dca15ec20501a6036428885070b820a9415782ad0246295484d8fff0122115420c8923057a227440e804904dd1066091835f114a221c3fd85d3021227ea1afc399048e0d7c20c892b08a224a222ac1230fce1f543e587c10212091a21ec7d50fa61f5c0d2c2cf0349089e48e896d126a089c47d42f5845a15fa174c50d08020a74057857e85871fbc4b88087119d069617c81a5047e1c0438582c2845f247c4bd893711fe089e33282f90e51081606c831f050a002400682052136048c1138405081a10242c5858f038a019c09681e9029205ac0b1860d03f20bd4578800900ce08bc22a843d05d21f7222ac893105a022443e443d85d21962117c9471072022445c422781b20c7c14282052136048c7ff85fd07ca18042fb8227053a08bc49489990fd60a5c2e98477032210f42bc8213221e25ec11688cb114611544ab840312da1eec0448995029e211222ac47706c6013429b872a887b17f44cc850d0afe239c1fe8957087a228c0d184498a6e380221ec3fb12da07341198087119508be14e85fd050a1434117892b0fda11242bf88e907f60ff41808959087a229411981cc887b08a40d18293087911263f680090af2084c887822d114a0c04201895912fa019c29a804d18ad0c0646687ed010e)) (q (ReplayFast.packedGroup 6 0x89a21ecccb03d6339a151c27304ea0a8a20cc7d5010620d21fad20703d630321bfcc1103d630da12fc27304ea37fa113c7cb105a020c43e81f90aba021444941b9826e07dc28885070a1a06e4113853710721f640428083076e272c45c42278fda211c042808312de272c4664215925614dc48c41b983ee00240328a61026e047461f8c1903d606e43ea8835116602144e5891c837307dc004806514c20474288912d0dc904de0fb800900ca047402c84db042a089c2a2821d14c208941e18c2d187e30640dc81eb07ea097c7b681370f02208c405868304ea444212fc11d12320dfc45c413789063db412f87870faa1ae4139813687eb047449488cb06ff1b94327844e84bf0fdc2418f6d0f0e1c44293837e843b002403281cf110e223c3fd87cb13d6228c0258f01185a311c3c382730d720872113c00900ca073c0fc822709d221f2113c1f9001201945308a5d0786128c1128c2d187e31940f888cd1172232c45983f504ea410210ac52d0012019428381cf0a1a158c20c85670c6a07d427a80f509720e1406f824b025d07de02c84db0a0e14340cb812f0812100c28581f700b2136c09784030a5907de02c81f70232097c26d812f081212c424780ff0a1a065c201811d0c0205f40bd8477029a09fc0b680db0a6607e432085a1087a15fc109822d042a115c113808709e514ce28685070a1514c600480fb08ee05b2296c1f90111142e0b0857e8963034c02c90e700b2136c0978409032e28aa12fc05903ee14340cb84db025e102425880d30a16097c2bf817b0c99142e02c84b103ee04641e3c05701a6016482283c7242912c602c81f7023214340cb84db025e1024004850b09620cd415682f585ea0732285c1f702f605f402c850d032e136c0978409220a4632258c05909b604bc20481970a1a07dc0bd817d096213d48c644b181b607dc02c811901fe136c09784030812168420c81f9039e115c25884f3010e1fb43e587610fd513ce466887d0ec2232a258c96f12da1d84449445783f21ffc40b80870f810f1e00485b900ae09fc07b40df88ae037c41941f780b2136c0fb8470828703ac0a141f780b2136c1e3411d80b2136c08e828903ee0f1e1e6812e83ef016408e82890bc20df418b82830552002415280f509b6411419b85df22260034097846b06763f6c12584b1086e07dc1e384f289f3100404444f3857a0222125c0090a0e11141258640858b0b147288cf71af50ed628683b50af9128e3f987ff01061f02247c191031e1f0223bc2f304fd0ed6288850d138e08dc32a420f84e60ed206cc00d0a1a083c7d8405980b20364097445189462a4206fc45701be201a11ec5c5091d0366228805901b21444006850d09be13542708477074a186418882e7029a13e4286857b047a271c0448559078913b653087cb0c5e1fea275ca6904ae223a274c7cb010620b2272c20710fd12fe0bf812e8973002403487fb1106223c4f587cb009613ea258c5110a0e18c42e04497830604ba247c1230a22179c24784971046201c40d880b0b4e115c3744497892e24ac47789210b4e03846884497821234a44ea81c101be20ca247c123131e248c4c189050b4e27cc374448d87be3e32245c4e1025d11f626f812e88ef144428684d509c2187a22bc9f31486206a22ac9e31065114619e833101b214342288059025d11460c1821320e906de17e839880b306dc2288405081a115c02c89c70c820bcc044405988aa06dc2c780590a22143432a445788aa06dc2c7850d00b2144432a8455036e163c02c80d90c6614341ff8a7f0259115622881b7081a101402c80d9067a0cdc0fb837d011111462c581b780b2036418081b6889f1444286856120850966197919a8113096404488bc8833141c28691dc86fb1444286814f029a187a1b6c00907fa0194283850d0ace073c0eb8a6106da1052180c0d309ee144400485070a1a15f42bd83db07ae0c6c1fd83fd0802084c88781870ace08b403385fd0bd6045c0eb8a61082a0c041b6cc1913b23192180ca610a0e00241ae852d0e5a255a0ebc40106f906de02c80d90a220024283850d0bc606dc1b683090afa15ec1ed83d706360fec1fe84010426443c1ae822d00ce10644f581d70601106671f8db118d23a4c65b8f1f1ce90db618b900c86130db4184898e836f016428681b7080215ea0dbc059001214340db81cf083201921b6c36d1326173c49141b780b214340db841987fa15ea0dbca5500b210640db822583ae266429a895883af14cc29b8956836f016452a841914c214442f18c69036e207441385cd104506de60c8c2d036e30fc62b851100b2178c63486e507ca03642278999131e1fb44958457062e0a141128a57040e075a227cc6900b2113c3f885cd0fcd113e61f8c2d18d21b941f280d9089e2634491831705120a1407f8a570e12081c472444f98ae113c7ff8c62883314442f188a9114a1f2c44e87fb13d6223c2e6804b18d10166327805885470a8c2c1441598be29c46144225853e089406487090d3a263c35a8415026d0df61fd838a86b7100c0e883c681130964044883085d332b41d88ca084b30ba4041825885d31f14043883a85ab0d6c5a942c38faa08fc3eb42c1985a149c62b427f8a221434228426b8a6a151c740837518c9096604487dc84431534174408990f202243e740e3918e) (ReplayFast.packedGroup 6 0x3f8402b825d061e084c2ac809100ab0154432897313ea412a055c1f70096016428686010156065c09984f7096e133c26c8237053e089c13d85810c820c3c1188559025a084c005828f0122015413888fa80ab015414981770d9e1b4439f87bd0c9626044dc899680ab21a443884a513720e3c02a873a8527062c191830b060626044d08997125e0f9c22682a9090a209a138c865117a25cc449818b05ae0c2c329413380b202ac0cb81f70096141c006850d025e0a8c1f28403116210241e683a10ace15ec2bf86570c9a3c2432082850bf604cc11a826d10ca22f448e896f12da25c4449818b06060b5c2a4877084db144428382210f9a00bc4d6878309fe09441d88e78846b22bc3e9808711f504ce02c80ab025e0f34234412b87723de2070c5a9130d02ae0708339015604ac2c68641046e04ba095c0ab00b2143413f40ab81c20cf419980ab03ee012c02c85110a0e0f9427b81ef0b1e033c11a85ff04be0a7408f82c9029211a4017812b026609b447788f70fa60134372426d85ae13ec3d788b88267220c16b887c82571b8c09988871106223c42688a50f961c6c1488303025504ce12f826c81c309c4070813300b2089c055911b059211a4025849d144d09c6099833703d109b61368293054224aa136c6e314ba0db43b982ed06fa1b94275826d04e238021bec8b3033623ba1b6cae1168d07be00480670216033414e413380b214340f7812d0cae0db409784d702650db632b850d06220c3c15cc57d07fe16020f7c0ab01c20ae402c804b001a180419880d3027e04f416481ef08d23f6c20d85c8862307dc28885070a1a186c320858b0af60fec2b341ef81fe143426b84d908c6160422181ef0426221c42688a51152024418285cf0da50ae602c82b901a60b24238846f046e0b0c86e89fe8593144489642c3809601640068974857301642868235025a135c26c8133853e0c3c2c040e18156012c02c850d023e038411a84d709b20a7c11381330b0108d602c85111b2211c2113c23705ce0a7a0fec2f30469038606982b881570164288850d0156195c18a830d0afa160430f83ff068102ae02c800901c207f46fc80ab01f507f600480691f6641fa055c05901c23f7c0fb804b001200342868df901ea089c21f833b083602ac1428289066e03fc231812f05860b242bf81fd1e12101c05c42c983ee01647ef8df90586012c006840d09da09343408f09013e2f745e78bd117c22f645f183730bdd07f60fb80591fbe0b0c1f280e101b6141c025850d0ace07f412f86e30c820a740488a7314ba161c3be86c905da0b2447f8857099205ca164c4fb0592095a176cd990a4e35a2164c19b04a213cc3ff42c388020fec1ff81fc8157003419d81f700b2141c28685e108c213bc09782f30c82162c2bd80ab0acd089e02c85110012141c286802f06ba089c2f0823505e619042ac83bf0d3e15ea113c0590a1a11a47bb84f709ae133c501908681c301647ef80090a0e3d9403480e1088a110c1ae841b04ce29941448463025e101c202822681c3002402c8f6500d23f7c1618883114a1fec44c80e10b4e338c2938d0885873f6c0f742a580b2144428684f5054a162419f82610bc20bb430d42a3881604ba14fc0590a2214342679212853709cc164427f825e09ee26b827a84eb30fc1038bdc84bf08944f5424d849a02e211ac5110a1a411c30c41f780961444006850d03f207dc2ae8561046e08d409783e9017215fc39e910e849708940bc423780b2144428684cf14f508d60fc81f70ac214442868235080e273c3fa812e844f073c25c84ed0786089453184fd187e319c60c8c2d053e23dc48785b10906097a0fbc1f7046e273c0a8804b1355027e04f88690fc2025c47041f783f21434283856305e207d419e8161023a0ed20bcc15717b90476025800d0c1e05e2057c1f9023a158a025c2270096016426d80af164207dc24e8ed908d1089e02c84db044e012a0fbc04b00b2136c0fb8227880204ba0fbc0af00962c840fb80af00960c7c1e4880483ef012c057850d0a22187c18883c9142d0476178886c815f012c057805909b6025613c812e8097047402c84db0a22012c08c8095225a11c204ac059009604640fb904500ae002488c80d306fa025407e41f789b604de2ed84708097012c09b81f701e609942de827e83ef012c1be8fdb00b2136c11341b98a3e309a09bc04b0a62012c1be831f03720bcc0fb811d00b2136c09782750c82092c06d813701a6485209bc5450012019409b821d14c2089427d829b121d04de2c8813702590a6e0048065043a29841e18a6309f630b415188ee84eb016402584db03720df4179816d08b6089e327846883fb0024032840f039e075c112836c837309fc0254137839e0ae206ec5070a1a18c42db89c48097012c3e087f30106012c09b87ff037207e482286310f91012e00481f7026e037407a805900ca047402581b9208a1f242da80df0c6207e40e786bb10f906e602c80d321cd037602c84db078e099402b85b9208a3f6c2ed8468809711540048065009620e404187d88097136c09781e501120fec20282d70536002407a83e5091e106424180dd0096020c1bf83f514b220f4422826d04ea176c0fe884a81bb0b5c3e287eb0fc20374332843d0586056c3f484a909760caa09bc1f70012019409b81b9039e))) (q (q (ReplayFast.packedGroup 6 0xab40a5433b80fe0cea1e6c04b1dfd0a5e128800284fb16ac17c829704f90f1e1008260876b3b0c375438fa33e149c3a6437f8ce619f43998727200504c6187813086eb11d454c436d910221fc00843358566016c0a3432d890611e454e432980f602fa193cc97057e3272191c5030a023f8a188c03700863032028c0510c750b761ee812e85b70b6c16e8ac70b522b2a16ec5a70b4a2b2216dcabf157a168c55a403180620b5601f82d4806300c416bcc75006a2f32018c03b007200c45fd42d5807200cc5e8400383da000c78a42d18a423752164c07922fd096e212822b04b50b0e2cb879082b3106c0ac42b9857e188c2aa42a58b3611fa150c3330ec50a7e03889f8853b11cc22841b380e206ca13fc30b0da509ee00d832884e312ec52f40a3802a028a0dac1b513ed028627b80a081c31094070426b80f24692130c073109d08de1a387a2844f1094193409387ee024a108c07903bd07f61738a84820f000408341f7868a3d6a0e2c5eb14ce037626d812e81b307cc7c740ab86360c5408f40598a4e384a02ac5270a4a389a027c5271bf9012e02781f700960024283800d0a1a015405580d901ba0e844e28059081a10241ae8177826605dc3cf809992c2219404c87dc82ef29dc0f981f10a3e35ca099c851118202643e7411d879e258202cc0d900aa024402c850d025e08dc14f40dd81b202ac0278059080a0d0409784d913be274a06cc0590a1a09fc05580550122012c02c800d09ee071476c864d08d24124099804e815702ac02781f700b2065c26b812f01ba002428383fb06ba0ffc200806701b221f445c87cf119622f4158804d0a6a0ee463240d98012019c53b838b144a0024283835d08a6251c04387d880ab02ac02781f700b200242838055032e135c09780dd08020fec033835d07ae0f6c0fe4055809e012c02c800d0a1a015406c8405025e0d0426c829f14820d5c4ef830f164608c4126821281b30154055804b00b20034286827b1db204bc2018407049a27f412f8ca50a4632da02ac0ab00960164006850d02ee093402a827b1db215ec09782a307ca033423480d913fa047402780590a22141c2868f7f0c390366283800906ba013c0fb89c50a1a00341d0804b0c1e185406c82210f3e21f445c88cb119e09ac15840d98a0e00241ae85110a1a22f4449896112da21941db896912e229dc16a86650cce132415884a70f0e0dc43b64055801a012c0bb80bf0422093406c80590c0210342b8812f096e133c113812d01a601520bbc0ab00b214340bb812f053e09ec11bca4103d30c3c8924177809e07dc4e2850d001a0e8402583e5046e3b642bd857f0cae3c241e4828503d208ec42888c10f9e232c45e88b309920f4c18186cf02ed08ee0f5850e846f143400683a10012141c085840906ba07f60f481fd0272085643e88b902f2055c39641fd98fa143c63f8bcf06ea22e20f4cc7b1922276464b41c58a1a15fc206809e827307ac0f98c96826b0dd41b980ec8157012c02c800d0a1a02ac09a84d7025e08541ff857d045a3c240e641358156013c02580590a1a04d409784cf13be421a09ac50d0af616040068215026902ae025805909b2193c5048657001a3ddc238811f056602ac0969049009e0b9424e8b608157013c19c80ab0267116c0b640ab80960034824404f83ee0164286804f038a04e426c864f015604bc19e8239047609c40994139838a013c02580590a1a04e42c084d7042d0716027804b045a071405581390586085a055c04f0096016426c86570c9e02aa0e2c04f045a012c02c829d038a136432b80aa838b0164027822d03fa0a74130804b0a1a180409c821702aa07a40e284b709ae08dc13d80910c82156402a429d809e193c09c81e901a60a9c16441fd809e016419b822703fa193c13840b3816615f2149c2ab039d038607089870b46243a138c50d025e07342c781cf067208b42bf8197055611c4137c13b02d9098606985fa844700241cd4217801a14340978215038a0ae210ac3db149a09320e2c30f1409063e15381cc82730a7c027812f13920c4209acf09038904ce2bf80f387f60222055d1db039a0acc08f8470809f012c055804f04c244fc17589aa809f02ac099826501b60a9427a804b00b20024006850d06620a3c06982af0592047c19a80f30272013c09a8887042a202c4f78c2d0a4a31a209ac18b03ee0c0c0c7888f10fa22943fd84810cc6040c09a86b9042e0cb416e82d1114e183c44542178446085c451857110fd063e123826f0206095c411881304ee09cc224404f855e047c426804f10b504e60cb82a3025e02e4204918c809f0abc3fb8861048e013c13740f3801202ac0998059055e0cd402582a5023e034c164828f04ca036c30080f309ce063c426887510f6216c3fb85cf098e0c1432388690f72065c35a813910c1063e15784cb115224bc41381030d6103ce0558133066213d428680f30122084c2be858107fe04ba079c60101560a9413280db051e034c1578271015604cc02c82af00960a9408f80d305920a3c13281f70a221804428884d10f6216c3fb821f060a063c2d782dd05a20b6c43b885d10521844079842108d909c61388177215a0c0c49742718d9a1b4435a87bd2096268449788270206121409a413389ea012c02c850d0c0212dc26b84cf09b208dc14f827b0b02) (ReplayFast.packedGroup 6 0x25cc1fb85d7060a0644077812f11f60ffc11f8291059e25b47258e5304520dcc3b9408380a6025406a82b3039602c404187d90fe21f5c3f1847507de197c26180ef028a03ac3e980db0f8a0b3c0c684b30655020e04a80d5056602c40418989028a03ac042884a8107014c0588511006203cc2f5809501aa0acc02580830966046c0a28151106e1ecc41f81050cd208fc419415181d203ac49c8901047e041208dc921023620d2041c0f3012a035415980831242051407582c68107014c1f981910162144401880f30bd6025406a830501060dd4498408385660514082823f010603a40758900810705440778ee91186020c41f4151810a20ca082c5d702a5014e1cd80b1006203cc04a80d50566072c3f389231326259c49d81910cbe0c14029898301de0514097890501b603ac1ff8291059e210c4c684b304521b12029c7e712ce021c463823303f23ba40fa815105e21514482884300a62642079c0d5016200c4288850d05121dac2f182190af9035604a800901aa05c4154839b0209035606a80b10a2200c42f5921b012903560588511006217ac04a830901aa051c253839b025e0ffc12f8e850a4e380206ac04b001200340338401025e134426f839b02be0b94165833307c20352058c031012a137405880f306620024082c12f0dea051a079c04b0a2203cc83f81da81e72a3c0f7812e8163064c04a82b3016202ce19981cc8163025415981450162012c2bc84dd00621444006828303b609e40c383f1097502c604a82b30396012c26e831304120b2c17280f3025d025604a80b123aa02ca06bc1d51a5102d603881eb003e4002059c223012902c604a835f0166129c04a80b5039e2c841cd804b0012003422480b0816700c406984a707360254153804b066214442f3865d0a1a02cc1af40b5812a035c05a810388020d7a06bc293012b02540b8839b06ee035a058c16507be128204ac0d70122002403480310a22025420080b1056e091c3fd8887109a0cb40818105032617aa082c031113a223c08280b5036d04166ad83791a9d02d6240812e812b13b406b800d016a02dc0c18094816b035c0048069006214442bc80b50ae617ac15b83030962301206bc00900d200c428880d709da04142bc846d0ae617ac18184b104390416136810507fe002403480d700620a5423e82b6852b13b400480690b662ff45fd84e5179909b608283ff033b05c41f64105801201a406b84ed0062012c283826d043a034c24a812f07f617f41ae8499094a05c41418317052a04140ce852114dd129628885eb21360ada24cc4ed001201a42d98c03143a300224ac0d30a2213741cd85fd08d705c42f540d78096100406b833306720b2c1f6c12f0737003426884df02c900c626b8031025d08760258bdd185a0874623426d89da0024034804b08c6097c5ee8c2d043b31ac61f829b180900c613684a50a0e002424c84d7009600341ff83fb080211ac0338031073613b410e83ed03f20fa417881f5066644da23dc3af18c90876136840109ae141c0048499094a0ffc1fd846b073613b403380310096003428683ed03f20544177854507d20584199911302da061c16581650942106c07d8057043a097c11d849508ad0fb61e581d70476105401083b100e63e921cdc00900ce141c0258511001a14340a38a8f1f3a0cc419e8337094e097c0c3815d028607d42e285670c7a08846328cb31d2238ec6d68f1f1ce509b625285070012126426b804b0a220034286839b056604bc1ff83fb097211ac25d81cd06660ce411981870596159c0b2815d1ec612840ec85c3044209b41db88fb12c625c44b7896d08f612b41f6426d8f3e09b445744bb85660fec1ff8145097607640b5832500961444283850d0ace3d8c260c5c7223511ae26b800d0a1a0d5c24d846a8443143428385670442489225dc3fb0566072c00480fd1dd2022225cc4d7001a046c2bb841b08d50e6e00484d7025e10041cd42c58a4e0b12258c919110e14d44944495834e30b2181c8631846218c35b8bfa82e3129c24a41038606040c0b88a92895307ac7c444a780960cc419b82ca894b135c1bb44a38566252222fc50d20e90726260836303921d4c22f448f9f5e0a2208ac34d12710416004800d020a045215bca3f056e2072241c25f0581041649d810517411206288907888ff002400688c711660434429447989a6160223bc581015714340558a1288e7415408f43958b0214343268f09072a15ea14ac29511c911b6889910688d3441c2c04385870a2fcc5f88a1d17dd118e0048065039e097c2768c4688c3003428683d70741115e46f88e3069a236a1cec35708cd078e03c81e285bb15041ce83d705b9098e1ff840904c5115628c84371f96065c1ac44518a7a48a215cc2530571113e0258754889b2f6c6148207187511260588064888b0e0c097443f8a7a0eec1a08356887b133c26b839c8833417423284250aea119a1f3c42d04a619ea0e2d09b0389006600c85688477164c38e823b0386376a1edc01d003e00545f443d387723f0c1a743cf8cba084c2c0429b857e0a6a1b5c0210d220d3a16dc1eb05b50d4600f8015182508ee0dd871c833b30dc5ea8207184504e611d813918f502367ab86e6809b007c37786e70d1e1c9436a808d206e01340ce42ad86d619f41a8414b8276017c0348239039a)) (q (ReplayFast.packedGroup 6 0xfa42b382e701a903de05180e109ae043409740e18146135c097840107f60ffc00781190a220024283800d0a1a03840b280f702d60bbc17982eb044205642b385c70f9a08d207bc04b01ee3d8c04a80d3143e141c288816d01d6130207bc0950146135c09783fb07fe141c28681612436176c2be40e18146135c09783ff001e0464025850d01ed028e051812f01530e6c05482e501e5028e00780a302760254004840100ce0454070816c823722cc45a88bd047e26b208ac0090146100403383fb07fe141c286810d07d2159c1788324821b0fec200852c81c30ce415a40a3812a278407080a300ae03a4081c0f3025e0fec20083e90a5903ce007800d01e5038604a89e1001e003407580e1025e03ce0bf84d102bd03861fd84010a5a029e1fd83ff012a012c283850d07d216d491440a3812a2784007804b0a220024283800d0a1a03f40b580a70b8e18fc054812f07fe0fec20080a302c23e8a054c00f009605fc1cd8125061a0b2a051c09513c2002407e816b0096141c28880a70b8e18fc2d080db01a6003c07f850d07ca0ffc1fd84010ace05844f481f50666486c16585cb01462d4c0cc8053111e22644518893016e1994054814f098a2132051c3fb07fe03842e5840109ee0f94288841f012a003c07f804b0a1a028c10383d70afa12842ee80b7034612c40bc40b7816e2282070c0090a0e3bec00688db06da115c15840a38b9610041ff84f707ca144420f8095009614341eb857d094217740518c23186a30ac61484891279028e006816502de141c0048efb001e03fc1e584eb127a02dc0518156816f22643e588a3113a06441f540a7a2360252030c0e100c2240204ac095001e0f2c02585110012141c05b816f02fa05ec0bf812f07fe0fec200835d014e046408b81db0bce0c2407982b3001e141c04a80b702fe04bc1ff83cb02de05ec20080a700120fec1ae81190a22045c2f3817d0096076c18480f3039a1434116857c81e7002412f80671b62380473a8e8518d206ec1d540a7809600240328463039e097c2768c2d18d630fc5ee8275057e00ec05340b7812a003c00680b7066e129c1cd815d02ca04bc38383ff0802040c08a813d02d902de04a800f0012003405b839b02ba0594097870707fe10040798067022a05240b5810c822b0024033825f0a0e0d740068165090e012c090811f08c613b4223826918d630fc6288f29057e318c498893508360452086c095001202dc1cd812f080200340ae850707fe03cc033825f02ca1c1c02585110292287c07585c50c7a0fa440082211d3e36b416d8e3a81e7025400781cf039a0aac19c826e816f02dc26b812f07fe0fec20080f2820b0ccc19c82ca81e7012c28680f301ef0b940aa82cb0c260c4c2be40f38096022417180d5939e0ccc16540b7801e012c2888125061a1c3c16585e305ca0b8c0c980b387f613e204ac00f0a22065c1fe8193025e178c0bf83a90735021602582e10595018607089870b4a2612018c04b1cca3aa415f8e42801f003c1fe819d0061014e0ba92068063003c0cb8511006217ac26e8188806300c400783fd032e064c029403193fa0214030800f07fa065c09784df00620adc0d48d288063003c1fe812f0736012c00684df09a2057c17282cb0666129c309808500621444283814503b203ac2e289cf012a0c1c0e088d4812b0184018800f032e27ec0d1810d08fe35b40cd8856810b00c400783fd00960034042812f09a2137c240839b012a24940af861310b6129c02e816711ae02dc3ea811b012e104c6584085801e0ff40428095025d02c602585110012141c0ad814d135e03dc11e4095801e065c26f82b713f5021600783fd028e04bc253839a80c3003c1fe847d00c1020e107839880c300c400781970096003403084d109ba0e6c0af82e505960ccc041805313f5020e15b84a3088101860c4800e8063003c1fe81970062064c4c94031801e065c28886430bd600c4029c9fd061100c6007819700a6227401885110c8617ac49183fd009600340308083025e0e6c26f84a70c2621bc1c088e50fce02dc0d18097191501864c5804b001a058c4d789bb120a0b8c17388c71322066c3018dba80a700c4288800f032e190c2f5805313fa0c2404180612395020e4c585110c8617ac491804b010624ec3048e671c1209cc6af4083931612f44918305029a0adc818886e80a7012c00681631376129c19c81cc80630654007c031012a02c406a80f3001e27440298083118e0acc0e588188107274415981cb010625cc3f8808711a1020e4e885110bd60acc0e58083010a055404440858bae2744288800d0a1a108c1d183990112053410b820f01ad020e3ea891d010e22ca029c0d5001e0254159804b001a0fec09786a309be057c17280b30595003e007839b0921003e0588511006203cc2f5809501aa0acc0e580090a0e0d740298083084a089c20f80850956041400787d90faa0fbc54d4105873224bc4ae82fd069a392c1398d46801f089c0828917060a003a082c22705fe003e1f98191095614442f5921b0612003a042c0b10a2200c40798425083e089c1cd809501aa0acc0e5804b0a0e14341db891d0fba24d44b983f70bae06443b78969025e1184250408380a6141c004835d073602c4288803101e617ac04a80d50566072c2868083076e24743ee893512c6) (ReplayFast.packedGroup 6 0x286050833306720cf4059812e8143017402b800f0a1a2834042c00f009614340bf817d079d020e007804b0a1a15fc2bd90c914010176007804b001a143409784db099e13640b286130b01015e007804b001a015c09784db099e286c194405780c6003c041812f00ae0174050408380c6002c00785110a0e0034042808301a604bc25b80d50306015c0b283290396134c0538a871402080c88c40a7801e0ca454580910a22172c2f58315072e0a0c16682eb01fe03ec330815102a6029c430895d1262181413f4083810a018c28880830bce178c154831905060d0c7c14083801e00340588083030202fa041c0b1062a0c7404140b1810a018c05180830552487c24740838612020a051c04b001a4324514865c8107002c7be80a3010a018c2888507010624ec4c780b101de16fc4c185a3006102c64c785110a0e170405840839efa0214031800d025e025406a818300ae035c54581d902ca0cd4249844101060df46d540a3801e25fc4c8895b125a04144cf4085801e002c28880850196028c0b8897f1322256c496899f0bce04161b185d30229028e24b804b001e14342888085019605c42f381050b020c3c16582e305ca01a4253825d061215ec0318613025e0514842849301b61514051898f108624142d28686820b003c02590c92116184c19440cb810a003c025851102f63b8450086130686178a042c069094e0244005800f009604bc25b80cb03060864194830f0ae2097416582cd05c602140b8870f01fe172c07d866102a2054c05388f710c2257444781051171054e007898110d223fc44b8105118105464378993120a231c44e8105831605cc1858299043e3ee207dc00f12fe256c4c880a788ea0722042c0630a221a5a031c08501a6054403181cd00d3012c0824063825e021406985fd02a20214069800f0096144407080630652032c3098571068204842354063810a034c070800900c601a40a8800f014e07a47ba84ed013e03ea031c0630711032e007804b001a14340c180b90652184c269906280c70544007800900c6032c0a98313061e285a0a9c04b05960ce47b040cb810a034c09785fd01c217fc04a81510016003c02585110a0e143419480cb04ba184c4e785c709a6421c335856a82a300340a88165010a034c09780e10bf905461aa80850682034c0908153050604bc269815082a70d0c1a0813d062a054604280d30a2217ac2fe413d801e285a070c7930a2205fc0c2818305060712042c0e1010a04f424b82890a2241dc84d85e2827b12fc07040dd87ea29bc45a408581c212fc0708355010902c648285a50061021607080b1025e14440c284e12416021408640b181c2037400585110a0e170409784e109b6482c2118309021a110c058413188be04ba070c00f0096003428680e102be059430980f585ca03d416540df849e3fa206ec0df01ba053c070c3410686038409740fb80962f4c5ea8bcf17ca2f445ee801f03d601c40de82bf07a9037607d800d02ca122c07d800d02ca144409e813101ba178a09ec0fb1f06003c2868476826303ec097810d851200340b2850d001e0e9426d83090262035a07dc0df02d6003c025850d029a0554165861301eb0c4c2c040df8096002407a812f01aa02144d78313030a133c07040d5801a4822005c0d5001604bc27084d301bd002e07d84bf021a002c07d80dd061214442f289fb021a002c07d80dd061214442f280d501e604bc098c04b0a22025426a81830846047c16c8a151cb238c414d8e98823f012c90383991ba6382415f893a822b353c6f682731ca5043607d800b0a2203742f184bf051103ee07d812e8207182c33b40fb8096003406a80f302ba0bcc31e80df0016144428384cf0bc60384247812503b243742e240f38096279a06fc04b001a057c0b282f305950356005800f009600341978331066618fc06a80df025e03dc07980e18a2204842f1828901c103de00684d306260592079c4cf02ca04c479f40e18a22482c5038095056e0c2406b40df80960cbc31f800f063e0c6c79f40d581aa061409740d580960cbc31f83310016003c006812f01be051406a8165099e134c09283151e7d0356198804b065e18fc199800f01a9037e06f804b065e18fc1998331001e0034075815d01ab04c406a40df80960cbc31e863f0662003c2888507001a17144f880e90542057406ac3131e7d02a600680e902ba057c19f80a8816705fc025800d0165002e069800b0bf902ce165828502ca02a62678124814f003c53e40a3873211bc04a80d7142a11fc6d581eb1c610256007800d0a1a1c5a005c00f025e002c53e4057801e00340c180b8801f003c079812f014e02a40518009001e0254059805701ea03cc025850705e2292c31e835d0b6a037c097840100ca073c27683848167003c08140a78166003e053800f09ae04bc1fd83ff0a0e143417782f30ace0352053c00f09ae04bc1fd83ff009603840538f6303f20352070c16d0152028c004800f09ae025409783fb07fe03ec02b880107d2035611080a9014600242008065039e13b40eb8c2f183606f4632400f8152028c007800d0a1a04840bf814f01aa434c09740d5812a034c05480a3001e0484091921f0bba05fc33a83e307fe0c02054c19701520622051c00f0096141c006850d0146135c08c812f07fe0fec070815d01ee)))) (q (q (q (ReplayFast.packedGroup 6 0x91c02982c100d609cc0dc406b809e012c0358a6f1dc501ae027804b037a296c7714069801e14342bd8031048e0b04018800b09ee012c1128069026e1414410892902122632034c031001613dc02582250a6a04dc2828813123204244a8405d80160244007850d0af615fc01884f707ca228c3e5822900ba03b4064869b0d421ce43c385850a8a01a4201825f08ba04dc44e406983f20e2a02ec7cb0016141c28684ed0806224c043806102c207e2027c00b040209e4100800f0a1a013c2bf805b80160024204840d02162734032404f8402013c0e780310016003c00485070a1a15fc2c5858f0b0210242068405213613b41ae809f028e017419b81f4809f00c410e8521037100c6005800f0012141c018804f08121034202835d00ca3e140e784ed00d2016c0358083111e1f2c44b809b17b20dcc5eb408380d6002c027840d006200242048065001e3e14006850d080a0e840e784ed00d2016c226858b0a0e0d7411d872d12961f644a3809b228101ae034805b0016013c20680310812002403281cf09da003c7c28275185901a6007800b009e10347c280310ae202aa02dc00b009e10340188409001201940e784ed0b160034007850d080a0e84283835d100621fc46f88db0b2a1054396847a80af002c20385070a1a02ba027c00f0096141c286857b0afe0c7402b805b02f6193488785670c7e088402740618ffe1f3c024887c809f465428f804e80b7003c025800b09ee14342bd857f0062002420184071f0a01942d684ed00b6048c282848280b7002c20380310806003c7c2850d0afe002403285ad09da15ec02584f702d2176c24140578062012c23981208063002c00780090a1a00c402b813f00b6100c202840700ce15ec2bf831d05ed016e0188057027e0184006813b0016016c4588063801e012c006850d0af615fc326831d059640b202dc00f0a1a002c207805b0af615fc18e81ee80c3043c00540578062002c27b800f00960034286805700c2103420280b90742018c23284a102ca057c0f480f480c70034007850d001610141d0840d0172141c004840906ba13dc025858b0b1e27341e7825902ee0172030c0570062002c27b800f00960034286857b0afe0c7432e846500c23e1420383a10942286a030c00f0a1a15ec025857f063a002c27b865d0bb61444283800d07923c2410985ad221e0524034816502ba128407480eb074210fc2e284031ec6097c0308cb51b5e38f40f5813280af00c400584f7001e012c2888507001a1434092806b00ae22c42018409074215fc8838069070e059401784a080af00c40928057001e002c006858f081a0a1c05c9107013e141c004800b080a0d742c581f900bb04e410a4057806204941548269001601ac00784f7009614440048507001a1434041857b0afe0a0428281d304be0174883864d221e0f2402b8069081e04cc0b2815d01d203ac20f85c51df6128431e86e30776071c03085491d3d0176007850d0afe08040058507001a033c7c2812d080e05ac0b0815d02be3c140fe82bb044236b46328e3b036637f202bc25f001e092c4158ca4806303fc005817b022e05f408c803100ae0ce419e80690b1e0524041800b001e012c28885070a1a172c2f382bd0afe16b4887805d0806159c31f822100c632e409c83271169018e044850d0a0e159c006800f0742002c1f2800901d203ac0a78361016e08d408d819b14ee1e7c08e8da480bb036c00583e52236168406181d100ba03a4075814f0dc602dc33280850322018c46488c30866231a042c0530fb21f5c3ea87d314f20afc0d2406380a60644229800b07ca25444aa829d12990176007800b081e13dc025800d02c612841dd863f040a08bc0e382df0cc21a1c25a904d1e9a014c76a80e303da1524488895680af00c4007811902fa045c0bd800b0a22143410980570bce02b44f0812d057a15fc0b5858b080a14b202bc17b010900c608c817d022e05ec288813b006217ac042800b001e14342c7857a8063003c00584f70096144428681db03ce0af42bf864d0426443c11681ef080605b4044400b80ba028400584bf0249002e050805d00ae018c0258511001a002c88c85e70062426c04a865d065e0c4c8164095a342028a018c13d00c6002c02b8f090289002e018805700c6003c2868141025e029c326800b09c20c6c2bd82310259002e02b80a70c9a018c097809501420174005800f0a22141c28680a30bd6138c2bd849303d2035407480eb0b8e2a1c1848061023e285474b40a7825e003c006850d014e04c423c815e814f00c4031812f0282002c288850701d205ac07585c7014e053427080e109aa2a1c08640a7801e14342c080a38096003407b84d31e49028602b800f0a1a0e5403182a9001a0c641418117025e134c0b2815f00d23bf2018c05d00c6144401880a1151e178c2f3831920fd0286018800f00ba015c006850d015a028409780e1024a05942698394814304bc03480a100ba00c40568063001203840a4812501523bf407e40a180ba00c4056800f00ae018c006850d029204bc07580e101aa057c092806909a611a2018c05d00c600c409780a102fe049403582a90e1e03ac06a40a18286051c25380d48063018c05081470a0e1444005806301422a3c2df828900ba0cc425382af0566028c030830918de36e401887f91c0d) (ReplayFast.packedGroup 6 0xc8207fc3b11d66488a07ec51500ad03ee2ce805681f3007c6b240f78a4a476207ac20b0766413c04d8ff081e700841e940b38a4e02ca078c021075903161d880c481df00a402d4087869212747ed80838106021a068c01f0a4e034429080d51c410346290801501a103ae03d80aa8107016c078808281d307ac1d88f3081c701ec00440a180e20282069c07101a5029603983b10149038633e873707623f5491140dd84a2014a05bc251016d03660f983b90149035e293919281ab023403c80d38cf21b6c14f81a721bd02360d781ab011a0982068c5271cf5033e29f864f0f0a13c2061d0d11fb2271205fc5210a4e3932055c345015502c613581ed1da1029e29085251cc100c62cd8030814b02fc00240358cfa029a00ac527233a123400a8f8d22c2127c133913d002a00d4057849f1f1a458413383a700fe0d1c6498e17077a38d405280ab187902960f980f901b100d6293801522c2127c7c682671c66328c7c6849f079601fc013807501490056293848d016200d48b083bd1f1a005463f83dd14ee28b40948c15019611140e88525054a367a01ad1611f1a0f2c03f849f0162005463f8d87004200d453b8525019e367c060c55f09dd0296103803b203e47f405240b19ae200562468527002a007c8b083bd074e01fc1a38a77015602c4038920300322f62058cc8f1ea230e201ac0710d26081c05286ef02de1b840ee4015802a458424f8f8d0796384c03f8347003e07ac1d38c9f014a3d440b78c4f00be172200ac07f006a0d1c7c69161093e0f2c00a80b100be07ac038801923ed02c61d385c902de02c2052c075014902c601381eb00e20294639842b049e3cc2052c03b040e1a5200ac03522c20e9c0528027191e30e403780151c4102961a3805f014a31c479781bd192902960138411007601bc3498fd30db610ac12d80c2806b007c0588e0b1f1a0f2c6228c9b006a06ec060820721be1a6405240b180fe0d1c02f8e450162150c06891ab0856326c8e8912281a345841d3841104b632347d49028819f0d1c1e68d9e8197007466740c399e2030c67940bb840202ea061c1bd217902fe7578249075902e601a8bd8816f44a40d040b38a4a47b2058ce4f1c1607b47058129193502be00f9202815b10ec11540ab80560042054c1eb0ef5029e39b922281470aec2784065868a146403240a183d6006204fcec91f8902661278242812b10a41564009801207da044c009084d021e00485ba810b00243c8408380122a22035c009046d01a6004828a80cf00247a1406580123d4a031c0091dc9018600490f880bf002479d405d80123f0202dc0091e390046004801080af00242894053835606c481a404983da0122027c009068a145c5b6404b80121ed2024c079003100c60048794802b0dec01a8fc6801f0024161400d80f20dfa005c05f1f6608e40c74009802a002c00780090a1a016c0068403080e019403382b305e9003602b8015009e002c00785070a1a012446f8161001a03440668052801b432c0fc800f009600340448f6312e200c405c814d029e24d44b486070e5d00c6865804f11be00c400584f7001e44cc04c813880af003c283850d074e015c28581f880af0e9c024800d001e14341d08015008a002c02585070ace015c207808907063d8c3cf88cf11821f3c465805d012202e421c814d029e1a6c45a88c90eae09c202ec04f115a0034007850d074e0e84018800b09ee0ba4899813280af143428383a70ace0124006800f07420054027800b0012102c06880cd06ba1e7c45680539f42084a024c0150062002c27b804b001a15140fc82210c7e3d8c173832f011205740668186802b00c4005800f0012141c006850d002a1024202858b07420d74024805307660ee470a8dd71b120d4473881f11a8a01c47f240538092002c00a84050b1607e40e78893117a07c402940498012002c00a800d080a162c0fc800f0a1a0e840e784090a0e0d7402e4015839e003c286857b0afe0c7400580090a0e003400a82bd0816101c1d0835d00ae0584024822100bb0174449879f10f9017602780310096014c123806104760084038806b00660a7c80f82bf1b6d0126025800d1ec603cc0ae40158096002c27b800f0a1a15fc2bd8169006214440068049024e051c547833d066e0a3c25382af05523c242f380b9088e05bc02e8053048e0184025807103ea0054031803f01b9018e00a804b02221abc35686770dee007c52d91551819005601980150ce1018612b83c280bb002c1f288a30f96221c44588a51106064411482f9059e14a2024c00f0a1a15ec2bf831d0062002c27b8049226611b4887806100ba1fec359840307150186007850d0afe00c400584f7226600342bd831d009619341658165221e144428384ed00c2100c1d080630ace128409c863f005e0264110879e80bb003c286857b0afe0c74024910f0c9a00c4005804b0a0e01a420185670c7e08845ef8c49180e3104636829b185d0126005800f001a143402e80490742100c276806880930174007800d0172002c04184ed0806003c286857b0afe0c74018804b00a6091c12b808504e6021c15f8049029a0b2c1718088810f012c043408584ae00c4005804b036a05c40428049057e021e70181c31add01263eb8049101d02160dd81bf05d9020e02e841500a601e4035c3c30062)) (q (ReplayFast.packedGroup 6 0x3754128842901d100be02d802f006247c202dc03101a203da017c527006206da016c34501d6016c0168bea8027148c0678de0802310ac0128411002606d40d2848709120d4c6f787231d5a1ccc017911f00f600446e5402f80ee3cac8c2809d1b7e078c15d84f123e1004e6e585a1004a359c0fd8def1b7e02640584011804a0602002c0130232001472a8dcc800b004c00283a702323f2c1e88437005e04cc1ec8011038a121c1c987310e661a2c034905d06820efc08f8117014e308c88e81b31f29029e00980a680d3070c3394013826600141d381191f96111c2cc8437005e0f6c00980690176042403991b8817702ec7ee8ebd017902ee0bc80bb1b7d02f60d58d2f19da044c61d4069802600bc1ed8005074e046421b905d07b21a8c2438177017a01a433987330726473a034d099034d004e01783db000a04640dc85990a3210dc15f801307b21a8c2438177017a040c034802ba132447a009c34b0b4200bc0dc82bf002602ec05a802a817705e40e0402b83720afc01783db000a166428c843700e20c441e081870205004e1ed80710026359c8d48d1680271044009813b02a5004e09d81391981001600280b3086e0f6400281b902323f2c28c8359032e133c23882a31f0a045c7e880bd005600bc88f92072132068415f80df19c900167e584370a320d641ec84cf090e3f440158013023206e41e88599005e417422a82a3000a02fc0d040058176057c0bc800500e20592002c00502061b5415f8527028502ee0d58109240e0afc30581030dda00e40ad80bb0591071608480731ca9070e0bc914d1b9507060208fbc837306e40dfc04b037b47846f741bb99ba093c6e541b98a4e14840ce41b78a3e148c700415d82f6372a093d1591ba9041e8c08de881cb091413e8242818701d401386790db619cc75681af027e01bc0db4099849e044403c81071a46093c01181b505760afc6f7818b21a210942438745082e1d0c3a087491d5a1ccc35286ff01864714072809903ca049c13482110ca2027488f4107849e008c0da813b05760afc6f7818b21a210942438745082e1d043a486a50dfe041a001c24f01b637a40018fab1bde1b6475f815d035609141278023057636fc15f8def0b2e150c24f916121a218741d38de90c4207b4890415d99ba02c603c8de91ace3e2c011824f1f5637b40ae80b10db60aec1008735019d06de0c58de881f7127407d40d986d219f2037c06f01b106d68b18dea836707ac8b241af84a202a2063c1f10036463c1a987230d1a3ab47f88f9503be046c063909f05f63e020d5cdf10a3e378a086c10d02f5015e1a48056834f323c01b8bd282b70b5416b40fb8a7e056c07d41a59bca42346f541a380de326206fc02301bd06866e7851f1b95067e6c380d11cdd06766cc80d11d0d066e6b880d11c51019e6708df11912019c6164199807a41c20cacde50327147c6fb4039807a00e46914191884a10a40c5418f8b3a108201ac07301fe0da401a418b9bd608ac6f7417ba34e01c40bd40678052019a0bdc0d3035606bc0f58f68829315043c5412f80f207ac08781490dcd033603d8599025a05ec249812f019a09320c4c3490a7e0f340328517093a056a0c3c48703fd061629085271a95060e03c875e8303094c2188353211a1c9c24386ab242d05fe021803b194d05f6021803f1aa105e6021900681133a8c0448ea4822b0f7c4e18101023e0452089c273022505de08a84071f0903c608d807103e20ee407841758a8203ee1a480fa82e7022474741719a9e02246a6410d80f20afc08682bf00f23fac0d6901e827b008409e40f181e21b9a0b6c07301c1052e01083b10aae26c205ec07102d9012602480b981a2045a005c043007e31da003c00700161ea2034c03b017101260b280490a2e00b41a2814b0a7a0ef405e839f0eea1144131812f087a0f7416e858d09a602cc2c09107042601a42f4414b822e035406b404982ca14842938e810a4e148402481170166052c7268541052e019474140af84a2055a024c1650092148429380eb015e3292024c1170a42149c73d8e810092315a0b7c35b078905b6039806f192105ae2938d9a82d30afc08d40b9808602e20b2c5272345052e29391b2820b01cc082410980e6042207cc02101f1032e00f80ca826301fc0984007800e052a052c021014902be057811682c345246b3415f8a420bb20aec1ed21ad056e327832282b311641a380578a82015a0a9c153189d055e15f811082ab0afc0f6900082a7315462d802f17e105461288eae829f09448bb414d8a86127c8b0807f23fd036600f80d882930ec407840fd8692166407e41479f16367a0a2c5231c85050e61c8ceb033e38820a0c2bf027504fe15f810e827b0ee40388fc68277093c088c071022104e603881eb10cd00460098011068a1d1a090c3470241043e038810e826f10b48a5413380560f0208ac1151dc104c624d839c825b0d240418420824b01f41a4849b01061074210850906ad048e0128ece824314f402e411f880e1a8c7c2411d88ca119a04fc09f22d5046e0389178805f14642cc802e815701fc055411989360f6208bd149231504568048f84822307ac14640d5803e0352069c01f01a500d60108034821f07ac0f0410d836206bc771410b80424202084c0711b8103fe01080fe81c3008407041058042) (ReplayFast.packedGroup 6 0x479a01fc021077210941a987230e66010412080730a46013c20c809b007d013e1a48e111932020c006404180420ee4212852306920104041811d034645bc64c4041884a003401f804f00824644646404f82023832001c04f0006021471784590a4605d47214085809e00841dc8085084a0d4c39187330006025c1a482412256020c699809b80820312001c0210772021421283530e461ccc04d838d2446090424385270b32447c096800281371664027851f02b238aa042c04f07720084042834f0e461ccc04d922d090e03fc28f80688137025c0c78144812f121c24d92231c5d02161b9804f1c7a0dcc916849b0a46000c82e8e3e80d3126c715404f8772008403881f1009e0dac047868d0159013e02780710772008403486390eee1c94897834e80d307c403883b90042021485587ad04f61a14034834f01e604f4391803d0d1a10e47f84069a1561eb42b6868500e20ee413d81f100420dbc1b9809300d23fc43478777221a1542049c1f100e2024c37786e70f561bc421c8550812707c4038904f012619e43bb909f0aa102160f880710772008404b8ff1010a03cc2a880d90ef1025e03883b90042022634680ba810b01c41dc8021010a0d3c04480970235022601083b9010a0d3c0388089012f44bc37740898c0a181c01083b9010a0d3c1b8908f209e04d41fc8661095e063404d8097213e1e1c3b6819906ce1332042c22900421c8c3938ead209e046c0b482fb02f6147c84f877d0de60664106404f83e201c41dc802106a6463c39187270d1a3ab43b48ff1011e18e411483f9009e05a40bd851f018e01ee0cc80ec809f42ac3d68685033209ec064403f801a34aa017c04f005e013c01f807b05a239aa03dc033009e00848c5804f0182003482e8425023a121c009810500f6020473e853d0261020615f84a903521bea03dc1eb018237bc15f8157016e06ec21d81b480b3309c0868c5c809f45242938013037a481428f8dcf0a7203f405781b4808701c48f2403f809e16740194039801a373c006851f018100ce059807a8037021c0de400d801a00cc8d1801b001a045c01f80d28067149c006c00d003600cc902914700720cec0de403980820afc05a4033801a00cc6b38dbf016a0afc19d8dee806736fc006838d00360d24005803300fa00e4613805f057e359c011c1bb02210036011800d1ace007c0218023001a07ac0d5801b000606d412885b1016e060c13b82bb1bde37b424e84f0801b006c01f82730086008c03880570cfa19e439b87270dfa3bd402c8f9f2072333c6ca8da1001a167c0a5405980b203440018d9c80b3000c74640578042032c00f800c8087008c017d1a31b7d008e51285270036010400181b50a3e053c6b4401b8036460c293801b9a46006c6018d2d0142345a00dc023005e35240558023005e352400d859908b2008c01780571a91006e011802f1a92352c02184590a8a006a021c023005e352c6a4851b02ea46c201cc1ab13ae06f2011c0232306149c011cd2d1a46345c0688d510072008c086403980420432011c0230179006e28f851d02e100366b380491b0d000e05f80590072462c01c800d01a2004c22d8dcb00063372006c081000a00e40218599003604340be800d0a421494745917302e5006e03c85990692348c6e5801b184e022466e8085000502261a4843b01de447c014800b0185020601c80051c8a07ac0408d01049e060c0cf8dd481031664002843b1eba116c2438e6f010204fc75a86ed1cda145430540438042007c6c34039800a010c053803880870104021844a807345242cc8005069200e4044808500f219e436d8005013a034422d8ddd1f56336a04ec0790a4e06f40aa8ddc811305ec6e4403980f219dc75f85990b42003428f838f007239746ac8dfd0a4a09cc0688ef50111016605f8599000a016404e8dbf1a5a00fc0b6409d8a4e027468f40bf81ae06aa01cc5990692021200dc0051baa16641a4801b00660dfc05f400b8072002c88f40c182ba382a05fc0851bd1016602c8dbc817b33040248d4281771c8c1a780ad86d219ca008c3af0021029e0109158813b01040b64099877237a203dcf8b086901de1d8807300421c9439a867902160d941c84069804204aa031c04b20c1000600080dc8077149c0db4039807600e2029c00100a5016e21682b88063149c0c9402f8a4e460a007cdef001e37bc03983b1004237a40178393090e36fc0f880310eee1de4347867f01ea023c08d8c8702ce0aec7fe40319b7e01cc1d88393090e1e5c31084ef23e100be398872102161b546f48de70a5e42f46b34013802602e4007c00f1b95004e05c91530172004c8b0849f036e03040314013835601cc01780f9001e00c402d8069036a004c04a851f089e37da009cdbd04a201cc0d781110db61b5c15d87351d5a0f1c0094069801e00bc8ac822b084a18c400783b12052041439184871d5a148c86882bb021e13bc6e3405ba28e003a018c02f01f2003c28a81b50a0601cc8ac80950a3e06dc01a8df7090e047407080411a4d003e6b3802f1baa003c6f2833b1fb606ac2128dbf01d209440dd80ad0369003e0178dd50c0200c40d591611b7e0e9c0f58191068e3cc4128800f036900c66df802f1baa14ec3008031036a062c04c85150b2e109466e810501d2121c12490d1057615bc0974031805e))) (q (q (ReplayFast.packedGroup 5 0x22006c005008a012406d9149240e003405486db2292007c90380710f5600b488f400d807600340248015036a14643ba806b02dd0056024920704a200fa006c51f00920d140069149007601846e78251036900360248517068a452401d9207079a00fc0ab81bc800b045c0198049240e0124002800d0a8200fc032814f036900360028071003e01240d5803f016a0a7c33e82bb057e080439b80cf0379001602480e30055000e0ca80018006149c000911d000a059400140058006045c00281ed00ae04a2002c001000602e408b802f02fe00147458e23194e05ec1038075057e407c06f80211a0e012473640058a4e000e08b801f022e00cc0278003000a06d400a8dbf03da372c0068f4f052e006a00ad205022e000c00281b50002447c01e8075009e07b48a98151022d000e0938003002a00cc6df802f1bd2057408b81ed001a455c7b9801b88ca449c0de40158006372c0068cdd002a10ec82e8032802b000c6e5802f1bd2045c6df81b5052e06f407d8032800700bc00191808003006c00a91cd0036149c017801b14ee00540cd80d1000207e401c8e13000a01247128ceb0c4609540288265157d00e600a8e0b002a00041dc801b00ae00343cd80431c3e106402a4015802a006c0208039000a0124162817b00a645da020c0150002006c068817b0006020402080d51cf9010600d817b024a003201cc015003605ec006812501a6149c0468e68802b010400d817b001a000402380710072361c0108da1077200546ca8419028d011e00d817b057e0104000807103e23e2429381ad0362361c010901e8083006c0bd8001000a012402082bf00e207c4162828c808300e46d08189028d00e6293801a8003006c017816b003600bc344801b005e05ec020803904a20002020c01b02f60034068802f014201040668c6c808302040bd403982f603440408ea6800305ec0009176803700bc083920702c2006c02081bd010e00e2020c005036a0a5c01fd15302b9006e020801b007e03e4048807103e2046c80086ef0dce1a3c39286f1024e07c41dc834f1fe21544023852b01d9006e01f800d057e006a01fc03f1b7d013e01781068083372400180c0807f00bc6e28dbd000700fc001851f008210bc2188069209e013c08d406983e201c41dc80210dde1b9c34786f11fe2023c31c8551213e189480d404f807e01c41dc802101120bec0018041086210bc28f8527007e07c403883b900423fc4047821b05a63d3435e86c30de61a142b6820d213e156c04980f28083147c293803f03e201c41dc802106a6463c06387230e4e1a3403d8ff0807f00fc243851f006a01a201fc03f031e) (ReplayFast.packedGroup 4 0x33846e780170cee1aa433c86fd0cfa1e3c291809f085a094c09b80e5090a16aa005c52700e2481a003c0010061000e293851f000a370c6168ce1000600248ac80eb0a4e147c6e1800519c201c45b58b67223e00743d58007022d0026293812300da01e403a81ab0292447a003c6ef0db6437c054810f109e0a6416782fb20c90016003815f000a001c290852703d63882002c0070a42149c0028e6b000e14842938e4d0012001c0b280d10a4e002c0408e7c8017001c01380d10a4e01e400c8059005202340524009800e009c0b281290a4e0d1c0458009030a447402f81148013034403e80811955001e0018007000a456400280f9000e4524019920700e202540da8009035601dc01a86ef090e122408780a30379002628f80db071a04846fe91e304f630b40338029007a01ba003cd671b7e05740028dd5000e06ac00482bf037a004c0a64009800a37546df815d000e06ac1a381eb00420ed405b8249036a002429e805d006500266df810f03d601c46f4809901e201348f54007800236fc6f2800f057e185a002c00501d601240068dbf007e00140038383001a01246df8f8b1bda045c1a28009036a14643ba806100d60f12004c345015e06f41e6864f00c6004c34f9150800f045c0068049000a36fc0e881b5007e09448bb800b000e)) (q (ReplayFast.packedGroup 3 0xc6df82bf000a008a003c0010016121c00481ab0006379400381b5000a337421682531b7e01fc86c8de900b606f48b083a700e200740f8828d0576058c0b3808f0d4e039a005c001001206ac0018de5000e06d40028cdd085a094c6df918707ce3b343a087490c420aec15f87670dfe06f42d58f9f0a86127c2e8861d0b3637b2004c001000e000c6df8005036a33741298de5085a1e340de80130161001e002800700063372003c1bf0006481c019834500c237a48ab8d668007149c90380070a3e149c002803b19c200248ac83451b9e000c0da804b00c206f46fe91571ad1000e293851f000600dc003800b000a) (q (ReplayFast.packedGroup 1 0x67400081650282000c8ce80018002001c001800519ba37946df8dd5004a10ac00480131bd200440d5854300fe448c36e8fab1acd002600181bd1ace) (ReplayFast.packedGroup 0 0x30182000c00280010a42341400080030a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29901 : (runProg 6 (evenMask 217) (s29901,get4 s29901 0) p29901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h89 h99 h108 h110 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s29901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z4913,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6769,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R (R Z7621 u83 83) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u6 Z249 6),Z4260,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1405,Z5236,Z1405,Z1405⟩,⟨(R u48 Z2259 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R (R Z7782 u99 99) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z517,Z4442,Z517,Z517⟩,⟨(R u32 Z1577 32),(R Z6126 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2507 113),(R Z7248 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩,⟨⟨(R u77 Z764 77),Z4646,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1844,(R Z6482 u85 85),Z1844,Z1844⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4106,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u32 Z1215 32),Z4957,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2134 u73 73),(R Z6805 u82 82),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3158,(R (R (R Z7654 u85 85) u99 99) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z321,Z4294,Z321,Z321⟩,⟨(R u32 Z1431 32),Z5383,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2342 u110 110),Z7132,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3397,(R Z7835 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4486,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1630 32),Z6205,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7321 u83 83) u89 89),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3632⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4726,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1920,Z6557,Z1920,Z1920⟩,⟨Z2946,(R (R Z7538 u82 82) u99 99),Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5069,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6824 u85 85),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R Z3210 u110 110),(R Z7681 u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u6 Z354 6),Z4338,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1488,Z5442,Z1488,Z1488⟩,⟨(R u48 Z2406 48),(R Z7179 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3454⟩,⟨⟨Z605,Z4538,Z605,Z605⟩,⟨(R u96 Z1655 96),(R (R Z6366 u82 82) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7351 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3697⟩,⟨⟨Z1001,Z4768,Z1001,Z1001⟩,⟨(R Z1971 u110 110),Z6618,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2994,(R (R Z7570 u83 83) u85 85),Z2994,Z2994⟩,Z3974⟩⟩,⟨⟨⟨Z187,Z4214,Z187,Z187⟩,⟨(R (R Z1355 u82 82) u89 89),Z5203,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2227,Z6860,Z2227,Z2227⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7721 u89 89) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z475,Z4390,Z475,Z475⟩,⟨(R u96 Z1546 96),(R Z5977 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2437 112),(R (R Z7221 u83 83) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3505⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4590,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1763,(R (R Z6416 u83 83) u99 99),Z1763,Z1763⟩,⟨Z2780,(R (R (R Z7489 u82 82) u83 83) u85 85),Z2780,Z2780⟩,Z3756⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4803,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u119 Z2023 119),Z6745,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3044,(R Z7595 u83 83),Z3044,Z3044⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1162,Z4921,Z1162,Z1162⟩,⟨(R u112 Z2073 112),Z6776,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R Z7632 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u6 Z267 6),Z4268,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5248,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2312,(R (R Z7101 u83 83) u116 116),Z2312,Z2312⟩,⟨Z3339,(R Z7789 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z522,Z4450,Z522,Z522⟩,⟨(R u32 Z1581 32),Z6142,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2515 113),(R Z7262 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3579⟩,⟨⟨Z777,Z4670,Z777,Z777⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z6514 u89 89),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2866,(R Z7523 u82 82),Z2866,Z2866⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1221 32),Z4961,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R Z6810 u83 83),Z2144,Z2144⟩,⟨Z3180,(R (R Z7659 u85 85) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z328,Z4310,Z328,Z328⟩,⟨(R u96 Z1445 96),Z5422,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z7143 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3417,Z7852,Z3417,Z3417⟩⟩,⟨⟨Z567,Z4498,Z567,Z567⟩,⟨(R u32 Z1639 32),(R Z6258 u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u51 Z2633 51),(R Z7330 u83 83),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3654⟩,⟨⟨(R u51 Z945 51),Z4735,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1925,(R Z6569 u99 99),Z1925,Z1925⟩,⟨Z2965,(R Z7549 u82 82),Z2965,Z2965⟩,Z3875⟩⟩,⟨⟨⟨Z158,Z4182,Z158,Z158⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2192,(R Z6834 u89 89),Z2192,Z2192⟩,⟨Z3234,(R Z7692 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z378,Z4350,Z378,Z378⟩,⟨(R u77 Z1508 77),Z5492,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2410 48),(R (R Z7202 u82 82) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3460⟩,⟨⟨(R Z617 u108 108),Z4556,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6378 u82 82) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2749,(R Z7362 u99 99),Z2749,Z2749⟩,Z3706⟩,⟨⟨Z1015,Z4773,Z1015,Z1015⟩,⟨(R (R Z1976 u70 70) u110 110),Z6641,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨Z2998,(R (R Z7578 u83 83) u89 89),Z2998,Z2998⟩,Z3984⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4222,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,Z5212,Z1360,Z1360⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6872 u116 116),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7733 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z497,Z4410,Z497,Z497⟩,⟨(R u96 Z1556 96),(R Z5986 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2458 48),(R Z7228 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3519⟩,⟨⟨(R Z694 u13 13),Z4602,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u51 Z1775 51),(R (R Z6426 u83 83) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2784,(R (R (R Z7495 u82 82) u83 83) u116 116),Z2784,Z2784⟩,Z3760⟩,⟨⟨(R u6 Z1098 6),Z4817,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R u48 Z2035 48),(R Z6750 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),(R (R Z7600 u83 83) u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4080,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u119 Z1194 119),Z4926,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2083,(R (R Z6795 u82 82) u89 89),Z2083,Z2083⟩,⟨Z3141,(R (R Z7641 u85 85) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z300,Z4276,Z300,Z300⟩,⟨(R u32 Z1414 32),Z5266,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2333,(R Z7110 u85 85),Z2333,Z2333⟩,⟨Z3380,(R Z7803 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z534 u9 9),Z4462,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1601 96),Z6166,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2519 113),Z7290,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4686,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6534 u99 99),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2882,(R Z7528 u82 82),Z2882,Z2882⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1236 96),Z5014,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R Z6815 u83 83),Z2156,Z2156⟩,⟨Z3189,(R Z7665 u85 85),Z3189,Z3189⟩⟩,⟨⟨Z335,Z4320,Z335,Z335⟩,⟨(R u96 Z1452 96),Z5434,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),Z7156,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3432⟩,⟨⟨Z581,Z4514,Z581,Z581⟩,⟨(R u96 Z1644 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2645,(R Z7336 u85 85),Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u51 Z956 51),Z4740,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u6 Z1931 6),(R (R Z6578 u99 99) u116 116),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2978,(R (R Z7555 u82 82) u116 116),Z2978,Z2978⟩,Z3879⟩⟩,⟨⟨⟨Z178,Z4194,Z178,Z178⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨Z2204,(R Z6842 u116 116),Z2204,Z2204⟩,⟨Z3249,(R (R Z7702 u89 89) u99 99),Z3249,Z3249⟩⟩,⟨⟨Z398,Z4366,Z398,Z398⟩,⟨(R u32 Z1521 32),Z5757,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2429 112),(R Z7208 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨(R u77 Z652 77),Z4566,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6397 u82 82),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7369 u99 99),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3719⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4779,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1992,(R Z6735 u83 83),Z1992,Z1992⟩,⟨(R u51 Z3008 51),(R (R Z7585 u83 83) u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z3994⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z4234,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1373,Z5216,Z1373,Z1373⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7041 u85 85),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3319,(R Z7742 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z503,Z4424,Z503,Z503⟩,⟨(R u96 Z1560 96),(R Z6005 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),(R (R Z7232 u85 85) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3525⟩,⟨⟨(R Z745 u13 13),Z4614,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1820,(R Z6442 u83 83),Z1820,Z1820⟩,⟨(R u119 Z2822 119),(R (R (R Z7503 u82 82) u85 85) u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3764⟩,⟨⟨(R u6 Z1105 6),Z4904,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u48 Z2044 48),(R Z6755 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,(R (R Z7606 u83 83) u116 116),Z3075,Z3075⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1206 32),Z4933,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6800 u82 82) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3152,(R (R Z7646 u85 85) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z309,Z4286,Z309,Z309⟩,⟨(R u32 Z1424 32),Z5318,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2338,(R Z7116 u85 85),Z2338,Z2338⟩,⟨Z3388,Z7817,Z3388,Z3388⟩⟩,⟨⟨Z545,Z4474,Z545,Z545⟩,⟨(R u96 Z1605 96),Z6193,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2556 113),(R Z7312 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4710,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1905,Z6542,Z1905,Z1905⟩,⟨(R u113 Z2927 113),(R (R (R Z7533 u82 82) u99 99) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1244 96),Z5063,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2171,(R (R Z6820 u85 85) u99 99),Z2171,Z2171⟩,⟨(R Z3205 u110 110),(R Z7671 u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z348 u67 67),Z4330,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,Z5438,Z1463,Z1463⟩,⟨(R u48 Z2402 48),Z7166,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3437⟩,⟨⟨Z591,Z4526,Z591,Z591⟩,⟨(R u96 Z1649 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7344 u89 89) u99 99),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3680⟩,⟨⟨Z991,Z4754,Z991,Z991⟩,⟨(R u6 Z1943 6),(R Z6590 u99 99),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2988,(R Z7564 u82 82),Z2988,Z2988⟩,Z3883⟩⟩,⟨⟨⟨Z182,Z4204,Z182,Z182⟩,⟨Z1329,Z5197,Z1329,Z1329⟩,⟨Z2210,(R Z6851 u99 99),Z2210,Z2210⟩,⟨(R u119 Z3254 119),(R Z7710 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z405 u70 70),Z4378,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1532 32),Z5923,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),(R Z7213 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3493⟩,⟨⟨(R u77 Z659 77),Z4578,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1759,(R (R Z6405 u83 83) u89 89),Z1759,Z1759⟩,⟨Z2774,(R Z7383 u116 116),Z2774,Z2774⟩,Z3735⟩,⟨⟨Z1045,Z4790,Z1045,Z1045⟩,⟨Z2007,(R Z6739 u99 99),Z2007,Z2007⟩,⟨Z3029,(R Z7590 u83 83),Z3029,Z3029⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4248,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1380,Z5225,Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,Z7760,Z3325,Z3325⟩⟩,⟨⟨(R Z508 u73 73),Z4432,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1573 32),(R Z6114 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2475 112),(R Z7241 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3557⟩,⟨⟨Z749,Z4630,Z749,Z749⟩,⟨Z1828,(R Z6462 u85 85),Z1828,Z1828⟩,⟨(R u119 Z2833 119),(R (R Z7512 u82 82) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3817⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4908,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2050 48),(R Z6765 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7615 u83 83),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4066,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1149,Z4915,Z1149,Z1149⟩,⟨(R u112 Z2067 112),(R Z6770 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R (R Z7622 u83 83) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u6 Z261 6),Z4262,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5237,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7090 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R (R Z7784 u99 99) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z518,Z4444,Z518,Z518⟩,⟨(R u32 Z1578 32),Z6130,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2508 113),(R Z7251 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩,⟨⟨(R u77 Z765 77),Z4650,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1857,(R Z6494 u89 89),Z1857,Z1857⟩,⟨Z2840,(R (R Z7517 u82 82) u89 89),Z2840,Z2840⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4110,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1216 32),Z4958,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2135 u73 73),(R (R Z6807 u83 83) u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3163,(R (R Z7655 u85 85) u99 99),Z3163,Z3163⟩⟩,⟨⟨Z322,Z4298,Z322,Z322⟩,⟨(R u32 Z1432 32),Z5385,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R Z7138 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,(R Z7836 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4490,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1631 32),Z6221,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7323 u83 83) u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3635⟩,⟨⟨Z941,Z4730,Z941,Z941⟩,⟨Z1922,Z6558,Z1922,Z1922⟩,⟨Z2958,(R (R Z7540 u82 82) u116 116),Z2958,Z2958⟩,Z3870⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5070,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6829 u89 89),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3211,(R Z7685 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u6 Z356 6),Z4342,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R Z1489 u13 13),Z5450,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2407 48),Z7185,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3455⟩,⟨⟨(R Z613 u108 108),Z4542,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1658 96),(R Z6370 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2724 113),(R Z7353 u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3701⟩,⟨⟨Z1005,Z4769,Z1005,Z1005⟩,⟨(R (R Z1972 u70 70) u110 110),Z6622,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2995,(R (R (R Z7572 u83 83) u85 85) u116 116),Z2995,Z2995⟩,Z3976⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4216,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1356 u89 89),Z5206,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2228,(R Z6863 u116 116),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7724 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z478,Z4394,Z478,Z478⟩,⟨(R u96 Z1547 96),(R Z5978 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2453,(R Z7224 u83 83),Z2453,Z2453⟩,Z3510⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4594,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1770,(R Z6418 u83 83),Z1770,Z1770⟩,⟨Z2781,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2781,Z2781⟩,Z3757⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4804,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z2025 u99 99),Z6746,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z3046 u115 115),(R (R Z7597 u83 83) u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,Z4922,Z1165,Z1165⟩,⟨(R u112 Z2074 112),Z6777,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7634 u85 85) u89 89) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u6 Z268 6),Z4270,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨(R Z1411 u83 83),Z5258,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2317 u13 13),(R Z7105 u83 83),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3372,(R Z7790 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z529,Z4452,Z529,Z529⟩,⟨(R u32 Z1582 32),(R Z6146 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2516 113),Z7275,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4674,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6525 u89 89),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u119 Z2869 119),(R Z7524 u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1229 96),Z4979,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2145,(R Z6811 u83 83),Z2145,Z2145⟩,⟨Z3181,(R (R Z7661 u85 85) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z329,Z4312,Z329,Z329⟩,⟨(R u96 Z1446 96),Z5431,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),(R Z7144 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3420⟩,⟨⟨Z568,Z4502,Z568,Z568⟩,⟨(R u32 Z1640 32),(R Z6269 u116 116),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u51 Z2634 51),(R (R Z7332 u85 85) u89 89),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3656⟩,⟨⟨(R u51 Z946 51),Z4736,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1927,(R Z6570 u99 99),Z1927,Z1927⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7550 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3876⟩⟩,⟨⟨⟨Z159,Z4186,Z159,Z159⟩,⟨Z1309,Z5092,Z1309,Z1309⟩,⟨Z2193,(R Z6836 u89 89),Z2193,Z2193⟩,⟨(R Z3235 u55 55),(R Z7695 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z385,Z4354,Z385,Z385⟩,⟨(R (R Z1514 u85 85) u89 89),Z5506,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩,⟨⟨(R u77 Z646 77),Z4558,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1712,(R Z6381 u82 82),Z1712,Z1712⟩,⟨Z2750,(R (R Z7364 u99 99) u116 116),Z2750,Z2750⟩,Z3708⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4775,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1977,Z6703,Z1977,Z1977⟩,⟨Z2999,(R (R (R Z7579 u83 83) u89 89) u99 99),Z2999,Z2999⟩,Z3986⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4226,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1362,Z5213,Z1362,Z1362⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6873 u116 116),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7735 u99 99) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z498,Z4414,Z498,Z498⟩,⟨(R u96 Z1557 96),Z5990,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2459 48),(R (R Z7229 u85 85) u99 99),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3521⟩,⟨⟨(R u77 Z703 77),Z4604,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u51 Z1785 51),(R (R Z6427 u83 83) u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2785,(R (R Z7496 u82 82) u83 83),Z2785,Z2785⟩,Z3761⟩,⟨⟨(R u6 Z1101 6),Z4850,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u48 Z2038 48),(R Z6751 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3051 u115 115),(R (R Z7602 u83 83) u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨(R (R Z1195 u83 83) u85 85),Z4927,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R Z6796 u82 82),Z2084,Z2084⟩,⟨Z3144,(R (R Z7643 u85 85) u99 99),Z3144,Z3144⟩⟩,⟨⟨Z306,Z4278,Z306,Z306⟩,⟨(R u32 Z1418 32),Z5271,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u77 Z2334 77),(R Z7111 u85 85),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3384,(R Z7806 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z536 u9 9),Z4466,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1602 96),(R Z6177 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z7307 u82 82) u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4690,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6535 u99 99),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2892 u116 116),(R Z7529 u82 82),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1238 96),Z5057,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,(R Z6816 u83 83),Z2159,Z2159⟩,⟨Z3191,(R (R Z7667 u85 85) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z336,Z4322,Z336,Z336⟩,⟨(R u96 Z1456 96),Z5435,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),(R Z7158 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩,⟨⟨Z586,Z4516,Z586,Z586⟩,⟨(R u96 Z1645 96),(R (R Z6354 u82 82) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2646,(R Z7340 u85 85),Z2646,Z2646⟩,Z3665⟩,⟨⟨(R Z957 u17 17),Z4742,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u6 Z1934 6),(R (R Z6580 u99 99) u116 116),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2983,(R (R Z7556 u82 82) u116 116),Z2983,Z2983⟩,Z3880⟩⟩,⟨⟨⟨Z179,Z4196,Z179,Z179⟩,⟨Z1317,Z5150,Z1317,Z1317⟩,⟨Z2205,Z6846,Z2205,Z2205⟩,⟨Z3250,(R (R Z7703 u89 89) u99 99),Z3250,Z3250⟩⟩,⟨⟨(R Z400 u70 70),Z4368,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1522 32),Z5758,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2430 112),(R (R Z7209 u82 82) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3467⟩,⟨⟨(R u77 Z653 77),Z4568,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6401 u83 83) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7374,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3721⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z4782,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z2001 u55 55),(R Z6736 u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3009,(R (R Z7586 u83 83) u89 89),Z3009,Z3009⟩,Z3998⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z4238,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1374,Z5218,Z1374,Z1374⟩,⟨(R u48 Z2243 48),(R Z7044 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3321,(R Z7754 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z504,Z4426,Z504,Z504⟩,⟨(R u96 Z1561 96),(R Z6006 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2469 48),(R Z7233 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3536⟩,⟨⟨(R Z746 u13 13),Z4618,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1821,(R (R Z6450 u85 85) u89 89),Z1821,Z1821⟩,⟨(R u119 Z2823 119),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3810⟩,⟨⟨(R u6 Z1114 6),Z4905,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u48 Z2045 48),(R Z6758 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,(R Z7607 u83 83),Z3077,Z3077⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4094,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1209 32),Z4935,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z6801 u82 82),Z2110,Z2110⟩,⟨Z3153,(R Z7647 u85 85),Z3153,Z3153⟩⟩,⟨⟨Z310,Z4288,Z310,Z310⟩,⟨(R u32 Z1425 32),Z5373,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u77 Z2339 77),(R (R Z7119 u89 89) u99 99),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3392,(R Z7820 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z548,Z4476,Z548,Z548⟩,⟨(R u96 Z1606 96),Z6194,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R Z7314 u82 82) u116 116),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,Z3618⟩,⟨⟨Z894,Z4714,Z894,Z894⟩,⟨Z1911,(R Z6546 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2930 113),(R (R Z7534 u82 82) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2172,(R Z6821 u85 85),Z2172,Z2172⟩,⟨Z3206,(R (R Z7673 u85 85) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z349 u67 67),Z4332,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,Z5439,Z1466,Z1466⟩,⟨(R u48 Z2403 48),(R Z7174 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3439⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨(R u96 Z1650 96),(R Z6361 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2712 113),(R Z7345 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3682⟩,⟨⟨Z992,Z4758,Z992,Z992⟩,⟨Z1953,Z6602,Z1953,Z1953⟩,⟨Z2989,(R Z7566 u82 82),Z2989,Z2989⟩,Z3884⟩⟩,⟨⟨⟨Z184,Z4206,Z184,Z184⟩,⟨Z1330,Z5198,Z1330,Z1330⟩,⟨Z2211,(R Z6853 u99 99),Z2211,Z2211⟩,⟨(R u119 Z3255 119),(R Z7716 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨(R u32 Z1533 32),Z5958,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2434 112),(R Z7217 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩,⟨⟨(R u77 Z660 77),Z4582,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1760,(R Z6410 u83 83),Z1760,Z1760⟩,⟨Z2775,(R Z7386 u116 116),Z2775,Z2775⟩,Z3737⟩,⟨⟨Z1050,Z4794,Z1050,Z1050⟩,⟨(R u119 Z2013 119),Z6740,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3031,(R (R Z7591 u83 83) u116 116),Z3031,Z3031⟩,Z4012⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4250,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1383,Z5226,Z1383,Z1383⟩,⟨(R u48 Z2253 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R (R Z7770 u99 99) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z509 u73 73),Z4434,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1574 32),(R Z6115 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2476 112),(R (R Z7242 u89 89) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3559⟩,⟨⟨(R u77 Z761 77),Z4634,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1834,(R Z6466 u85 85),Z1834,Z1834⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7513 u82 82) u89 89) u99 99),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3823⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4910,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2058 112),(R Z6766 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3100 u116 116),(R Z7616 u83 83),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4068,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1151,Z4916,Z1151,Z1151⟩,⟨(R u112 Z2070 112),(R Z6773 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R Z7625 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u6 Z262 6),Z4264,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5239,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R Z7093 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R (R Z7785 u99 99) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z519,Z4446,Z519,Z519⟩,⟨(R u32 Z1579 32),(R Z6134 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2509 113),(R (R Z7259 u99 99) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨(R u77 Z766 77),Z4662,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R Z6498 u89 89) u99 99),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R Z2864 u55 55),(R (R Z7520 u82 82) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1218 32),Z4959,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R Z6808 u83 83),Z2136,Z2136⟩,⟨Z3176,(R (R Z7657 u85 85) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z323,Z4302,Z323,Z323⟩,⟨(R u96 Z1440 96),Z5398,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R (R Z7139 u99 99) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,(R Z7842 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4494,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1634 32),(R Z6237 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7325 u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3639⟩,⟨⟨Z942,Z4733,Z942,Z942⟩,⟨Z1923,Z6561,Z1923,Z1923⟩,⟨Z2959,(R Z7541 u82 82),Z2959,Z2959⟩,Z3873⟩⟩,⟨⟨⟨Z141,Z4174,Z141,Z141⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5072,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6830 u89 89) u99 99),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R Z3232 u55 55),(R (R Z7688 u89 89) u99 99),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u6 Z357 6),Z4344,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R Z1490 u13 13),Z5455,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2408 48),Z7186,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3456⟩,⟨⟨(R Z614 u108 108),Z4550,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6373 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,Z7354,Z2734,Z2734⟩,Z3703⟩,⟨⟨Z1010,Z4770,Z1010,Z1010⟩,⟨(R (R Z1974 u70 70) u110 110),Z6626,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2996,(R (R Z7573 u83 83) u85 85),Z2996,Z2996⟩,Z3978⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4218,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5208,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2231,(R Z6869 u116 116),Z2231,Z2231⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7730 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z483 u9 9),Z4398,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1548 96),(R Z5979 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2456 48),(R Z7225 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3515⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4596,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1772,(R Z6422 u83 83),Z1772,Z1772⟩,⟨Z2782,(R (R Z7491 u82 82) u83 83),Z2782,Z2782⟩,Z3758⟩,⟨⟨Z1095,Z4805,Z1095,Z1095⟩,⟨Z2030,Z6747,Z2030,Z2030⟩,⟨(R Z3047 u115 115),(R (R Z7598 u83 83) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u55 55),Z4923,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2076 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3134,(R (R Z7635 u85 85) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u6 Z270 6),Z4272,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5259,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2318 u13 13),(R (R Z7107 u85 85) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3375,(R Z7795 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z531,Z4454,Z531,Z531⟩,⟨(R u96 Z1599 96),Z6150,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2517 113),(R Z7280 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4678,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,(R Z6526 u89 89),Z1871,Z1871⟩,⟨(R u119 Z2870 119),(R (R Z7525 u82 82) u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1232 96),Z4985,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,(R (R Z6812 u83 83) u116 116),Z2146,Z2146⟩,⟨Z3182,(R Z7662 u85 85),Z3182,Z3182⟩⟩,⟨⟨Z330,Z4314,Z330,Z330⟩,⟨(R u96 Z1450 96),Z5432,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),Z7147,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩,⟨⟨Z569,Z4506,Z569,Z569⟩,⟨(R u32 Z1642 32),Z6285,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 Z2635 51),(R (R Z7334 u85 85) u99 99),(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3658⟩,⟨⟨(R u51 Z954 51),Z4737,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1929,(R Z6574 u99 99),Z1929,Z1929⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7552 u82 82) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3877⟩⟩,⟨⟨⟨Z160,Z4190,Z160,Z160⟩,⟨Z1312,Z5106,Z1312,Z1312⟩,⟨Z2199,(R Z6837 u89 89),Z2199,Z2199⟩,⟨(R Z3236 u55 55),(R (R (R Z7699 u89 89) u99 99) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨Z1519,Z5592,Z1519,Z1519⟩,⟨Z2427,(R Z7205 u82 82),Z2427,Z2427⟩,Z3463⟩,⟨⟨(R u77 Z647 77),Z4562,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1723,(R Z6389 u82 82),Z1723,Z1723⟩,⟨Z2754,(R Z7365 u99 99),Z2754,Z2754⟩,Z3710⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4777,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1981,Z6732,Z1981,Z1981⟩,⟨Z3005,(R (R Z7580 u83 83) u89 89),Z3005,Z3005⟩,Z3988⟩⟩,⟨⟨⟨Z194,Z4228,Z194,Z194⟩,⟨Z1371,Z5214,Z1371,Z1371⟩,⟨(R Z2238 u108 108),Z6877,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7736 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z500,Z4418,Z500,Z500⟩,⟨(R u96 Z1558 96),(R Z5994 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2460 48),(R Z7230 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3522⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4606,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1818,(R (R Z6428 u83 83) u116 116),Z1818,Z1818⟩,⟨Z2786,(R (R Z7499 u82 82) u83 83),Z2786,Z2786⟩,Z3762⟩,⟨⟨Z1102,Z4868,Z1102,Z1102⟩,⟨(R u48 Z2039 48),(R Z6753 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R (R Z7603 u83 83) u99 99),Z3052,Z3052⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4084,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1201,Z4929,Z1201,Z1201⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6797 u82 82) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R Z7644 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z307,Z4280,Z307,Z307⟩,⟨(R u32 Z1419 32),Z5277,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u77 Z2336 77),(R (R Z7112 u85 85) u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩,⟨⟨Z537,Z4468,Z537,Z537⟩,⟨(R u96 Z1603 96),(R Z6182 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2553 113),(R (R Z7308 u82 82) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4694,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6538,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2921 113),(R (R Z7531 u82 82) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1241 96),Z5058,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2162,(R Z6817 u83 83),Z2162,Z2162⟩,⟨Z3193,(R Z7668 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z346,Z4326,Z346,Z346⟩,⟨(R u96 Z1457 96),Z5436,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),(R Z7160 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨Z588,Z4518,Z588,Z588⟩,⟨(R u96 Z1646 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2647,(R Z7341 u85 85),Z2647,Z2647⟩,Z3668⟩,⟨⟨Z989,Z4751,Z989,Z989⟩,⟨(R u6 Z1937 6),(R Z6581 u99 99),(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2984,(R Z7558 u82 82),Z2984,Z2984⟩,Z3881⟩⟩,⟨⟨⟨Z180,Z4198,Z180,Z180⟩,⟨Z1327,Z5193,Z1327,Z1327⟩,⟨Z2206,(R Z6849 u99 99),Z2206,Z2206⟩,⟨(R u119 Z3251 119),(R (R Z7706 u89 89) u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z403 u70 70),Z4370,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1523 32),(R Z5907 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2431 112),(R Z7210 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩,⟨⟨(R u77 Z654 77),Z4570,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1749,(R (R Z6402 u83 83) u85 85),Z1749,Z1749⟩,⟨Z2762,Z7375,Z2762,Z2762⟩,Z3722⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4784,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z2002 u55 55),(R Z6737 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u51 Z3017 51),(R (R Z7588 u83 83) u99 99),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4242,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z7055 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3322,(R Z7757 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z506 u73 73),Z4428,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1570,Z6102,Z1570,Z1570⟩,⟨(R u48 Z2471 48),(R Z7235 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3553⟩,⟨⟨(R Z747 u13 13),Z4622,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1822,(R Z6454 u85 85),Z1822,Z1822⟩,⟨(R u119 Z2827 119),(R (R Z7509 u82 82) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3813⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4906,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u48 Z2047 48),Z6761,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,(R Z7610 u83 83),Z3078,Z3078⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4098,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u32 Z1210 32),Z4953,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2131 u73 73),(R Z6803 u82 82),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3156,(R Z7649 u85 85),Z3156,Z3156⟩⟩,⟨⟨Z319,Z4290,Z319,Z319⟩,⟨(R u32 Z1426 32),Z5376,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2340 77),(R Z7123 u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3394,(R Z7821 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z557,Z4478,Z557,Z557⟩,⟨(R u96 Z1607 96),(R Z6198 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7318 u82 82),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3619⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4718,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1918,Z6549,Z1918,Z1918⟩,⟨(R u113 Z2933 113),(R (R Z7536 u82 82) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2182,(R Z6822 u85 85),Z2182,Z2182⟩,⟨(R Z3207 u110 110),(R (R Z7675 u85 85) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z351 u67 67),Z4334,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1477,Z5440,Z1477,Z1477⟩,⟨(R u48 Z2404 48),(R Z7175 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3451⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u96 Z1652 96),(R Z6362 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2713 113),(R Z7346 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3683⟩,⟨⟨Z993,Z4760,Z993,Z993⟩,⟨Z1956,(R Z6606 u116 116),Z1956,Z1956⟩,⟨Z2991,(R (R Z7568 u83 83) u85 85),Z2991,Z2991⟩,Z3885⟩⟩,⟨⟨⟨Z185,Z4210,Z185,Z185⟩,⟨Z1333,Z5200,Z1333,Z1333⟩,⟨Z2212,(R Z6855 u99 99),Z2212,Z2212⟩,⟨Z3260,(R (R Z7718 u89 89) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z471,Z4384,Z471,Z471⟩,⟨(R u32 Z1534 32),(R Z5973 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2435 112),(R (R Z7218 u83 83) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4586,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1761,(R (R Z6414 u83 83) u99 99),Z1761,Z1761⟩,⟨Z2776,Z7395,Z2776,Z2776⟩,Z3739⟩,⟨⟨(R Z1063 u17 17),Z4799,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u119 Z2017 119),(R Z6742 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3032,(R Z7592 u83 83),Z3032,Z3032⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4254,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨(R u48 Z2254 48),(R Z7085 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R Z7775 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R Z510 u73 73),Z4436,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1575 32),(R Z6118 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2485 112),(R Z7243 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3560⟩,⟨⟨(R u77 Z762 77),Z4638,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1840,(R (R Z6469 u85 85) u116 116),Z1840,Z1840⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7514 u82 82) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3826⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4911,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2061 112),(R Z6767 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7618 u83 83) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,Z4917,Z1160,Z1160⟩,⟨(R u112 Z2071 112),Z6774,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z7630 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u6 Z263 6),Z4266,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1409 u89 89),Z5241,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2295,(R (R Z7098 u83 83) u99 99),Z2295,Z2295⟩,⟨Z3337,(R (R Z7786 u99 99) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z520,Z4448,Z520,Z520⟩,⟨(R u32 Z1580 32),Z6138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2510 113),(R Z7260 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩,⟨⟨Z775,Z4666,Z775,Z775⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z6502 u89 89),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R Z2865 u55 55),(R (R Z7522 u82 82) u99 99),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),Z4960,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2138,(R (R Z6809 u83 83) u99 99),Z2138,Z2138⟩,⟨Z3179,(R (R Z7658 u85 85) u99 99),Z3179,Z3179⟩⟩,⟨⟨Z326,Z4306,Z326,Z326⟩,⟨(R u96 Z1444 96),Z5418,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z7140 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3415,Z7847,Z3415,Z3415⟩⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨(R u32 Z1637 32),(R Z6242 u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7326 u83 83) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3641⟩,⟨⟨(R u51 Z943 51),Z4734,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1924,Z6566,Z1924,Z1924⟩,⟨Z2962,(R (R Z7546 u82 82) u116 116),Z2962,Z2962⟩,Z3874⟩⟩,⟨⟨⟨Z148,Z4178,Z148,Z148⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5088,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z6833 u89 89) u116 116),Z2189,Z2189⟩,⟨(R Z3233 u55 55),(R (R Z7691 u89 89) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u6 Z365 6),Z4346,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u77 Z1502 77),Z5491,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2409 48),Z7187,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3458⟩,⟨⟨(R Z616 u108 108),Z4554,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6377 u82 82) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2748,Z7360,Z2748,Z2748⟩,Z3704⟩,⟨⟨Z1014,Z4771,Z1014,Z1014⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z6629 u116 116),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2997,(R (R Z7576 u83 83) u85 85),Z2997,Z2997⟩,Z3982⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4220,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5209,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2234,(R Z6871 u116 116),Z2234,Z2234⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7732 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z484 u9 9),Z4406,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1549 96),(R Z5982 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2457 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3517⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R u51 Z1773 51),(R (R Z6425 u83 83) u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2783,(R (R (R Z7492 u82 82) u83 83) u99 99),Z2783,Z2783⟩,Z3759⟩,⟨⟨Z1096,Z4807,Z1096,Z1096⟩,⟨(R u48 Z2032 48),Z6748,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z7599 u83 83) u99 99) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u119 Z1184 119),Z4924,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2079,(R (R Z6794 u82 82) u85 85),Z2079,Z2079⟩,⟨Z3135,(R (R Z7640 u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R u6 Z272 6),Z4274,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R Z2319 u13 13),(R (R Z7109 u85 85) u99 99),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3378,(R Z7796 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R Z533 u9 9),Z4458,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1600 96),Z6158,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2518 113),Z7284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4682,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,(R Z6533 u99 99),Z1873,Z1873⟩,⟨(R u119 Z2876 119),(R Z7526 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4128,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u96 Z1235 96),Z5012,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2153,(R Z6813 u83 83),Z2153,Z2153⟩,⟨Z3184,(R Z7664 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z334,Z4318,Z334,Z334⟩,⟨(R u96 Z1451 96),Z5433,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),Z7150,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3427⟩,⟨⟨Z579,Z4510,Z579,Z579⟩,⟨(R u96 Z1643 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 Z2638 51),(R Z7335 u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3660⟩,⟨⟨(R u51 Z955 51),Z4738,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1930,(R (R Z6577 u99 99) u116 116),Z1930,Z1930⟩,⟨Z2973,(R (R Z7554 u82 82) u116 116),Z2973,Z2973⟩,Z3878⟩⟩,⟨⟨⟨Z161,Z4192,Z161,Z161⟩,⟨Z1315,Z5107,Z1315,Z1315⟩,⟨Z2203,(R Z6839 u99 99),Z2203,Z2203⟩,⟨(R u119 Z3248 119),(R (R Z7700 u89 89) u99 99),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z389,Z4362,Z389,Z389⟩,⟨(R u32 Z1520 32),Z5666,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2428 112),(R (R Z7206 u82 82) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3464⟩,⟨⟨(R u77 Z648 77),Z4564,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6393 u82 82),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7368 u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3716⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4778,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1990,(R Z6734 u82 82),Z1990,Z1990⟩,⟨Z3006,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3006,Z3006⟩,Z3990⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z4230,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨(R (R Z2239 u99 99) u108 108),Z6881,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3317,(R Z7740 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨(R u96 Z1559 96),Z5998,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2464 48),(R Z7231 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3524⟩,⟨⟨Z724,Z4610,Z724,Z724⟩,⟨Z1819,(R Z6438 u83 83),Z1819,Z1819⟩,⟨(R u119 Z2816 119),(R (R Z7500 u82 82) u83 83),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3763⟩,⟨⟨(R u6 Z1103 6),Z4870,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u48 Z2041 48),Z6754,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3054,(R (R Z7604 u83 83) u99 99),Z3054,Z3054⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1203 32),Z4931,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6798 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R Z7645 u85 85),Z3151,Z3151⟩⟩,⟨⟨Z308,Z4282,Z308,Z308⟩,⟨(R u32 Z1420 32),Z5314,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u77 Z2337 77),(R Z7113 u85 85),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3386,Z7815,Z3386,Z3386⟩⟩,⟨⟨Z544,Z4470,Z544,Z544⟩,⟨(R u96 Z1604 96),(R Z6186 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2554 113),(R (R Z7311 u82 82) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4706,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z6541,Z1899,Z1899⟩,⟨(R u113 Z2924 113),(R (R Z7532 u82 82) u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1242 96),Z5059,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,(R (R Z6818 u85 85) u89 89),Z2170,Z2170⟩,⟨Z3202,(R Z7670 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R Z347 u67 67),Z4328,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),Z5437,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2401,(R Z7161 u116 116),Z2401,Z2401⟩,Z3436⟩,⟨⟨Z590,Z4522,Z590,Z590⟩,⟨(R u96 Z1648 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,(R Z7342 u85 85),Z2648,Z2648⟩,Z3670⟩,⟨⟨Z990,Z4752,Z990,Z990⟩,⟨(R u6 Z1942 6),(R Z6582 u99 99),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2985,(R Z7560 u82 82),Z2985,Z2985⟩,Z3882⟩⟩,⟨⟨⟨Z181,Z4202,Z181,Z181⟩,⟨Z1328,Z5194,Z1328,Z1328⟩,⟨Z2209,(R (R Z6850 u99 99) u116 116),Z2209,Z2209⟩,⟨(R u119 Z3252 119),(R Z7707 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z404,Z4374,Z404,Z404⟩,⟨(R u32 Z1530 32),(R Z5919 u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2432 112),(R Z7212 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3491⟩,⟨⟨(R u77 Z658 77),Z4574,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1756,(R (R Z6404 u83 83) u85 85),Z1756,Z1756⟩,⟨Z2771,Z7381,Z2771,Z2771⟩,Z3733⟩,⟨⟨Z1044,Z4785,Z1044,Z1044⟩,⟨(R u119 Z2006 119),Z6738,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3018,(R Z7589 u83 83),Z3018,Z3018⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4246,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1376,Z5222,Z1376,Z1376⟩,⟨(R u48 Z2248 48),(R Z7059 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3323,(R Z7758 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z507 u73 73),Z4430,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1572,(R Z6113 u82 82),Z1572,Z1572⟩,⟨(R u112 Z2474 112),(R (R Z7239 u89 89) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3555⟩,⟨⟨(R Z748 u13 13),Z4626,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1826,(R (R Z6458 u85 85) u99 99),Z1826,Z1826⟩,⟨(R u119 Z2828 119),(R (R Z7510 u82 82) u85 85),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3816⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4907,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),Z6762,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R (R Z7612 u83 83) u116 116),Z3082,Z3082⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4102,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u32 Z1212 32),Z4956,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2133 u73 73),(R Z6804 u82 82),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3157,(R (R Z7652 u85 85) u99 99),Z3157,Z3157⟩⟩,⟨⟨Z320,Z4292,Z320,Z320⟩,⟨(R u32 Z1430 32),Z5379,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u77 Z2341 77),(R Z7128 u99 99),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3395,(R Z7834 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4482,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),Z6202,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7320 u83 83) u85 85),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3620⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4722,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1919,Z6550,Z1919,Z1919⟩,⟨(R u113 Z2936 113),(R (R Z7537 u82 82) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1255,Z5067,Z1255,Z1255⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6823 u85 85) u116 116),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3208 u110 110),(R (R Z7676 u85 85) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z352 u67 67),Z4336,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1484,Z5441,Z1484,Z1484⟩,⟨(R u48 Z2405 48),(R Z7177 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨(R u96 Z1653 96),(R (R Z6365 u82 82) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7350 u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3684⟩,⟨⟨Z999,Z4762,Z999,Z999⟩,⟨Z1962,Z6610,Z1962,Z1962⟩,⟨Z2993,(R (R (R Z7569 u83 83) u85 85) u99 99),Z2993,Z2993⟩,Z3886⟩⟩,⟨⟨⟨Z186,Z4212,Z186,Z186⟩,⟨(R (R Z1354 u82 82) u89 89),Z5202,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2214,(R Z6857 u116 116),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7720 u89 89) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z472,Z4386,Z472,Z472⟩,⟨(R u32 Z1535 32),(R Z5974 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2436 112),(R Z7220 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3500⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4588,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1762,(R (R Z6415 u83 83) u99 99),Z1762,Z1762⟩,⟨Z2777,Z7397,Z2777,Z2777⟩,Z3741⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4800,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u119 Z2019 119),Z6743,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3035,(R Z7594 u83 83),Z3035,Z3035⟩,Z4016⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4258,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1396,Z5235,Z1396,Z1396⟩,⟨(R u48 Z2255 48),(R (R Z7086 u82 82) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R (R Z7776 u99 99) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z6122 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 (R (R Z2487 u108 108) u110 110) 112),(R Z7245 u89 89),(R u112 (R (R Z2487 u108 108) u110 110) 112),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,Z3561⟩,⟨⟨(R u77 Z763 77),Z4642,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1843,(R Z6474 u85 85),Z1843,Z1843⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7515 u82 82) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3827⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4912,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2064 112),(R Z6768 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3104 u108 108) u116 116),(R (R Z7620 u83 83) u116 116),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29901 ok29901)
