import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s12694 : Store4 := (node (node (node (node (node (lf 2113546) (lf 16980091053) (lf 3326259) (lf 2113546)) (node (lf 936845489248256140) (lf 114912858300559) (lf 135249326424076) (lf 936845489248256140)) (node (lf 99517413499013) (lf 17114587295) (lf 129753513033766) (lf 99517413499013)) (node (lf 855780697969049742) (lf 9150697582724241866934) (lf 855780697969049742) (lf 855780697969049742))) (node (node (lf 10134610055) (lf 1548473) (lf 3318163) (lf 10134610055)) (node (lf 6715326495144419672198) (lf 16174948497) (lf 129751902421006) (lf 6715326495144419672198)) (node (lf 1035923583082487942) (lf 1908965) (lf 135255768875116) (lf 1035923583082487942)) (node (lf 1482805) (lf 1135045111048782010) (lf 1482805) (lf 1482805))) (node (node (lf 7379454317793767399556) (lf 128107668906183) (lf 963877533110681628) (lf 7379454317793767399556)) (node (lf 10404369013426366930954) (lf 14564384969) (lf 137449020801046) (lf 10404369013426366930954)) (node (lf 128104447402121) (lf 9150634525732254580904) (lf 128104447402121) (lf 128104447402121)) (node (lf 1107989974287311014) (lf 3252619) (lf 1107989974287311014) (lf 1107989974287311014))) (node (node (lf 918828891648401540) (lf 119860459299010) (lf 5682236762817187397644) (lf 918828891648401540)) (node (lf 103914386186381) (lf 1126021967399051418) (lf 108862657576996) (lf 103914386186381)) (node (lf 15906250925) (lf 2023667) (lf 15906250925) (lf 15906250925)) (node (lf 16845873339) (lf 3293467) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 1204359) (lf 12819325087) (lf 3211591) (lf 1204359)) (node (lf 10335994003) (lf 999913480378728646) (lf 127552744914956) (lf 10335994003)) (node (lf 1026919682362613892) (lf 1810649) (lf 129755660517446) (lf 1026919682362613892)) (node (lf 11879702673) (lf 16712130777) (lf 11879702673) (lf 11879702673))) (node (node (lf 13355901063) (lf 1630403) (lf 3228003) (lf 13355901063)) (node (lf 7896026205551489900678) (lf 5839052823) (lf 108861181181966) (lf 7896026205551489900678)) (node (lf 22542605918217) (lf 1876133) (lf 111063962566726) (lf 22542605918217)) (node (lf 103366442524836) (lf 16980599021) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 1812062219) (lf 972891882211819656) (lf 78074452492296) (lf 1812062219)) (node (lf 120407060603027) (lf 14564270233) (lf 129752707727386) (lf 120407060603027)) (node (lf 6789194545579406164104) (lf 7315742795) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12416639145) (lf 3326211) (lf 12416639145) (lf 12416639145))) (node (node (lf 9961593105863934074890) (lf 114912724082829) (lf 82472767504396) (lf 9961593105863934074890)) (node (lf 17044242358287) (lf 16980353243) (lf 1343524) (lf 17044242358287)) (node (lf 12684992653) (lf 138555110080740) (lf 12684992653) (lf 12684992653)) (node (lf 138001528610971) (lf 3260709) (lf 138001528610971) (lf 138001528610971)))) (node (node (node (lf 9463472261) (lf 17114325175) (lf 3293515) (lf 9463472261)) (node (lf 1237015) (lf 14027448521) (lf 9076473702282449567758) (lf 1237015)) (node (lf 161631296618535) (lf 2900074) (lf 129755928952906) (lf 161631296618535)) (node (lf 11879653521) (lf 1121531562716496056) (lf 11879653521) (lf 11879653521))) (node (node (lf 1188989886728896521) (lf 179226167279687) (lf 3178861) (lf 1188989886728896521)) (node (lf 119307280507017) (lf 119311441649815) (lf 108861718052886) (lf 119307280507017)) (node (lf 97318121824421) (lf 16577781959) (lf 127556905664586) (lf 97318121824421)) (node (lf 7986405399) (lf 1139548160517701820) (lf 7986405399) (lf 7986405399))) (node (node (lf 95117487743109) (lf 50033081278475) (lf 91268592222216) (lf 95117487743109)) (node (lf 120409073868947) (lf 6107521051) (lf 108861986488346) (lf 120409073868947)) (node (lf 12483674284) (lf 1135039063399366828) (lf 12483674284) (lf 12483674284)) (node (lf 12416622745) (lf 3211535) (lf 12416622745) (lf 12416622745))) (node (node (lf 783713206245908614) (lf 130306155323533) (lf 90169349013516) (lf 783713206245908614)) (node (lf 999903581552459926) (lf 14967070935) (lf 137449960325156) (lf 999903581552459926)) (node (lf 1433647) (lf 138554707312820) (lf 1433647) (lf 1433647)) (node (lf 8389107741) (lf 3211559) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 9597689991) (lf 1441185969646010416) (lf 3227987) (lf 9597689991)) (node (lf 118208171548823) (lf 16174948557) (lf 91268994875406) (lf 118208171548823)) (node (lf 100617059360903) (lf 1990887) (lf 1900648) (lf 100617059360903)) (node (lf 168229171806260) (lf 140204578660539) (lf 168229171806260) (lf 168229171806260))) (node (node (lf 7379382255801213173892) (lf 8486466154191170060422) (lf 3252619) (lf 7379382255801213173892)) (node (lf 1269787) (lf 999917878962077846) (lf 135249997512726) (lf 1269787)) (node (lf 97318121824393) (lf 136905372803303) (lf 9076861061328427384936) (lf 97318121824393)) (node (lf 105015642742935) (lf 3162371) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 112711552835717) (lf 12175328519691929477130) (lf 135249057988616) (lf 112711552835717)) (node (lf 981886983818403986) (lf 138003676356811) (lf 135250265948186) (lf 981886983818403986)) (node (lf 1417261) (lf 132507057856689) (lf 1417261) (lf 1417261)) (node (lf 16711622809) (lf 3277079) (lf 16711622809) (lf 16711622809))) (node (node (lf 1187857) (lf 1062970472298815628) (lf 111060070252556) (lf 1187857)) (node (lf 160531650773029) (lf 14967038159) (lf 1359910) (lf 160531650773029)) (node (lf 12819226791) (lf 1684415537855774774) (lf 12819226791) (lf 12819226791)) (node (lf 16980091067) (lf 3162419) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 1106053) (lf 4228341791) (lf 3350935) (lf 1106053)) (node (lf 936845489248256136) (lf 122609439695047) (lf 137448349712396) (lf 936845489248256136)) (node (lf 810742502202318980) (lf 1827037) (lf 135251071254566) (lf 810742502202318980)) (node (lf 3288719401) (lf 9372058511608756486326) (lf 3288719401) (lf 3288719401))) (node (node (lf 11208351879) (lf 1548465) (lf 3514795) (lf 11208351879)) (node (lf 7895918115861830975622) (lf 22683533398) (lf 1163278) (lf 7895918115861830975622)) (node (lf 1035927981128999046) (lf 15638241445) (lf 2015350) (lf 1035927981128999046)) (node (lf 434213) (lf 1144052310303523002) (lf 434213) (lf 434213))) (node (node (lf 1006739467) (lf 119310502125705) (lf 1135024766928781398) (lf 1006739467)) (node (lf 10404369013426501148682) (lf 16711885015) (lf 90170288537626) (lf 10404369013426501148682)) (node (lf 97318121808009) (lf 9150666052579047833768) (lf 97318121808009) (lf 97318121808009)) (node (lf 1107989974287310998) (lf 3260675) (lf 1107989974287310998) (lf 1107989974287310998))) (node (node (lf 918828892453732493) (lf 119860593516738) (lf 78074720927756) (lf 918828892453732493)) (node (lf 120958896808090) (lf 1126020867820175514) (lf 111061680865316) (lf 120958896808090)) (node (lf 12684992677) (lf 2056435) (lf 12684992677) (lf 12684992677)) (node (lf 138001394393243) (lf 3490077) (lf 138001394393243) (lf 138001394393243)))) (node (node (node (lf 1597575) (lf 17114325179) (lf 3293511) (lf 1597575)) (node (lf 434201) (lf 999913480378728590) (lf 9076842996352382992396) (lf 434201)) (node (lf 1026919682631049348) (lf 1810641) (lf 1622086) (lf 1026919682631049348)) (node (lf 16174686383) (lf 16712130745) (lf 16174686383) (lf 16174686383))) (node (node (lf 13356032135) (lf 1663171) (lf 3260771) (lf 13356032135)) (node (lf 7896026205551422750854) (lf 7986667543) (lf 111060204470286) (lf 7896026205551422750854)) (node (lf 57727112241189) (lf 16577798375) (lf 9224281872839343685702) (lf 57727112241189)) (node (lf 1499191) (lf 16980599005) (lf 1499191) (lf 1499191))) (node (node (lf 5033287691) (lf 1044953874766045320) (lf 9076437670186895654920) (lf 5033287691)) (node (lf 120409073885339) (lf 16711884953) (lf 1261594) (lf 120409073885339)) (node (lf 8560118009301034123400) (lf 8255266891) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639129) (lf 3350935) (lf 12416639129) (lf 12416639129))) (node (node (lf 9961593105864873598986) (lf 130306960629963) (lf 9076473701182937939980) (lf 9961593105864873598986)) (node (lf 87421577519247) (lf 14832853149) (lf 135250937036836) (lf 87421577519247)) (node (lf 15906349229) (lf 1135043461781422260) (lf 15906349229) (lf 15906349229)) (node (lf 16845856923) (lf 3309861) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 11074084997) (lf 12819226783) (lf 3342667) (lf 11074084997)) (node (lf 1252047979033067543) (lf 16174948559) (lf 84671925010446) (lf 1252047979033067543)) (node (lf 161631833489447) (lf 1892581) (lf 1654858) (lf 161631833489447)) (node (lf 16174686377) (lf 2056315) (lf 16174686377) (lf 16174686377))) (node (node (lf 84122371432581) (lf 179226167328839) (lf 3285391) (lf 84122371432581)) (node (lf 119309428007049) (lf 135804250415255) (lf 127553416003606) (lf 119309428007049)) (node (lf 101716168335525) (lf 16577781927) (lf 129755928952906) (lf 101716168335525)) (node (lf 65424633159703) (lf 140204578889951) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 112710479126669) (lf 58829174300683) (lf 111059801817096) (lf 112710479126669)) (node (lf 837756402579759250) (lf 8255135771) (lf 9224263834251578359834) (lf 837756402579759250)) (node (lf 1425580) (lf 1080994217999302828) (lf 1425580) (lf 1425580)) (node (lf 16711622837) (lf 3244303) (lf 16711622837) (lf 16711622837))) (node (node (lf 927828394321764486) (lf 130306960629901) (lf 90169349013516) (lf 927828394321764486)) (node (lf 999903581552459918) (lf 14967070927) (lf 111061815083046) (lf 999903581552459918)) (node (lf 1360121175547961358) (lf 138555109966004) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 12685107381) (lf 3309863) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 10134560903) (lf 1564861) (lf 3277139) (lf 10134560903)) (node (lf 118209782161559) (lf 14027432081) (lf 91268994875406) (lf 118209782161559)) (node (lf 127005875364007) (lf 1892547) (lf 135255500439656) (lf 127005875364007)) (node (lf 20535754804) (lf 1144052860663513306) (lf 20535754804) (lf 20535754804))) (node (node (lf 7379454313395251101828) (lf 8486466157489704943750) (lf 3187075) (lf 7379454313395251101828)) (node (lf 50031738740763) (lf 1108007568621101206) (lf 137449020801046) (lf 50031738740763)) (node (lf 128104984289447) (lf 136905372803273) (lf 137454792163436) (lf 128104984289447)) (node (lf 135802505322663) (lf 3195139) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 112711552966797) (lf 12175328519692063694858) (lf 111059801817096) (lf 112711552966797)) (node (lf 981886983952621714) (lf 122610245001371) (lf 137449289236506) (lf 981886983952621714)) (node (lf 59926403915789) (lf 132506990739664) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531963) (lf 3293463) (lf 1531963) (lf 1531963))) (node (node (lf 9346855575561) (lf 1695823) (lf 127552744914956) (lf 9346855575561)) (node (lf 160532187643941) (lf 17114587351) (lf 135251071254566) (lf 160532187643941)) (node (lf 11745419407) (lf 140204444672215) (lf 11745419407) (lf 11745419407)) (node (lf 12685058221) (lf 3195187) (lf 12685058221) (lf 12685058221))))) (node (node (node (node (lf 1204357) (lf 12819325111) (lf 3473729) (lf 1204357)) (node (lf 936845489248239752) (lf 113813078204559) (lf 108861046964236) (lf 936845489248239752)) (node (lf 1026919682631073957) (lf 1827033) (lf 137450094542886) (lf 1026919682631073957)) (node (lf 11879702701) (lf 2039929) (lf 11879702701) (lf 11879702701))) (node (node (lf 13355835527) (lf 1515697) (lf 3162467) (lf 13355835527)) (node (lf 7896026205551489900690) (lf 1761367) (lf 135249460641806) (lf 7896026205551489900690)) (node (lf 1035927981531652230) (lf 1941733) (lf 2048122) (lf 1035927981531652230)) (node (lf 12416622757) (lf 2072701) (lf 12416622757) (lf 12416622757))) (node (node (lf 1812045835) (lf 128106595147913) (lf 76974940848136) (lf 1812045835)) (node (lf 120407194837147) (lf 14564384921) (lf 108861986488346) (lf 120407194837147)) (node (lf 101716168319113) (lf 9150666052578913616040) (lf 101716168319113) (lf 101716168319113)) (node (lf 3825639465) (lf 3293443) (lf 3825639465) (lf 3825639465))) (node (node (lf 918828892453707908) (lf 59928551710733) (lf 7453124193896525578252) (lf 918828892453707908)) (node (lf 120958896808076) (lf 1126021967331803290) (lf 127554355527716) (lf 120958896808076)) (node (lf 11611185293) (lf 16846348531) (lf 11611185293) (lf 11611185293)) (node (lf 12819325083) (lf 3178789) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 1597587) (lf 12819292335) (lf 3342663) (lf 1597587)) (node (lf 434205) (lf 999913480378695822) (lf 129751768203276) (lf 434205)) (node (lf 1368103) (lf 1777873) (lf 135253218738246) (lf 1368103)) (node (lf 11879686313) (lf 16712016089) (lf 11879686313) (lf 11879686313))) (node (node (lf 1122313) (lf 1630279) (lf 3309923) (lf 1122313)) (node (lf 1253401) (lf 65426780905495) (lf 9076842997451894620174) (lf 1253401)) (node (lf 57727112241161) (lf 15638257863) (lf 135253218738246) (lf 57727112241161)) (node (lf 3691307031) (lf 16980484285) (lf 3691307031) (lf 3691307031))) (node (node (lf 5033385995) (lf 1663051) (lf 90169080578056) (lf 5033385995)) (node (lf 102815008776339) (lf 1794139) (lf 135250265948186) (lf 102815008776339)) (node (lf 8560118009301034107016) (lf 13429788191944845393964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16711622839) (lf 3178761) (lf 16711622839) (lf 16711622839))) (node (node (lf 113811198713999) (lf 121509793849485) (lf 84671790792716) (lf 113811198713999)) (node (lf 105014031999119) (lf 16980353229) (lf 137449960325156) (lf 105014031999119)) (node (lf 15906218125) (lf 138555110080692) (lf 15906218125) (lf 15906218125)) (node (lf 1126004373065261210) (lf 3326245) (lf 1126004373065261210) (lf 1126004373065261210)))) (node (node (node (lf 11074117765) (lf 17114325167) (lf 3162451) (lf 11074117765)) (node (lf 1252047979033116695) (lf 14027448465) (lf 84671925010446) (lf 1252047979033116695)) (node (lf 161631833538599) (lf 1990885) (lf 137452510462026) (lf 161631833538599)) (node (lf 16174686353) (lf 69827243499579) (lf 16174686353) (lf 16174686353))) (node (node (lf 92918464454789) (lf 7896134315035445444742) (lf 3482023) (lf 92918464454789)) (node (lf 118759605084310) (lf 135804116066455) (lf 129752439291926) (lf 118759605084310)) (node (lf 92919941079177) (lf 15503777959) (lf 135253487173706) (lf 92919941079177)) (node (lf 101717107859607) (lf 140204578693311) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 112711552868493) (lf 58829979607051) (lf 127552476479496) (lf 112711552868493)) (node (lf 981871590655615122) (lf 138003542139083) (lf 111061009776666) (lf 981871590655615122)) (node (lf 1523884) (lf 1135039063399170220) (lf 1523884) (lf 1523884)) (node (lf 12416524441) (lf 3277077) (lf 12416524441) (lf 12416524441))) (node (node (lf 927837190414786694) (lf 990906280989769868) (lf 91268860657676) (lf 927837190414786694)) (node (lf 999903581552427150) (lf 17114587355) (lf 127554489745446) (lf 999903581552427150)) (node (lf 11879702695) (lf 2023543) (lf 11879702695) (lf 11879702695)) (node (lf 12685107373) (lf 3326247) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 11208302727) (lf 1564857) (lf 3293523) (lf 11208302727)) (node (lf 100615985488019) (lf 16174948553) (lf 108861181181966) (lf 100615985488019)) (node (lf 819750800968704134) (lf 133056343867586) (lf 137454523727976) (lf 819750800968704134)) (node (lf 20535787572) (lf 1144052860663513274) (lf 20535787572) (lf 20535787572))) (node (node (lf 7379454317793297612932) (lf 1646665) (lf 3219847) (lf 7379454317793297612932)) (node (lf 50031738707979) (lf 1108004270018969750) (lf 108861718052886) (lf 50031738707979)) (node (lf 101716168335497) (lf 136905372803241) (lf 137455463252086) (lf 101716168335497)) (node (lf 135801968320663) (lf 3219847) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 774704907479523460) (lf 120410416455883) (lf 129751499767816) (lf 774704907479523460)) (node (lf 1946378253) (lf 138003407790235) (lf 91270471270436) (lf 1946378253)) (node (lf 11879686309) (lf 132506990543024) (lf 11879686309) (lf 11879686309)) (node (lf 8254873627) (lf 3244315) (lf 8254873627) (lf 8254873627))) (node (node (lf 79724190736521) (lf 43435743043599) (lf 129751768203276) (lf 79724190736521)) (node (lf 160532187676709) (lf 17114587343) (lf 137450094542886) (lf 160532187676709)) (node (lf 12819226767) (lf 140204444672183) (lf 12819226767) (lf 12819226767)) (node (lf 12685058205) (lf 3277107) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 1597573) (lf 12819325103) (lf 3162439) (lf 1597573)) (node (lf 10403111059) (lf 122609439694991) (lf 111060070252556) (lf 10403111059)) (node (lf 1026915284316102788) (lf 1827025) (lf 111063962566726) (lf 1026915284316102788)) (node (lf 11879702697) (lf 16712130793) (lf 11879702697) (lf 11879702697))) (node (node (lf 11208417415) (lf 104466222612656) (lf 3195235) (lf 11208417415)) (node (lf 7896026202252887867526) (lf 7986667591) (lf 137448483930126) (lf 7896026202252887867526)) (node (lf 1384489) (lf 15906676901) (lf 137455463252086) (lf 1384489)) (node (lf 12685058213) (lf 208915598884924) (lf 12685058213) (lf 12685058213))) (node (node (lf 5033271307) (lf 1044953874766045382) (lf 9076428662987640897544) (lf 5033271307)) (node (lf 102814874558611) (lf 16711885001) (lf 127553684439066) (lf 102814874558611)) (node (lf 128105521160357) (lf 8255283307) (lf 128105521160357) (lf 128105521160357)) (node (lf 12416639157) (lf 3318163) (lf 12416639157) (lf 12416639157))) (node (node (lf 43433863667727) (lf 130306155323595) (lf 78074720927756) (lf 43433863667727)) (node (lf 1302559) (lf 14832853197) (lf 129753378816036) (lf 1302559)) (node (lf 15906218149) (lf 16980582581) (lf 15906218149) (lf 15906218149)) (node (lf 16845889723) (lf 3195173) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 106662426886276) (lf 12819292319) (lf 3244363) (lf 106662426886276)) (node (lf 151736094523416) (lf 14027448525) (lf 135249326424076) (lf 151736094523416)) (node (lf 1324087980348211239) (lf 122060556402896) (lf 137452242026566) (lf 1324087980348211239)) (node (lf 11879686289) (lf 16711884985) (lf 11879686289) (lf 11879686289))) (node (node (lf 40134926082057) (lf 179225630408775) (lf 3342691) (lf 40134926082057)) (node (lf 101715094462601) (lf 135804250415303) (lf 90170020102166) (lf 101715094462601)) (node (lf 57727112224777) (lf 15638257831) (lf 137452242026566) (lf 57727112224777)) (node (lf 7986405415) (lf 139104127525053) (lf 7986405415) (lf 7986405415))) (node (node (lf 1155085) (lf 58829979639883) (lf 91268592222216) (lf 1155085)) (node (lf 120409073901723) (lf 8255135819) (lf 7453376403172240179226) (lf 120409073901723)) (node (lf 12550791341) (lf 139104127393965) (lf 12550791341) (lf 12550791341)) (node (lf 12416622761) (lf 3211529) (lf 12416622761) (lf 12416622761))) (node (node (lf 113811198828687) (lf 130305886871693) (lf 84671790792716) (lf 113811198828687)) (node (lf 122606218043535) (lf 14832738461) (lf 111061680865316) (lf 122606218043535)) (node (lf 8707709976289488437388) (lf 136355684057268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4094124085) (lf 3162407) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 90169349832837) (lf 17114325151) (lf 3195219) (lf 90169349832837)) (node (lf 100615985504407) (lf 14027432137) (lf 90169483231246) (lf 100615985504407)) (node (lf 96218610196615) (lf 1876163) (lf 129757942218856) (lf 96218610196615)) (node (lf 3959873589) (lf 139105067032763) (lf 3959873589) (lf 3959873589))) (node (node (lf 6198790635083801870468) (lf 8486430125394151096454) (lf 3211639) (lf 6198790635083801870468)) (node (lf 118759605084296) (lf 1108007568621101254) (lf 1228822) (lf 118759605084296)) (node (lf 128104447402149) (lf 1908841) (lf 137452510462026) (lf 128104447402149)) (node (lf 135802102669479) (lf 140204243140798) (lf 135802102669479) (lf 135802102669479))) (node (node (lf 95118293049477) (lf 12175328513094859710474) (lf 1114120) (lf 95118293049477)) (node (lf 981886983952629915) (lf 121510733373595) (lf 129752707727386) (lf 981886983952629915)) (node (lf 1523886) (lf 1135037413527748780) (lf 1523886) (lf 1523886)) (node (lf 16711622825) (lf 3211543) (lf 16711622825) (lf 16711622825))) (node (node (lf 927837191354310790) (lf 8707854109071898132620) (lf 108861046964236) (lf 927837191354310790)) (node (lf 1351717) (lf 14967070879) (lf 129753513033766) (lf 1351717)) (node (lf 11879702671) (lf 1684412239320891446) (lf 11879702671) (lf 11879702671)) (node (lf 12685107357) (lf 3457327) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13355786375) (lf 1564849) (lf 3342675) (lf 13355786375)) (node (lf 118209782145171) (lf 14027399313) (lf 127552879132686) (lf 118209782145171)) (node (lf 1035927981531660455) (lf 15906709733) (lf 1933420) (lf 1035927981531660455)) (node (lf 20535787574) (lf 1144052860663316666) (lf 20535787574) (lf 20535787574))) (node (node (lf 7379454317793767399558) (lf 57729259986953) (lf 3506557) (lf 7379454317793767399558)) (node (lf 10404368998033204142090) (lf 1108007568553853078) (lf 111060741341206) (lf 10404368998033204142090)) (node (lf 128105521160359) (lf 8855486620552901755048) (lf 128105521160359) (lf 128105521160359)) (node (lf 855785096552431766) (lf 3227907) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 918820095555379332) (lf 113263389532354) (lf 137448081276936) (lf 918820095555379332)) (node (lf 1279055281468424204) (lf 999920078253801626) (lf 91270471270436) (lf 1279055281468424204)) (node (lf 11879686285) (lf 132506722107568) (lf 11879686285) (lf 11879686285)) (node (lf 12685107355) (lf 3277083) (lf 12685107355) (lf 12685107355))) (node (node (lf 97316511015053) (lf 114912858300615) (lf 1146892) (lf 97316511015053)) (node (lf 95119098552453) (lf 14966972575) (lf 111061815083046) (lf 95119098552453)) (node (lf 105015105872015) (lf 136905775308983) (lf 105015105872015) (lf 105015105872015)) (node (lf 12684992669) (lf 3309875) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p12694 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x85410581568c73083431c4673842a192a338c25f0ae208dc11d82c185e20b02337c167064e0d5a336c61b0301198600a81650bfe195c330810a8cd707cc11346698006198e0aa8153020e1976085865d03e6198a330c1f30cc1199e0f580d88ccb05540a98663840e19860c382268cbf0bbc072465d8216073c083465b80260514083465980260514084465782ca00542ff81cf021518be015862e853b0a741af4655802604d408381fb0211194e09b832f020e000c0914651805608ea327c1f302a9193618981228c970bf41db4649803a04f408e45dd866a177212dc2cf04b5103e0ab81f502a50b06160858a84b7096c20782a28c8f07ac322c3630745032e0f0815480c705b42d0806303ee032c0714641866a00ac320464382a608140e4863c8c8304840e48157040a18fe0ab81530c7b06340fa82268c77047431cc20502ad18de0ae81528c6b008c0bd80708c3b0cc430e46338552105a318c29303160d7a317c335046d18b618983570c570d4414c835e8c53006c2bc462784120bdc06780f08877063c21d4625810a06240a94097812e02d2311c15702a607d40c7816e8c430b2c0ec80b685930b0416480a68c3f0b2c05a461d80520ad411d40a986460412052c0a5001202a230dc153040e055230cc011004202c401c435b86be0d6c0c5861782c2054a30ac1c9044d184e0ed81568c23010c1e2403980fa00e2307c1eb02a918360ed8566886304b408843d184b609ec218823a80d30f44034460b8056048a304c42b0c0f0ff40cd460582e2054a301c01d001d180601582388bff059400a81068bfb06c41bb45fb803a004c09a803c8bef004c2fb4431854a0a8a1a6c431069917e609581108bef04d408345f58aea04422f9c14f073917c6192831c8bdf07ac2d045cd824e17322f6c01f0b0117ae15382a28b6b16d42b840d581ca03522f4c0490789179e0b68152813b027407845e5859e0a8a2f0c1350bc1178e137825e8bc3007409045df839a0e421aec18b06b9177601581248bb7084c07945d9883a0a8a2ebc1ab024517560d981128ba706c40cf45d183f60614113410f835e043a2e7c1af033517360d081088b930cbc2e442c581420b1415b45cb852608da2e4c1370241171e0e7814a8b8b065403a4373834a0dca2e1c1b1085917060b881148b7f04b4089443188620d1203fc07f00b916f6197813f036a048a2ddc21f044a070a2dcc36306420c722dbc12901f116d616682a28b6708fc11843d981260f642b745b1878a0ffc0cd45af81d6161a0f4c1c90385078e0f181e88b5b069409983728b570a6c04141e983d2089a2b2c1a106dd156e09780f8887b0a9413d823a886b0b4411b823904f60a9412d840f080510ce20e83ea885b068c20244218aca066a1d5c36307560e82202c19b07bf156c07e4377884e10dc1bb421987be08621ebc19b07ae024a12bc26504ad100e16882a2880309f411943a5859a0e92000c40300010fde201840087c310841f043db88420f6a1efc43507ed0f5621983de879f10cc1ea43c9887a0f3a188c42d06210866202821880030f24000425f8456097a11cc229047108d61148234846f08a411b4261845609821d2c3a5074116a607580728b4f150c1f345a583b605640aa45a382f6008c03b45a182da055201ac14d006a01c22cfc17b07a5167602c800e8b3705ec01181248b3308ac18e459783d6055a2cac54307f5151e2a3822e8b270ab411940418092010221dc05102dd0f96188843b07c916460108590877b05c41de4591810e03ac055458f810e03ac06d442f87e2044a1e9c02101d601da1dfc42f062101ae009800e808303a40358001077e0f4a01fc041000600fa2c6c2f5076d0bee17d82b68b170a5c2c4c2e7061d0a7e14f808088470d94211427786060c1c13b4587804201c22c2c0210af1160e0bd81568b030044007443f86c20c84211c32b06390f8e21f842307c515fe1b0831c84c708a414282628afb008c0074437887a10da212c32906d50dce1948108868b10941884343868a0c4c1a1436d86e60c541b6457b8026152a2bcc087001d10ee21d842488370a8c1e1c001083610cc1e1457781d603521e6c43b079908ee114823a818f031c007456386c60c720a4c149029a0cbc09243d78ac60f5a21cc2c707210f7621c83dc88330d9418e440f881e10622b8c22b04c510c621d8430884f109c18843d988660f62205c571045d0fd6210840a87970fd415183cb083d15d62ac83ee8ae70f2c1fa43d1887a0f421dec3bd0229157e0d7855f0ab915c6205842107e515be1e180008adb0a9c20bc23308130a8c204843d082d103e21c840e87730ee400043ed87960fb22a6c0010a9a03f22b5c04501ba030220ec421083915a6219841a87e30c441f8843d084d159e151819f0acb107421083fe8ac710f41fd4561835e15561888555033d0ef61f883bd07f6067a0ccc1990abf045429f83fa8abb06bc0cf442b88560c422adc3f90ab310ec1f24557862206742aac42b07fb10cc1fe43bf88720efa2a9c07d003201d22a0c54104b5104621084108783096420783c10aa30efc00045418a82103a2a7c1150a8b15141f843c7862210b41e2c3c7078a00022a6c3e508760ee22a5c019001d15261198547881215161de83bb877600022a1c43d081115061e0842988520c4229fc43d07e1) (ReplayFast.packedGroup 6 0x1bf6022848688cb011423246f78626002428846ef855e0b6416a86e28cc3187c06b462f87aa030a2d5c153077b076c1de42af8ae216ac1304239855e090c11c4511850a19c2160c57104be097612e862f05820bf227bc5cb050a18bc33082fc8987194406b425185520942200c1ad078a1bea128c31107ea107411982a304a20f1a02fc05f0802128627483270a3d100637f84010dfa017c239c329095e021c261440185521bfc1a486cb00be0c441fa8401065211ca02fc701010e190c37b86ef0e0617a419286f700be1444250804d079a1b9c27b47018dee1c0419284b48e0b0c9427b4703864a1322380c64305521c0420e83c50546095406447018dee017c1928532881b02e420646f78dee1bfe02f85128177025405d819e8dfb013435a46f78692032234fc57307ee1a7a379c32509cd084e10980748b6f02b42db440583461012376c2ff01e1155e2ab812b07df0fbc2ac82e48b6f08f401e4405878a101202fc32900be1bcc37b85b7095e021c26180450dd916de2db81ad0df70fcc1ff869e8def1bcc23980430ddb0f14376447389ba0f3424b405f8de6017c23946f38de61bdc32146f9808a0f1237bc05f078a1bd6022847e8de7018432185b7096d1bae1ff819c8d9706b4357c6af077d169616e8570880b0fac1ff85a485df06b40d1840480bf0ca402f4061810e132a02fc3250a3e13a437581a3010e132c03084150c860fd42f484a300be14941e684f9080a06ac36582a5054e0bbc309c12b01f60f9c1f4853f07fa17e41c0c61303390bbe19083150626146c1c1838107660bba373c3c50dcd1bbe19083250a2d1bae37581650dde12dc19385b70a3e0c44378c3470a491bbe30780888dd71bac25b46ed8c8613a2375c4e90b6e190a373c12b07d60fcc36ac0f90c0a17e232fc1a30626002436b464387fe0fac35245578256155a2dbc2a907ea10742da8232806f01f401b4557835a044a20bc1b702491036048808888130004203c40d083e1b2a175c2a908120baa1e6c313045f05ec2cd868d0c86160a0ffc17b0cbd017e251825f04f60984166832100be13a42ab86330626115c20b822f054e101c1e6855903fe148c25b84f9037a166a2abc457047e14621a2c17b02a5017e03e805e83ff001409485b70dce00c2071c3ed0da9032621583450ab20ff4352406183ba0d1c2ab405f800a0324030805f03fe038a374c1a30c11032600282610192017a366c2d9051902d615486cc807301f40048005007202d401d430386060c2c14445538012154a119c2a904651b9e0ac807900c1154e03e8553042701cc10980f085df0e2413442eb855208c2071c0e300b60bac130405d80ba018417780e28dcb057c0aa427384e60c3a371c269061e09fc12f45ed862e17b22d5c28304d1019602e85ab00c907f60fe81fb0dc6088c0fe81fb010601722e0c30b051910160cd840507f6056429f85c102a51b8e032829b00b909b6102822684d309a413646e183ee038a36fc01d02451b7609e81228db7084c07a46d98312020a303c0fb0c0e0fa236bc3eb07fe175e07d81270bae066a20ac415083e156436ac3f70d491b4e03182608da30b5413046cf84de178c35b82f3051a0c2c14a80628d9b1b3420f84028d9b013400046cb846616d613d85b48d9304a42db81110c0b056430246c7803e091411c46c585a201341e046c3856a1b0601482388d7707ac1d146af8ae615543098114819705a4065426d84da0c3a330c2c10ae110d60268434853f04d414f4641840e1982314c0110c5118ee0bc863a8c4b1ab431245dd8c82177231bc1750c6d00e600880388d1b008c357466982ce19a204bc1cb012d197e01386ba8ca307fc32f42fd866a194215fc2fd057d08de19682368c3f085c3464601866a18020ecc1d90c3d16f601385bc8ca7048c09281330262194a05ac1d501691afe11483350639069e19481a702090b960d180fa85c70b9418182e28d7b0ab411846bb866606f4092464b844a088c0d4436587420e7c1b2864a8d7309ec2a046b784de098235ac349078d1ace1be83b68d6306140b743ab85ce0eaa125c6ab04950ae617882b88d5f05ec090465f80b6197a356c18f01091aae11c8291047517c61b085f0851f098414785708d530d8c1d483a08aef00142bb46a782fa05dc11346a58346169607e85a503391a8e0ed81548cd30c9c334454b8022152a33ac1e70cea1912350c137067d1a7e08a819f0c2705c430945678556159a1e5c3cb02211a76012828500e51a6e0d183df87be067234cc1a303391a5e1c3836a874f07c41d34679852a19e2059c13d016600fa34ac1cf038e048a349c2d305451a46075858f010e1a3e06982eb01c908de122801f046d0afe114822b05260a2215ec2bf060a0af2346c30101e91a2e00d80aa8b970a1412f429d853a172c1af4689831618c414e862e8d0f0cbc19f468586661062341c3cd006106e601381b902491a06179828c8c9b048c10681c70ba10a7e00e8013053e07440e5864d021117ee0b28154853f00dc14f85fa8497092c11c43b185d20ec233fc295010902a60ba814f015119f60aa815702c60574329c179044d02a609b832302a6055432980a902f2071c335461b82ca186a33dc167064e0d4a211c323084515fe194857e8c37054c0aa861b0cc119e60c4806d010119de18182788ceb)) (q (ReplayFast.packedGroup 6 0x1bac19283a906a20a641b1836906b606a41c3838d0b121c2a0d4c6eb064a0ea41a882990352064c1af41a986c60c941d483690dd60d4414c831d0452091c0058007020e07f40d44247858e091a0fec03b007a0204165827083530c74003822b0dd60c941d4835105320d8c1b4863d03a606a417381fd04e906a619283a906c60da431e81d303521aa21adc31d06361bac19283a906a20a641b183690c7a074c1da830506b60e0c1c843b5863a001c19283a906a20d8c1b4863d03a60cf41ac8107076a0bd40d4839c876b105c35483b50cd50ce619c82a90556143219cc4b9054e12c218ec32506c60ce418e435b860a113219cc6eb06c60c941d4836906a20ce414c835a82770c941d48363060e04ec17a839d04da05841a883b386b20d6a09dc1d3064a0c1420b86a904220ecc13685df03820d6409d833e889f0e9c22a812b089d06ee17982d504fe0c3a0dbc1bb036e089a0b4c3270b4219042f34121803201f437640f3844205a436040a780560cd409040a5814a029c04380f2889b0ecc1c8822506bd0e9e22684e5025a137206fc3a701bd09de2c582d904ed0f0602383c08c031884053441786c6105a2bbc64b04d90bfe17f806f0db503962bb858f03ee039204fc34b0e5900a60148335013e1802036c29500d9046609181090242046408345db83621af208fc333026606dc08f45d380960f122cac2f70bb514ae022852a81eb1c7408e802701e909b60f9826c8b27061c112821f0c7d0d4e0d185d6841b179c1a986310bc5046e2c985950ba501b603686d88233046408d820c8c170cd4305465d862e055432e81528b7f06bc2df435d86ba0d0a360c15502a607940ef874085630ac412186c08ccf0b74333474182ea089a39cc2170e7118560c9861483e3006c043859a81bf07c406f473f861a0b0c300828c8e7b07b410381528e7707e411341f583ea10e60f3822686770cec21c4739860203c22bbc5770b091c1e0f98207044d083610687068e6f169416e81eb06c91cd631b822703ca19f20c8c29503211cce0378157081e07b2361c0eb01410f8e12286c2874f0f8c1d340a3804203ac051472780421c9a398c05f06391cbe1808217024a0eda0ccc6d30b3504f60d78198827304e409e82268e5b0b3c2a0472b801201d2394c00706391c9e07585910146072c05b4409855210222a1c54304651bae19286ea8e4b0d2c391c2cf0781096e1a5825a8aa305c42a84721835a157212bc0470692095a34dc3490a6515462a281108a87150c213452b8ad60f742a8441183b61a6a1e8c41d082200241e8419183220212269c01b0141133e269852b099d134e16882cf09a506fe0df81c306660482150c1bf024a070a040c2a101011c7e0b28150828705740a181068beb0cd40c2426d838e09b20dec1bd004e048a07dc1290bea03ea28ac2d105a614521aec29306b90b8e17182e105ce097a376c0710dda01d238ec023023902060ca80808d7b066c1fd85430d791c46106818b044d151e11f85468dc7071c0e6836a835307cc0d4462d8c5a16922bfc3310afd18f6192863c8be30cc42f84253803a094a0c2c01d03090a7e112829e8d2f0c8434b45b1803616c21c3c321070d1b4e193871084730cc411c46c7865a1b1a361c3310d850b5e13786d2855f0b5c16d82ae85af0abc16b86e28b3708ac00741e98046003c18d859b0d1a160c092820503d11afe1b183250d7d1c6e1928562882f0ea41cd41258666008c0bd84170249159e0ee8566868309141a042bb86420aea09bc323026d0aee19782370d8e09140a082f906820b0c15d46df865e050436f4549865e152238cc01302110496346817b024a18fa38bc22b0af9144601285108d2f0d8434b46eb87520d5a34fc0b1006d19560b383a906a118f61b186ea8c67039c05680a4817b02f4151454982f6160c346815303ce04fc31e4255854e06bc34f840684a7195409a85f702ba1c52127c2a9049e094c12a8632849f1524127841a870b1074188417f870a0d02092c1bb02fe049238ac63b044d1aee1b08598826f0cbc09b438786c20e1c1b445678362159a295c2d30a5518b635d85968c0b0d2c26d45ab82d6077c0aa457582a605dc316455d8b5605521fcc12b021f0fe42ae81db02aa055c0ac817101f215d408743f987f60fe429f85590c0a043a1d6c217076d0d4e0b6826f06a50db61d6836c8e170ea438586a88dd70ea41b8423b8622107420182d1009a08ea29dc3c50dd514ce299834b0a751c4e021846e84770a9435c823a8e230014331c1670cc51b5613f8283061e1aae13582d704c1191e260834b097d1066198800d083118be2b983ed0da9181e16e864683fb07f40d440378012001401b45d983461a342cd81270356181a2b2c2cd0bb103a616981dd009203a4317856e85170e142b2424b8d56092c182828a8e1f003421f470d868e14da326c1650215027e04f81228bc3089c35385c983ca05420c2c6550bc204d42fb8123021206141068695044d04de2e481370212193408347078d2a17421f8c3f10e0d1c2e1cd820b076d0bb617682788e1305ec2ee4707835a18242e681128e0706bc37d46dd868e136a2a7c1ad0a9d16c60da86dc877b06b42d842738bce0ef42d0427184e209ca380c34909fd197e1e2865e8dff0b7413046d582561b52302c60501f11aee33982dd0d75) (q (ReplayFast.packedGroup 6 0x85600f8245065a10d20e8c331003e08ea06bc04d00921192037c07b047e04b434183b880b70b7437f85a500b606a2012c1d1004a1bfc2d282dd042a016e0f585970c1e01bc02d80d6842b043416e81eb0b2e19d4372818084271bfc333805b0c1d07460d48025804a132a0d4c2dd0dfe07ac2cb860f03a21cdc10a839e82b706bc3574025804a13a2097c32d0a2102f605e825f0ae20b6413440bd850e08e413486d0804b00940ad81a90172043411580bd0426068c11a812f07020b9211ac0cb002201f42a5805d011205641ef80fd03b60f9c0ab82170a7e05c405783e90221084e115843f0a4506a6012822b017a084c0cf843f0949067e2f4864282b7056c0cf8024817b02f4227419f833e068c309847a833f08ac20280bd087e120205ec30b054e06bc38183f7033e107405e415b808a1012087c1a302b502660b88074804b043405c850b004a1bbc13b851105e20cc4196812f021e148a012c50b021a026413b8511004a172c1428263065a0b3409781a9052e0a6c11a807502e20a941e541a98a220cb4198831904c60da414285cb004a189413c869d00ea06a41be85f30ae90df60e8839702a909de285822b06fa084e22084a28133142c01d80b9003e11342e5828506d2098c166845504d60c3c13b829b046a1a7403a8213054a02640b8803f024e0f2a22ac3690b960c340058278889b142c22a844108c6113424f44418882146222ac22b06f90bc6142830505e2090c22a403b850600ea22ac6190aa5113e1e2870285e3007c178444d808a1b9a221c01b05e1110602486e6887b011c236441b8362182220bc1b10aa90c7618e855a881b0f1436b440b8056101e0d1842b077e0ff41f685d6868305041a043e9824e00da0bfc12702fd0f96096842e87871b1c15283c30bc90ed636382a50bc90ece0d185ce84e30a9c13843ad835e1ba21d5c129085d0e061f383e90a7e0ff41c08110875308a42bf41d38666074a165c12905950e9e0b3855c87470ca430d43a1845610fa1cec261051e0bb21ccc43d08350e4e11f847686af1a3c06d433b867613ca1aac23f081610c218fc357063e0d521c8c22303010c7e18f8630871b07740ce4239850208e21c4c0210b510bde17b86da870f00542cd438380be003a1bec32d0b7106ee12f81bb04c10da62e582e704c504be22783a706d204bc27a437b88ea1114096847a84d709ac133830e86d304a41d34131826204cc113435f82d60d521adc1bf0e1a14ca19dc2cf09f90b7e0bb817d0ba20b7a19cc04d00961182039c2f900e50c762d385b2862f017c18b80130c050c2e153840686030aa404a42fb80be17b217ac3eb07e61b22178c0110b3509d6103873a8403008403b41d184020d3c35840b783a202da11cc287061d046e123858304f6076c08d405f80be09d2030c4c9010e12d202fc23909f2017c251832909d2155c37384b700920182161c0f7058508e615f82f5081a132c11c851306920bc211cc05f062a08e437882f085eb017c25184b7010e132c024865f05850bc621583bf07fa0fb435282c285bf1c1c0aa42c3865213a202fc05f079a13e202fc05f05860afc13a834905790b2e1f282e480bf1284161834900be1b2c239405f85860d2402f831300120ca411d84e0858f0d2413286c485870b0c37b85128587017c28542bf864a147a15ec62f077d020e370830b01050ae61a483be84eb0c8428c415b82b61532090c00900fa04841048070836f06dc32942398dfe0b740f5860f0746194411c4271859e0312123c5710b46189c2c1420f8e7a055204ec20f013908e60438660842f055c06586a684230b1c39f420b810e1c9a0fec32f0d4107ee193866283c7004c2fa40a3810e028a0e9c00d0e6106663348198837f093434d41438026050a0c2c013030906a618083ac832b007c11c418986c60dba0b0c1750c2d029e34480a682770d1c13280470e45037e0c4866c818b0e141514053835a11aa01dc2d90ae1002e31e800b06c60c941d4836903a607ec0b0822703ce0e740ab82150ba1002e1b1832507520da4375835105320c74115805301be0c0410b800b07420eac18783890b19002e02986eb063a08ac06f821706020c941d48351018a0d8c1b48299045206a4005800d000e18f40e981f3044e0d640c98195048e0eb401d837d0c01037e1d48363073a105c17382f7019e0b7a062c05307520d8c062839d0c4e105a062c053063a002c19283a906a20d8c1b4863d03a60afc39c861f018a078c0c585c4818b014c39c80b906c60c941d483690dd60d4414c831d045206a4115839307420eac0628275009e04ec22180df088104ee0298363064a0ea41b486eb06a20a6418e83ab06020c3c1c482290671014e1b1832507520da4375835105320c7411481a90016003418d863d03a604ec02981bf07420e7417a82110d6506fe0f982050e2218540df413b85320ea41b180ab02760e741d9826c8277074c108837d067604ec1db41a9858606a420b837b05f506a617382f1061d014e31e8363064a0ea41b481d30dd60d4418e805303fa06a2029c22904560a641d483630416014c1ce827105e60a22138c00b00ee01cc0c4870680a70a6411582e704ea002c00682bf05ea0e6403982df00a6034a105c00b082e1aa415f81f3041601dc0398189044d07f611482bd05860ae41bd84168353) (ReplayFast.packedGroup 6 0x89c12180b280c3018406d418d852a18920b7c58303ca05ec0a98225031a0a8438e414d80fa18d207ac6730c89037e35b816d04de179c06f8062818709842b8828f0cee0a32039c17b081e054c2c180730c7206d40f6822701d6063c31a4073845e0cbc0bd840f02a6160c092871700e61c740f6818d043a082400d814c813b16f419780c280b7016c004817b0b06054c311840f00e201d40f3816f050e164c04e80f483b300240bd85830c4601c439580cd04121cca058c6250711028e05882b3014506fe10d82230302103a034c04300d106a617985c105c101ee10981a880e7167c143807a80670a04312401b8036134c34580b1006601cc15b407b804203ac162859080d301ec03483ba833707740cd41b983ba0b4c2b541b38bc6179c137816d063d066e169852a81330c4420e82a90b6a150a03cc27b00f202620cac23904d6097a0bfc01f00560cc4203406b8696117a00fc06b043205fc293834b049a007c165845882ff01ac0d7824d003e086421e83ab08ad01ae03584f8821f012c06ac3990a81027e023846680d7027c035832d081501ae03584f8812b01341e2406b849a007c384806b012a027e1be86bf087902560158335049a08ec18883bf099610742e983ed093e156c1258159054a183c2f284a680d7093400f845680c3077c06a403980560cd41a940378a26007e03081b9021e00dc009806b003e06cc01c406b83f606fa01cc2290072012c02386cb00d500e61148579012a0cc4114800f00720b3c1e88310812b08a404a857903f6003c02f82150d96078c25a40958af2027a01cc6cb097500de03081b9021e00dc04a8039087a0dd411681d902fe011c23d848306d21b1c16781a3035a0a9421082a282ff06543638237054a0ad40bf41958a3a0b94167844c8073007c114858100721c3c2724039803e08a42c08629032a08d4025819b0d8e09141528039094e10542f2419b8966068c0d6819b07ee0ae41398516846b08a431482e50d8e08dc152817f84f6096c11a84ba812b018421e81b9006e0184087809503b205fc1d68527027612020ecc4ed05160f0c272417f82fe0f1c025804708f6120c23e848108c61b1c16785ab035e1a44152860c82ff05fc023847e82ff0b943638237054a09ec12d809f8a4e0e1425d4095837200dc030810f045218a417d842b07fa025427283b30a3502562158569065a1b1c12283b5054a149c0bf84ba806f01840dc810f012a10f404f82bf006e0b4435a40378622109c29f8331003e08a43148581057a13b425782cf035a044c1e88609024e012c1b08497034200dc0ec836e857f0af419184e6812b043c0dc8061066e08a415f8311012a0f1c168c2bd0515025631482bd095e13ac15585d301290afe1a583f8813f007c114805f0b0211fc02383c706961b9c276406b88c6161423440618372043c04f806b003e08a41cf80130b2e0e0c0fd800f02e2021c10a804700c20d2400983f1096d01862a78060842b11f4201846880d7043c0dc801f0452017c035821900be007c114858108e2183c0f581590de60c541a48265069a0e941e041e384ca1c920e2c6a702ad06ce00f822903661602087c4f9021e027c0f184cb09d20714185843c83a31b1c36f837f0681071600f8335080d043e0878349057d043e02f81c50e0a007c114810f00d61372087c01f0452160423a8047021d071618b801f09d20c4c20341b98996027e04f85128187089c0bc81b8813f0714168809f045215ec061805f06fa186c28f83df08fd071604f8709038a032427441c5885e10f2061c6d30af5027e04f81d101860ea427c81c50a45030e10a801f06fa030a10ac1d1013e0df400f84f9002608ec18983e9035e148a0e8c419013d030e198823a813f10fc28a844109d2027c21e81d0813f027c24c84a507c6129a04fc04d087a085429281dd07ba030c04f83bf0a32019c2b985f909f10f761ee8428889b1ae430e4441887e0cd400f843d047510fe1cf843f09f21afc1be443f803e08ec19a84f8887b0d2c29243f98a4e14741fc84ec8397028c2c881cb0c720702217c39f09f10f7e13283c086ef013421e41b380be186a0bfc3bf0ae606cc2ea817f06ed0ef600a864c87230f7c277428b88e2011c2714203877a13fa0c1c1b10c120a2c2fe41738a020d1c2824095835a158421783110c12109c1ed853f012a0454101818302e50d06190834085fb054c0aa820707221cf2125c02b066a092c17e43b987fa10aa1a9c3b90ade15641fe8352886b077434c4419862e078a201c34907e10e0e1c1861a87d310bc2e6860887c70d2c0ee856087b3004c0fd41ef83020f620e2c1af074d05ce0f781c502e50f7e1a584f087b3059c0a9406f808601ba108c30504210f2e192865484a70c5c1294339808e0ce2191c2290be1001e003865c83fb0c8c0fe41bd866606f210cc0f704310ef61a5850486830cb41a0439f843213a21c2c2ab035a0ef404583d886fb0d2428f40c5854e031210cc37d070905ce10c8172870b0094289438186921172029c1af00a503ee0d180fa8617068c30781590a9a0c2c02385ef08fd0df6005830b81c60c2a128c24f04a10da623b846907c61202185c2b90a3d0bd6153838508050bc61e282f4842f032c21c821685cb08d4259429b808611e2142c51304ef174c321426980be106211ac1a30779)))) (q (q (ReplayFast.packedGroup 6 0x8a438d866902d210f41d381af0a4e0b3c06d8480813f0e8c0008037065a0ca41148563013d00de05e8169006e011c05e800102ce0c8c0aa815303b605c42af848e806f00dc05e80010646113c28d4037817a000401b81670646054c0b880a7089e116205ec3a3000200dc05e8047088a11ec02383a9091a011c1a483e5035e120205ec0bd0002034c1d480d081a70f141f980010d6a16fc1d4852081a30f141888349089e14e205ec001006e01c41e34031877614fc01840018746000405e852881970ca41b0832b0e5207ea05ec001065211dc02380bd08ee011c35a850880f708840a581a6807f004c03d40018a26000423f83290195000603a847f0a3e011c0008413058e04ec13284cb0a4a00fc12c81eb09460b34200858f096d01e60d2838b06dd00c61dd83c9047e04b42a3843100f200c203dc14301a201ec040c163010101ee03d810a81a305141b940cd8286004c0a981550cb61c1c08540cb808e02f2063c1eb0b4a0b742cb839d018605f41b240bd82ce02d40d08105024e15440a940b582ce1a8c29d40b3862a186a058c4470c22112a053c5450861028612f82670161015e02b845c813f11fc292813b0a3d012e025809e813b1bc428f409b82ba041c0c38150812b1a9c11380ed0129025e06b833909a901ce3538072812b08040c6858680e701cc0a94029809200a4231408183ea071203fc0eb0042028203dc2df02a501ce0ab815d03ca089a00fc29f003d016e12680368037006c00f4051860e09e2014c0450925007e27484a3050a00a400f822d0d9e013e01d8404807f09f412b4029850a007c014803f00fe147a024c0490e2500fe1b1807b03a618b201dc04308fd00a60cf84ca803f13a401484a9003e00a4028401f803e00a401d850f0d9e14241a380c8807700a401d84848053128c014801f0a4a016c2894029809e01cc0e886c70642050436f8245057600a404d803f0d0e110c0404073809e007c01583350a4a115c2ee867102e201b413d806908fe01cc04684ca80e717740ba8179066a00ac33880f3055e089c1848241042204fc16b835c809f007c04a801f00fe01cc00f807f014e013c19a802b0ce20a0c13f85dd02ea05e4292851f0166132c07484b7056216c4187826b044e0ebc1af4095866a00ac338827b0bba05c422b806900fe01ce23f80730a3d01fe37880c880e70c94106405b869605fa02bc34708bd00e60fb8064803f13a401c801f0a1500ee0218404803f003402f8685003e144c251800d00be1a142ee817900760edc004805b010e015a02dc607011100e627484a300b600e403d802b00af0cd41a98049099500e6251805b034600dc01583350072103401582290092177400784cb02ea005c30781eb0196015c04e80d305ee036201cc037005608a401c8049001e132c12580170c1e07ac152815900ae03f406c856507d5016e02d807b093a067c262405b893a014613b850680371c24028800b0035014602881250a450146028850b003605ec2c181e703b6165c207802309d2016c2658073027204740d5855500eb0df428940738a920a9c0bd815302b2146418e845305ea01c61c0845a80b713a400d858303ce05ec2cb840f0a92016c05e8071024204e434f4071854e05ec0a981590a320c7422b405180e2006c0bd85970b06079c0118153081e01842be843b0dda18d4077807505120c34148801b02f6103c2c181e700c2054c2be843b0c6a01440118139007e025c08e4051803605ec2cb802302a6103c21d858303ce1bb40bd801b02a60f3400b815f042e06d4028871d039e0622038c02302f6006c0a9840f00c215f421d8075050218d439785970b06079c376822f06320f3403882d5072e08e4039807f044e057c00b407f836a0e3c38e81cf06d501ce0118139023a15dc1b8407184c20e6c2ce82ec80b30de421b842680ab031c03f401b8e12006c2748513087a032200dc01b09d21494285805503b205ec0a9815902ae103c092802300b207b431d81270996148c15380f908661a4a02cc161045e0c640bd815302ae103c092805f010e033406881e500b20984113834f0dc6192202ac17b081e054c0ab802302be01540f6821d0c7218ec104814d029101560bd815302ae0334068863500aa0982026c04d0df9018618d822e80b305ec2d18635052a063a028c1d7039a1c7201ac0f10b45006e384801b00a200d4274807300b214b426784cb0a5e159c25e405980b20184169843507fe107404a85eb0a69018626a86050321016626d84c1016a14da00dc05100361764274405189d201cc274805900a201840bd815302b201c41a580c880e314d42e184be80a307a40bd815702a60144207816f03ca056400b82270c9206ac216406180b214bc03884c100c2093c29b407386661762038c0c909e10186260811b024a14f202cc07300b1006e0ff817b00460c6c2c1840f0afa07b410e821f040a18ec076801b029100d60bd80230e2e055c117840f065e07b410e821f0c76082401a405982f6008c2cf80eb060601c414a8289060a0bcc17c806100fa082a028c17b02a6055c02880590c6a033c130419189b209c426d418f804601c40c880850b761c7206dc04701a9029e0158335014e064c14e40c186621aea046c04903ba0b4c1e2856f07fe0f54060808d071902ce2d585dd058205840bc86790daa) (ReplayFast.packedGroup 6 0xc60058426805b002c18840218016032200cc1b107ad005e09a871880230f1c005c01709f2000427482ef096e0044289843d0016006200fc61b0035004600c80110332007c00b84f90996006400b803109d21bd401040118032005c0188010802f0064036801a802300440168037002d00861788010803f008400f804102b2010c02280f88043010c0088129003f007c010404587ce14fc088817100e5010e00f84e88083007c0a9817109d2004407d8028803f006400f803702ce1b0201bc00109f1007e00c801f0392075401b8133044a08740f74037810e01fa012c3d30cfe16ba00fc09f003301d404e8019003601e4099801f00a6165c0f582dd0b4a06f407a401f803e006400d809d00ea01e4099821d002200b401b8025004e06d40de860b02460474061831305b20b542ca8041061a09e40214041856e02ac0528005016e042201bc01f0032006c04e8079044218dc008802d006700540b285fb00ca020c02e402580ea006400d8025051e0b34186809d00f2010412f81bb04f600dc0198171023e13642b684d0806f009403a804104be0a4c00c801b052207f404e830d037600da020c0750032006c012828f04ba0a5c14c81fd099600de01b850b008a01d420484b6806f00442428489072601d414782cd00dd009604e8075004a097c2b882d504f1009603a8019013a09ec00f8011004a17740b88033006e01a42514037803e119c00c85dd02e2010425b4033802200cc034846e8067007c24a40258d9a030a00fc0190036027403a807902660874008802d079a05ec011861b0b2e1c740da824700661bb200cc4f9000201d4012809c8023006400880628033004400d801902ce0c9c2fb806a803300dc1ad80118022006400d806d0c360c5c0274019806e00640b980310023004400f801908a1004603d8057002101ee00f8019006e05ca00fc01b00da013c009c135062e094c0098109003e071c0bd871c80db18dc0b3832702a60554054806d04ea01c6099808e80db0c9c0b3862b0cdd015e0098198809f00dc02b40198002004600c84a30022023403d401189d200a4274801105de12da008c07b068e01b400d8037009e00c422e8071002207c2027c01909d2013c251407b806e1492036c01b00c700dc101806d0a25006600d803700c6080c1c8807b00da14c4321803700320bbc3234019806e01ac036801906b601f40aa81530aba05dc0be81ab035e14d404085ab010e178405786c2810307b40f981f90d2d01f60ac816b02da121c1e2804509aa1044348407b8036018c01b8203072204ac03d817107de17e203dc03700c60e440a9815900e710440ab40718dba135a031c4e90036115c031822b006e0bbc0718643083e01c403984cb013a12dc35580e5059a0b6c1518195054a028c0e5407387c200dc29281b908fd01c601b8031013901ae01b806b08b500de039801b006e01c403980790cae0c5c22b407180e601c400e845680e301cc03880790266087403d83cd09ee05ec063811d036a071c12386ed0cb200ca03dc07300fa115a03cc63700f501ce03884f900020092038c07900e601e431b807100f7020433e407180f204cc03d807d00e2027e0b38327011f0694082408183c210e203ec31704a6186c00f407b80f201ec31b83cd02f6160c0a98167010201c4324826d0cb101ee03c8073800201cc1ec845080f313a410c802880e71c04280406f85d612da036c43d00020e7a031c02909bd014e37f82dd0b4a07ac2cb860f05fe130a021c2610d02097a01fc47500861262018c5e7036609bc35b85e305d2018c06f807d00d900a607b8021803613e2000c3a3000200840b3815503b60ca40a98029021a081c01b803f006206040c38105034208ac2bf819d07f614fc1ff8171019a04f405a8111016204b403740298002008401483a10652059c0a98155017a043410381c1019a19a4369872100e606fc0c0855d0cca0d640d781050cf60d440d0826706ce02d41a1824905921244021805280e7008401481670652054c0aa80bd02ee1a9c16f8275034e0d4419e836c80df122c02184ac8053000401081670652033401b80290e42054c0b8855d035e146c240850d08b212e404f835500de09ec05084a480530004010810d006e059c0a98155040e0ca40148181030e04140d08021021a059c0aa81db02a605c419480cd016a06741fd853f02220dec021849f0862112201fc16702a60554103866906520cb409780bd0ce20bf40df81810cca1b541ac8241067d00c61948167019a055413185cb0062033c13386250d3900de0b3815502a60f2c31e818b034a1c1a014c3a106c20ca40b380cd02a600c40bb85ab00f21782010c001004211fc01b83630c5a01ec2914021800201cc285800104aa148c23f8001006e031c01080c300520b341e2856f08021bec1e783d50ad212dc26581ab0ad60a8c06e8197054a02fc319808e804300dc000822b0846031c01f84cb008a100425b85190042115a04fc4cd0336149a01bc037013a056c291407b8e061be42654037813a11fc1e380450086132c0008037094501ce19480c0807f0ca401f403786c200dc0a9815502fa05dc0ef8227034a0e2c21283b1073900de1b0832902c601e4039403182a6083c0bb807a8043008401840018a26000401b809f065a032c05340bd865206940a38104814f)) (q (ReplayFast.packedGroup 5 0x5ec03080250002002408080ff0d1a1c7431d8319038607341b7401782ca003e005804b053612aa000c0010af90036000800e801713e400d82c30002003400d8637003e004c005806d002e010c03d805103d20066011834501fe058c38a4017803601b40068027002e007c099801902f6160c38e81db03560112013c017024a128a00bc01f00760042005c01b003e003411580790d0a005c117800b00a601240368018802f006c03c8133001a08ac342801f002618dc18c862d009201b400c821d004605ec00b871c8033030c25282cd00de1272005c221004e002a00bc1b5048e1bb41408084801b006c27b800d01720124251400d8036005c161800c802f13dc0248492801b000401583870bba0b0419a80430442003401b82ff029e0d5a006c33500560884005c1b50ca500260ae8072800b19f400d4001800200b400284ff0016005c27d833100be00a42cc851109ba02cc0184005809a0244044800b005a005c00084fb066200f402f800d00120014126805b00320cec03580690936011c014847509ba17fc1de81650b8e015404d4019805a005c005800104d2140a00bc001005a01340d882ab002e016400c804f06c615a4151839509f900b6005801b009a024419a808900fa04cc021400b8016142a00cc04d0556017c031401780ba0132005c00b005e00fa005c01b00be002c0c28017026a0ccc0d080190a45002e02682a9005a0fd41ed807500ae16cc22c81b10016022c0494057809a0aa4016841d0546013c1fe83db007a146c02b81b10175015e01e84c7003600142d680438e6a077c33e403f810213fc021804c807b000403f84f8806300fc008402f809a06b40188115022600b40938171009a0aa40d68009000a0fd41ed823104660c04049823d04f6039c03380ad005e01dc01e8448806314fc0184001809a06b4000805709d10206128804c80ff00240028137003500660268009000a0ab42ed85b7003101d603a801a80fb017c00480050231002e005804c80eb0024002805f0c6e01cc085864f0c6e0ccc0db4073866601d2026c04d0043000401084e8809b13e425b801b010e0134024807309ee128a026c4b700be006c30d808700220ddc02684d480e7006c039800503f6021c02f801f0b5a01ee00d863700f201440bd840f012901ce02f80730025015e0d1805680eb058c0db4073826a17fa024c2c30c3601240084051818606a412f82e305ce0142020c0410339002e005841a80b3002c02c406f80160312035c00b021d01a600580d480c7002c0c1405d8016105a02bc00b0c11013e005842a808b002c2aa404380160262020c00b077100de09986950209) (q (ReplayFast.packedGroup 3 0xc5c0048005012e059400a8039041d000627c800102ca00542ff83bd000e06840068117004a1c7a000c4f90026000c31b800b012e018400c80008027003c00184f900160874110865703da160c04b400f800613e40058079043a04cc00485ff0026025c011834502f61c740da86ed0d5a0c1c14a8034801313e411080030c6e002c1e683170066025a001c4f90c6e00241a2801700060074007806501c2007c098810303420554012c1db0081007e0bc85c8801f13e40048345001d005e27c8009002e0c4c03886c0802f13e400480170442194c0d5815503b6011200bc4f90d82002627c863702ca004c00b8023079a) (ReplayFast.packedGroup 0 0x10801109f2006c27c800b0c6e000c0078001079a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12694 : (runProg 5 (evenMask 217) (s12694,get4 s12694 0) p12694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h41 h42 h50 h51 h55 h57 h69 h74 h85 h89 h98 h105 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u106 := (R u42 Z2136 42)
  have u46 := (R u42 (R u41 (R u10 Z2143 10) 41) 42)
  have u34 := (R u42 (R u41 (R u10 Z2145 10) 41) 42)
  have u58 := (R u42 (R u41 (R u10 Z2146 10) 41) 42)
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6553 u34 34) u55 55) u98 98) u119 119)
  have u80 := (R (R (R (R Z6554 u34 34) u55 55) u98 98) u119 119)
  have u64 := (R (R (R (R Z6555 u34 34) u55 55) u98 98) u119 119)
  have u128 := (R (R (R (R Z6556 u34 34) u55 55) u98 98) u119 119)
  have u25 := (R (R (R (R (R Z7693 u34 34) u55 55) u89 89) u98 98) u119 119)
  have u122 := (R (R (R (R (R Z7763 u34 34) u55 55) u58 58) u98 98) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s12694 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R u96 Z1560 96),Z3561,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z403 u80 80),Z2007,(R (R Z6999 u34 34) u98 98),(R Z403 u80 80)⟩,⟨Z926,(R u112 Z2437 112),(R (R Z7623 u55 55) u119 119),Z926⟩,⟨(R Z1199 u119 119),Z3049,(R Z1199 u119 119),(R Z1199 u119 119)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1648 96),Z3756,(R u65 Z125 65)⟩,⟨Z559,(R u112 Z2076 112),(R (R Z7132 u34 34) u98 98),Z559⟩,⟨(R Z985 u81 81),(R u122 (R u113 Z2550 113) 122),(R (R Z7761 u34 34) u98 98),(R Z985 u81 81)⟩,⟨Z1307,(R Z3156 u117 117),Z1307,Z1307⟩⟩,⟨⟨Z193,Z1852,Z4168,Z193⟩,⟨(R Z643 u9 9),(R u112 Z2273 112),(R (R Z7394 u55 55) u119 119),(R Z643 u9 9)⟩,⟨Z1025,Z2678,Z1025,Z1025⟩,⟨(R Z1408 u89 89),Z3322,(R Z1408 u89 89),(R Z1408 u89 89)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1922 u69 69) u117 117),Z6886,(R Z296 u69 69)⟩,⟨Z705,(R Z2344 u105 105),(R (R Z7522 u34 34) u98 98),Z705⟩,⟨(R u85 Z1125 85),(R u122 (R u113 Z2921 113) 122),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u85 Z1501 85),Z3447,(R u85 Z1501 85),(R u85 Z1501 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1601 96),Z3644,(R u65 Z25 65)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z2024 u119 119),(R (R Z7023 u55 55) u119 119),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z933 u81 81),(R u112 Z2477 112),(R (R Z7736 u34 34) u98 98),(R Z933 u81 81)⟩,⟨(R u96 Z1235 96),(R u122 Z3081 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 (R u65 Z1701 65) 113),Z3769,(R u65 Z129 65)⟩,⟨Z563,(R u41 Z2204 41),(R (R Z7141 u55 55) u119 119),Z563⟩,⟨Z992,(R u122 (R u113 Z2557 113) 122),(R (R Z7772 u55 55) u119 119),Z992⟩,⟨(R (R Z1354 u74 74) u89 89),(R u122 Z3189 122),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1866 u98 98),(R (R Z6738 u34 34) u98 98),(R u1 Z205 1)⟩,⟨Z651,(R u112 Z2286 112),(R (R Z7448 u34 34) u98 98),Z651⟩,⟨Z1036,(R u49 Z2687 49),Z1036,Z1036⟩,⟨(R u96 Z1444 96),Z3327,(R u96 Z1444 96),(R u96 Z1444 96)⟩⟩,⟨⟨(R Z323 u3 3),Z1954,(R (R Z6922 u34 34) u98 98),(R Z323 u3 3)⟩,⟨Z735,(R u112 Z2377 112),(R (R (R (R Z7527 u34 34) u55 55) u98 98) u119 119),Z735⟩,⟨(R u85 Z1129 85),(R u122 (R Z2993 u106 106) 122),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1508,Z3493,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1605 96),Z3668,(R u65 Z62 65)⟩,⟨Z512,(R u112 Z2061 112),Z7066,Z512⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7743 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1244 96),(R Z3103 u128 128),(R u96 Z1244 96),(R u96 Z1244 96)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3810,(R (R Z164 u2 2) u3 3)⟩,⟨Z600,Z2224,(R (R Z7353 u34 34) u98 98),Z600⟩,⟨Z1016,(R u113 Z2615 113),(R (R Z7804 u55 55) u119 119),Z1016⟩,⟨(R u25 Z1376 25),(R Z3208 u128 128),(R u25 Z1376 25),(R u25 Z1376 25)⟩⟩,⟨⟨Z285,Z1886,(R (R Z6814 u55 55) u119 119),Z285⟩,⟨Z663,(R u41 Z2313 41),(R (R Z7457 u55 55) u119 119),Z663⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z2782 u117 117),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u96 Z1451 96),Z3384,(R u96 Z1451 96),(R u96 Z1451 96)⟩⟩,⟨⟨(R Z347 u69 69),Z1966,(R (R Z6949 u34 34) u98 98),(R Z347 u69 69)⟩,⟨(R Z773 u80 80),(R u112 Z2428 112),(R (R Z7563 u55 55) u119 119),(R Z773 u80 80)⟩,⟨Z1148,(R u122 (R Z2997 u106 106) 122),Z1148,Z1148⟩,⟨(R u32 Z1535 32),Z3500,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3701,(R u65 Z115 65)⟩,⟨Z545,(R u112 Z2070 112),(R (R Z7097 u34 34) u98 98),Z545⟩,⟨Z979,(R u113 Z2512 113),(R (R (R (R Z7755 u34 34) u55 55) u98 98) u119 119),Z979⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z3147,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩⟩,⟨⟨Z189,Z1815,Z3854,Z189⟩,⟨Z618,(R Z2237 u105 105),(R (R Z7360 u34 34) u98 98),Z618⟩,⟨Z1021,Z2659,Z7835,Z1021⟩,⟨Z1403,Z3317,Z1403,Z1403⟩⟩,⟨⟨Z292,(R Z1896 u33 33),(R (R Z6846 u34 34) u98 98),Z292⟩,⟨(R Z669 u69 69),Z2335,(R (R Z7484 u55 55) u119 119),(R Z669 u69 69)⟩,⟨Z1095,Z2879,Z1095,Z1095⟩,⟨(R u96 Z1458 96),Z3427,(R u96 Z1458 96),(R u96 Z1458 96)⟩⟩,⟨⟨Z353,(R Z1976 u98 98),(R (R Z6993 u34 34) u98 98),Z353⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2432 112),(R (R (R (R Z7593 u34 34) u55 55) u98 98) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1185 85),(R (R Z3025 u51 51) u57 57),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u96 Z1549 96),Z3553,(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1575 32),Z3613,(R u65 Z19 65)⟩,⟨(R Z404 u80 80),Z2014,(R (R Z7000 u34 34) u98 98),(R Z404 u80 80)⟩,⟨(R Z930 u81 81),(R u112 Z2472 112),(R (R Z7628 u55 55) u119 119),(R Z930 u81 81)⟩,⟨(R u32 Z1206 32),Z3051,(R u32 Z1206 32),(R u32 Z1206 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1649 96),Z3763,(R u65 Z126 65)⟩,⟨Z560,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R (R (R Z7133 u34 34) u55 55) u98 98) u119 119),Z560⟩,⟨(R Z986 u81 81),(R u113 Z2552 113),(R (R (R (R Z7764 u34 34) u55 55) u98 98) u119 119),(R Z986 u81 81)⟩,⟨(R u25 (R u10 Z1315 10) 25),(R Z3157 u117 117),(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩⟩,⟨⟨(R u1 Z195 1),Z1853,Z4688,(R u1 Z195 1)⟩,⟨(R Z644 u9 9),(R u112 Z2274 112),(R (R Z7401 u34 34) u98 98),(R Z644 u9 9)⟩,⟨Z1027,Z2679,Z1027,Z1027⟩,⟨(R Z1409 u89 89),Z3323,(R Z1409 u89 89),(R Z1409 u89 89)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1923 u69 69) u117 117),(R (R Z6891 u34 34) u98 98),(R Z297 u69 69)⟩,⟨(R (R Z720 u74 74) u80 80),(R Z2346 u105 105),(R (R Z7523 u34 34) u98 98),(R (R Z720 u74 74) u80 80)⟩,⟨(R u85 Z1126 85),(R u122 (R u113 Z2924 113) 122),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1502,Z3456,Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1602 96),Z3649,(R u65 Z27 65)⟩,⟨(R u42 (R u10 Z475 10) 42),(R Z2027 u119 119),Z7025,(R u42 (R u10 Z475 10) 42)⟩,⟨(R Z934 u81 81),(R u112 Z2478 112),(R (R (R (R Z7737 u34 34) u55 55) u98 98) u119 119),(R Z934 u81 81)⟩,⟨(R u96 Z1236 96),(R u122 Z3082 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 (R u65 Z1704 65) 113),Z3771,(R u65 Z130 65)⟩,⟨Z564,(R u41 Z2205 41),(R (R Z7148 u55 55) u119 119),Z564⟩,⟨Z993,(R u113 Z2603 113),Z7775,Z993⟩,⟨Z1360,(R u122 Z3190 122),Z1360,Z1360⟩⟩,⟨⟨(R u1 Z207 1),(R Z1870 u98 98),Z6746,(R u1 Z207 1)⟩,⟨Z654,(R u112 Z2287 112),(R (R (R (R Z7449 u34 34) u55 55) u98 98) u119 119),Z654⟩,⟨Z1040,(R u49 Z2698 49),Z1040,Z1040⟩,⟨(R u96 Z1445 96),Z3328,(R u96 Z1445 96),(R u96 Z1445 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1958,Z6930,(R Z326 u3 3)⟩,⟨Z761,(R u112 Z2378 112),(R (R Z7529 u34 34) u98 98),Z761⟩,⟨(R u85 Z1130 85),(R u122 Z2994 122),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u85 Z1512 85),Z3495,(R u85 Z1512 85),(R u85 Z1512 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1606 96),Z3670,(R u65 Z64 65)⟩,⟨(R (R Z536 u3 3) u9 9),(R u112 Z2064 112),(R (R Z7072 u34 34) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u113 Z2506 113),(R (R (R (R Z7744 u34 34) u55 55) u98 98) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1245 96),Z3105,(R u96 Z1245 96),(R u96 Z1245 96)⟩⟩,⟨⟨Z178,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3823,Z178⟩,⟨Z611,Z2225,(R (R Z7356 u34 34) u98 98),Z611⟩,⟨Z1017,(R u113 Z2616 113),(R (R Z7808 u55 55) u119 119),Z1017⟩,⟨Z1380,Z3249,Z1380,Z1380⟩⟩,⟨⟨Z288,Z1887,(R (R Z6840 u34 34) u98 98),Z288⟩,⟨(R Z665 u69 69),(R u41 Z2314 41),Z7460,(R Z665 u69 69)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z2783 u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1452 96),Z3385,(R u96 Z1452 96),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z348 u69 69),Z1970,(R (R Z6955 u55 55) u119 119),(R Z348 u69 69)⟩,⟨(R Z774 u80 80),(R u112 Z2429 112),(R (R Z7589 u34 34) u98 98),(R Z774 u80 80)⟩,⟨(R (R Z1172 u21 21) u55 55),(R u122 (R Z2998 u106 106) 122),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u96 Z1546 96),Z3505,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1643 96),Z3703,(R u65 Z116 65)⟩,⟨Z548,(R u112 Z2071 112),(R (R Z7103 u55 55) u119 119),Z548⟩,⟨Z980,(R u113 Z2513 113),(R (R Z7757 u34 34) u98 98),Z980⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z3152 u117 117),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z190,Z1817,Z3866,Z190⟩,⟨Z634,(R Z2238 u105 105),(R (R Z7361 u34 34) u98 98),Z634⟩,⟨Z1022,Z2671,(R (R Z7845 u55 55) u119 119),Z1022⟩,⟨Z1404,Z3319,Z1404,Z1404⟩⟩,⟨⟨Z293,(R Z1897 u33 33),(R (R Z6859 u55 55) u119 119),Z293⟩,⟨(R Z670 u69 69),Z2336,(R (R Z7485 u55 55) u119 119),(R Z670 u69 69)⟩,⟨Z1114,(R (R Z2887 u119 119) u128 128),Z1114,Z1114⟩,⟨Z1466,Z3428,Z1466,Z1466⟩⟩,⟨⟨Z354,Z1977,(R (R Z6995 u34 34) u98 98),Z354⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2433 112),(R (R Z7595 u34 34) u98 98),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1186 85),Z3031,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u96 Z1556 96),Z3555,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1599 96),Z3617,(R u65 Z21 65)⟩,⟨(R Z405 u80 80),Z2016,(R (R Z7005 u55 55) u119 119),(R Z405 u80 80)⟩,⟨(R Z931 u81 81),(R u112 Z2473 112),(R (R Z7629 u55 55) u119 119),(R Z931 u81 81)⟩,⟨(R u96 Z1229 96),Z3052,(R u96 Z1229 96),(R u96 Z1229 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1652 96),Z3765,(R u65 Z127 65)⟩,⟨Z561,Z2189,(R (R Z7135 u34 34) u98 98),Z561⟩,⟨(R Z988 u81 81),(R u122 (R u113 Z2553 113) 122),(R (R (R (R Z7765 u34 34) u55 55) u98 98) u119 119),(R Z988 u81 81)⟩,⟨(R u122 Z1348 122),Z3158,(R u122 Z1348 122),(R u122 Z1348 122)⟩⟩,⟨⟨(R u1 Z199 1),Z1854,(R (R Z6721 u34 34) u98 98),(R u1 Z199 1)⟩,⟨Z648,(R u112 Z2275 112),(R (R Z7444 u34 34) u98 98),Z648⟩,⟨Z1029,Z2680,Z1029,Z1029⟩,⟨(R u32 Z1424 32),Z3325,(R u32 Z1424 32),(R u32 Z1424 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1934,Z6893,(R Z298 u69 69)⟩,⟨(R (R Z723 u74 74) u80 80),(R Z2347 u105 105),(R (R Z7525 u34 34) u98 98),(R (R Z723 u74 74) u80 80)⟩,⟨(R u85 Z1127 85),(R u113 Z2930 113),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u85 Z1506 85),Z3488,(R u85 Z1506 85),(R u85 Z1506 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1603 96),Z3651,(R u65 Z32 65)⟩,⟨(R u42 (R u10 Z478 10) 42),(R Z2028 u119 119),(R (R Z7027 u55 55) u119 119),(R u42 (R u10 Z478 10) 42)⟩,⟨Z936,(R u112 Z2481 112),(R (R Z7739 u34 34) u98 98),Z936⟩,⟨(R u96 Z1238 96),(R u122 Z3092 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩⟩,⟨⟨Z141,Z1765,Z3773,Z141⟩,⟨Z565,Z2209,Z7161,Z565⟩,⟨Z999,(R u113 Z2604 113),(R (R Z7792 u55 55) u119 119),Z999⟩,⟨(R u25 Z1374 25),(R u122 Z3202 122),(R u25 Z1374 25),(R u25 Z1374 25)⟩⟩,⟨⟨(R u1 Z212 1),Z1871,(R (R Z6796 u34 34) u98 98),(R u1 Z212 1)⟩,⟨Z656,Z2295,(R (R Z7451 u34 34) u98 98),Z656⟩,⟨Z1041,(R Z2759 u50 50),Z1041,Z1041⟩,⟨(R u96 Z1446 96),Z3351,(R u96 Z1446 96),(R u96 Z1446 96)⟩⟩,⟨⟨Z336,Z1959,(R (R Z6936 u34 34) u98 98),Z336⟩,⟨Z767,(R u112 Z2388 112),(R (R Z7530 u34 34) u98 98),Z767⟩,⟨(R u85 Z1131 85),(R u122 (R Z2995 u106 106) 122),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z1515 u89 89),Z3496,(R Z1515 u89 89),(R Z1515 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1607 96),Z3697,(R u65 Z67 65)⟩,⟨(R (R Z538 u3 3) u9 9),(R u112 Z2065 112),(R (R Z7078 u55 55) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u113 Z2508 113),(R (R Z7747 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1247 96),Z3121,(R u96 Z1247 96),(R u96 Z1247 96)⟩⟩,⟨⟨Z179,Z1813,Z3830,Z179⟩,⟨(R (R Z614 u74 74) u80 80),Z2235,(R (R Z7357 u34 34) u98 98),(R (R Z614 u74 74) u80 80)⟩,⟨Z1018,(R u113 Z2617 113),(R (R Z7813 u55 55) u119 119),Z1018⟩,⟨Z1394,Z3253,Z1394,Z1394⟩⟩,⟨⟨Z289,Z1891,(R (R Z6842 u34 34) u98 98),Z289⟩,⟨(R Z666 u69 69),Z2329,(R (R Z7464 u55 55) u119 119),(R Z666 u69 69)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z2784 u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1456 96),Z3417,(R u96 Z1456 96),(R u96 Z1456 96)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1972 u98 98),(R (R Z6961 u34 34) u98 98),(R Z349 u69 69)⟩,⟨(R Z775 u80 80),(R u112 Z2430 112),(R (R Z7591 u34 34) u98 98),(R Z775 u80 80)⟩,⟨(R u85 Z1175 85),Z2999,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u96 Z1547 96),Z3506,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1644 96),Z3704,(R u65 Z117 65)⟩,⟨Z550,(R u112 Z2073 112),(R (R Z7128 u34 34) u98 98),Z550⟩,⟨(R Z983 u81 81),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7758 u34 34) u98 98),(R Z983 u81 81)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z3153 u117 117),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z191,Z1818,Z3868,Z191⟩,⟨Z638,(R Z2239 u105 105),(R (R Z7366 u55 55) u119 119),Z638⟩,⟨Z1023,Z2672,(R (R Z7851 u55 55) u119 119),Z1023⟩,⟨Z1406,Z3320,Z1406,Z1406⟩⟩,⟨⟨(R Z294 u69 69),Z1899,(R (R Z6874 u55 55) u119 119),(R Z294 u69 69)⟩,⟨(R u10 Z676 10),Z2341,(R (R Z7491 u34 34) u98 98),(R u10 Z676 10)⟩,⟨(R u85 Z1122 85),(R (R Z2890 u119 119) u128 128),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u25 Z1485 25),Z3445,(R u25 Z1485 25),(R u25 Z1485 25)⟩⟩,⟨⟨Z380,Z1990,(R (R Z6996 u34 34) u98 98),Z380⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2435 112),(R (R Z7596 u34 34) u98 98),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1188 85),Z3032,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u96 Z1557 96),Z3559,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1600 96),Z3642,(R u65 Z23 65)⟩,⟨(R u65 Z443 65),Z2018,(R (R Z7012 u55 55) u119 119),(R u65 Z443 65)⟩,⟨(R Z932 u81 81),(R u112 Z2474 112),(R (R Z7733 u34 34) u98 98),(R Z932 u81 81)⟩,⟨(R u96 Z1232 96),(R u122 Z3080 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3767,(R u65 Z128 65)⟩,⟨Z562,(R u41 Z2203 41),(R (R Z7136 u34 34) u98 98),Z562⟩,⟨Z989,(R u113 Z2555 113),(R (R Z7768 u34 34) u98 98),Z989⟩,⟨(R u122 Z1351 122),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u122 Z1351 122),(R u122 Z1351 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z1865 u98 98),Z6729,(R u1 Z201 1)⟩,⟨Z650,(R u112 Z2285 112),(R (R Z7447 u34 34) u98 98),Z650⟩,⟨Z1030,(R u49 Z2686 49),Z1030,Z1030⟩,⟨(R u96 Z1440 96),Z3326,(R u96 Z1440 96),(R u96 Z1440 96)⟩⟩,⟨⟨Z320,Z1953,(R (R Z6897 u55 55) u119 119),Z320⟩,⟨Z724,(R u112 Z2376 112),(R (R Z7526 u34 34) u98 98),Z724⟩,⟨(R u85 Z1128 85),(R u122 Z2985 122),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u85 Z1507 85),Z3489,(R u85 Z1507 85),(R u85 Z1507 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1604 96),Z3665,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R u112 Z2058 112),(R (R Z7032 u55 55) u119 119),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R (R Z958 u17 17) u51 51),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7740 u34 34) u98 98),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1241 96),(R u122 Z3094 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩⟩,⟨⟨Z161,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3774,Z161⟩,⟨Z599,Z2223,(R (R Z7310 u34 34) u98 98),Z599⟩,⟨Z1005,(R u113 Z2605 113),(R (R Z7793 u55 55) u119 119),Z1005⟩,⟨(R u25 Z1375 25),Z3204,(R u25 Z1375 25),(R u25 Z1375 25)⟩⟩,⟨⟨Z247,Z1885,(R (R Z6808 u34 34) u98 98),Z247⟩,⟨Z660,(R u41 Z2312 41),Z7453,Z660⟩,⟨(R u85 Z1070 85),Z2780,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u96 Z1450 96),Z3352,(R u96 Z1450 96),(R u96 Z1450 96)⟩⟩,⟨⟨Z346,Z1960,(R (R Z6942 u55 55) u119 119),Z346⟩,⟨Z768,(R u112 Z2389 112),(R (R Z7542 u55 55) u119 119),Z768⟩,⟨Z1147,(R u122 (R Z2996 u106 106) 122),Z1147,Z1147⟩,⟨(R u32 Z1520 32),Z3498,(R u32 Z1520 32),(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R u96 Z1608 96),Z3699,(R (R Z87 u74 74) u98 98)⟩,⟨Z544,(R u112 Z2067 112),(R (R Z7085 u34 34) u98 98),Z544⟩,⟨Z968,(R u113 Z2509 113),(R (R Z7754 u34 34) u98 98),Z968⟩,⟨(R u25 Z1255 25),Z3141,(R u25 Z1255 25),(R u25 Z1255 25)⟩⟩,⟨⟨Z188,Z1814,Z3852,Z188⟩,⟨(R (R Z617 u74 74) u80 80),(R Z2236 u105 105),(R (R (R (R Z7358 u34 34) u55 55) u98 98) u119 119),(R (R Z617 u74 74) u80 80)⟩,⟨Z1019,Z2628,(R (R Z7814 u55 55) u119 119),Z1019⟩,⟨Z1395,(R (R Z3262 u119 119) u128 128),Z1395,Z1395⟩⟩,⟨⟨Z290,(R Z1894 u33 33),(R (R (R (R Z6844 u34 34) u55 55) u98 98) u119 119),Z290⟩,⟨(R Z668 u69 69),Z2330,(R (R Z7479 u55 55) u119 119),(R Z668 u69 69)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2785 u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1457 96),Z3424,(R u96 Z1457 96),(R u96 Z1457 96)⟩⟩,⟨⟨(R Z352 u69 69),Z1974,(R (R Z6992 u34 34) u98 98),(R Z352 u69 69)⟩,⟨Z883,(R u112 Z2431 112),(R (R Z7592 u34 34) u98 98),Z883⟩,⟨(R u85 Z1177 85),(R (R Z3023 u51 51) u57 57),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u96 Z1548 96),Z3540,(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1645 96),Z3706,(R u65 Z118 65)⟩,⟨Z554,(R u112 Z2074 112),(R (R Z7131 u34 34) u98 98),Z554⟩,⟨(R Z984 u81 81),(R u113 Z2549 113),(R (R (R (R Z7759 u34 34) u55 55) u98 98) u119 119),(R Z984 u81 81)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R Z3155 u117 117),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z192,Z1828,Z3878,Z192⟩,⟨(R Z640 u9 9),(R Z2241 u105 105),(R (R Z7373 u55 55) u119 119),(R Z640 u9 9)⟩,⟨Z1024,Z2677,Z1024,Z1024⟩,⟨(R Z1407 u89 89),Z3321,(R Z1407 u89 89),(R Z1407 u89 89)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1920 u69 69) u117 117),(R (R Z6880 u55 55) u119 119),(R Z295 u69 69)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z2343 u105 105),(R (R Z7497 u55 55) u119 119),(R (R Z695 u16 16) u46 46)⟩,⟨(R u85 Z1124 85),(R (R Z2891 u119 119) u128 128),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u85 Z1500 85),Z3446,(R u85 Z1500 85),(R u85 Z1500 85)⟩⟩,⟨⟨Z382,Z2004,(R (R (R (R Z6997 u34 34) u55 55) u98 98) u119 119),Z382⟩,⟨Z921,(R u112 Z2436 112),(R (R Z7608 u55 55) u119 119),Z921⟩,⟨Z1191,Z3035,Z1191,Z1191⟩,⟨(R u96 Z1559 96),Z3560,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12694 ok12694)
