import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34172 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3506545) (lf 111061815083046) (lf 1335435)) (node (lf 4228243499) (lf 7527046286976412385308) (lf 4228243499) (lf 4228243499)) (node (lf 114363102478478) (lf 882794047180668942) (lf 114363102478478) (lf 114363102478478)) (node (lf 139104664330421) (lf 909804095509184524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 1134996726496591896) (lf 134153707094086) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9371927866530652176424) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 17247322148) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140459) (lf 8707773007988211138574) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 50031738740763) (lf 927837191689322542) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 9372062981116543303732) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 1157559257807093828) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 107756703219734) (lf 3293453) (lf 3293453))) (node (node (lf 160532187676709) (lf 1117009266760155220) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044949476048404616) (lf 9298239996915272777818) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1941613) (lf 7748380183268449107976) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 135250265948186) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624369291) (lf 3391869) (lf 9224281855247157641254) (lf 13624369291)) (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 9933168660) (lf 14027432081) (lf 14027432081)) (node (lf 113039213253971786519593014) (lf 8707809035685718540300) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 221207) (lf 774708756708950046) (lf 135255500439656) (lf 221207)) (node (lf 1531963) (lf 8855364991469339918380) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 11140382753) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 9002704743684521541652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 8855355991966666555450) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 1157552661676752978) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 135247849406486) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 1135043456478969976) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768011) (lf 1157502079175065608) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399416012) (lf 8707745983091911983112) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260747) (lf 9076897047244492931098) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112710479126669) (lf 810737552788455440) (lf 16509747242) (lf 112710479126669)) (node (lf 1482805) (lf 8043591150937750011934) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 141300398063638) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440295481) (lf 7305604285601620901902) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 116558702772373) (lf 878297596123529256) (lf 9224317903835385970762) (lf 116558702772373)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 141300532297770) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 9224119715764967358484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870935) (lf 1144021519950659638) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521466949) (lf 8855365009061525962828) (lf 178126521466949) (lf 178126521466949)) (node (lf 843847) (lf 76974940848136) (lf 843847) (lf 843847)) (node (lf 3162407) (lf 945866977925742614) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034123400) (lf 7600842263873569800208) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 1157506477490077708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584177088205996078) (lf 9224011624975863758860) (lf 13503584177088205996078) (lf 13503584177088205996078)) (node (lf 3375457) (lf 13153894436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 113809185431691) (lf 756694357796782104) (lf 1126015363751493674) (lf 113809185431691)) (node (lf 65424633159703) (lf 8855419026968287068190) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 909815645750247450) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854496202495295672) (lf 891790796242894862) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 9371909855430677545006) (lf 16980091053) (lf 16980091053)) (node (lf 137453652033690) (lf 14093918290) (lf 137453652033690) (lf 137453652033690)) (node (lf 3219847) (lf 7748542319452104507412) (lf 3219847) (lf 3219847))) (node (node (lf 855771900802187406) (lf 1080976071694614604) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15637995717) (lf 9298140911126400680014) (lf 15637995717) (lf 15637995717)) (node (lf 136355549880488) (lf 81372987424776) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375413) (lf 9224119719063502241818) (lf 3375413) (lf 3375413))) (node (node (lf 90673421238059478307651596) (lf 7527046284777389129752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 1157552656979132428) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 747674506507878412) (lf 7986896979) (lf 7986896979)) (node (lf 3309929) (lf 1107994367903711268) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 22541666230281) (lf 3252619) (lf 134151559610406) (lf 22541666230281)) (node (lf 105015105872015) (lf 9371765730346996776988) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1157540562485264398) (lf 5436465229) (lf 5436465229)) (node (lf 136355885252788) (lf 108861046964236) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 114908697059469) (lf 783715955829489692) (lf 127556905664586) (lf 114908697059469)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 111061479538724) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067032763) (lf 9224416950041839468558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120407194837147) (lf 981880387217866798) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 1157540566243360838) (lf 6375989279) (lf 6375989279)) (node (lf 3293455) (lf 91262283989014) (lf 3293455) (lf 3293455))) (node (node (lf 56628003282983) (lf 1080981569252753494) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1044909887320309768) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 8560181047596826542106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 9076743931454231822374) (lf 42333143965709)) (node (lf 7583703081) (lf 9372062967922403770396) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1157536164841340948) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 666610812995141646) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3557007381) (lf 918823944785068062) (lf 137454792163436) (lf 3557007381)) (node (lf 11585104751533025091610) (lf 9371900847131911159852) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 1157533967026012198) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 882786895388770324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 837769597188259894) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515697) (lf 9298086856935755857978) (lf 1515697) (lf 1515697)) (node (lf 942183) (lf 1157554862176436328) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 13556596758) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128457) (lf 1144052856904466556) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058123378647646346) (lf 747686057956655112) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399170220) (lf 8707773004689676255240) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3457357) (lf 882796790993436708) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918820095555379338) (lf 927831143100301328) (lf 1098986069003108394) (lf 918820095555379338)) (node (lf 11363716799950966136852) (lf 9297996769550045495326) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 141303082745878) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 9529753614) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 918826693899681832) (lf 9224416987425234813010) (lf 5838675991)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 141303082745898) (lf 67626072694859) (lf 67626072694859)) (node (lf 140754603163838) (lf 1062930883167993876) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 52231030431771) (lf 963872585778118714) (lf 52231030431771) (lf 52231030431771)) (node (lf 14295867589) (lf 9150566957436944203852) (lf 14295867589) (lf 14295867589)) (node (lf 6912794663) (lf 9076428662987640897544) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 84665214205978) (lf 3326247) (lf 3326247))) (node (node (lf 1342130966160048171) (lf 8855364976076177129488) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 114912724082829) (lf 88520081571852) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194665) (lf 81373255860236) (lf 7584194665) (lf 7584194665)) (node (lf 3490145) (lf 15570108452) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113810124955787) (lf 878297595049787416) (lf 108864805060676) (lf 113810124955787)) (node (lf 104465954168998) (lf 9298239963929923944478) (lf 104465954168998) (lf 104465954168998)) (node (lf 119311307415701) (lf 1157552657918656538) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827377979451) (lf 107761669537806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454292) (lf 954857689941966892) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228341807) (lf 9298239972726016966702) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 16375881844) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 84664811470870) (lf 3416479) (lf 3416479))) (node (node (lf 270365) (lf 954876381639639118) (lf 270365) (lf 270365)) (node (lf 15638143175) (lf 9372026966613175435342) (lf 15638143175) (lf 15638143175)) (node (lf 7315742795) (lf 9126985736) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 1044919782924959770) (lf 3359031) (lf 3359031))) (node (node (lf 103365905588364) (lf 8043618169236979400728) (lf 103365905588364) (lf 103365905588364)) (node (lf 43435743043599) (lf 1157562552583929868) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159669) (lf 909804095509135372) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309933) (lf 1108000964973576228) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 11342585993) (lf 3449251) (lf 7748515307749944885286) (lf 11342585993)) (node (lf 104465417232526) (lf 7822338307344378200092) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448785) (lf 1157560353694859278) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511271) (lf 129751768203276) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 114908697043081) (lf 927831143905607708) (lf 137452510462026) (lf 114908697043081)) (node (lf 16711622839) (lf 9371765739143089799212) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 141302814277668) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663447770) (lf 747678904554274836) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 120407194820747) (lf 1144009973803499566) (lf 120407194820747) (lf 120407194820747)) (node (lf 499745) (lf 9371873831031705026614) (lf 499745) (lf 499745)) (node (lf 761945) (lf 1157560357452955718) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 1044926379994693654) (lf 3440913) (lf 3440913))) (node (node (lf 1324114369164197927) (lf 1080983770423492698) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1486246157188956235) (lf 9372081032898448162936) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13429788191944845393964) (lf 108860778528776) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162439) (lf 8560235090792355086362) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1207006484530069517) (lf 3441023) (lf 9076861025044543668262) (lf 1207006484530069517)) (node (lf 11879702673) (lf 7527046288075924013086) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 1157554856539291668) (lf 6107603027) (lf 6107603027)) (node (lf 139654621749430) (lf 9529638926) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 46731190542357) (lf 963877533244899358) (lf 8707773038774536716358) (lf 46731190542357)) (node (lf 137451705696443) (lf 9371927868729675431980) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1157552658723962918) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975724) (lf 1062930883167944724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 954863187500105782) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 1925283) (lf 1157559260491448428) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 16375513110) (lf 3473695) (lf 3473695))) (node (node (lf 101716168335497) (lf 9371648630159615164432) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 1157536164036034568) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584145487) (lf 9076842994153359736840) (lf 7584145487) (lf 7584145487)) (node (lf 3293523) (lf 344100) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1171471) (lf 981874338628845584) (lf 945866977925742634) (lf 1171471)) (node (lf 134153036562613) (lf 9298077834343338311710) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045637) (lf 84664811528218) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 1098956382188896270) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691241495) (lf 963862690173468712) (lf 9224471044914414518380) (lf 3691241495)) (node (lf 12685107381) (lf 9371864819434403758126) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 13154656324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056893) (lf 108861583835156) (lf 1056893) (lf 1056893))) (node (node (lf 86440483642843358226989070) (lf 1116994973108994106) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 179226167328839) (lf 9372026965513663807564) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 6124958618387998687240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 1062934181702828058) (lf 3162411) (lf 3162411))) (node (node (lf 26941055131685) (lf 9372062961325334003728) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 10805673996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011597586640) (lf 9395421196) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3195235) (lf 16778215460) (lf 3195235) (lf 3195235)))) (node (node (node (lf 927828394321764490) (lf 878304192119652376) (lf 129755526299716) (lf 927828394321764490)) (node (lf 1107989974287311014) (lf 7600842277067709333544) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 972894631594852500) (lf 1107970179386490906) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827243696219) (lf 127552879132686) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 2080612379) (lf 1080958479508570156) (lf 2080612379) (lf 2080612379)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 17249026170) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 945840589646282774) (lf 3547567) (lf 3547567))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 14027366537) (lf 9371927890719907987540) (lf 14027366537) (lf 14027366537)) (node (lf 876587) (lf 1125974681820774408) (lf 876587) (lf 876587)) (node (lf 3440955) (lf 1125984577425588250) (lf 3440955) (lf 3440955))) (node (node (lf 129754989961356) (lf 9372026936926361485336) (lf 129754989961356) (lf 129754989961356)) (node (lf 5302181903) (lf 88520215789582) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 1125976880844144652) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260783) (lf 1126035154961088548) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 10403029131) (lf 3219847) (lf 8560181054193896308774) (lf 10403029131)) (node (lf 3288719405) (lf 9371873816738053865500) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 1157516373631746068) (lf 16174948559) (lf 16174948559)) (node (lf 69826975260759) (lf 7453376395475658784780) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7674638256168252833928) (lf 1116982328255512604) (lf 135254024044626) (lf 7674638256168252833928)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 135254427492562) (lf 137449758998564) (lf 135254427492562) (lf 135254427492562)) (node (lf 1135045110511911098) (lf 1098959680723664916) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 981871590655615114) (lf 927840490224205876) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564857) (lf 9372026953419035902006) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1157554860163170378) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 344086) (lf 3408153) (lf 3408153))) (node (node (lf 100067236438178) (lf 1117024659922944112) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813212455051) (lf 141300800765985) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 129751499767816) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342663) (lf 8707908122574102265882) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293049483) (lf 734173610343907344) (lf 14093533226) (lf 95118293049483)) (node (lf 16174686381) (lf 9297933719155262193694) (lf 16174686381) (lf 16174686381)) (node (lf 7718232147) (lf 17247322134) (lf 7718232147) (lf 7718232147)) (node (lf 2039929) (lf 1062927584632946702) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 1116982328389730334) (lf 9224317901636362715206) (lf 117108525703317)) (node (lf 137451705688218) (lf 9372062976718496792620) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 1157562554328760358) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 7231871355800711905300) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228684) (lf 1080963977066709046) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630403) (lf 9372026955618059157562) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1157562559563251828) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 1098986069003108374) (lf 3195173) (lf 3195173))) (node (node (lf 828759099802173576) (lf 9371702673355143708688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59929625469003) (lf 1157559253780561928) (lf 59929625469003) (lf 59929625469003)) (node (lf 7583948847) (lf 7305550241306580729868) (lf 7583948847) (lf 7583948847)) (node (lf 3359067) (lf 129749620178980) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43433863667727) (lf 1134996725959720976) (lf 1107996566926999594) (lf 43433863667727)) (node (lf 1098981675520925844) (lf 9371873817837565493278) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762974726248130400518164) (lf 10805788698) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641238713) (lf 7748380186566983991310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253401) (lf 1134999476013858856) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9150512897748741242926) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 13557047370) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 129752305074196) (lf 2105597) (lf 2105597))) (node (node (lf 105014032031887) (lf 954875282128011340) (lf 105014032031887) (lf 105014032031887)) (node (lf 14430101703) (lf 9150548944137946316878) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 8559928836122088685576) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 7453232287984164061210) (lf 3309867) (lf 3309867))) (node (node (lf 59926403964965) (lf 9371648634557661675544) (lf 59926403964965) (lf 59926403964965)) (node (lf 936861435992506508) (lf 1157533965281181708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986913395) (lf 1107962482066112524) (lf 7986913395) (lf 7986913395)) (node (lf 3342691) (lf 909835981346619428) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9346855575561) (lf 963859940656201752) (lf 111063962566726) (lf 9346855575561)) (node (lf 3825655849) (lf 9297996775047603634216) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 1157562553523453978) (lf 65426915254355) (lf 65426915254355)) (node (lf 114248139091603013227069530) (lf 137448483930126) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 6107144219) (lf 810743601377476654) (lf 6107144219) (lf 6107144219)) (node (lf 12819325111) (lf 9298113875234985246772) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 1157540566109143108) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1125984577425457174) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 963886879429279828) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077577) (lf 9298239994716249522262) (lf 15638077577) (lf 15638077577)) (node (lf 16846266603) (lf 9127100424) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 115459056353306) (lf 3375425) (lf 3375425))) (node (node (lf 3288719403) (lf 6862900449926877265948) (lf 3288719403) (lf 3288719403)) (node (lf 114912858267791) (lf 88520215838734) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724918087124272185396) (lf 9076545758776975998988) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3408241) (lf 945847186716180518) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 1597579) (lf 3178869) (lf 115459861659686) (lf 1597579)) (node (lf 3154468879) (lf 9371720694350722990108) (lf 3154468879) (lf 3154468879)) (node (lf 114363102445710) (lf 1157532865903755278) (lf 114363102445710) (lf 114363102445710)) (node (lf 138555110105300) (lf 945832893065019404) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 82209907429036952849055752) (lf 1144003925751349272) (lf 135253218738246) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 9372026945722454507560) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 2105380) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140443) (lf 8707809036785230168078) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 6107389979) (lf 6107389979)) (node (lf 12819292319) (lf 9372080995515052818484) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1157560357318737988) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 108856349065238) (lf 3326221) (lf 3326221))) (node (node (lf 1315079681447624741) (lf 1135023665269669972) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874094915720) (lf 9372026973210245202010) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68727060930637) (lf 9002758780282980319240) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 137449289236506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 909811796654784651) (lf 3416479) (lf 8560235097389424853030) (lf 909811796654784651)) (node (lf 3288702993) (lf 9298140883638609985564) (lf 3288702993) (lf 3288702993)) (node (lf 1974481) (lf 17248190484) (lf 1974481) (lf 1974481)) (node (lf 113038991888536552793096246) (lf 9076842996352382992396) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 679959) (lf 783715955963707422) (lf 137454523727976) (lf 679959)) (node (lf 34638576050203) (lf 9298086849239174463532) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901719) (lf 11141128230) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 9224065672569438814228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 1116991674574110772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9298077849736501100602) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 1157554860700041298) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 137447141097494) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 1144050655733727352) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 725157614459142152) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399415980) (lf 9002902895471056437256) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293515) (lf 9224470999834437779482) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552868493) (lf 819744752043212816) (lf 16778215466) (lf 112711552868493)) (node (lf 64325524299813) (lf 8043600158137004769310) (lf 64325524299813) (lf 64325524299813)) (node (lf 117661972979906) (lf 141300532297750) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528305946681) (lf 7453178238191565750286) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 116560313385109) (lf 810740302842593320) (lf 9076843030437243453514) (lf 116560313385109)) (node (lf 8389107771) (lf 7600896323561772761134) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 141300800765994) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578889919) (lf 9932455956) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52228882915351) (lf 918836589504331834) (lf 52228882915351) (lf 52228882915351)) (node (lf 21743894597) (lf 9298086866831360507980) (lf 21743894597) (lf 21743894597)) (node (lf 843815) (lf 7453115184498247565320) (lf 843815) (lf 843815)) (node (lf 3211559) (lf 1062960569982205974) (lf 3211559) (lf 3211559))) (node (node (lf 1044936280432255112) (lf 9371729694952907980816) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 100344827939109294114897932) (lf 141296639590412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521123394619293742) (lf 666609713080860684) (lf 13503521123394619293742) (lf 13503521123394619293742)) (node (lf 3408225) (lf 13288128548) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96217938927759) (lf 774708756306296856) (lf 1108013059601661994) (lf 96217938927759)) (node (lf 11437512784544570728470) (lf 9150566932148176764958) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 117112149942421) (lf 1157536165243994138) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 909805195020812302) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 837764099630121004) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 8855419035764380090414) (lf 16980091037) (lf 16980091037)) (node (lf 137453651968154) (lf 17248698450) (lf 137453651968154) (lf 137453651968154)) (node (lf 3252619) (lf 9003056024455457079316) (lf 3252619) (lf 3252619))) (node (node (lf 104464343359630) (lf 1117004868713644108) (lf 104464343359630) (lf 104464343359630)) (node (lf 13356277897) (lf 9371927887421373104206) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 10335109146) (lf 3391797) (lf 3391797))) (node (node (lf 90673421238059478307602444) (lf 9371720692151699734552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 1157554856002420748) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 9395535884) (lf 8255332435) (lf 8255332435)) (node (lf 3342697) (lf 1062960569982205988) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 145138219352073) (lf 3277175) (lf 135251071254566) (lf 145138219352073)) (node (lf 855780697969049742) (lf 8043618171436002656284) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 1157552657113350158) (lf 7583965263) (lf 7583965263)) (node (lf 138554908508340) (lf 111060070252556) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 129755928952906) (lf 114908697059465)) (node (lf 12416639157) (lf 9297942734051098345516) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 141300800765988) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578791643) (lf 9224434964440348983310) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102814874558603) (lf 1080959579020197934) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325151) (lf 7896134305132256542774) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1157552660871446598) (lf 8523603999) (lf 8523603999)) (node (lf 3326223) (lf 11140382742) (lf 3326223) (lf 3326223))) (node (node (lf 10847144912193109426215) (lf 1117010366271782998) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 1107960283043020808) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227973) (lf 8707755000186771390490) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 9224317884044176670758) (lf 42334217707533)) (node (lf 7583703057) (lf 9372080982320913285148) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 945837291111456788) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 81373390077966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704491029) (lf 927831144039825438) (lf 135256305746036) (lf 5704491029)) (node (lf 138001394393243) (lf 9371909854331165917228) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 909818394999078950) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 891794094777729044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 918834390481076278) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9371873833230728282170) (lf 1515681) (lf 1515681)) (node (lf 942187) (lf 1157559260223012968) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 14093533206) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 7526956208386795044880) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478159274122) (lf 1157516372826439688) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523751531) (lf 8707809033486695284744) (lf 8523751531) (lf 8523751531)) (node (lf 3490125) (lf 891803990382395428) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918828891648401546) (lf 927848735286345744) (lf 1126007667169984554) (lf 918828891648401546)) (node (lf 134702591025301) (lf 9371783745845017919518) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 141303619682326) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 891790796242845710) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 30238650343447) (lf 927833893154439208) (lf 9224435001823744327762) (lf 30238650343447)) (node (lf 4094009373) (lf 7600977388355065577518) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 141303619682346) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754603131070) (lf 1098959680723828756) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 34636696838159) (lf 981886984287633466) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924366530) (lf 9298140910026889052236) (lf 116561924366530) (lf 116561924366530)) (node (lf 1908841) (lf 9224002615577585745928) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 10335059994) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966965354539) (lf 9371873810140984098832) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130305886871749) (lf 141296639705100) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194641) (lf 8707529812508821061644) (lf 7584194641) (lf 7584194641)) (node (lf 3514795) (lf 15838576676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 113811198697611) (lf 810737553325326360) (lf 111063828348996) (lf 113811198697611)) (node (lf 1107989974287311014) (lf 9372026940224896368670) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771093) (lf 1157554856941944858) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727732068443) (lf 108861181181966) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 972878685320454280) (lf 963864889196724268) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 9372026949020989390894) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 17248977012) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 747682203089190934) (lf 3449251) (lf 3449251))) (node (node (lf 270361) (lf 963883580894396494) (lf 270361) (lf 270361)) (node (lf 14564253833) (lf 9372062995410194464846) (lf 14564253833) (lf 14564253833)) (node (lf 7315742763) (lf 909801896485765128) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 1062934181702877210) (lf 3424567) (lf 3424567))) (node (node (lf 129754989985965) (lf 7822338305145354944536) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989323) (lf 141296773808142) (lf 6375989323) (lf 6375989323)) (node (lf 68727329415253) (lf 945832893064970252) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342701) (lf 1108013059601661988) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 11342651529) (lf 3506553) (lf 9002893904764476096550) (lf 11342651529)) (node (lf 855780697969049742) (lf 8043699236229295472668) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 1157562552718147598) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 134149814779916) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6493974569610265067656) (lf 927848736091652124) (lf 127557442535506) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 7527109346167288709164) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 141303082745892) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663447738) (lf 9932292116) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 120409073901723) (lf 819754099167117364) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 9371900852629469298742) (lf 401441) (lf 401441)) (node (lf 761937) (lf 1157562556476244038) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 1098969576328445974) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 1117012567442522202) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246157188972619) (lf 88520082333708) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057873069) (lf 111059801817096) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 8707809043382299934746) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1207006484530167821) (lf 3539327) (lf 13153894442) (lf 1207006484530167821)) (node (lf 16174686383) (lf 7600833264370896437278) (lf 16174686383) (lf 16174686383)) (node (lf 7718215763) (lf 1098959680723755028) (lf 7718215763) (lf 7718215763)) (node (lf 1144050661371592886) (lf 891790796242731022) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801155093) (lf 981874339568369694) (lf 9076707920249398837318) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 9150666019036560490540) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 1157554857747251238) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975676) (lf 1098959680723779604) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186389) (lf 963870386754863158) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 1597603) (lf 1157560360003092588) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 16509747222) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160359) (lf 6346391609265000529936) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458688581) (lf 1157540562082611208) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584145455) (lf 639588115316588556) (lf 7584145455) (lf 7584145455)) (node (lf 3391829) (lf 108856349114404) (lf 3391829) (lf 3391829)))) (node (node (node (lf 25840603766799) (lf 981891930814890000) (lf 1044946171204288554) (lf 25840603766799)) (node (lf 1098981675520925844) (lf 8043708244528061857822) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135043605) (lf 88521021145114) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 91268994875406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838725143) (lf 981877088682983464) (lf 5838725143) (lf 5838725143)) (node (lf 12685107373) (lf 7822347324439237607470) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 17248583748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056889) (lf 111060607123476) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798358) (lf 1135009371618508858) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179227241070663) (lf 9298276018015710412876) (lf 179227241070663) (lf 179227241070663)) (node (lf 1621361844068098150) (lf 78074452492296) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195179) (lf 1107970178647621658) (lf 3195179) (lf 3195179))) (node (node (lf 59926672416811) (lf 9372080975723843518480) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 17248124940) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153054011597390000) (lf 891789696731103244) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3228003) (lf 945863679390810148) (lf 3228003) (lf 3228003)))) (node (node (node (lf 927837190414786698) (lf 918823944382414872) (lf 134153572876356) (lf 927837190414786698)) (node (lf 135252682399910) (lf 9371729708147047514152) (lf 135252682399910) (lf 135252682399910)) (node (lf 1098997070630109332) (lf 1157560354500165658) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69827243696187) (lf 129751902421006) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 32437673631771) (lf 1116987276527599660) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1157533969039278148) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 1044919782924828694) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 1135020366734786638) (lf 1319065) (lf 1319065)) (node (lf 15638143173) (lf 9372026969911710318676) (lf 15638143173) (lf 15638143173)) (node (lf 8255266891) (lf 693629112224530440) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 107762474844186) (lf 3473723) (lf 3473723))) (node (node (lf 1062952877965025420) (lf 9372062965723380514840) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 141296773922830) (lf 6375989263) (lf 6375989263)) (node (lf 66528305913909) (lf 747674506776330252) (lf 66528305913909) (lf 66528305913909)) (node (lf 3285391) (lf 11140415526) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13624254603) (lf 3244411) (lf 9076689888258703278118) (lf 13624254603)) (node (lf 3288719401) (lf 9371900838335818137628) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 141297176625172) (lf 14027448465) (lf 14027448465)) (node (lf 69826975260727) (lf 8707754992490189996044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 188437) (lf 1134996726765027356) (lf 137453047332946) (lf 188437)) (node (lf 16711622825) (lf 9150503889449974857772) (lf 16711622825) (lf 16711622825)) (node (lf 135254427492550) (lf 141304022384676) (lf 135254427492550) (lf 135254427492550)) (node (lf 1144052309766652090) (lf 693635708891643924) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 981886983952629915) (lf 954862087988478004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 9372062982216054931510) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1157559258209747018) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 108856349114390) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 1135039058432458864) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 141302814277665) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091565) (lf 134149546344456) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162443) (lf 9224416956638909235226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112710479093899) (lf 756694357259911184) (lf 15570108458) (lf 112710479093899)) (node (lf 11879653521) (lf 9371720695450234617886) (lf 11879653521) (lf 11879653521)) (node (lf 7718264915) (lf 270358) (lf 7718264915) (lf 7718264915)) (node (lf 66528440393833) (lf 1107963581577740302) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117110136316053) (lf 1144003926154002462) (lf 9224434995226674561094) (lf 117110136316053)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 2040025) (lf 1318954) (lf 2040025) (lf 2040025)) (node (lf 8523833463) (lf 7748380189865518874644) (lf 8523833463) (lf 8523833463))) (node (node (lf 846764701413179532) (lf 1116992774085738550) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1126035157578367094) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1098987168514752534) (lf 3227941) (lf 3227941))) (node (node (lf 1044936280432255142) (lf 7527046280379342618640) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 59928551710733) (lf 1157560353292206088) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523669583) (lf 7453124193896525578252) (lf 8523669583) (lf 8523669583)) (node (lf 3391835) (lf 134148203560996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1215997190170869775) (lf 1144003925214478352) (lf 1126010965704917034) (lf 1215997190170869775)) (node (lf 1499191) (lf 8043735266125826129950) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 10335821850) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641107641) (lf 8560036925811680657422) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13745439023113) (lf 1144006675268616232) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 9298086850338686091310) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 17248632906) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 134150351650836) (lf 2105593) (lf 2105593))) (node (node (lf 855771900802187406) (lf 963882481382768716) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117661570228418) (lf 9298122896727891165262) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803241) (lf 666607513118081032) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 7748380193164053757978) (lf 3326251) (lf 3326251))) (node (node (lf 59927477723179) (lf 8043492068447412797464) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062963875027697804) (lf 1157536164304470028) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8255348851) (lf 693631311247785996) (lf 8255348851) (lf 8255348851)) (node (lf 3178857) (lf 945864778902454308) (lf 3178857) (lf 3178857)))) (node (node (node (lf 44531361882121) (lf 981891931351760920) (lf 115462009143366) (lf 44531361882121)) (node (lf 3825655833) (lf 9371783751342576058408) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 91270269943844) (lf 48934106587159) (lf 48934106587159)) (node (lf 114248139091603013227069498) (lf 8707745986390446866446) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 50031738724379) (lf 819750800632234030) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 9371909858729212428340) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 1157552660737228868) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 91262015537174) (lf 3326217) (lf 3326217))) (node (node (lf 1315079681447624741) (lf 981901277938794580) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15638143113) (lf 9372026971011221946454) (lf 15638143113) (lf 15638143113)) (node (lf 15906726091) (lf 1107960283042971656) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 127553684439066) (lf 3408193) (lf 3408193))) (node (node (lf 34637770743847) (lf 7526983236581629083676) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 141296773971982) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 9395585036) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441009) (lf 1062940778772643878) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 13020446858) (lf 3277173) (lf 127554489745446) (lf 13020446858)) (node (lf 3154436111) (lf 7600842270470639566876) (lf 3154436111) (lf 3154436111)) (node (lf 113813011087502) (lf 1157533965415399438) (lf 113813011087502) (lf 113813011087502)) (node (lf 138555110105268) (lf 1125976880844193804) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 137452242026566) (lf 79724190736521)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 141300398063652) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140411) (lf 8707908115977032499214) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 87421711769739) (lf 954858789453594670) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325175) (lf 8043618185729653817398) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1157562556342026308) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 127550328438806) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 981902377450422358) (lf 1368103) (lf 1368103)) (node (lf 1044953874766020744) (lf 9298276025712291807322) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 68727060930605) (lf 9076545756577952743432) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 9076680874462378754074) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3441021) (lf 8707809049979369701414) (lf 1155085)) (node (lf 7583703085) (lf 9371927859933582409756) (lf 7583703085) (lf 7583703085)) (node (lf 1712273) (lf 882786895388745748) (lf 1712273) (lf 1712273)) (node (lf 113039213249465437307715638) (lf 9076861010750892507148) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 679963) (lf 810737553727979550) (lf 134156257230956) (lf 679963)) (node (lf 67624193450011) (lf 9371873825534146887724) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 17248337958) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 747678904554389524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 1135006073083625524) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 140751985574048) (lf 1098993765584617505) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440925) (lf 13153894422) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 1144050657881211000) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 1157506477221642248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080994218401956012) (lf 9224263824355973709832) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342667) (lf 9224480007033692536858) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552966797) (lf 837759150552727568) (lf 945863679390810154) (lf 112711552966797)) (node (lf 64324987297813) (lf 9371765731446508404766) (lf 64324987297813) (lf 64324987297813)) (node (lf 119860996235458) (lf 111061479538710) (lf 119860996235458) (lf 119860996235458)) (node (lf 113643749955258445950943288) (lf 747675606019506190) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 116560313417877) (lf 819747502097350696) (lf 9076861044835752968266) (lf 116560313417877)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 141301337702442) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754603163894) (lf 882786895388819476) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 34636696870927) (lf 927843788759089210) (lf 34636696870927) (lf 34636696870927)) (node (lf 21743960133) (lf 9371873843126332932172) (lf 21743960133) (lf 21743960133)) (node (lf 7986798663) (lf 7748263089678137262088) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 1098993765584617494) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 9371765723749927010320) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1157509776025010188) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584173789402480686) (lf 6124985642184786214924) (lf 13503584173789402480686) (lf 13503584173789402480686)) (node (lf 3440993) (lf 13556596772) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113810124972175) (lf 878296495538143256) (lf 1108015258624950314) (lf 113810124972175)) (node (lf 135802102669479) (lf 9298140884738121613342) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 945844442769276954) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827377979507) (lf 1062927584633110542) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 119307280490633) (lf 918828892922937388) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 9371927869829187059758) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 17248878696) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3318163) (lf 9076897043945958047764) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1135019267223158860) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 9150666037728258162766) (lf 15638077639) (lf 15638077639)) (node (lf 893035) (lf 74769206788104) (lf 893035) (lf 893035)) (node (lf 3424565) (lf 891797393312661530) (lf 3424565) (lf 3424565))) (node (node (lf 130304007577741) (lf 7600842268271616311320) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104534087) (lf 1157559254048997388) (lf 52232104534087) (lf 52232104534087)) (node (lf 2007157) (lf 882782497342259212) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 1062964968028782628) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 145138219417609) (lf 3408249) (lf 137450094542886) (lf 145138219417609)) (node (lf 104465417232550) (lf 9297996768450533867548) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465169) (lf 1157554856136638478) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 115458116829196) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 134153975529546) (lf 114910844559503)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 141301337702436) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 693635708220522516) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603019) (lf 1116988376039227438) (lf 120407060603019) (lf 120407060603019)) (node (lf 516153) (lf 8855364996966898057270) (lf 516153) (lf 516153)) (node (lf 778333) (lf 1157554859894734918) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 891803990382395414) (lf 3375377) (lf 3375377))) (node (node (lf 1324114368627277863) (lf 1135024764781297750) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12175328519692063703115) (lf 9372063014101892137072) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13429788193594314407980) (lf 1125974681820938248) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293509) (lf 9224263834251578359834) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 9003056034351061729318) (lf 42334217805837)) (node (lf 11879702701) (lf 8043537107742221467678) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1157540562887917588) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 747675606019391502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704687637) (lf 954852741804097566) (lf 137455329034356) (lf 5704687637)) (node (lf 138001528610971) (lf 8855419034664868462636) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 1157536166049300518) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 945837291111481364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 194621209395302) (lf 1157560359734657128) (lf 194621209395302) (lf 194621209395302)) (node (lf 3408159) (lf 15570108438) (lf 3408159) (lf 3408159))) (node (node (lf 97318121824393) (lf 9371630615761105649680) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 88519813185544) (lf 1679437) (lf 1679437)) (node (lf 7584178223) (lf 9002956938666584981512) (lf 7584178223) (lf 7584178223)) (node (lf 3227987) (lf 1044926379994693668) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918828892453707914) (lf 954852740864573456) (lf 1062958370958917674) (lf 918828892453707914)) (node (lf 134702859460757) (lf 8043699237328807100446) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 141303753916438) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 1044913185855143950) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47830836387863) (lf 927848736896958504) (lf 9224480037820018114642) (lf 47830836387863)) (node (lf 8389107757) (lf 8855355985369596788782) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 141303753916458) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 1125981278890704916) (lf 2105473) (lf 2105473))) (node (node (lf 52228882882575) (lf 981891933633462330) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 9150666036628746534988) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 639585915353808904) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506473) (lf 891797393312612378) (lf 3506473) (lf 3506473))) (node (node (lf 1342130966965370923) (lf 9371900831738748370960) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 112713566560397) (lf 88520081621004) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 9002677717688710758412) (lf 7584161841) (lf 7584161841)) (node (lf 3539297) (lf 16375513124) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113811198828687) (lf 819744752580083736) (lf 115461874925636) (lf 113811198828687)) (node (lf 135252682408119) (lf 9372062969021915398174) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470204565) (lf 1157559254988521498) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732068411) (lf 111060204470286) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 7969822190145161560200) (lf 981879287706239020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341883) (lf 9372062977818008420398) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 17248993398) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 84665214124054) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 981897979403911246) (lf 270353) (lf 270353)) (node (lf 15637995657) (lf 9372081009808703979598) (lf 15637995657) (lf 15637995657)) (node (lf 1007723) (lf 1062924286098063368) (lf 1007723) (lf 1007723)) (node (lf 3359035) (lf 1098962979258712090) (lf 3359035) (lf 3359035))) (node (node (lf 129754184654988) (lf 9371873814539030609944) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232104534031) (lf 725164211931660302) (lf 52232104534031) (lf 52232104534031)) (node (lf 64329148440629) (lf 1044912086343516172) (lf 64329148440629) (lf 64329148440629)) (node (lf 3211631) (lf 1108015258624950308) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 92369178460297) (lf 3539321) (lf 7453376409769309945894) (lf 92369178460297)) (node (lf 104465350049934) (lf 8855355975473992138780) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448525) (lf 81366276644884) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 135249326424076) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 954852741669879836) (lf 129756465823826) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 141303619682340) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144052860663316666) (lf 882786895388655636) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073868939) (lf 837768497676632116) (lf 120409073868939) (lf 120409073868939)) (node (lf 96718788214909369626001440) (lf 9371909859828724056118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 1157540566511796298) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 1107976775717404694) (lf 3490065) (lf 3490065))) (node (node (lf 95668787273890) (lf 1135026963804553306) (lf 95668787273890) (lf 95668787273890)) (node (lf 120410416455883) (lf 141296773898254) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639757) (lf 115457848393736) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227975) (lf 9076743924857162055706) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95117487743115) (lf 734170311808974864) (lf 13288128554) (lf 95117487743115)) (node (lf 11879686313) (lf 8043555122140730982430) (lf 11879686313) (lf 11879686313)) (node (lf 63228026216531) (lf 1157559254585868308) (lf 63228026216531) (lf 63228026216531)) (node (lf 136356019486902) (lf 909805195020648462) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 8560235114981610897478) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 9372026947921477763116) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777877) (lf 1157559255793827878) (lf 1777877) (lf 1777877)) (node (lf 1153060609606910140) (lf 747678904822841364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15705063586) (lf 1157562559026380908) (lf 15705063586) (lf 15705063586)) (node (lf 3522847) (lf 16778215446) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402121) (lf 7526983229984559317008) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 1157552656710696968) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523751503) (lf 639588115719241740) (lf 8523751503) (lf 8523751503)) (node (lf 3424597) (lf 111055640805412) (lf 3424597) (lf 3424597)))) (node (node (node (lf 43432789811215) (lf 1080953530431176720) (lf 1062960569982205994) (lf 43432789811215)) (node (lf 134152768102548) (lf 8855364983772758523934) (lf 134152768102548) (lf 134152768102548)) (node (lf 102762089264516544363790356) (lf 141297579278362) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775325369) (lf 7305658328797149446158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 1080956280485314600) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 8043708253324154880046) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 17248600134) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 115458653700116) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798350) (lf 1144016570873266234) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179227241136199) (lf 9372081008709192351820) (lf 179227241136199) (lf 179227241136199)) (node (lf 1621357445551800360) (lf 7305550239107557474312) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3244331) (lf 747682203357724698) (lf 3244331) (lf 3244331))) (node (node (lf 33538124898341) (lf 7526974227183351070744) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886822541) (lf 882794047046451212) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011328954544) (lf 1044912086343401484) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3260771) (lf 1062957271447273508) (lf 3260771) (lf 3260771)))) (node (node (node (lf 927837191354310794) (lf 927831143637172248) (lf 135253084520516) (lf 927837191354310794)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 1098997070629994644) (lf 1125984577425514522) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827243499579) (lf 134149948997646) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 1135001675037114412) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1157536168062566468) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 1062934181702746134) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 1135020368882270286) (lf 1319057) (lf 1319057)) (node (lf 14564237449) (lf 9372062998708729348180) (lf 14564237449) (lf 14564237449)) (node (lf 8255266859) (lf 84671522357256) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 108861986488346) (lf 3506491) (lf 3506491))) (node (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 747686058359308302) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 91268860657676) (lf 68727329169461) (lf 68727329169461)) (node (lf 3309935) (lf 882796790993469478) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 10403045515) (lf 3277179) (lf 7748542329347709157414) (lf 10403045515)) (node (lf 3288719377) (lf 9371909845535072895004) (lf 3288719377) (lf 3288719377)) (node (lf 1712333) (lf 9932382228) (lf 1712333) (lf 1712333)) (node (lf 65428660084791) (lf 9224263826554996965388) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221205) (lf 1144003926019784732) (lf 129757942218856) (lf 221205)) (node (lf 16711622809) (lf 9298077842039919706156) (lf 16711622809) (lf 16711622809)) (node (lf 135254360342726) (lf 91270269976614) (lf 135254360342726) (lf 135254360342726)) (node (lf 2072701) (lf 6125012668180596998164) (lf 2072701) (lf 2072701))) (node (node (lf 981886983818403978) (lf 963869287243235380) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564833) (lf 9372080996614564446262) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 1157560357721391178) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 115454224187414) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663461) (lf 1144046257687216240) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221707) (lf 141303082745889) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 135249057988616) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195211) (lf 9076861018447473901594) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112711552835723) (lf 774708755769425936) (lf 15838576682) (lf 112711552835723)) (node (lf 16174686377) (lf 7600842271570151194654) (lf 16174686377) (lf 16174686377)) (node (lf 12470512453668972429395) (lf 1318934) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528440393817) (lf 6125012664882062114830) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117110136348821) (lf 774711505823563816) (lf 8560235117180634153034) (lf 117110136348821)) (node (lf 4094124085) (lf 7600869301964008489006) (lf 4094124085) (lf 4094124085)) (node (lf 1777817) (lf 2105386) (lf 1777817) (lf 1777817)) (node (lf 8523800671) (lf 8560036929110215540756) (lf 8523800671) (lf 8523800671))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 9372062984415078187066) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1157562559697469558) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1107994367903711254) (lf 3309861) (lf 3309861))) (node (node (lf 1044931881915957384) (lf 8855211853688846254096) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928551661581) (lf 1157562552315494408) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523669551) (lf 8559928838321111941132) (lf 8523669551) (lf 8523669551)) (node (lf 3539291) (lf 135247849406500) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1216014783430656015) (lf 734172511369134104) (lf 1062964968028782634) (lf 1216014783430656015)) (node (lf 65424767508519) (lf 9371900839435329765406) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 17248239642) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 9529802766) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210772) (lf 783720904101576748) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 9371873826633658515502) (lf 16980091061) (lf 16980091061)) (node (lf 137453652033738) (lf 14093533217) (lf 137453652033738) (lf 137453652033738)) (node (lf 2105585) (lf 135249863294996) (lf 2105585) (lf 2105585))) (node (node (lf 87971601793166) (lf 981896879892283468) (lf 87971601793166) (lf 87971601793166)) (node (lf 14027382981) (lf 9371909873022863589454) (lf 14027382981) (lf 14027382981)) (node (lf 16175145129) (lf 666607514057605128) (lf 16175145129) (lf 16175145129)) (node (lf 3391789) (lf 8560036932408750424090) (lf 3391789) (lf 3391789))) (node (node (lf 59926403964941) (lf 9371657641756916432920) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 945844441829752844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679251) (lf 84671790792716) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 1062958370958917668) (lf 3211625) (lf 3211625)))) (node (node (node (lf 82208726765350394861289480) (lf 1080953530968047640) (lf 127556637229126) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 9371873823335123632168) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 141298384551972) (lf 48934106488855) (lf 48934106488855)) (node (lf 114248065300118170422165562) (lf 8707754993589701623822) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3959676955) (lf 837765199141748782) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 9371927873127721943092) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 1157554859760517188) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 2818867222) (lf 3178765) (lf 3178765))) (node (node (lf 160531650773029) (lf 981901280086278228) (lf 160531650773029) (lf 160531650773029)) (node (lf 1044953874766020804) (lf 9372062999808240975958) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16846250187) (lf 747672307753074696) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 129752707727386) (lf 3440961) (lf 3440961))) (node (node (lf 25841409253391) (lf 8043492070646436053020) (lf 25841409253391) (lf 25841409253391)) (node (lf 114363102478534) (lf 9529729038) (lf 114363102478534) (lf 114363102478534)) (node (lf 139104933028021) (lf 882782497342308364) (lf 139104933028021) (lf 139104933028021)) (node (lf 3457393) (lf 107763280150566) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 1122313) (lf 3211639) (lf 129753513033766) (lf 1122313)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1157536164438687758) (lf 1712209) (lf 1712209)) (node (lf 1135043461982617780) (lf 107761535320076) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316511015053) (lf 774708756574732316) (lf 115462277578826) (lf 97316511015053)) (node (lf 8120639529) (lf 7600842279266732589100) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 141300532297764) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067163867) (lf 9076842997451894620174) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 102815008792731) (lf 963865988708352046) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 9371783759039157452854) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 1157536168196784198) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 135247849357334) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766004360) (lf 9372063002007264231514) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129722466349) (lf 9127149576) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 7748524308352129875994) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 9002956955159259398182) (lf 24740957921293)) (node (lf 3288670225) (lf 9372026939125384740892) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 1157533965818052628) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 6124985643284297842702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1220629) (lf 819744752982736926) (lf 135255768875116) (lf 1220629)) (node (lf 67623924883483) (lf 9298113870836938735660) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 1157532867514368038) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 9932406804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 1144013272338382900) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 8855364999165921312826) (lf 2105533) (lf 2105533)) (node (lf 876647) (lf 1157560358258262098) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 13288128534) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 1144052854756982908) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 141296371154952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930401964) (lf 7748542312855034740744) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391821) (lf 11140382756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 774704907479523466) (lf 918823943845543952) (lf 1062957271447273514) (lf 774704907479523466)) (node (lf 11363464596172608667668) (lf 8043618172535514284062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119861130453186) (lf 141302814277654) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445950812216) (lf 78068144439310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080579607) (lf 837761900606865448) (lf 9224434997425697816650) (lf 2080579607)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 141302814277674) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118619838) (lf 945837291111530516) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 52228882915343) (lf 954865386523361338) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521466949) (lf 8855419052257054507084) (lf 178126521466949) (lf 178126521466949)) (node (lf 7986798631) (lf 8707493781512778776584) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 1108013059601661974) (lf 3309863) (lf 3309863))) (node (node (lf 10994736881380318609451) (lf 8043618164838932889616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 130306155323595) (lf 76968230133772) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 666609713483513868) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 14093533220) (lf 3473761) (lf 3473761)))) (node (node (node (lf 96217938911371) (lf 783715955561054232) (lf 1126029657402867754) (lf 96217938911371)) (node (lf 135802505322663) (lf 9371927861033094037534) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 1157540563290570778) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979483) (lf 1125977980355821582) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119309428007049) (lf 927836092177694764) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341815) (lf 9150666020136072118318) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 17248911468) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 9224470996535902896148) (lf 3350935) (lf 3350935))) (node (node (lf 270367) (lf 1144026466477916236) (lf 270367) (lf 270367)) (node (lf 14027382921) (lf 9298239990318203011150) (lf 14027382921) (lf 14027382921)) (node (lf 8255283307) (lf 747672307484508168) (lf 8255283307) (lf 8255283307)) (node (lf 3506485) (lf 945840589646413850) (lf 3506485) (lf 3506485))) (node (node (lf 130304812884109) (lf 9371765728147973521432) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214727) (lf 1157560353560641548) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867123) (lf 891789696731217932) (lf 68727597867123) (lf 68727597867123)) (node (lf 3244397) (lf 1098993765584617508) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 10268844169) (lf 3424633) (lf 7305793449980110340134) (lf 10268844169)) (node (lf 96768768655502) (lf 9371783744745506291740) (lf 96768768655502) (lf 96768768655502)) (node (lf 7583965261) (lf 1157559254183215118) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511283) (lf 127552744914956) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 97316510998665) (lf 918823944650850332) (lf 135253487173706) (lf 97316510998665)) (node (lf 12416639129) (lf 7822230229749414133804) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 127550328438817) (lf 135804250415315) (lf 135804250415315)) (node (lf 138004481663163) (lf 81366276554772) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 120409073885339) (lf 1135002774548742190) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 9150512902146787754038) (lf 499769) (lf 499769)) (node (lf 778329) (lf 1157559257941311558) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 945847186716147734) (lf 3408145) (lf 3408145))) (node (node (lf 1324114369164148775) (lf 1144031964036055126) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1486246156383649867) (lf 9372081028500401651824) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13429734148749316948012) (lf 107761266884616) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342661) (lf 9224281848650087874586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1206988891270283277) (lf 3383707) (lf 9076843010646034153510) (lf 1206988891270283277)) (node (lf 11879702697) (lf 6862963501421172195358) (lf 11879702697) (lf 11879702697)) (node (lf 63228026200147) (lf 1157552657516003348) (lf 63228026200147) (lf 63228026200147)) (node (lf 139654621749462) (lf 78068144324622) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 29139004497941) (lf 963859941058854942) (lf 137455463252086) (lf 29139004497941)) (node (lf 104466222637210) (lf 9298140892434703007788) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777879) (lf 1044926383820439590) (lf 1777879) (lf 1777879)) (node (lf 139105067180221) (lf 1044916484390027284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736230924) (lf 927848737836482614) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 1925315) (lf 1157562558757945448) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 15838576662) (lf 3440927) (lf 3440927))) (node (node (lf 128104984289447) (lf 5829873768000938803216) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 909815644542287880) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751527) (lf 9224317867551502254088) (lf 8523751527) (lf 8523751527)) (node (lf 3277139) (lf 1107976775717404708) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918828892453732493) (lf 963859940119330832) (lf 1126008766681628714) (lf 918828892453732493)) (node (lf 103366442524820) (lf 8855355976573503766558) (lf 103366442524820) (lf 103366442524820)) (node (lf 64327135158293) (lf 141304022384662) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 1062927584633061390) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 47832447000599) (lf 954855490918711336) (lf 9076861061328427384936) (lf 47832447000599)) (node (lf 8389107741) (lf 9298077843139431333934) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 141304022384682) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 107762072190996) (lf 1056895) (lf 1056895))) (node (node (lf 52231030431767) (lf 1080966176089964602) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468229559387799623) (lf 9298239989218691383372) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 62129454243881) (lf 639585916293333000) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522857) (lf 945840589646364698) (lf 3522857) (lf 3522857))) (node (node (lf 1417261) (lf 9372026932528314974224) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 141296639754252) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279994892218925104) (lf 9076464693983683182604) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162467) (lf 16509747236) (lf 3162467) (lf 3162467)))) (node (node (node (lf 783713206245908618) (lf 837759151089598488) (lf 127556503011396) (lf 783713206245908618)) (node (lf 135252279746726) (lf 9372080983420424912926) (lf 135252279746726) (lf 135252279746726)) (node (lf 1098997070630109380) (lf 1107970178647597082) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731871803) (lf 115458251046926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1269787) (lf 981891932693938220) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 16778535034) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 10334978070) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 1080977171206242382) (lf 1319071) (lf 1319071)) (node (lf 15638077637) (lf 9371909876321398472788) (lf 15638077637) (lf 15638077637)) (node (lf 876619) (lf 1107960283042856968) (lf 876619) (lf 876619)) (node (lf 3391803) (lf 1107970178647670810) (lf 3391803) (lf 3391803))) (node (node (lf 1062952877965025420) (lf 9371900836136794882072) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214671) (lf 1157509776159227918) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867093) (lf 1062926485121433612) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244399) (lf 1126029657402867748) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 9597722763) (lf 3187075) (lf 7748524314949199642662) (lf 9597722763)) (node (lf 1450033) (lf 9298077833243826683932) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 747686058761961492) (lf 1712335) (lf 1712335)) (node (lf 66528440148023) (lf 137448349712396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 963859940924637212) (lf 134154512400466) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 7600977387255553949740) (lf 16711622837) (lf 16711622837)) (node (lf 118761685926086) (lf 141303753916452) (lf 118761685926086) (lf 118761685926086)) (node (lf 9372081034554964132026) (lf 945837291111366676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 837756402579759242) (lf 918833290969448500) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564861) (lf 9371927874227233570870) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 1157552661139882058) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 1125991174495322134) (lf 3522833) (lf 3522833))) (node (node (lf 100066833784994) (lf 1144034163059310682) (lf 100066833784994) (lf 100066833784994)) (node (lf 129206509478091) (lf 141300532297761) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307900154029) (lf 127552476479496) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293511) (lf 9224317877447106904090) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112709673787531) (lf 734172510832263184) (lf 13556596778) (lf 112709673787531)) (node (lf 11879686289) (lf 8855211861385427648542) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 17247272982) (lf 6107619411) (lf 6107619411)) (node (lf 139654554370230) (lf 945833992576483342) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 99516339658901) (lf 1080953531370700830) (lf 8707809067571555745862) (lf 99516339658901)) (node (lf 137451571470490) (lf 9298276000423524368428) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 1157560355305472038) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609204256956) (lf 91269397528596) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846764701413228692) (lf 981884785264377910) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1614019) (lf 9298239979323086733370) (lf 1614019) (lf 1614019)) (node (lf 860263) (lf 1157560360539963508) (lf 860263) (lf 860263)) (node (lf 3178789) (lf 945863679390810134) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 8043492064049366286352) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 1157554855733985288) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751471) (lf 78074720927756) (lf 8523751471) (lf 8523751471)) (node (lf 3490133) (lf 127550328487972) (lf 3490133) (lf 3490133)))) (node (node (node (lf 43433863553039) (lf 1116982327450206224) (lf 1098989367538040874) (lf 43433863553039)) (node (lf 134153036538004) (lf 9298086841542593069086) (lf 134153036538004) (lf 134153036538004)) (node (lf 102762974726248130400632852) (lf 10335035418) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238745) (lf 7453232281387094294542) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447049751) (lf 1116985077504344104) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 8855364992568851546158) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 13557309514) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 127553281785876) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550765582) (lf 927853684363739212) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468229559387799623) (lf 8043744299713359953998) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1621361843598311464) (lf 7453124191697502322696) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3260715) (lf 91269800181786) (lf 3260715) (lf 3260715))) (node (node (lf 24741897609229) (lf 8043483061248158040088) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 1157532865769537548) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445818463007429755056) (lf 1062926485121318924) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3309923) (lf 1098986069003108388) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1187857) (lf 954852741401444376) (lf 137452107808836) (lf 1187857)) (node (lf 3825655861) (lf 8043618178033072422952) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1125984577896005658) (lf 1761367) (lf 1761367)) (node (lf 67627683373115) (lf 135249460641806) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 3959660571) (lf 1144008874291871788) (lf 3959660571) (lf 3959660571)) (node (lf 8523341855) (lf 9371873829932193398836) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 945863679390810145) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 1098962979258581014) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 1144027565989544014) (lf 1368227) (lf 1368227)) (node (lf 15637979273) (lf 9372081013107238862932) (lf 15637979273) (lf 15637979273)) (node (lf 7181262891) (lf 74769609555976) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 111061009776666) (lf 3350935) (lf 3350935))) (node (node (lf 26941189349391) (lf 6346391615862070296604) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1157516373229092878) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681396) (lf 8707610877302113878028) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3342703) (lf 909818389160345638) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 13624270987) (lf 3375485) (lf 8707773021182350671910) (lf 13624270987)) (node (lf 7583703087) (lf 8855419025868775440412) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 10805739540) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 8707773006888699510796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 679957) (lf 756694358199435294) (lf 134155988795496) (lf 679957)) (node (lf 9150418326558640242840) (lf 9371864818334892130348) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 141298384584742) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 84672327663636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981886983952621706) (lf 981883685752750132) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105535) (lf 8043699252721969889338) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 1157562556744679498) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 134148203560982) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174565) (lf 1144046259834699888) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243915) (lf 141303619682337) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104127393965) (lf 137448081276936) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 9224434971037418749978) (lf 3244363) (lf 3244363)))) (node (node (node (lf 95118293082253) (lf 783715955024183312) (lf 16375513130) (lf 95118293082253)) (node (lf 16174686353) (lf 8043564129339985739806) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 2105366) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440295513) (lf 84671925010446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 98966516727957) (lf 783718705078321192) (lf 8707809069770579001418) (lf 98966516727957)) (node (lf 4094124077) (lf 7896026214343152943150) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 141300398063658) (lf 16711884953) (lf 16711884953)) (node (lf 8523800639) (lf 9002758786880050085908) (lf 8523800639) (lf 8523800639))) (node (node (lf 17044242358287) (lf 1144014371850010678) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 974951) (lf 630578716099051528) (lf 974951) (lf 974951)) (node (lf 3326245) (lf 1126008766681628694) (lf 3326245) (lf 3326245))) (node (node (lf 1044936279962468488) (lf 9371720687753653223440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 1157503178955145228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523472943) (lf 8707502790911056789516) (lf 8523472943) (lf 8523472943)) (node (lf 3318163) (lf 137447141097508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1216014783430770703) (lf 734173610880778264) (lf 1098993765584617514) (lf 1216014783430770703)) (node (lf 65425170161703) (lf 8043744273325080887326) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 1157533966220705818) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302006923448) (lf 882783596853936142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210760) (lf 810742501865848876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 9150548926545760272430) (lf 12684992669) (lf 12684992669)) (node (lf 120410617757850) (lf 14094180434) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 137448886583316) (lf 3187075) (lf 3187075))) (node (node (lf 104464343359642) (lf 981896882039767116) (lf 104464343359642) (lf 104464343359642)) (node (lf 14564253893) (lf 8855419053356566134862) (lf 14564253893) (lf 14564253893)) (node (lf 16712016041) (lf 6124985639985762959368) (lf 16712016041) (lf 16712016041)) (node (lf 3506477) (lf 9076545766473557393434) (lf 3506477) (lf 3506477))) (node (node (lf 59926403915789) (lf 6641602569237720039448) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027648652) (lf 1157540562351046668) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8255365235) (lf 8707556834106585333772) (lf 8255365235) (lf 8255365235)) (node (lf 3228009) (lf 1098987168514752548) (lf 3228009) (lf 3228009)))) (node (node (node (lf 82209907429036952849072140) (lf 1116982327987077144) (lf 129755660517446) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 9298140890235679752232) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 10804871204) (lf 65427317907539) (lf 65427317907539)) (node (lf 114248139087094465260372026) (lf 8560199055398266290190) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 6107160603) (lf 918829992434565166) (lf 6107160603) (lf 6107160603)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 1098986069003108385) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 294934) (lf 3244301) (lf 3244301))) (node (node (lf 160532187643941) (lf 1080980469741125716) (lf 160532187643941) (lf 160532187643941)) (node (lf 972891882010476680) (lf 9372081014206750490710) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 137454793089226) (lf 91268592222216) (lf 137454793089226) (lf 137454793089226)) (node (lf 3473729) (lf 134150754304026) (lf 3473729) (lf 3473729))) (node (node (lf 3154468903) (lf 9371657643955939688476) (lf 3154468903) (lf 3154468903)) (node (lf 936862535504150670) (lf 9530515470) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 891789696731267084) (lf 136905641074869) (lf 136905641074869)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p34172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481c90487fb0dd6203c5ce8af1162617bc253864a95e31b5c36d8b1b160e2edc5ce8d2906da0ddc36e8b19240e48243fd86eb0e9633f4686844915e2128c25589e7002629d40d58549241b0d54905c345240b441c3c84b9d850e0a2453a801313cd2bc65838bb71a520db41bb86d70dba2c6490392090ff61bac407871b173a1b6c58d86d9163a1b3428e864b0c9217942f8920508ea2bc406f80bb13cd482658386d70dba2c6436685210b9e103c205841316122c444e283df010a100a903c229045629d400889c4a40b183458386d70a3a34a41b68d0d0936122c58a5203960e1b5c36e8b190db22c741a48b090b062edc1bb8d28a40303bc58386d70db62c6c36e8b190db22c7436685210a3a0ccc19380a708ea04dc2f28a090c9647cc091880f0b0a160c3758a9116121c441ef8043138a47fe11591fd8826020a8fdc4cf1a2947e611584130b9d47de16486a8a3eb2824022813aa3e70b3c27c864b0d5247c640691ef904620828f6c4ab01d2279a8f5d0e9039547a629083330662010c04c51e7868e1e3c39f8180a3c71cf48f0c7bf0f192c1e58386d7127e250429a51db90222092680c3490c052c1e193832d160e1b6c36c91e1049e181258bc5e504a52c1e05385810dae1b6c58d86d9163a1b3458b8b0715e217c416482831a02165c58484f50d521d9641286eb0eca0922680c6d70db62c6c36c8b1d162e2c1c57885f10c0a18c42bc85630dba16a41d683d51a012c5e2bd86dd0db61b642908331064e07a42d483d9162e32562368602962f476c64a4b078db61b641968327160e180c1284b078af215ec36c86d7163a0c9c18f80bd1412478c15a84e3160e2c5c8f2c0fb0cde31e28edc6d70db62c6c36c8b1d065a0c9c8ed51e38dae24fc4a091cca3c31b5c36d8b1b0db22c74196832704b22bc42f88cea9a0334dc6808d390bbe14fc8efc3430f0f14b43c391dd902e1f3a8edc5f104a22bc28ecccc917c6075c64951d78a3a0ccc19680e8992b332c5f286d706620c9c64a81e903ae2a428eaccc903fe32ca8e9c3e71a25474600e811ea39f348c0518c48a39b00640025119876e44628e5c3b703ae01e44dd46f5902e1bd28e4c6d90dae471e34884d92271471600e8004a38709140c051c18dae14928dfc10d027146f636984a309f614628ddc3150c9246e68ca877c86b70ce41ad51a9883a46a28dbc31f02c146d60858004a367006402551b18a321b0441687c0a35f05c429251ad867a125a8d5c44309bd435e194831921ad46a61a4837ea33b12d42394bd7866e105c8ce8525072a12d41a54bd597aa2f5c19a51a786920f622ebc6dd0bad1dee3bd8314a34b172429b85c2a33b105c8ce8524a3470e541ed51a182ee06e28cfc72905521bbc3ba519d86be0ffa8cdc3390009466600c8046a32f1bc43e651958dd6203a8c9c5190e46208c3e1475d90461d728c8c171008a04e23e4c6ef0f9214627f4cfe1090a3fa20f1c2cd09ea16240f183c30ebe1eae3e587aa905b20bc416476390461d8a8c7c3150ec6208c3bd518d8976197a8c5c5790b4d46262368250a30f157c3305185846a0b640f44c999932326c19a518382e645cc28e8334a30320443b2415b82de056a8bfc5790a6945f665e8cbb0669327664e8c9f066945ee17c82aea2f302fc8bc80c4a2d70cdc8b55179897245ca8bbd115039545d60b984bd01d545ce0b980ea8e0b1c1440c879c8e8714b43a1818ca2e3017c24087948e0f017c3a2848190121c1a23dc48108f614623b6c82f0ed945be4118722a2db0c543fe87ff0efd45ae2318444a2d3202440d51678ea21f9640b87e4a2cb44541c851638dba1b6436b8b6d0b6e2d9a567c6d915162b3a8b0c1ff040a2fea3cbd14d06a51d563df87968dc71b8c3aa515f83ea07328aec1fd03991d6e89887408dcf1b9c3ad515b8eb60d0c373878ea2b315dc8abc393222a07328aad11106a51d263738748a2a71d241ab86e70f31454640c8704a29f152436e86db0ac2066c1a9818d229b1e5c3df8746a23b4474296479f90121e7a8a5c5650a591cfe373873ea2930cec1e6834aa28f07648a2c181228744c43a84b0d8b7e16dc58647b18f7e1ec23d7c7f30f5d45060ff81c8a27f14b43a1c74310321f4289ec205032144ee1f38d10a273317489bc0a1187d44d636d86d7065a0c7c1348630a26711843015131902e1cda897c6db0db20cb41938605224a093a896c8170df944ae2b491298dca0e42893d0e50f3d449636d86d908ca180a891c01700e5448630f8aeca23f185c5b5511d8fae44063d1839295171b7436c91011515446e193831f055d44661c89117a2120d0a88ac7590f471efc3d146e58f4614b437287d6a2270d5c888c7930f39443e1da910d8722442e1a391098f36441e40b8786a20b1b6c36b84930c5d440e00b808500e5440636e86d90b0e16245744a8b9516160c54446e18ea61b843a1818ca1ff09840c750fd83be0eec0918032a1f714c429790f9802e001287bc3b5068d43d6296835721e71f443c9c8190f251d563aa81caa1cf14b487381cca1e320243aa50ef8dc643b63e9852ca1d7161c2c48b80a1b7436c874c52d21cf1d54872c8090fa5438e3a990e190321d0a86fcce30bba33aa86ec1ff0ae2073286dc1ff039943660ff8190a1af05dc10550d586620cb40c981baa1a7148428e835906f9) (ReplayFast.packedGroup 6 0x1bf45c3811114da14241fe8b6a8223044400246fd8db61b5c4d1852109fa13fc5b58a6d07fe01a4002445589e2029c36d86d70d9a1bf45c384df09c610a433184550d4e476c3da46fd8db61b5c199831f09fe057c53640618816104c5b589d107fe018400246df89e2029c36d86d70d9a14743e186e90f66208422a86a70852198c26e8b870856125c5be43e58db61b5c4d18327059e0b0c1668a29167a2ae48da91908623112450483d507960cfc1d684f1014e1b6c36c86cd0bde129c22c87b30f6a1ba437587c3104a1aa43518311059e0b3430186cd1a1e346c5f2857307ca0e3c3cd86df0dfa00ca1f2c3e307ca1462504c449141232d619b834a9413320c36c86dd0b52112436d86d70a42168429785310af60ff465a85ef0bea2dac5808a09240233cc1f38cf494131b7436d85210a3a15848c2837f1412030401c8004996b148428e8d0f1996346c1f3837d06fe47d465a81ff229d4856324860d09354806290851d067e0df2649c0e114ea04ba403c819100d320e8fe8a9f0dba1b6436b8465190614bc4cf89a90b42160c8e74c838892481c64986dd0db20cc4193920102ee48542d489e7039e090405d81e9000a00d400a819b1905485690a8a9ea4034804911814f08ca2a7c36e86d90a421474914849919da486c67385a10af62c4487d840106b548a636d86d70c61489600c91b6a4470cb418f8268a40311942249207153e1b7436d86d90a4214741be86050ac209040cd92010dba1b642d481cf1905486e36e86db0dae486a90ac465240325045a891ce99272a7c91186dd0db615849128c9319fa25045a8c6dd0db21b5c5a89215171d324e198819b153e1b6c36c86d70a420ccc3028603242209042248941168a02649008c9317c605ec016802b13614806198832703e62d44900522782fe0904302522583361b7436d86d90b52279c0e782410c061124641cc8319a605ee0bd91e3a3c60d12911c5210a3a0e1a910cd33243f340c1da8d1ca43b1b6c36c80b9016e181a90dd2190b062e3430b8b7aa4331b6c36c86d71722185c5bf5217817a180a90ac5871575484e57785b916d9480636c86d70dba2e3c290833306620c9c04c81f313a62aec015858717c52d4636e86d70b06162455a4a9f8dba1b6436b8b5116aa2a44900858512822a7a908c6db0db247f405e8604a413148428e837ea40f11b48fe52019522339a8c4c32d064e462412751f58dba1b6c0da8560a3db2a4436b86d916aa1b745a88331064e07cc54f858519cd47a63788716a24f00245da4d31827e302a5ced0f30a592d1629083330662013c0268017012d2c6e29083330662004404c4b198a5a449c1c74a9195222c42589c079238a303a588c6d90dba2c262d48b0786620c9c0f44ad18686478c0be4a918db21b7436b8b510a420cc418f85a10af643ec108840115a216e45a24a758e46208c38c4a458dda1ff2504c6dd0db6004c2b049e78db61b6430249c5806a00124a0c331064e07aa3a7c6f10e9d053e36b89411612053c003852106660cc44f38099141227124f3cb110dae1b7458c86d9163a25045848583160e0ccc00c8017236e31ac6068a45027e31224a0cb070dae24fc4a08521173a1b5c36e8b1913ce29d40a780070db22c7428e832d1626161454891e9138a00249084b138db21b5c58e86db16362c4c2f78b0723fa34c24f3c9e7160e47b4698852123fa0d248fa83dea3fb1b6c36c8602a3eb2c1c290834907ae006c58851ed960e1b5c36d8b1b0db22c7449f89410a4217bc5898b9d86922e724f3cb070dae24fc4a0852113ce2e761eb83df162b006c0024b118dae24fc4a0800493cf1b5c36e8b190db22c742c28a912426053c00386db16361b3428e8333065a0c9c19f8349162617bc25384f11622152c325880d0dd21ecc22c80a701da279c05891f49623053c0038af186620cb40e1414f8dae1b6c58d86dd16320cc41968af10a96154453a81c30dae1b7458c86db16362bc42a88a750a962c1c36c8b1d0d9a481c5ce80130022279c4e2816b0956104c0a78b0909ea160c504802501061c3c38887130dd21bac37687a70e361f1c1e183c101be146419f83eb1622434c58a8633091234ca504c6d70dba2c6436c8b1d0b062c1c198832717c600ac8f6414f8dae1b7458c86db16362bc42a88a750022271400989e7173a481c583893f128214841998327029e0f6c8fe92011522009c5048139240700840025201960e0cc419381f2a3fb1b6436b8b1d160e1b7458c8331064e2f8c2c291ed83e62a420a7c6d70dba2c6420986db163612ac0b5893f12820094041870f0e221c4c37486eb0dda1c8c38d877f0f8e037c0a78a09007600120a7c6d90dae2c743668333063e13e41678519025a0c540a780ef02be2912578cb070dae1b6c58d86dd16321b6458e85210a3a0ccc1968af10b0a160c5488b092426482490183df004a010c02289c5141205b411584f9059e47f438786e90e4604b409780a723da4802909c6d70db62c6c28e832d05122e74908d17313cd483e01e8004a4131b5c36d8b1b16261b6458e85ef2412180c5dc52098dae1b6c58d8b13094e1b6458e85ef0d9a192c40786eb0e221b7458c8af10b062c242c28a91160e0cc4193920703e647f60128043138a05b48fe4af1960e1b5c36d8b1b0dba2c6436c8b1d0d9a2edc694836d06ee)) (q (ReplayFast.packedGroup 6 0xf6c5b48a9e94eb318c1dd8bc494d705a453a49a594121ecc36c86d70dba2e3c16784f902d228a436685210a3a0ccc198832d064e03a44d280a702561ca437788290d52160457d46eb8f661b6436b86dd171e0b3c27c86db171a1b3428e8333065a0c7c2f784a716ea03bc0af8a6b01ea2e0c27184df0cc610a435288250dd61ed45b7845696eb1b5c36d86dd171a129c36c8b8f0bde1ecc16784f902d228a436685210a3a0ccc1968b7113e203a4053812b0e4a1ca437586ef0f6a20a422c86a9067e0f6454f8c83077a2f925b8c4a702d20a240588a7581c229d409547b38dae1b743d98021133a267c0024b3983d2168a3fec327063e0ac2189c58106251ece36e86d90dae0ccc18f815f14d61ecc5c180f50ffa31e42be86908ffb1b6436b86dd171e0c9c18f86630cde0acc59c47b38db21b5c36e8b8f059e13e40b48a290d9a148428e8333065a28245b889f101d2029c4d2812b18da1ca464186ef10521aa43fe87b296e31c6436b86dd063e0ccc0af80c714d52c2616784f90d4a47c43234a0981421c623fec2cf09f21b342f28ab90ff91c6636b86dd14520cc4193871903d22ad238cc6d90dae1b745c784f902d21c643748723065a1b3436d8b8d10422dc42c086fd15fe0c9c16786a90bca09640538721161228a44ce899f0a420ccc19881cf004e273c504809496e328a45e18c490dae1b745148327066207cc55a81df186d2c2651486dd0dae0cc41938a9f161207cc55a8b51005a2f8a584c6d90dba28a45844b6f814e02c407489f096d328a436e86d706620c9c01681ef15692c062c0852106620c9c0108afb83de0f6c5a88a9e9413001436c86d70dba2e3c16784f914521b342908327063e007400f83db0b02168c353857909c60ad450447198dae1b740b48a290db62e34290833306621c644068afb15fe2c044f884ab0512037c06e8007014e02644e7800915061b34198832d064e09640e185e50a96192a580c6d70dba2bec57f86db0db21474199832d01d2269405d860318952bee36b86db0dba2e3438c8afb13e2475c36c86d70dba2e3c36d8b8d0be20904514899d133e312c3038c8315fb11b43de800495f70a0c0b484ab015e037257bc16b19252ae636d86d922651df618a80df0efa1c6e408871a95231df418a4a6d8666005c9124a298dba1b5c4ce899f000a287600c913894132ce43378b8293e746e418a49ef82d60384041871b10221c424e6cb73017a2bfa3dbc6ef0f6d269636c86d70dba2e3c36d8b8d0bde17c45b980bb15fd1da641787688ffb138433186a48f8f464c09647bd8dba1b5c290833306620c9c1ec839d003e00841cc8b83012a04e48db8b69139e289c535805501ea2fba3d9c58107bd1ea6144864701c21cae40986ed8f961c7a22acca903fe3302189c5210a3a0c4c1bf43bf803e0012189c5210a3a0c4c1c2434b9a160f9c68b4313866e018436e86db0db21b5c290851d0626268c5ba91a908c62a7c2d085790af60ff426e8b6b170e0e2c6838d1f1a2a13341f88c63238a301a189c54b00c21b7436b86cd0a4214741998331065a11541898a9107aa46a404c8b7316de2734209822b0b9e1fec375880f077e1bb4144834a8ddb1b3428e9214877f1b5c28e832d09560d2e8b989ee8627152c19f83370dba1b6c36c852106620c9c1d685a90696168423185790af60ff42b084dd0f660efc37487f9062607a427a80a70dae1b3428e802507861ea43768727104e1bf4390849715f602f450e4721859e04ba189c52107fa1b7436b86cd06262e5c5cc85cf07ce2da222ac0610a960cfc19b86dd0db61b64290851d06660cc439091a908c62a7c2d485a109ea14c42bc857b07fa158426e87b3077e1ba43e187f908aa271404c445589461b7436b86cd08aa140428c816d0626173c4e7445596c6272c0b68454877f1ecc27a86d70d9a1e9c41086fd0e560f0c1df80250716461457b47b38dba1b5c207840916d11cae36e86d717062bf42079185004a0f0a390c477066e029c36e86d90dae1b34290833306622dcc1a583cb07aa02644e6816d082608ac2e787f90ffa1ba437687230f8e11545b8844309ba137c2bc869301de043c50d84f9059e04aa37ec5f123ed115627591bc80c301842f7844923fa33aa188c551224d044638d88110f89018608886db0dae26944d18061141213c4053831114520b3c002845514da4824053852106660c7c00386fd02be00841ec44558db61b5c29083330662482400386fd07b2008422a8399003e2fbc5b5809500aa274237ec6d70db61b745c68025007a00dc0978ab913a21c9c112841301061bce37687128dbf1bc43de445581de1b6c36b8333073a007c5c391b701ea29b2188c6db0dae26944d1852106660c9c002803b07b2008409c41118db61b5c0b4816b145227cc90e80b7173e17d4580406194121b6c36b852106660cc41ea831100c205ac0b689f313a2003c04c40618db61b5c18889a3066e112450483d5079613c405385210a3a0ccc196832700c2143c25084a916fa27cc89c80ef092e45cc0078445000a274408891bf022a00745368a29167a0ffc17582cf02562dac39080550de61cac0aa43e5905e1caa030c6db0dae0c444d186dd171a28241e5833f066e13c4366852107ca1b7c22a80610a3111565048337067e0f2c18883e508aa1b6c36b89a30a42) (ReplayFast.packedGroup 6 0x1ffc3e6871d0a32122406f47bd80c2104c11586d90dae1b6c5c884ab02d2203c40988110f961c4438f808301c200a40588b5506922dda23dc6d90dae1b6c5c8864513ea12ac1b18007157205a409485e500c21b3428e8c2f1a42192c058880f10262ddc40887cb06921f1438f8b5501be103c27b847b092e2dfa322c363000e2ae40b485e50db21b5c36d8b9100c21b34007801313a62a1411584130aa2348468587210c8a203c301881106921c445aa802901051c8636c86d70a3a1834241849516fd1ba61368820825344bc36c86d7135217943908c83240e1ef43748025014e269c0029211003629b401b8a2b09be29bc4e98129171118ce58e8633073120861cc8b1c8e431c8464186d90dae269c4d4852123fa11b41ec80050e471b6436b8333064e0c7c00f839d00420abc0b08139167e280c515472199061b6436b89a71352483a094c061082608ac0b686d90dae148427680f50252318c39188230e1e01fc1f7805108022db2377c1d919211aa627c87210de21aa2374c0a700c21b6436b86cd01de00640988005134e227447b81690b0a1ca2033c6db0db22c1c0338c83192a1ef2035c6dd0db21ba454f4067960e0c9c199813b00ce01ac3de86db0db2180c8c4860480d70ccc196851d01d20c9c09d86dd0db21b5c2908331153e16a45a88c3118922f8c377806b06c602645db80db135901ae5a88d2318621b5c28e847119fa113450d802d1551019e583913900ce1b7436c8333063e2ae43de8a9f0b522d445f18cfd076e346426b811900d6058a3dec52107b20f7c2bd89b087331b6436b921907322dfa394c4f9059e1aa409586f190521bae3e587288733033c626407b80f62894507810113fd01ee4108a4b01ea2cd2035c3390db61b6429083fb074a0eac2bd860306920f7a034cc5d19e20a9c65e40678bca1b5c1998331064e0c7c03d81390732007c4e881ef055e281c34b806900d61bac03386f1144a283c4ff810118b91bc6193833103de0c7c1578a070d2e280c4f88ab90f7901ae193831f055e018436b806b0b722caa035c327066604e44dc86d700c2317407d85b916c501a6193831f055e007c503869700a21b6436b806900d61bac3788a2b13fe2894507866f1413040463c46978db21b5c34b4a078db21b5c27185790d251bc6193831f055e160450181690db21b5c3668b3f166a292c27c82cf0d5213fc17980f510560554378873494071b5c4108c5c93e31b5c59a8a4b01ea318c63384c918f127461cc801f064e0ccc03d81390dba1b6c36c85210c0627348d385a8939b007c290833306620f6c54f871916a2026468c8be3076e0d8c67e49b980c21b5c2dc8a1893631b7436c85a287330c9c199807b02721b7436c852106620c7c04a8b0700461c641cc839f042226e42d189b093730c9c199813900c21b6436b89b91456161450149b986661484198809500c21b6436b89b90b0a274c5778b6d004e015c5df49b980c21b5c55285b9151926c6198831f0422148419980950dae33245f18c0d0406270c503802715191c6636e86d9153e16a45a88718934b45b42e7499f80c21b6c36b8b3d0aa229ea410c0fb01e6299a3dec52107b20cc41938b1103e51bae36b86eb140d1ece15381ca8dd71b6436b8aef15ca4794564407b80021b7436d86d90a420ccc1988327063e2c04010801d012a01ec09d86eb153e1c644f385a9230a10041088561032a488c0a787b30f7a00a45e947bd80c21b5c50c85b9140d1ece03086db0dae27444dc89c30aa2061c65847198dae0cc41938be303de1bbc4d8802d137d1bbe014802b14051bae0108521234e47f203dc5211906481c1ec40618dba1b5c1998327133e2674514807b144e04ec37586ef1906018400283630f7901861938a2906661b5c36e807b144e04ec3778c830272267436c8b8f133e14840028b0100421ef41ed846d00c22dca34bc5790d2d1bae37786eb14521b5c36e807b144e0c9c199813b133a1b644cf86db0e322bf430347198dae1b7403d8a27064e28a4199813b017a47f2377c6ef19d51bae1938a2906661b5c36e807b144e04ec64186ef17ca148419886ea8ddf0c9c51483330dae1b7403d8a2702761b645c786db171a17bc2f889cc8dd702644e7832700f6289c09c899d133e2c4c5dc407b94521b6436b86dd171e1b6c5c6852106660cc41968327063e1c6437580992306273c4f8807b153e00a45d080db00122f045418c8317ca17c457f91850dd316a45a88be280f71b5c36d86dd171a148451487b30db22e3c03d85ef234e2dca03dc07b0a4228a43d983db0b021b5c36d86dd171a0cc418f8327065a1bac8c189f1051212ac1998099139e1b645c786cd177247cc004854b15e22a0a03dc52114521ecc1ec83db0b021b5c36d86dd171a0cc418f8327065a1c64375918313e20a2425583330132273c36c8b8f059e13e40b486cd0a3a179455c86a910421ba43e1880d0c8e183424c8b7b090e12245ef8bb300f61462375c7b30dae1b745148521000e1bac5b986ef234e47b2377c1690db21b5c36e8b8f09f20b3c50486ef025a28a41988327005a2ad40f78a29075a2c42377c6d70dba001c4d289f10db22e3c27c82cf14121b6c5c684ab051229ac0578aff014e0cb41938b170e521bbc41486d70dba1b645c784f9059e28a436686a917a628a43d985210b02))) (q (q (ReplayFast.packedGroup 6 0x3ac3228017178204a461a86d90dae00741938333027228ac08283610db62e44290851d06620cb404c80ed174a274c4fa80090052009c5428b55157646a48c289b0820b191408280eb00a21b6436b86db1722018419985210a3a0c9c00b801d027228ac0b48ce50aa22a141c28011000e26e400989d313ea104c14484ab01021c4c3ff871d0a2a0382082c0eb0db21b5c4d389a906660cc4193831f21f2001400e801f02720abc59f8069020a07bc4e64105940e1a5a075c6d90dae1b6c5c8806106620cb43fd80eb020a0d846058551150a0d8c0e1410581d61fec09486d90dae1b6c5c883330a420cc41099105141e04144e9836d012d04160758b9500c21b342a58105104200942c0847b0e4647e2109c0eb180604a460786d90dae14745018c08820b1b6436b80eb020a29bc4d389a9177e203c606800501d62efc36c86d706661484193821302722fbc51580f500522e245aa839d07b1084e36e86d90a420cc4193802102c307a41ec85a8820b03ac36c86d7134e26a41998331064e0c7c0b091cd000a2efc0828a2b03d21c5a075c7fb06661474196821306da03ac36c86d713ea1b5c36c852106620ccc3fd821306da025c4e9832d063e058c537805300aa2bbc5b6835916fe1c840668399174e2c74004827103262a12109c7fb02521b6436b86db1722018428e8331065a0c9c1098259138a2c0c2a88a8503860d8c0098c2308ea27d40598b7684271fec36c86d70db62e44030833306620cb418f82130aa22a140e180110026274c4fa816314de014c02a8aef16da43541ac86328427029c36c86d706661474196821313ea0c4407542138db21b5c36d8b910956084a188c7fb0db21b5c4d386dd066614841988327063e0d8c0b18c4714de04fc634919b0f7a008458081e907b216a469442138ff60c4400383630a26084a188c6d90dae1b6c5c8806106661484198832d012e070c18842138db21b5c36d8b91051204a46958c9117361fec03086cd176a03844dc83630e3e33ec3e588130e9a200432485cf0bb214fc109914b030a1f5c3e781ab0f7e205c3c687370686161c0be49c5825234ac64886d90dae0cb419389c4941f303c605863b1821280e237844b16ed27c61028203193d203e01286d90dae269c4d485210b02203c1ef8a2b00522d52109cc0b0db21b5c198831f1962081410947fb86620c7c290840304221fea4e8c3e71809203e199832702722c04002451582521b6436b8333065a0c9c053813b04b228ac0578b028a27001c09486d90dae1b6c5c880610666148428e83310a2a144c209840f13a62d5404a8011001e010c0208025150a27d455d8a2b050e0b2c57b80b1101d27166178259048a2c0a4dcc0610db21b5c114822b150a00444e949b1960617cc5bb482197e61b6436b8941157630340ec8bfa901f029c23a8b768427084c57747fb8db21b5c5b6882100c11c8e40086e98f961c5223dc22b082601fa094c47b0a9604a42f286d90dae1b6c5c886dd0d9a0ccc19386e9137204ec515872313ea0a24255864b101e204438887fb13622c6c2b049b182d2001c2a580610db21b5c3668331064e274c115841323f226c404147238db21b5c1938129066626e409d8a2b02d211ec3748377000e152c36d89a71352148400789d30c0600144e2802916aa1c8c8d349c580c2104c11586cd0a420cc419380830e2a1f2c40091f90b0207cc1ef806a937311ec37491f5000e152c36c86d70db62e444d389a900c20cc418f8025137227d4007801313a62a140b6822b08260a1c0418715000a1f2c00b874d041606ac8b08aee93730094374800708f6152c2f286d90dae1b6c5c880610d9a05ac14484ab0c96203c4088711137247fc4e949b98db61ba423d86dd002215824d8c0270b0207cc55d46e98db21b5c36d8b910bca0ccc19681290a3a03b44fa828908f6152c36684ab0c96203c40887c502d6269c4d48061064e1ba4033836113620d645b6840b0c0611c421f8b89000a13f400c8519026e13b451549b18dd2019c36b86d9134e26a4290835b000a006c00b84008dd31b6436b8333065a04a428e80ed13ea14841bf8ab90dd11c8636d86d70c5d1ba628e84970db61b5c31786d90dae0cb418f86e888f70c9c094833308f604ec09b80190c8b1b6436b89a713520012188c9d306222a1223dc5210a3a11ec1c3847b0dae1b6451581690bca1b6c5c889a71352018436685210a3a0cb418f80070c8a0a2425587210aa22a141be801100ce274c012822b0826020c38a87130f961ffc409871d0c8e037c306800514da29bc06680cb16fe2c7486982710326484a410c5b915dd1c8636c86d70db62e4432284ab0512001c51581690bca269c4d486cd0c96204c3e5871f01be1c8400287bd8db21b5c5368019002e29bc6988c688e4311ec290851d00ce0df2322c6d90dae04a4199851d065a191238bc0271575191607489f488f71b5c36c8a2b02521b6c5c889a71352018419985210a3a0cb423d80ed070a27d40338489168a2bc45428311138a274a244c6db0db2340223dc6d90dae1b6c5c8847b050e0a24542801313e911ee1b18007157204a42f286d90dae1b6c5c880610d9a147432289f5095611ec2a88a850022274c11584130f7a191c306849516fe12245aa834916ee02c46168721184d12260b484f70052020c38b87130f0a) (ReplayFast.packedGroup 6 0x14623e1c7c50a311f063e185188f031f0428c43158f020c523bfc77f06292e6635d856d0a7e17125cbc33721f1054e0b3815282ab059c0aa415182ce0542040c16d0101055e0b3815696c315b45b04b038afa2c0a5cac54903212e4636d918c8a2b1b6428a439d82ea0e72075c17301d511ee0b6847a971f1b548fc4b8d896a46a25c4c171237d2e0e20e91a696ff1d348b1409982ea0262049c1750125025e0ba8096826f05c409b409582ea025209cc17102710e9e19d83a682c705bc0b1415f82de057a2eac6dd0ba9174e36e85d28ba31b742e84443867a110a220c33d08812df62bb8390888b0cf422243a386760e8a1d5c33b075503a60b980e8832b05dc0ca43a586760e921d4c33b07511ade36c86b68cc31b6c330419782ee065a0ccc17703311b2e36b86ca8cbf1b6c32f465d8db619725bdc543227905760b7815c8d931b5c36446c78dae1b1a362c6d70d891ad636c86b48d671b6435946b18db21ac21c1c175070509c60b982708e9720443a54783862a14648cb878296ef076439b4779862a0aa43b6877896eb028c77f4b738ef20c523c2c3150f0a1e0a5b7c017010a012a5b6c1a3031d2da62b985750ace41525b1c08500dd2d862b8856520cd1fbe3f790af0bc642623f7c5e10bbe426a10ac52d21ca1fba107c20f063608525aec3b506852d6e2ed8cea96b315bc2b28d1896af14841eb8c07181a300c1da803696ab47d49044a899512111a322c14f0e9a19125a8c7930e711cde39b817c8f9f1f3c2964b4399c6028c61f46e58dca0e4c2608b43088f0cf42234a89898244720a7c14f0db61b5c5444a878a822a1a5a2caf707ce301a5a1c47721e92cfe8888392966b147424b4b2b8bc6338a594d20b06a52c9e902834293931b6436b8692937326e44e789c8964b018436e86d91649272636c86d713912c96593866916cd2c7635d806096071b6436b8b029637112c1a24b17827a017a589c6db0dae18c4317825b08ee2822385c7770e151c263df8708941315245044b0f89160d5a52cca5900a6272a0a7c6db0dae2c3c88f814e961f184c30f8b0e961b17246864b0b8c76188a405c7f3101520763f9881c960f1b7436d8a7115b2154456b4a7d80c22dac2a88a7c95132a245ae4b0389b61a42580c6dd0db22b5c2c28ada95ff33142418cc095fb0d5c57dc7930ea52bde1f783f11a0d2bbe0c087378a5a477439b4aeb947a053a572cae523f6319a572c4cd0992318a540c6db0dae01845c3855115012b8636e86d900c22e043348b2e95bf1b7436c80610cce2d9a564cabb0f291f4e2ed856d0d3e452c33e91690fa52b062e485c2957f1b6436b8b5b16ba199c5ab47978f2e064255dc8090fdd19fe2b685df0d7619fa40dc787068d19fe33f90ef10352a1e2b690f48307068c0c14a7b90121fbc2e249d393a62a1c68849d393a629ea55acb6b15b216dc5b24a97961a053a544cb0b0c2a2d62543cd09090e310a542c57121cd2a0e89d8d1c947b28f46524a7b9a4e12146264a6f8eaa0d5a536c51d093529563a686dd0dae2c9c2db8b2a8fab1f542964a3d99da098461f4a2ba27e063a514c331063e0cb4193917c944f15dc36c86d715ba2b6c334866722ad28961f38cd494371aec2e246458db61b5c3228a1b0c2a184c55f4a1b8dae1b6c322814f0c2e2b82507c79d0b8a1fb640c87ec9413454c0c84a039a6e349c55c8d028fb31f6429647d18fa214b24fac5df19d9274e2418ce2939f19d4337806a939b19cc336806a939326e45b1866916c127161f38d0c93870eb41c849b98db21b5c5928b2b0cce2ca24d8c6d9153e2c8c3338b1e93532a242da8a8690271b5c4098aa4904307143348ada90271b7455085b7150d203e10181c88fff080c0e643338662014418f8211064e0ad419983ef04062b0a199c38909c60ccc02891b70db21b5c10183ef0e422b7456d8ad50cd228223fdd16503991ef654a8669155d1e365f483bb1a691d362df85b900c11cd61dd80368e431b7436b8a5914aa16dc51e471f813e306a38ecb4b168e161454c47178a5a43cc1a94037953e1b7436c8b410b6a2a5c2c28b42806b29b436e86d915ae29545b38053139200dc01a8b410b122a8238ac3d50b411c4e0b480b1050a038236fc56f0b860e3c34bc7a30fe91916560912115bd18ce2e085510c410e0e213823f012d0e061c0851b0705145617186b48a271074292439d884a02521ccc6d9052e17f432e413b82e204ea188c2cf0d4d09c614780ea84b312bc20b8524843b054c26886df0e69084e10989c3043e273a109c22b043a2baa097c1690596009c0974129848a3b42088c33d08ca1112076c2890956146408880dc81d712cc074406b80d603ac00b864480d71484076806b07b203ac00f864480d703ac36c86d7134e26a41998331064e2d5458881ef157601ac0168a2b238a04e2082c1ff196103b607580510db21b5c03086cd0666148428e8331065a0c9c082854b06c2191400b801d003e04e4515816906ee02644e982130b0247e440087cb0e2a11ec0148b5504b204a407689f5016246a45bb42598dae1b640758645003a0c9c1998017027228ac29083310db61b74082801f06ee02644e9806102d20144366854b042616048fc88010f961c5423d8027157600a45aa83610a3a15848d491850189084e2908331064e07bc1ed87188253)) (q (ReplayFast.packedGroup 6 0x1e7c0ec87db21e2072487a83b503fe1f3c89881d304ba434c1b18d80a3db0ed48ef51e58886123429251dd8d260c1436551db8d361a4416b86b6a3af064c5e951bf852219728cbd197009146f61c984c1088946e60cd8ad0a36f0fa41a946e38dc61cea139ccb5088612bc289426f84e60c641375187876a461a8d7c52d235347848c351a789820eb45be519785be07aa8c9d0ed0a5a1e7c8f09191872246362609186a31311dc1aa5187888a45b62248346a2c70d941b48524843b13fc10e515789b211128a5c463227b110c246913386ba1492893d1e1068544861308e30a23f1a6c34c844508c21adc18b86caa2130cbc192817102ea07ac02750ef895e110a869c36120213bce13087e69b03408c6168d80991f11842214c2787c20e4c218c4c1088d074e0e9853f0a5a309c8f090ed0f3e10c2628d0ed0a5a1e7c8f08430810f021c02341d383a6323c7794c318a5a0fa45374c27991e074c8694be596ba3f02263c3e71631074e64781d306c214fc2638c8f03a60d84613463f8832174a0e9cc8f03a6309c29f84c78a5a1d548898fc283a7131c0e9853f191e2f943e887d70b92162c5cd8554898f30c40e9853f066e323c0bb83bb21da1f443cf87d7100e131c05280a31e0a188c369863f0a2e31448e68bc6a1cb08d40254c158a7e43b43e890f10f3e1f6c40381c9039607d4150819904b6189435c85bf0b6e30541c94c3188ee0d6c1f0853f21da1e7c6184c8f83a62dc60ec853f0f9e44c40be819b0a7e076487690f116e2072260ac4c10d2a1a742c64c118b921552320c0a31e4911e60d7819484bf46bc08c425da1da30443e74247974e2df20edc0a31e4d074e12384790c82323c331854703fe439405287d10a5a43b43f688070f4643c43ed8391071e07240e684c103a607740ed82a108b21b542da862504be0974154876d16e6027c6288bc710223052872c4870a8e439429642478c82198c23c8c8f076a091c1da84871e01323e0ec86410a8e447a320cfa708f2076429f852d21da1e8c87887db039243d41da8ffc8b971c0c3c744798cc643bc89084790b9619046474d0184620832647c1ff0a8e1f4429690e10f460e3c1f387719a563c0a320c33f048d172e23c8c268b1717243e8852d21da1fb43d190f10fb617041c881cd0b161ae426082a10d3a1a5228bc7d121da1f5c3f690f10fb6190223fc6e7039111e623c81ff0a8e0cfc33187d10a5a43b43f688070f4643c43ed81cd0542091c1c78391098211642e485b50c4a09841b08f0488b3162c2e0869d0d721a52123c1ff0a8e43b487881c903b6074c0e6852d0f6202943e787cd0fa21fb487083b90b0e16242e191090b820e2c367843d013e1d0c0c882a904f218543ba87710eda1edc8c08b73048e145c2fb845888f307fc2a387d10a5a43b487087ed0f4643c40e481d303b60d8423f84790a8e449c36a85c90b96161c6478d010721449e2a385c10c3e0642890c54703b2447e87690f1228143ce0d0817ca1df43bc7d344c7898e0fac1c946418a7e1724879910903a6076c1dc8640a21314fc10086bf0b8143ce2e4853f039607242c6858f05d207e427a82c30c830ec43c186410aa543be87790f303b214fc87690f103921f6c29687a321ea14fc1d68c9f2211444e1f38356a21314b43d887d10f2610f41c583571ffd43ce29f836121e543d61c785b90b1d43ce3e7913101463c4461683631acd43be2418fff090e0d841b1853f0f9e44c47888c2d1acd34062618d01032143963d18f01076a10dc1c850d3876a3bce0518f009a6307f4695c2610321349e0518f0a9a33151c0c84d15a1c60722684c1fd0321340612f825d0f0533d604f8dc8997b2e741aa4c9f889232d264ac3b51631324e258865c9923450c0e44c83a2120e3a636c1eb11ed31a687681fd18bb43c40e44c4d83421d0a218c34708620e42625c1fd039117e631d85f898930fa4889838e987f0aac61f4c438842025a61fc2ad066930de25f80c2986b028c779480d901a47bc3524c31886e0e4a617c3bb00f200c2616c1d91845309e24184871e05188e311825b032e066c2ab4c23834e05f260dc47707c20d6a608d0f122622e825f2c0a31e092f4e0cc819703ea066c0e48bc5a28605f25dcc73d0eb22e825dbc3b5176b445c1c74bb38f161f6c2c84ba78f361e948988ba58dce2e860be8b9f83922e6e0cd8b7183ea06525b6c01916130cdc002482f866e14d2411c63b10331f444038622902f07741dd859090230064098811c90130eec1c7480587d20d5a401c13101891fce2368cb4843b059c10e47e78a7a2db23e5c6d1161103b60b580ec8d5305a435447a98da61ea23dfc4f316e11ca60b487288f2f15243cb471389521c4a188c6d106211bf636986fc86270c4c03547778db6461a325c6d30c9519263698648825b05a4096412b82d204aa360c6cf0d8101f60b6807c8c8f1b4c323408382da020a03fc16d00fd173e36a85ce81c305ac07040dd82d6037206fc16b01bd1a9636886a48d471b4435146a78da21a9a399c7cb0e651c0e3bb87028df71ddc37d47018f7e1c0237cc7bf0df11ed640887b48ed720443b547bb90461eea3d3c8230f4d1dbe411876e8f7320bc3dc47dd8fe620123edc8090fcd1bfe40486fe8faf20643ee46f790321bda3e6c81710051f1640b87da8a5b1f5c29645198f9a) (q (ReplayFast.packedGroup 6 0x47da3d3ccc30dba1b5c0ca8cad191607fc0eb89a88e2b173458843c39a3e330c1e18d068b9b447c8fa81151986341c19b852107fa1b7436c851d07aa16842bc83851a3e440c1e1cc07168a080c56a42138dba1b642988715042508061d685a8822b47d419b911f0a420ff428e856f070a04541f7874d07ce30148818201000a084e36e86d906620c9c2988b388403330488f8327063e007462f820123a6138c15a84cf054e2b12100d191198104568fa86dd0db20cc419381150af207e62d085a307aa07a208ac5cd23ea148428e911f07fa0e1419b86db0dae07e46638ccf0402045453e4201999e1b5c18f801100260454100805102c62962100c6dd0dae084c5bf8007064e0c7c5fd910300e6279400e82e9056a295208acb7f0dba0c9c18f85b70cce25bc592811516bd07e62e681ff0a42447c1fe8b7f0a3a0e142b78d0b23ea1b6c36b81f9032a041465c91fb14f907e610181f90402148488f83fd16fe001c2b7833f0b021b5c0088013138247ec03089cb13ca104c01283d501022a7c38784f50f4e0f0a4f2c6db0dae1b34193806116d6272c4f6816d0826020414484ab0e221ba438d831501c20b3c053813b1431270610180070dae0cc41938bbd182616dc8818be903d2326c0eb8aa48b9b47d4290851d223e0ff41c280070ade0cdc36e86db0db21b5c3668add15ae2b6c56c8d2f160e17340088013138227940b68289095647fc56a8a0515860b0c17683150dda037c04d80e0940b333c4808337064e0c7c15082b5039a46d43ac8a05239a1e8c5f48029071d2b5636c8adb0dae2b744808327063e19a43338ac315aa045615a8115000947fe290911f07fa24048fc4d2f8a42447c1fe856f198e289c8c88d2ea3f71994333911c977b1b741988327199e2ef41018c1322062fa40f48c9b03ae2a828fcc33722fd47de87881cca3231b7436c85790b42168c1d681cf23220722573c74d0dba1b6c36b8ae70b6a2bb28fac5210a3a0df2685c5410a6e342a8f9c1cd05421a4a8c8c6d90dae1d643d18b7d09821a42566c5b51599461e33290ec8cd719ac338806aa2971b6c36c922682c31b7436c852106620c9c0b04a8da27a26a64d48a8ca27b1d3436e86d7154216dc55251338af6006c1e783a6a23f15ec36e86d906620c9c2d185a1079e07a239bc1d70e6d345668a818c964f2c9c1a951098af60e9a87ad1cd0129434e11985d2942f29440798a16a05b1f6c8764c0387de080c68c4c019802300c2924d19a1da43c43cf8abb1a313eae147826a9f5302947ab4f0187ce0e3a75fc159041201d2725c7030f49389e0528e6e9b8b37740528e0c9b0747bc3bd4d8195761e7c87883ef040634665d581c8996311dc657c449088531ee26c844698cf0ed48c84c65867a47325efc33d23892f765ef8bdd0669309e6338c650669306631d85568bef18ec2fb4c1786c607025f9c44b1d7d2f9625c80e8979308e42e94bc78a5a1d548db4771839e072a28bc3e9071d11fe241835488b32e5c20043eb813e3ada12ec47f0f49074e22c853f21da2aec3cf90f107d6097428b817703a607240ee877117570e3c2c385c28ee30f9c1f78baa83a7145c0bb853f21da1f6c3cf83eb04ba080c0e9838f21ea0f9c0ee8baa83a70eec101851702ee14fc296875521da1e7c1f581d304ba1dc25d5ce4b172e379a3b8c771172e2eac6f347719756392a28bc53f0fa243848768abb0f3e43c41f581d304ba16043068517039207340ee82a10ee20e3c5be83e707de13047258de7172e14c488f47718a7e161c2e183e70ee23eaa28bc53f0a5a1d54876879f07d6074c12e81ff17563eaa1f5c3eb08b3097429f852d23c22f921f5c45902ee097429f90ed21e21e7c5e381c903ba0fac1c7858b07de145a1f5c53f21da43c41f58bc78a7e1f4440390ed0f3e11640fa819904b62f1c1c783e10b7e0d6c23b8624978f116429f81f5032a066c10187d10fae09741dd8c1102ee145e1b08e4d172e37b222cc1d304ba14fc876852d0fa243c43cf87db157647844038517178e0e3c5be84c11792073415084590b6a2fcc22384770c4a098477f4bf396ba3ea25e4c53f21da1e7c5be84c10a5a47840ff91871f512f1e28b853f0fa2438412e83b51f5207fc78085c184c2346228bc53f04ba305c28b858b06c23f2228bc53f21da43c460b83eb8392077455d825d0b0e170c2e083eb07de1b3c5f98361075a074c12e8581183237b412e858103a60eb460c8bcb178e2f2429f8517093e44ca60ccb97221214c41af835d239214925f9cbf117e60d7c8994c1783a609740ff8c7b18fa09cc22d9132982b07245d4c6e70fed2dc60bb8b9683a709740e98fc684bb09745b8853f21da1e7c0ec87db21e2072487a83b503fe3ff212ecd81175214fc876879f0a5a1d540ec90f1039209740ff8fff17570f9c1c984c1088e11dc8894ba99b0214fc876879f03b21f6c87881c921ea0eec10181ff03ea1f3c8988ba9182a11dc613835a97530d840ec8caf185a2ea4231845b08c22eac8e183631b052eae6e28e271832357c60b852507f2440a5d4c44306c612345d58ba9226532be6588caf227a452c2308ebd238640b26c0c53f21da1e7c0ec87db21e2072487a83b503fe074c6c0825d2021360629f90ed03b243c40e481ff0a5a1d540e98d8116e214fc80b83e7161e3c3a6c0c53f21da) (ReplayFast.packedGroup 6 0x1fec53f8211078616a600b919a8787447c68b857719f604540fa86dd0db214845f083d9076e16a48ad83c2840315dc08a81f50dba1b64878879f039208041c749c98bb228623fdc51d0a420df40b0c11506620c7c0b08b550419019e4e68067064e0c7c4e482b10ff61b6436b86910a96447c198832d064e0c7c66d917d055e136486f8b07167527264e68067022a1b6c36b8331063e27246788a07041a064c3184a079392447c4cf84dd067a447c4cf8a07022a0cc418f8211041a2a3600e8a8182ee00124e6c067223e045436d86d706620c9c18f85310af218c4108820d03260ac4678899f09ba2f7c50347fba23e045436d86d90dae0cc4193831f245218bc30187fb0af208340c982b1139a29f621f84dc8ff71b64914854b223e04540fa86dd225e16841d68a8d21aa29f426084dd13920a8466d85770ff529f636c86d7064e0c7c34882b1139b267c6784067939a2a040338a7d0aee04540fa919084bb15dc12e47e38e921f8a50cc11503ea1b7436c85770fb22c643738ac480cf2a040338d3d0bc214e488f811514322cf469c863b0fa21f5c403855703362dac12d8c4f090e2b9a59ec067199e019c5408d3d0a72045488f8a191a7a17840fa87d90f9e1b9c88381c9039e2d0c2448d049503019c6788a8119c52cee2bc811503ea1b6436b857721da43c48f94a818af2472253cc56f2251273688f8cda80cf019c54089cd054215d429b833f157e43a48af8114939b14dc19f8abf223e29e44e18d1d0c761aec4e6425d84ba0e3a53cc54b15ee0cfc55f8575223e04540fa87d913861b9c68d83c309131b7436c84890b51273688f86db0dae2cf44e689c319b5267e53c899e95031474290854b06fa058608a8a7f0672447c198831f000a084400b816094ff0cc418f81770419267e4cf89cf150129e636e86db0db229fc4e78667166e2cec2a88a7894ff1b645708aff0aa229fc3348a7695ff1b6c36c8b850cd22cc255fc5db1689019e29b86630a96447c08a8331063e330c6668bb119960844106817713962afc19c90f900cd2afe33185210a3a0df466083fd15720f9c26e849515fe2afa5d8c5df223e330c2b986bb0c7604543ea87d110161f5c310855704b6066c5b5c331063e065c1064b5f8a7243b25a2c5df0bc6280a4e1c5750a5a1f643d186e713852d0e36e86d90b5247f41d6916c938715d408a81f50dba1b640e481cd039e273c4e185a89507447c5414b03864e0c7c4e48b03055d2ce629d8cd4962315b42964b0b8ae20722583c53719c92bde29b853f1a592bae3aa83528eaf20743ab426d84da065a08ad11f02292b9e2ec8b0a940b08140c649e58bba112c21e4771a20a09b208ac6d70db228142bc86930d222bac26f81130ee2058400c8ae7022a0ce436e8521239a16842d1804300de10044f2890115db24442da890a95d71b5c36c8a050af2471a573c6d70db228142bc86930ee2058408a8339064e05dc0cc91cd22f528165028cf095bb1d341c94ad5978a072a562c1c90403073c1004ac38672148419890f4956b47bc3e04723971e1c8c23d4a8d998a29f60518c388f0f1e1c1a24a05940a29f2539d1010eb12816306832d063e09b430686bb03322baa3b8c31f065a29f4306826d033229f454685df14e614e408a8339042614d435d8a29140a1d340ff8770951b045419c82130a6a15e46784a7d99da04548828b4294e704541b08ce48ee315e42b18331065a0c9c18f8cb9195a1dc464e4a5995ce1b7436d86d71569289e2da8ae88ee314b43d187d90dce1b7436c8b1907260eb44e787710b5116f62de85b300c128662b7856d1a3d28161b086db0dae2bb40308331065a154460b8a7293db0e5426e49e586620cb4193831f22c21c5464e49d19996080c60749cb999e1aec66645ab8b5616bc29647a78a7230622e6caf70f4d045636e911f0a420ff436c8331064e173408a81e90b52165c1d689d107ce272a4e8ccc1190e075c5ec49cb8ade15044e0d155071d26a61f789d08f4f27c48a74715840607fc5fb41158b9a15bc36d86dd022a15840cd911f0a420ff436c87a71352440c1bb89c10a8645840c687150e8e1d046608cf3180a321c8f0913115ee0d148a59191144e2b6c56c85ef1a71270608a86dd0db615843d389a90a42447c1fe91030b9a15bc198832d064e0c7c6548c9d07ce2fdc1018a27232232e24d4c331065a06e23d3c5cd0dba0454290911f07fa1b645aa83d50b4215e45b887a7198230146898af70406289a3d3c52107fa0f9c3d3833702ee47323d3c327063e138c15a89b9199e0ccc60945cd8db61b7408a85610336148488f83fd06620c9c6838cc30a8217340f487a70e9a080c603910322462ec403b800b06a61bec3cc47a7864e447c08a83310b9a07a40e78cc30ae2341c2a0852107fa1c546568b5516e22d141a98afb03911c5636d86dd0ac20cc41968185229e06e48818b448b9b447c08a8c8b1986341c36e852107fa1b6428e85a90b4614bc2bc8d1f0b2e075c5ed83d516aa0dfc656910303fe2d1456a45978dba1b5c54643c3839e072208ad1f5066e084c29a8115223e330c29083fd064e0c7c2bc87150b2e0f0c89e81c5056229521e1d11f0a420ff48fa81150b9a2f6c38a85970f4e15e468f8cc30ae2345c29b83370a3a0e141a48011078647f40398d1b003a176c63190ed054e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb43d787d506960a841d8cae10a9a2bfa1a5d16921e208660e585890cf9078e15381cc820b04140f19139003a06142a9852106620c7c1fe820d00e6086466386ef08a9086636e86db06620cb42b08011037104160f1818519b614841ff810504320d2c66085cd17f50d2e0c28331063e082c03386dd0db21c548a78ad715b634342c28bbc843326a466d410583c60614198831f041614841ff855319b6019c6638d290696041458083b083c714841fe81e304310ec60338d29198e0cc418f8c0b0422080c5e542198762086403385531a52331c66d86dd0db20cc419381eb15462a842c1913d04b90ec62a9834a8433154c3778cc683c7336c198832d064e0c7c0f18c9d00ce32cc36e86db0ac2066c198832d18fa06e40ec83771672329a0f1c3270662019c0f586dd0db6158466d8b0d1452078c4e28b0703b2475c2cb41e399b62d545148b0d066e0c9c198806703d605dc18f81e31a1a15041a9879521e21e7c1c98219139a47345cb815b18d6084407f872083c72d5419f86db0dba15840cd81e30f2a1cec1d88c8703b205f21d8c54106a5078e193833100ce07ac36c86d721e21e7c1c7839307760ec426081e30542273c34a89e7043344f40e441e3839a072c10c8b7f03b2078a5e0d0e116f516f62a1818c88ab2f1466d8553178215dc36c86d70a420ff45e5845503fe16f41a9879521e21e7c0e58393054213044e7869519712f2e36e86d9177a2b6a5e2c55319b615dc36e86db069615840cd83e7195211542a18d149783019c6948d0d138a019c65991d5229d2ef612e858315ad2b760338adc9763019c69981dd17cd2dae2a4818c961f15145874b678bbe14b2571c6dd0db20184574866715c5288e59980f314452d9629e90ec96b3019c290851d181a0ed46004b53899e0a9c8ac4b4598d631946914b4395362d325a0c6d9153e2d2c33489b08f7b161c3de471d8dba1b6438e4b3d8fca1e6a59dc331065a0c9c18f8b3b07762f541da8b3b80ce33f41db8be296730ed456848138a420cc418f840110252cd68e682b495371b6c36c8b530b0a2a6a591c3b716312c360338b58960f322c1f38c86842b2e642ef821495cf0064098804c8ddf019c3778d2895bb34cc0ec8c96958b14ec1a94a2780d61b7436c8a2715b52b062a190ec95071f6c2c74a6d80c2160c0354a4ba27e2dea4f8c02109ae0ea24e1c1d915a127063338a4a902708442cb47fb8b0e16145914037875a15a41c7879b0fca1fec29b85c9006e163a3fdc52100ce0f5c1d6856906620c7c10884010ff62c042de8203198e0d842f38cc08ff714840338331063e0844200832703d6165a01bc52108020cc418f82110ad22c044f88195033600dc1d6838f0f3a1f363eb8c10806f0cc418f82110a42100458081cf006e16245bf473580ce1484198832703de0f6c4098b010e6a080c5e747c78ad2300a2f3c3e91381162e1d689c08aa7154c5038cdb00ce14841fe85e707b61f1c2c583bb17b11f1e198832700ce07bc1f387c7006d179e29083fd0aa62a0c66d8a070a9614741c280670dba0cc418f85e70f8e330458687cd180a08441f787fa8f9b0cc418f8a6c8f8f019c36e86d906620c9c2e483e70f99179e59c87c68b172ce42b480670dba1b6c36c8cc1161a2d345a78b410d3e179c3a6858b23a51f1e2b4806706620c7c4e18b0d0f8e0fbc6028a6da2062dc410647c78dba1b6c3e349c38ad21b7436d85c907ce1f1e3e38b648aa7336c50385530a96019c36e85210a3a343c29d838514da0ff42e483e71682270c36f4a6d8a42336c2a98ccb1a1e14ec50385690dba1b641fe85c907ce2d9c2c48a6d182a2b02541c5210a3a152c1be471f88c6110a2a9ca070a96148428e855306fa1b6c36c8ab9198a180c236871e944b2f0c04d8bc08aa7336c2a986db0db2180c2a586dd0db2148428e83fd0b9228945b3858906fa0d245a04a198b0e2b822a9c55319b615a429083fd0a6e43b48788a6d0391154e36d8cdb0ad2152c36b85210a3a14a41be83fd0b92018453681c90ea61f5c3f685531582183c89d8a190c5d29b60338331064e07ac89e4a1995722cd2503c06719cd1dc6196831f0ee1279e0338331065a0c9c18f8d35193227460ec8cce939b47644e68c8103ba2f2a4e6c1d903be2f3a4e4c327002e007409c49c383ea274488183da8ff7080c56b47cd96ce16240f58aa08f8f1b7436c8b670bce2c62244c7d90a5a1b9c3d18add03910c4e05b824e842705a4165802d0f8d07e603385e30bbe348c8828d3282c31f343e7414f8de61cc208ac1a30319019e36e86d906620c9c0b081f90426019c0b086dd0db60ddc2b0819b223e0d8408a86d706620c7c2b18579041a064c318814f1a3a347c68d8c8b0bb214fc35d87d906261cfc6148201848a05fa0a7c6db0dae1b740b080670ac204541988361063e08340c98631067e122455f814f150614fc4e183e71981053e36d86d70dba05840338561022a0cc41b0831f041a064c318833f09122afc88f852107fa158c3fd814f199a3444100854121d91fee36d86d70c6229b2244c6db0dae1b740b080670ac204541988361063e08340c986310af2084c6678d391a2634f48e985451391084e0b0806704261b7436d8561022a0cc418f848913ce46145cb821080cf019c67243c383ae470a0b0c067022a0cc418f8161198e) (ReplayFast.packedGroup 6 0x7408283390aa6001436c86d70b9b14c434881130d25154e2a9831f02be058c00e85ab940e07e408283390db200140a58c9b13a223d22a9c31f02c6057c00e814c88ab019c29083db172e0f5a0a6ca07020a0ce436e86db0dae0cb418f8005029605dc1348631147a23842c289388297019c4a04043863e052c021815f00ce1484503834b07b601840358585020a0ce436b8331064e31b48e6414b8a42019c503834b07ae0414198832d064e0c7c1b191828087019c2908a0706960f6c012806100d616140fc86d70d9a44dc22a855313ba27644f18167059e13e409680430e4e1bac8b789ad0de620a4115841308f61a940a5814d062a190c3e0455388aa44dc0338521140e0d2c1ed83d700d607e436b80c7004a27fc16784f9025a1bac41483490d4a17bc52e454d825a11ec244c6f30e4d11562908067140e0d2c1eb83db00c201ac2c281050db61b6436b803b008a010451d89e3137e033455583590692180c5528071155201542f78c0e866714e43eb88070c4507e60338ce70a42019c08281f906c20f5c1a586bb0dba198c66d8333192e321488283b516ba13746468b2b23c213242d58b46869729b454f433383f21484033810506c20f5c36e86db0ac2066c3318331064e0ccc0f5821909ba441490f8d031386333210cc6dd0db2086454c8aaf0b062ab2199c52100ce04140fc836107ae1b7466d86d9099219ac1a5910508aa33e45ae8333153d0d2e335852100ce04140fc836107ae1b7436c921f1a062a7c1a183338cce47842d58b4e8433073c36e86d921d61c720fcc067043207e46644219820a086488283330a6e019c2148cdb0ae61b7436d86d90a420d2c2448a031a6e0cfc1da860307ae2a7c224834123c217245a786650a59122619983b18b922c721a5c1f9020a086488283330a6e336c2b985db0d3e333431d87d10faa1f5c3ee85570bee019c36d86d906620c9c0f58c8102f22ada10cc219066707e4663421983f2019c66483330cc613740fc8cdb0ae604140338521198a08642f184c90696267c57083b10b062d041eb836315e10ec60828cdb0762154c2249129075a0ed465a8cbe87631b7436d86d9170a15345c043338cc6137466d857300ce14841ed83b10666178c2448d290a6e336c033852107b604142e691288913178c033852107b6336c2b986dd09122f841dd8391153e2d1c3d185aa891314dc2f180670a420f6c66d8573020a12242e6c5cd1675154e87685530a5912262b99128866715cc03386dd0db61b64198832d064e0c7c6908d2317ba0eec19943b180ce14841ed8cdb0dba1b64198832d064e0c7c2648d211a462f741dd8a9f0cce17245a741f98cc6336c0338327063e07e426084c9139e0ec415886ef0912348a377c1f9098233941d88ae50432041419c91cc8913336c033852106620cb4193831f07b62f741dd89b087633394244853919b607e4267810500ce1b642908331064e441463983b10dde0f6c0f78bb1153e199c54e46ef99b607e42678ce5091214e4082910518e6130410c8c648913339466d81f90992130410c866b139e133c2b9866321da1f4487887d7039612241a5899f033630440338b448913019c4e6445580ce348c1da8cf88697041419c8327063e2cd210cc66306620cb4193831f02ee0ac40dd899e83f3339466d85730cc6041436e81f909c61374882821906960ec42ef90ed0f3e0e4c1f08455167631940bb8a7f0ee228f454b88fa88ab07e4331810519b615cc67284dd09c6441410c834b0762177c876879f07260f841ad8a7d075a32d21d8c34b19b615cc08280671a660ed490f8abf06c61f3c5dd9131185a325a1a5ccdb00ce14f429c8cb71a6605dc1dd921f16da2f9a10cc067020a44142148cdb0ae60e443cd91070fca27d4894853d0a7232dc69981770686280c681869f16da205c5f341f999ca336c2b980670dba1b6c36c852103f20f5c10c833387222a7c5a48b4716961e7c2a69186843307e46728cdb00ce08648e7857314da0ed467c85e308aa0d2c24482a1143108660fc8ce5020a019c88282190a72488210ccce50cc6336c0fc87fd133e147429083870022019c1eb8067167615cc3318331064e07ac5b791b3009e2d6409b912516b643b43cf839307c20cca0fccce5020a336c19f821903f2441455f83b10dde0a84503857307760d2c29c8be68ddf0cc4290810504320eb41b183b101320c9c03381ef03f21b645708cb508c604ec38c87bd140d0ec6082821906c607e467286630db20cc419687fd133e2b848d08c6500d22ccc2c18a068433198c0338331064e0c7c50382190e3a2d044ae871503dd0866672866300ce1484193831f07b60d2410c82b1133d08663778ce519b615cc331810506620cb4193831f06c6468410c912907621c565b682b484331b6c36c82188ddf339466d85730db61b6436b8061170e2a7c2a68349225208663018b5a83f3339466d8573020a019c36d86d7075a08640308a6d170e07e4691854d0b9b32d4876852d0892154e3cf87b10726306c21e4219875a33945038c9f19b615cc198832d064e0c7c1dd821917ba11542a98b2b06970d2c87645538db20cc41968327063e0a9c3348c27132a2db222ac663064e0c7c15883b08433336c2b981050bc6115421e847706b60f841c987a10f4a1e7c40e86e721da0ec4150821888ab)) (q (ReplayFast.packedGroup 6 0xcec03386dd0db20cc4193831f00d2273c030853503d60ac4471894f0b0a254a030ccf100d2273c2608567020a00d4193831f00d6199c030834b0b0a0e5c51482b114aa26e40e385b121d101ae6788069139e1b7436c8327063e01ac0bd806b029a272c198831f03f2083408683e1031507e6035814d072a272a0c5c6d70db618bc198832d064e0c7c1068c9d021a2c4c1ac8cc0829b01ac6788069139e159c08280350dba1b64198831f031607e4106810d15d20e5c2d78acf039e05320fcc18b19e201ac35d8069139e13042b38105006a1b7436c851d06620c7c10c8395069e2b8c5bc82110936126400f83fb088a2b7c1d285bb03f10e566788069139e1b7436d86d90dae0c9c18f863105622b1c59b81930b9215846724219831633c403489cf09821b6c36b84770c5e0d3c23b84470dae1b6c317821906b6274a1a7ccf100d61aec2b381050b5e2b740a642198dae1b6c23b862f19e200d4198831f15c608441fd844713a5062e678806b00d2273c36e86d9064e0c7c0bdc5b705622cda086cb7f144d01a6198832d064e0c7c8be8cf1021a1a7c03586bb064e0c7c15885670db61b5c0bd806919da18bc318847704320e542e485b70b6a339436e86db0ac2066c6788327063e0ac410c825b08ee041403386d906621f6429687490eaa062c1a78ca519aa064c1ac81eb1042165a1caccf10d3e159c082803506761b7436c8ae11336135c296853519c61ec41cd89e5087a327c66942198a8216bc2dd8cd506b22c920bdc69f00d61b7436c8b370b5e1f4a086ccf10db61b5c086862f02f633b20fcc449075a0d2440d8d0282f71b5c36d862f006a0cec198832d063e1aec030806b069616140bd826b041a19141cb8395132e14d20bdc0350676019c36b8331064e05dc29a839b03d62ac2086c6db0db2043467586030c0a11241208a2919e205ec28e8ced19a60ec455c81f919c905ee0bd8cf10ace041429691e119da1aec536834082f71b7436d85410a7e2bdc688856106c2066c6818c9715ba05ea0fcc361092907be29f867e821b1b6c36b8631063e0cb41348035067605dc29a810d074200120a6d0e9038d04360bb8035067614d40338331064e00140f5839f0431041667880670db61b6436b8327063e19ac2ed89f50c5e339c5958ceb220a44d455c860316aa10fc1588ce50b922b8201cc3e106a500d601c81f9006a313a01bc8d911aa161445e40358072281c66d85ab029a00d40868455006e2faa01ac039140e041466d8331063e0eec1da8bc31882005c1b0845917d6084462383ef0b9200d2086c039029a30e466d852106620c7c086801717d6100410883ef04062b2a086ca0706960c7c2d5814d0aa6057c03386dd0db60cc419381ef027204345a14553807230e4503810519b6019c2908331064e0c7c00c801d07b62f0c0f7816315862fac1dd86228073053401c86110db61b64198832700ce281c2a986dd1716161c55b81ef002e17da308ca070aa600e4082833900ce1b7436d8331064e160c2c48999156607bc29a90fb0bed183e28582f7236117de01c852106620c7c200860e806f0fbc01b45538b56154a22cc52108b116ae000814c8aa7041429080670b560f5c01c85530bee0d64198831f172e183e1088a588bef0414290845906b516ae01c8a0700ce1b7436d8331064e2d340f58a9a8aa7281c03386dd0db61484198832707b607cc5a140398072053608283390db61b6436b832d063e0534002817704d224f43188a3c829714dc3e687d08217284c52680f3163d010e26c81188073010c2a98039143a042c086801d06620c9c03381ef140e148418f84010422052c5df881303ba2fea0a5ca0719b60fbc39a410d86620c9c03381ef0a420f6c5038cdb0db21b5c88d86950982137c0a585ab1676043465a45ab8dba1b642d585f70ff62c822fbc6dd0db2285c2c28a4f01e628522d5ca93140203cc518414b820a44145038cdb18e629d4308860f225504365038cdb07762cec2318a248217190c0fc8be900ce336c3c684e318f214841ed8a0706620c9c18f81ef199e0ad410c81dd01f6040454940fb93ee28d407d8a2e807710fc26f40398aa6010c503810500ce14841988327063e052c2d589c902162e24086803b0072137c20082110bee0d6c21f8cb50b2e1b343328b568d9b1d3454586ee821727242a9804319b6281c36c86d706620c9c18f8695021604dc09c803b0072086410885f709961b341c586ef8dba1d3456646cd8a42100450386cd027e199451946cd8a4210040338c0922d62d5a332c6d9027e00d42c28a568bef0cc418f82110a4210045038cdb17de31541f782031602165a2d5c14b020a0ce42d580050db21b5c29886908b57041419c80050db21b5c193831f0a621a4c08782ae8297052c2fb8327027207e463c8553140e1b6433286cd0b56005c01d8c13027e28e42c38a508d9b19942fb8327027207e463c8553140e160c2c2814d002e00ec609813f146119962fb8327027207e463c8553140e1b7436c8665002e00ec609813f14d2293c2c48a368ccb05342d545f78aa617dc0a68643940e07e466d80670a420cc41938019003a333c0f783db012a1e345f48c130c47077451889bb00aa014c12e45f7940e07e466d80670db2148419883270b56006466781ef07b61e345f481dd1539154e18f815f02c6) (q (ReplayFast.packedGroup 6 0xfcc529840306b2297c281807b22fe1b22091c165134a0b043bd839b0f0a20ac3bf86f302ea05bc08d80f3136e01ac2c08171063a049c03f850d004e00a407d810b0b3e0414353866302450e6e0ba816f0236269407989b7058201ac2c081710822104c085880d0b32167408280fb004e0e6a093c77f0f061bcc093807e934b046c0b780f1148d20861158413134920360b78171143e03cc53047138a3e0cac2ac865e8c77046c31d8b30820b046c0b78171020918ee0b7817114310cce31d83328ddf075c57746958ae207fc62e8ac08d03124c22345199752171223dc53f0d7618921d0c57b00360f3c1d4411b82de05c408d8c58850b1184222406b82de05c408d806b18b1089e244808283e713ac33784d2829319342b04147899244a20a2c5671041050e1f7820304b9050614484ab2375048e36481230cde19a453341239382291a035c123020601aa091c06b02de05c409180f913f1048e07f806b9442148c197806b044d03b6406864a80d705cc51089e900d62cc425582890e2605c45058175138e05bc5238165064a0cbc0768a230d6a050409182cb03d62a520a0c94b129a05bc523817105ee1a0403d41238246104c1158783062a049409386e90dda11ec09f80dc824708ac09140ed845612ac14482cf01da048e0a4814702860c5437486ed143903b616784f9082608ac25582890f0614640a2814123d211ec09180ec80d71c4c510817313d205c40ba89c702de291c035851f0d2a07cc142827b050229dc5828af3142e289c597807b0826142c1d0817313d205c4505816f148e05942f285ff0bfa2cb451184f309521bba389ca210a460cbc36a82278ba62cba0f9ca2114761a54113817313d205c45058175138e05bc523806b0a3e0cac0b28325065e0c543bd86e90dda47bc51c8a7700121c4c5968a370d6e1984511855909f20c4459784130b0a020c54a802503e528e65108a3b0d2a089c0ba89c700d6285c51c8413165d28ee0b78a4702e20bdc177807b144e2c1234ac1711442282c0b78a47064a0b1c1678af30d2a288a51cc17313d205c4505816f148e147c0b283150ef61bb48f783a1146e2cb427984a901621e0c0a180dc946f17942fd8a2309f21a92113c175138e089c1158a77142e2cba51ac51f02de0a141408a2d148217fc1d04a258a3e0cac0b7883310561b04306865d0bca17ec5124a33863a28be31386ca945305bc0b882e705da290c513807a8d2b17f435b439982de05c40798a2700f605d44db84130582147c0b28399237e276c53286950bca34ec35288290d7a1f22513c31d0c521b2a512c6a514c9288607b8a208d031a0429a4a2182de05c44fec0fd13f91da65b9876904c501ae18e86630d9201aa50ec47b0246037250cca2101e6298a4edc0f309f229924ebc16f02e205cc4ed80f313ad285e291832f0ab6175a035c16f02e201ac03d4a158de61dfa035c3250cc61ad4506806b02de291c0b880f11415284e3a48b94941b05bc0b886750cd20412035c16f02e2199c0358a48940f281c759844d1fad281e225844f1d51280e0eb817c940333740518c3a93ff080c2b885c293eb12e4237446788ce071a4f3c3cb075117de1f782050bed279620b835a93c70b6412749dd85c208b40f449d98af21a6a4e9c3a9082a0eaa4e8c5790d561a624e7c4631969031622480c4939b07b447249cb8ae214b24e4c3cd074927162be91da938710542238513088926fe29b85650f9d26ee0ef817c937315b43a149b182ea05bc03849ad82ea05bc1fd807093531d6c0be499f83422b424a0c64d0c09208634f85db102740b42c847fd96fa15dc8bb47fb859e1a923f1d1950e211eb68839131068a02cc0bf41f18c760d143d6855683db07b419181f08fbb00542578425038d1f5e1f883528fa715bc78047cd800608ec11780728f7b0cdc19d86ab07ad0706146822f032607023d8c2890c8d1ebe182862d0d951eb68f087e08f43007c1fd83a68f1b1aac34947778f2a0d4a393c7270ee30fbc1f890788e9b0c2c0ad47358be23cc2393ce6b07ce39b2390c68d0d8d1c7618486ca8e330c1436347158b92163a37dc3b706851bbe55a86a48dbb0edc64183468db7108c2ea46d98c6218dc25886608daf1bec3c746cd81b6003233fc4d5088d19ae0da81948ccb12bc10c464587de0e4a321c35f038d188e18181628c230fbc2fbc3930e0a017a2ddc2fd02c516c622983448b5f0ac408b45ab8a8a0d522cbc2dd0d65154e29d855506a614963aa87e08a43118c65a83750431147621185d08a2712b40e3449589aa0ea222cc3b5071d115617e811302bd10f631591be876312c432f43a185361dda1cfc2e704ee1dea1cdc4f923de45bc3ae86a7025a0a9c0f0439789f200b42c4812d0de21a9a1cac56b03910d3e1e5910886970b842cf86b4866b08fc04c4331834a155c3f1818e865b12fc0744327897e198218fc4d508890ae60268049046e025a15bc0c501820a548b94273836609940cb4035806a09ca12fc03522c5096601a825e84af00d48f24255806a30fa10cc0350a25085601a825883f300d45eb41c7806a14920c5c035066905ee15b83170571018612b832104a900d601a80610afa2c0a0a6cafb06a504361d683e1074d04165118a6480d703d450640678a7e0852030c06700c2339a034c5c515762b02030ccf1006a) (ReplayFast.packedGroup 6 0xa5c1d84af38afa14d2578cf950bbe3e5a577d0990bb2425a574d00d0bbe402a572cf8115c7177c7c14ae18ad2443a554c56b15512b7e8a8805e95bb15b48654adb84c23b7256bd1670b1d2b462b291a4959f0f4c0e34acd8aee2b0452c4acb83b20722082c5650a860412563ce0d14cb075c1db91270e7a1d645324ac388a63b1a560c3b5224d0fe61fc81c6957f069c2814ab9a24e1cf255bc4db07412ace18d81ea956307f408a4aaf8ade0fbc29b911c955b15bc29b852c9557136c1d440678ada019a554c1d917412a9629b8f889547178c8424a9f8a6e150c7ae4a9d8a6e150c8024a4194820d1a54dc5e103a51b7e1f786de9533021402449a9834607fc4d44a978c6a0c143644a95877643f4725839095270bf40af4a8b87d22cfc40241058b92041206fd19501bd1ed63da84569513028c7a14a838f4a1f4a53fc53b23bd00e601c910294fb1d5451b4a7783ba297a53ac1a3140529b60d189a993520452534c2452149299e1ce801494c311345304a65973e280a531c7b909a529862258eca94bf15ac0e54a5d88922ca252dc4db0755282e34e8a0a94b307645dc4a578d72171252ac0850029294e042804694a315942b8903c838706540cc828d0385293e7e481a51f4d29360d18200949346e400a4a05940a163a523c5e31cf1290e2ee8fcc947f14ec1aa4a35946a005250cc1a7147e28641004a4195061e2a2e1c5650ae24172082c5c3020a045251fc1a70d9928f6242835694770c1c0af4a39a262441c3e2817d0686161c2aa4a37890a0d5251ac4bd01d128ce2568470945b04c40604a29882a0f5a513c04718860132512c2d903d5288e12882db0181288614a84b322e5287e0b88175008d2876256847494331be439e4a1785a20942506c53b165119f634f867c941706042c88a058fb61cea4fec091009509b62b887d8835f0c6c19481af04d927e6184863093d30be40c549e78792071a4e3c2f9138d276e365869293b30b5409b49d78d9218c2263c565076a131a4e4c9d3038d271e17d81989387390c1f38e4093830f9c74049b7860e058a4d6c5650a59205e40b8e74934b1e3c1a348b39c62209e0508e3e904b0c24364482183ce07940c54817848a38aa406c09f1c55200626583908ff707fc08a47f98ade39b23d8c47715111eae15390dc8f071e0c3d4c6a91c6d1e0e0518e6e871b0ed41c6477f8aee0e4a3bec4b301851d7e26c8810873313541cc89c307551d760518e388e5315a4633442d8a5a478421683448e431214307471b8ad20ed440d4713814a38fa354c0a31c611a3e270806a8c8715a45d543338bb20cca31dc527174d01ee0b5807a8c5705b4410414182d60502307c53b197917de2b785f68bf3059c307414b8aca052a109c4f70425173e2b48d188b2715a464a4259803209621cfc2bd073d0cc629e83308a230d74321450f8bb217e2286c5691b01140e29b8c1083a715a40e944a98ad2205a24ac2cf0d5111fe0b587a88217151408540e185a603821cbc2cd072d11662b48458822b14f408a447b8a8a11fa21ec54122250fce368872881bf12ac06f43ed89f21fea0dfc57b13cd06f60df832903790f0625587b08737006c4e443998afa12521c3c1dd07290d662a18a04866b15dc1c7432d8a920d52188c4f906210c9e181815e861b007c4d642a586161b1a151c30b02c50a0614e832684f712c421e41e1884e0cd20e0c29d0659064e17f872082cb0ce4093c1770a6904961f882051411048e18d832904d1046e2ef847a8217122c1aa410595761d1207dc22d041503e61948323049d038634782b081bf0a24324406b823601ac081806b023603e408d806b02de05c407f89f880f712ac144877c80d705c40358a0b023605bc4fe406b823601ac2c0816f134a275c07980e1021601ec18682a5145218ec25580fb020a276c18888250e36048c05080de8247046c4d280f302de05d44db89d701c2042c03d806b0b020a9407d89db020a0c444138a4505d228fc1738a43000e002451681c10a9615745c7880c81f7046c4d289d701e60384085807b145218ec255816f02e20ba451f82e714860a8c0ba89b7058201ac2c081650a46048c4068413024a03ec2cf8a4d005213dc09388010dd21eac3e4807f07820fb402883890802294a093c17502de26dc209832f063a173c2a88a2d03260832092c413004e07843af875d0dd21fe404185cf000e00242a581c11459048e0b78175136e05c42cc859b149a013c0148bcc821705d40b7811b134a03cc4db806b02e21b54368880d14ca16642cd8a4d009e00a45c940e182ea05bc08d89a501e626dc115880d00d605c411180fb0b2622cc45a853480f705bc08d89a501e60b044eb816502e20c94070850f0a22129425484ab14be296c31d8a33146a01ec3c28a250cc628342fd86b281c305bc08d89a501e6275c035858102e2038413d82890502290c31d8a41144e01ec085810513b628341888829103e20b4091850314be18ac38983991019048e0ba816f0236269407989b702ca1f2420986c1101a1834389410b80d60c942fe89d90d6503860ba816f0236269407989b70582275c03585810a3e05940b885230ef60c54376839b0246049c3c189db09ee0494279810b01c2296c2cc8007069220341c3854b1041049e028816f0236269407988b3116a01ac0b88523063a)))) (q (q (ReplayFast.packedGroup 6 0x5d40b989e1004e26aa0b7c17502de05c428f89fb004e26d228fc17502de05c4016802b135d11d60ba816f02e228c44fb802913650cae0eb86e314050c961db8b7c863b45146254253813630f2035c325063a0ac46688cef197615d4129825900d613040b8817315ea287c66b8bd101820edc159c4492219094e66882b319d20c9428f832b04a611d460f845313d6096457a8a1f19ae0edc5e842b3856630f40b881730136307c23280c08b671d643f48387039616442c785b30cda272a57ac16f02e20084613811894231e9419a49eb82e205cc57a8a11015e27aa5c4c565171126c64d88c58901315a44044c37840a019a619d131040130ae0d0817e872715bc1c94c2983b2204a613c4d709b60aca50fc019007b05d40b88a1f007a01222d7c325063a135403582af0b5e0c9418e8021055d30960b8817308c60302411c177105d203e29c882285670acc0b78171064a0c7440782b10042045a5afc5d916bd3066101806694370fbc1018a1a982f15dc0e44bf998c202846224bf58136307a5d6ccdf014630f2407c325063a0ac426e806a8b5f05bc0b88325063a010c2d7432f8ae2203a108cbad065e0c940f481eb02ea05c40248001000600648bf821094e729cc0e44bf183fa29b2108c4e304212eb61e7832f064a07a40f583d519a12e8e1f883569363029466f499f8a922c9a1e7c325065e00f40f4437f82320aba15ac5710395096661e80a118b10846035851f02de0c94291831d04b100f601e8211075a0c9419781eb079e0dfa108c33f039e0eb4291838907b200f44cf8ba304222eb40ba816f0a460ff4038421197460e24291832f063a0ff44d882112372065212cc25905692e8e0bb919a933f148c19f838907b200f41d6817502de0cbc18e820d00de073c195832f175a267c0dc8ba2975b31fc0a18bf09747148c1c48401065e0c74106832b064a2e8c5d68c9d17f20fbc10281a114e12e8e2bb814317462fd460ac1ff192243ca4cfc1cf133d2ebe0ff83e704b90dfe0e78c8906fe267e0ba817314910dfe4cf817723360cfc28f852306fd267e5d78c89133e32aa234c469038d304e25b8c36982315e48ee4c0f835a081c0ca4c0d896612e422140bb897202ea605ce5707ce3952604c2a71e9503a618c8317049d02de14a80b701d1301e34282a490df09dc1244869817203aa432c33b24051f061c584e90f821eec269474f90de21944348004835706ac3a7881490e305dc134486990c60714433486590ca0714434486f90de21c40024c05846e07a2601c81f17931db41544ad785be08dc01f81e893d30b7c0f447b785be00fc09c476785aa0aba2d6d1f10c95154e0ca8268847f109c11f445788ae33dc61584531a49115e22b8c25089e33fa22bc44b089a30ca0c7c2df031608d411b8014831b068c29e8bcb0aa60d4c59487910f321e4c27791310f8a1d240bf8557031e0634162827d094e17cc05682490ece1edc22b85ad08661f4237cc28b13d116f60ff85bc81b32b5c0e4400d8df24784006834501b211240614b2d88ca110c36b8be309351d6e3ad8b6a817702ec0744a45948a40ac7ad84cf2039291652284cd09923d62522cb2d1ec116762ce8bc88ee729143b94bf397e64044809844f1d712fce6018bf31d75300e229844d204d126625784989803057c0374bfb857a09fc5b947ad816e04da11fc23f01291bd637a81a10f5a00325fbc60b0c0612ec14b865e97df16942d08beb85c21aca5f4c4ad13912f9e4b289cd0b0a25825f1cc370c112f861db839097bb0c0c1354679899215cc33c4bdb93a647025ecc28b052218125ebc17b17ab0ac417e8118979f04c408c4bcd82ee3fca561c44b15852c362a18b0c83e314e40f84bcb8a762c9a315c6d50c5517e636785f8978b151c6984b3b8ade2cea597c389165d2bce19d8af2873315f41cc44958da212523d9c5750f652cce2b58b32978705dc63241e38aea078a555c0211555296e0108a5a977f04c408b4bbd852a09425ddc05f09820a8409e811e977315e40b24bb185a60aba5d5c6ab0d2109b629b826c974f0cec0bb8af2974304fc45a430d87f60c325cfc177077f0cec1df4b9387f60d6a5c5c6ab23152e268d28ac995920d4a377c5710ddd2e1e2a4879306a52aae2be8aaa94b715f452d4801a22220025c2c53f21652e06256863496ff099c104819896f315ec29a4b5d8c9a180a33ec5670cf92d6e2b68571209d2d662b68fd096af1aac2d04b558d7619e25a7cb4f0af215ec8484b4fa15215f4845439389960e4a5a6c23b012d2d2e18d86ca94af295c34d4b498a7e09b25a3c28d04d52d1618586ca961b15c45864b078a7e15b45834b43839e169257dc6ab15f627425a0c6ab0c152cee2b890548e971d2c0d54b39967241442b99060967315d42bb90c0966f15b482d4b358ade15b48634b338aea15dc8634b31895611fa597c56f0ada3e3a347c3f5038d0ace18e832505661a3a596c4cb20412cae7d285e115e12816502817c964b0a9c3fe4b218f1e2d7258fc4710dad0c36186835a963b2a5c3174a0b8482282a586c7d121c22c32589c7e50b192c360ff8d2a960f1f54405811a8f43157c5c846d78c9a1822186c30d0cca1e82366c1a5068a1b5c3664b058c9a18ba581c4710c112c0682085df20852bfe73c85db1ce92bee3488af785fe1b2a1d8c60b0c06) (ReplayFast.packedGroup 6 0x6ac50f412d89f20b3c0964ce386121b1a4eec5a113ba169266fc4af038d336e2f18f8299af0cf419d84dc956b1194221431182d213e455a83108abb08f42ae4b918ab22e4266ac5fb0cc1194632881c699a7195c0e3455d8aba1b6a668c2eb02a9333e25a81c6999b0a7425f91729997005c5b782df0091332625f829d0cb9324e3138c9293f7104c4fd4cc79992331c82681df1bfd33267ee8de703ba3eca663c1d903ae386a662c4152345330e72c82031ff1330610281ff1ccd051e2f18146940b178c264911c8fbf15bc0ef83bb0b9228122c7c0a51eed07e62e485650a06163c3ed87de837f0d3c0fc81be88b7116c0e34cbf8cde072a65ec3e703fe456265dc5450bc22e7423d41918322438c60b4cb9813a3a9a655ccab1afd0a4664e82911935329648c8ca5124132ae6558d68996f24044b785b712ed32ce298800107561c9c4b6474f80021d3a655c2611b392d1e5a3886c995308340394ca58b7223e2148c291053a0a6c65284a5884a0052148c4a502ee0a445274ca790ce002441f4291853a0a6c2528329063205dc10682911952329c0008531084a10741b28073074e32ac656c727191532ae0bb800910ea219c605c057181532a64368009084a210a653cb47030e0024212883e994b12940bb83191afe320c32986cb194e061c0bb8329063232941068910994f0a4449f8ca5894a320c252817705220ca418c820d194a240449681871afd32962df85b50ab2242a64ec4bb192d1da621181c6894b0a6c14e886102d60a5c4618291118a09d419083191936105c4658c9d0c1a109420e84231076232446a822b0daa327c31388d118fe129465288c705ce0af43b44ca5855e0ac434680ef0cc62bd44694c9f91aa232c2da88da993b0a6c64d8417119605dc1948319041a1b2c45f85bf11b5326e25d81c699333c9c2418f2a992f105c0e34c9582ee3252646c177191a32566cb8d650346359a648c1a71e2132360bb8a4e991710944244a4f949e06840d3900499133a940d28eae990f16247084b3391ca2ccc4b241f3871607ca642c1a31abd320e0bb8d791afe068c6cb4c8181e63bba63fc8c5019e234263ecc7d1266032c4574c7d819a033c4534c798342356a639c0b3015e2252636c425038d31ae1948c678632083262acf0d1e2a120c7874b4790c2061c433464782f23152285c177168d1416282850b131d0a0e24f84b9097e24c449d85f30506191a12ec1d904b9318e0bb826e98c300040bd82fb13cd1c3e1b281c681f3117c22140e981f205dc074820c8d4f12d487744f587aa32d2208c41109ea01fc35391ef0e1d317e8f1818098bb02d4059885c98b326844c185f31249315674780a31d59314e07280c0989f08d48d04c4785ae0ac2621cc431f61311675881dd1b85310e6048fd0940f281c7e98fe708a63ab2378c6f102553106225909a987f09146e44c3d8b02077c1dd89cc9877133c153894a95872b0c822844f1d892986530904898730b4c0f44c278b4e073c34a46fd9dae091484f45ad85061bf42f885ac8b370b842cd823903d529a65348ed8984b083447c4bd780022f5a60fc1d71c212fe60bb8bf5845a08325f6c8d90b0a23525f4c30b02bd2f6e18586c897a300045294bad8de20fb25b5c00105a22f5a5b4ce17054e37725a1cb4303b237f41da8e00968737941da8de89667250c4b38669159e2ccc0ef81dd1f7d2b3e7088acf1fdd2cee0d180ec966b0c54375c6eb02552cce6f881d91c091f0e3e181df03ae3daa3e1cddf03b2376a3dac0270052239227dc531166607b2250c4fb085612843da87c29667168411c81e8965701942004af589fa1f0620487c095e32bc40eb9055076e411a578cfd5076e3f8a567c1d720cd292e516824e947b05dc1378269060a18ba518c177037a22f443188f311d2237c30480c30be602cc4ea8eb3034e3b8a50fc2870aa219224fdc22b010127de231803493d727940e347078b8204fc38349e782320b5415841b18ada150c52541ad835a06c40c549e185c604da4eacd791393366c1228d60936b138c22349b388c200d24d8c33d22fd26be59585e315e126b65998b69166a15a482d49ab8afa0c32410c54922a62daa234c541135900f601e84688fbb00f45f446f9807a2f6a371c03d1391144e01e85128dbb00f437c418f807a063a347c03d159d19f601e868e87f300f41fc4399807a0e62336c03d13cd199601e882088cf00f423345af807a1f72291c03d0cc9148601e85208a2300f42884035807a00d212fc03d04bd095e01e825684ab00f412a4219807a086210ac03d042907e601e81f88a3f00f48e041c7807a071a0c5c03d031511d655d90f107e2080c2b889ff0392171c5a144718a72206a1e7c52b0db90e4601e8471092627940e342538af2049a01ec253175a00f46128c1e84b3124c63d42118aca2cea0bacb9d147905ce1e5857b0b4105c6264839082df176c33e40c78f461f4a035c4ab13dd00f601e8af504b100f601e8bf5187900f6063852300d60f64668803d002e05cc0b880c1089205d41e79199075a30f41a3878b01421e7c5f68c5307de0cd2063c1710a4601ac1ec8cd102ea0f3c8cc8bf880d7334403580c70b5e01ac0638aab1361031e063817502e208440278bd0818f30f4108816f08ea031c28f4475876e335a0b7c16f08e9147e0b8817313aa)) (q (ReplayFast.packedGroup 6 0xfb2282c98f0c2a262c33f853101963cac28285fb0d22136c66945058cfe3cac78c85591e5e15ac65d42f7931e0a0c00782f709df05dc13789330c2a12ec4c5447d82ee448472942f78506156c007898f02ee09bc499861b0c2a03444c58f291e320a442bb81d30cba3cbc5d584c1167d0a0e2ad800f1e66034400784ef1e66156c4998f0f05063e0463d9099090a1b3c8414283801e156c2778f330dd21414331893f05ee20c48ca89331e1e03bc09f8e770506223407a89370d121b3c49e908309f2121423e85f92132101c60681c68507000416a87ad02720abc489831905f60a0c5b191728dd324cc78785310d2624a43679083090a426463d84431f0203cc44680b913c11b3e25e89ea8ab7003c45d88af02ee09bc453861f01aa3cca277c00f18c50b9618b8870845313cc277888e801f003c64e862e82af29840ff8bf2801f18bc14886370a62003c65b869a801f18bc74786370c1a000433186891e220b9418b831b060201d400788bb115616fc451400f852205dc00781bb0ab62bb2007c50502ce17f4114898f12aa25dc49388db12220af413f821b00b22ffc5fd831507ca1ba4668815701de03cc066889d110604e46668025000e01f4007885a8453059c36782f7105a3cdc2df88f9117e3c0411482211216166c46e4f37928a2464465890104362fea788c62f052221c431b4f0191fa2fec45f4e8f8c5e0a4431b85310d2632de17c88708ecf043c3b345898b0e16244cd4c7994d23f2a576ccb715da16fc2dc899c95f7259c47f85bf12ad04be4b288e5025e223a32bc6d50da626622accafb0d56180c32b82390ab21b6a5fbce9118f23a3a32bc6ab0af216843018bf70cae08625fbc6ab1e022fda71cc30b00e934c669880a11a663de2698cd311ddd322622184de878f0f1c0e34a91952238e46444f0f827a11dc63e80d710d93c0635586030c9e15e410c85a09dd708e42ea44b18962125a763c48704c224ca669c0a51ddd2d0604e8e9295f72e2c2bc86ab0b46107c3018b41038e193c57d4b418af22e2c35585a3083e180c5a082971dd61a4c168824f1e02334c7634f0d891641ea780c10f038e12fc0604ec7883e3b1a775c57917161aac2d1841f0c06071c32b864f16972d2c2ea4ec78baa0c6c157472b8e560372543c3f1150d1c562b2871484cf099c132818a8e0f081438343a38afa13541d14db39b6607747274b558bbe2d52762c3cb096a32d201ec3cb007a0d3a38cc6290e3100f665a8417007902ee14a80ba9d7b080c69b4ebb8dce0cba75cc09d1dd53ace2a390fe9d63005c0428c008dc307f43708c4a9d5f19345828ead8c6a1b0c1344ea9826246621fac4d700420e941fa84450a26111a752c5bd21c62c2a74bc6ab07b511d61f885410af60f2c23a87769d2b1aac2d14e8d8ce21712725c6750b89390e7068ba981463742568cdc90136374251dc071147601ca090c203065e2ea456840c5a25a441c019834702420312617c1df185d39060ec8c169c7306840d38ebc889f113c74c8f39089a3d12227c44f1d2e114c79b4af9834e1bf2227c44f08963a52553c06502c52a3e5478aa7058a2be2547c2cd05922a3a70fc19903750fce2fa80b507e50aae15586929c3704740af4e018bf611ba6b1c0a11ef535761228f308bfb0b742fe4c85815e02c448d4a919ac632146ae42f58d9e0bd45484ded897e0a7432f4d898342068c6c44ac383fe08147174a619586298482f4de99daa3b6c2258ece9bc305e44ea8ded034a37825d6ce011c3e07646f445958b2a1ad22fec2970bfa094217bc2f70d8104b65d6812c9bff146c24b4df1883e071a1e2c3c5038d379e2f187ce975715e45d54de58af60f7a5b3c54516cd377e00f846707ee0d3a6edc2ff0d91370e09880be8a1f007c1cc41618bb205842874d818a5248326bcc31906420ac26b3c417084a01c26b2c4690a820fc45374d5f84c228aa59fc3e7167e10f26adccaf065934f603689b69a77135c3ee45cb8b960d1a502c573140914962928ac49a730ed40a14cfb8ad233ea69bc53b07e22e22027c04f0b4e46cc4f043838706025c69ac4210b49021e00b80869a67028c04f8e8c9a63029404e80a11d2d283e2b78a0f0c8b15bc32246118ade1842697c4931623110c4f28cce8edf14fc2ef8b10873f0af41cf876f055134b65f981a1140d053e03f814f19a104be11184f9025d1b7616886dc9a5710540e34d29867214d2692c01b07312e0625b8b809a4717640e94d21862e0c8c1054d1f877a07742c84d1d8886123c0e34d1b878a116a0a6c541065e0fc40a64d1983ae305a585c1ff1615345e1f7856f076e0e3a135c28b04d60c5c1284d158476024a689c6e122b92ed61db8bb49a230ef440d4d0f802a10941be4d0d89aa45aa511ca230185342e2238443098211245704d07823216ec08e4d05803204c440885a90b76046267fccff0a59340e1f486e499ff1d548f08355195f11dc65783448567110c26082b299fb0c8c194825099f70ed42f34cf987ce0ed45e54cf787ce2ab43aa8ac495bb159456e4cf3875a2aaa086c75523c20d4c086834299e3080c8734ce78dee1e4c673835299df118c8ab4ced875a2b9a674cce9068533ae232915699d3481451f4ce780ae002a672c9e50a3d1f7622387dd0889089e1dd8144825f04bc0138226943f019415141ab8aa2) (q (ReplayFast.packedGroup 6 0xafc18a81bd118a235c1bfc6171e650c56131863500f60aec799826300f60aec007831319320dac67243138d4e071a15fc2630c6a01ec15d8c8d057e3bfc15d81a31e590afe03d81c702ee0dac3538c5485773c3c63e885e84c701ec0078177060a098c1948291051a0a2c14781c7041a1a9c0bb82bb06e612d41bd80c30c120afc227891b119e3bfc6ae8bf6857f05dc15f42bb82ee175415d81a506ea12d40618609061e0afe15f8157115a033443b430f8c12113c48d898112fe3bfc2a886fc834b05dc0d2830f192a0684648430f82ee0afc1878315019a22e418988b6862b05dc43f887d06271544802430f83fe362215fc8a3019a219a0d2c177034a0bac06688b911460afc45b42eb82ee21fc43e8867057f15447db81ff1f5906960bb8c951df6069478242bb82ee227c43088bf019a0aec77e81ff1df50aee46188d7096a030c30488cf1aba17cc74c4263801e0c14438422195f227520fbcd891aee06947db4153884615820a8c17702a206940d38e4482a305dc72681a11cb50376101817703fe394a05dc0dd179902de000815080f722bc007807b016e1b0c438893301a202ea0a8c08b00dd03761028e5c817b05dc0008d67041d02ee03d800f016e1b0c4388933115e02f44a482eb02ee3c6477f8f0b03fe241c1068bf9045e08c411988eb11a2213c4c481d903aa09e40d1862a816f198c05e80bb1316003c06e8683016e25244c682c309de05dc4578f331e323c2c793854701fa130417586631dde0aa426d87751e521ccc2bb8a8b02a102de4a4898d058605dc1378933115e032c43c8cc9097e07042f280a70bf225e430584f1016e1a9444b882901e61baa05dc17704de24cc03d80bd001e088405d868302a502ee31c817704de24cc4c680bb123a18142f881f681772634457817704de24cc06588790c72252400080bb028225e43018117112e17bc0798f7e844318e403d80bd129222bc007800101ba1a0c1108141022e320444b4221931a18e4131891c82830b6c127921704a103760bb826f02a624ca03dc8af017a2524175816706320ca419082750522262c110887902822474145829318fa234406e807b05820afc161889711d626340f4803f0b3600542b08c8c81bb05dc10d820d120d01ee25586d3062a1e1403d86ed102a001c06e8c8d014e152c03085e50c95050611088790522262c3698329063222bc05e894905d605dc15e82bb04de0a3430688d1041a241c10d81410a96154436d89888577090411088790522262c05e800f126631f431a81530d062634131c6050e690886148898b017a003c0bb828f052a24cc31a891d02a61a0c4c686050be23cc40fbd00904c242aa0a9c949115e05dc0008985023e04047c08eef04c23d5a05ec00f0d0a263405e81f7061e31f443c822105220a540a94221817a003c342898d03ee0c3c63e88790bca1a342238a17123a17d42f88979131612dc237828106ee33320fbc4d3017a22bc00782ff0d1a261413184ff0d0a263427586630442262c1488871126631f4177887905762474164827703ed0aee00082d106260dfa110c4d3017a22bc00782ff0d1a261413184ff0d0a263427586630c3624cc63e82ef04fa21e411081f705760b24167891d0626225a0fbc6d102ce05dc352881f10560f943c28155042e01440fb86ce84431b440b38177052a0a6448e88d105921a9440f882b07ca1e140aa821b0442014448380fb11d5186e342898d0da20bfc0b3817704de048c134828d0c1a1b741068275051e234448e890710f20b24179821b13e60f02269c0bd115e003c17f868d130a098c342898d09d605dc3318bcd09a6186c4c586a31266048c134828d0dba09d414788d1123a181443c82c91f7612ac59d46a3979a096c13086352081186e000829110e231f443c8f63207e12fc0e08119016e02e430544d3979a02f40078685131a1794187893318fa098443c90410c6a12fc666861b05010c3e0bb826f024618a436e8153931617c448e40bd9e3222bc00782ff0d1a26141318685131a13ac331882d017a24cc2f282ef02a60872131c0ef01ea0abc16a889682a70bbc27f84eb0cc6054c396872f23de1eec3b586a50d46134c1878a9b04c502f60078685131a1a3417f80011e62227448e8a1705a2018414882af131604642f780bd12f1227677f8f310d1a111c79585dd02ee3c2c342898d054209046ae85f11d26262c6098ce51e4e15c42a490da905b1a344c28685131a13ac17f816702ee198c137812304d218a436e820d04ea262c48e8605120e17c416482f31e261b440bb86a5105607fc3c28907042e0832367c18b1a42241a2adc483090e3c6a17bc4871e190a0e4a881c51219003e141800f05ee1b3c2ad47ad834235d2367c483091605dc1378f2b0eca31ec22186e91dde12dc148865d156a2d022adc2f70506156c007817704de1b3c1ad8765193a1ba23b2c6130c2e24fa374c9a30c3e24ea367c17704de3c9c28284871e1e24fc83d8613088624ec05d8ded19922cb40e042f78506003c17b898f02ee09bc49986150a0a262c1ad829109762e441fc8989041e16dc483450582ee3c9c1308ffe89df12ec4f542f78ab6263c141800f05ee13bc4c7817704de24cc30a898b0522197c32e850510f245cc30dc379038d17e605385e50bf617fc05c898d123a225c13b82c90eca) (ReplayFast.packedGroup 6 0x106c5768177060e3402285c0570c5e003c309850b0dda0de40d586cf02c60c6418d8e1e8ddb05dc0d586cf02c60c6418d81b88dab1d944c786151265142e181850a835705dc18381aa8c27015c20b8c9f00ae129420b86d50ac218bc0bb86ed133a262442a887d0c2600243788d7b03463612376c057094a105c36a85610aa21bb437888830b6a21d2378c0091b2d1bb642d85b519151b564d189990b6a25c2367c0010d87105c039423391ae20ec43088c911a612ac119460b80021a0c342811c815f221c46f80af10c5015e2128057001e0c2c20b86eb10e116261e9871d110d02367408e7b076e36fa02bc00f0616000402b86830d0a023470d43d387a6009c2c443d3906e00ac447439f988a075c0ec8dca810713f40b6808304c61c341c584e914c508ce0b68af4811b023436141c1909205b41cf418f880a1c9c4b7408d8d9e18d4148800f0616015c171818b0d06111c0bb808d0daa08cc09d81c107a61adc757841d011a0a444f28001009632d40c7838087a714c41e98665009d08ce367863500ae1a0c22382910daa17f428d80c322e608cc2f2860a8dab0a4428d8cd506de3802119c6cf0c6a0a44007830b00ae0b8c0c5808d014e2fa40778131042e146c8b980b90466182e1bc86608467198c367863500ae17f434282e70d0608cc2ac860a8d1b00ac5a18e108c1707b40b685310002274c4f28407082e10741cf860b0de2098a02bc00f0616015c0af86518a62042434640578466003c00086d5083a015c0f6804901120a8a02bc41700ad162638e8846872f162432842cd82ee37dc6f781a11a8d015e331800f04661074000804d0daa279429883a7084a1cbc02b8837110e224444d8cc700560b345d683e90dd9015e2988001074e1cbc026871d072e14c400083a70e5e1c740268c870a6200041d3872f009a198c02b883c8e3b1ed4016883c8dab0c2c000853109fe16842d1842117f21b5202bc5310b4207b402b888711221bc6663802b0e39015e29885a103da1ed402b839791ea1cb44b940578a6216840f681770de20144107874d01de0e5c473805711b91cbe29885a1000201240f6884712ae223c4e687b50e5b331c38ec3e717591bc60f687b5059e1bb447885831c211bb61118589082104be09788468467003c18580010832109c36a817704660832375c30b02ee0004194820d0dab01cc15146cf968a003a361c2a3001d1a3608386988ca323c42c188f489a7033c2694629906e04b442c42e79086210442282bd05cd182e30588ea84c724ac4b0894304c6245a305c8f111da239447486d509d212822fcc001180e1a0c08e42e785ce21bc5e4876089df249448b88df072e222a1cfc92d12de251448c82638daa08c6173839e819b3f3c0d190a080f705dc275807b017b13bc841407b9d8e122c18a8fdb216a068c462401387da13e4378400f82ee003c03d82630a36279411880cd0522004c137865f017a0aec1bc8ccc8a0b23ec06b88a2817b3cf438e84831c7617e420b83f11201004e13189e5001e1b0c0098417017906ae117820c817b05dc25f8483017a22ac48081ab1092014c71781ff1c5906ae03b8c8a817b12fc24180bd084a016602c88a300ae20e205ec0010a6238cc1f38e35016f10741d3405980b2015441f4013801e0334314826313ca01ec15d8ccd017a004c05b861b0846069406b88fb1272105c2dc892c834b05dc0008531114e228c0c38425082e107441c88ab074e302a066c26300f6003c0bb860b0a0a06ac3618635041e21c4146828f02a6129432880cd034a227a328c4a502a621840d2c423034906ae282860b0462098c28d807b001e05dc13782bb0356192e14c801322e51756743906303fa23ea0d5c17704de186c32580070ca2229c45c827d094617544518187043606ac21188b68ca3054c0bb80d71276128c328820f11f51946143800704361b2c18d86db127215440d58e8703fa418a325c51b22e618ae18c86ca8c3b3ebc0d3902e8a0b098c282800e8c37231406b889e8c17098c007860b0a0b120c18485048c1705dc10782311e66098c00786c30c6a21c4146828f02a6129464688bf01ba2b0c5e645f982ee3c8478a81fd1c7517560bb820e8a0b05dc365820d024618d2241c00100de106c03a42318c1a098c4f2807b001e05dc137848318f619fc22384430d061a3422482310576122c2ea85051eea229c49480f31119175605c813706422f92118c60d02ee08c430e8f0b0a8e3c64794857703a63cbc2ea83ad07a2206c79245d59e3214c461344ff8a62105420c85a0846305dc1378001114e08c4496871d083623ec421806f00a638c2118c8a702ee13fc7188059046113fe0008d66890718340bb826f04c6279403d800f000214c42758315114e175427f84830ab617e4496860b00e201d421084270112277466381ed11c1182e0bb8e3303fa08c602a88fb10860c24118820a8bf305dc13780010e3a106c47d806f03fa38ca27fc17704de229c0008d67084a105c27f8e368bab229c069807a89ff210c02a892c89df121484c44eb98aa13ac80d8485205113ae243848b202d0c561308c9884c7098c15fc4bd038d098e00782bf04c60da467243138bde03b2131c07b04c60aec15f83150626134e64c8f32897f05dc000820d041e08c403843158ca218d215fcc9b00f6098c15d81770c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424328820b00962cac13a8877130225644b4897b02d60baa13ac49f08ae197c46b88d111a6232428088ca841712d406181770082166400a86570ac20c4c4ea820b08ae281c5f9865f0dfa0cc443088d3107623542f980b309ce104c250420b90ee233c004884c81db0f6402b80370836003c148829f038e0c3c04c84b50186127c63d80ef02ee00043318047009a082c5e8806500c609bc1ad862f0702182c375854b151e03b2105c4b50816030c24f8581052209d4194831902ee14c410583830c7e001c1bd85990c562a3c4c183f3112a13e453543d980ae00dc20d8291053e071c1878099096a030c63d80ef064205dc298813b06ea17e41ec85a70c1616da2fccc7b096a102c76a84db0bf22344467842b11a517e625a840b0cbe191c4744375818605dc491886b1186237c48d888b1a5a0b2c3df4099896a030c1488321065205dc1b98cb506ea28c41ea8099027613d443588c31116321454844f582ee102c54888d7119e20ec44285f3004e3732187c057038e12d401b8321065207a427a8321065207a402b800f0522106c14f81c7096a030c24f8c7b04ea0c640bb866304de1834317820d02ae1bac43b88cf13020c3c3288983112a17c43e5430f8186182c2cd803f0ac200542fc830e8dd705dc5308bf30cbe07fc45f465f82ee2fcc5038d2d034627541bd86fc82af12d40bb88f902ae246a31fc56102ee18ac4678981120a25fc2a886fd1f5a3edc0fe8e4c8c5705dc5038a6117e61bf440b81a303fa22fa189c5610186262c468887912f2247418985f301663b8a1f9c86b10ee21741f988808a03140436987c08baf1aac30245858c6a1b2a20dcc7b006e0a44007828d0526161420d86e90c261aac05f85d3a33a13ce31a85d309e621fc43588770be6102c76d44f389e624ec48989310be602cc77245d3931625e448e85f318ba3b6a2c2c28d052218d431544f3819e3cca175c6d315e900de01b8321001e0bac35b841b0ca22fa2175c03706420a4418c800f05d60a2c1258635026e13be36586e88627262c2a8898885d70a44304806d80ae333a01bc3210522015c007806d0516071c01b841b0d6e12d4304403785d601b4145865f0652015c007866309de18fc0e384b506421adc24f80bf065207ac1488275006e237c491888b1186249448d89210596154418940378522158419086b7065207ac0bb8c79006e102c5488a1f002913be007806d05160a4418c86050c16057a175c319001e0bac0af431389e60c4a076c29104ea22544c1898109f217c4076440b98ba31cc43b43118002011c46f888b118624844928841004e161416642eb80da0a2c05f865f06420ca40f582910632015c00781770cc603bc63d8a5b038e127c2eb862f0dd60a8c305820d0ba6181432b84ef05d6247446f89191116248449285010816161418842eb8ac231e477f8397006e0bac2fc808506ea0f6c25a8a0712b117e60bb89d501b62a42277c5610c0a13bc1ed8085194a1bf44ea85f9034e22f22fccc7902f22fb2277c5610c0a13bc63c86fd072e258c4b085511191175e631806c8b6f18bc137406d80ae071c25a8319001e058c2db806302be01b402b865f05220a7c31a83290182018430185f90ec916de007831900da058c1948177000232a2036c057038e01b41efc4b5018101b618c800f052218d403686cb083501b632f82910632003c0b18065002a0004190832903d6011c03683e102be015c0e3863502ee17e430990410b6e0f7c1e98df91bb2373c6a480db168d16de190832903d605dc1b9835f0bae1bc429b85b71f5e3f847f681ff171116de2db81d90e59197e18c800f0cbe2a9c3a647658ba62bb23a6c321065207ac000800f00ae197c3a6804d063205dc0e3815f02c6296c04283d706e606f23a6c291051a18d41948319013202540db806300ca175c367c6cb15d9197e14980bf051a0a4431a8321065207ac02b800f0002011c367865f05220c6466283df07b61b2c4e284670c111b3e0008321065207ac023831900ae003c36783db14b6057a367c00106420ca40f58047052218d4007865f87a6197c3098e148cbf198c5f480ef0bf213bc30285899c2630fc6f140578846015a285c1d9076a2eba20dc321063214c4349869102260aba02bc057001e106c00780570a160a4428d85890a961b3c32f473586460832367c7350c6d1b0e5fc8aec8cbb0c5c5594589883a003c02b850b0522146c3a686370cba1ccc361876513ca07b41e98589198e1b3c20b8aec8d9f05dc0008531041e1b3c02883a7175a0f9c424896f12ae161c391458991ee23c42db85b50d9e239a1e9c3d30b1223921cfc39f1b8d1d9629886e902721ab416a86928d870004025804905be1ba40f5831b045a1b0c0ad474d8a160a440078735860621c2399c53116ad1cbe44888490052255a374c5310212041c34d46cf82ee1ba2285c057001e18bc28586cf0c2605dc00085310836105c5768307041a2fe40d583290ac210741d3804b0b4a45d41b8872f1fd6388c8618c3d219d1cbe29885a50002012c39685c910aa2584478802b16851cb60bb8fed2062389483286ed83461bb238ec9710aa225ba378c177205e418c7f58db11c460684376c1d71d491ba6036820e8b6f23dc47885b711b91b565a8817c8d9f05dc1818faa8c271b54374898a8a17015c007850b0837) (ReplayFast.packedGroup 6 0x854576428182a2356213ec51b06ce125a131c05700021a14341811e84272d1c109421f85c23012094c1291bd223a202bc00f095e31b402b42138e9e2f320d5c627093500b643088d7095600b20b4c0c10c060182097c4f5118504b600785310d5615645c585a3095a37c2094cdc91d4e075c76140eb887e4672057c21f045620fa036c8e711e216d447b4057801e12bc0e3841d0846101c10a8057000214c433181290636085c191832902be058c077805100e6018c0d585a5015e093c12880a70bca33ac6ff849906ba0d9c306917301d6195c318806d02121a0c1e98629025a0a7c03f87e3078101b60368001009614c41d38169042604bc1198857106a214442484ab15e904be4798863025e20f2109c96310e6211c097c009166103ae2ff85fd0ca20302057c001001e12bc0e3841d0252085418d816300c6012c21185310b4a01cc0d5815f06520c8c05780eb22e628bc37485cd07a645e435b85fb22ae32d424c8b1f025e02662058099111504be0bb8a91073e22f2075c00f095e071c2d7837906ce03ac1408ceb092d02be000800f095e071c20e8129042a0c6c0b180630096108c29885a500e606ac0af83290646101c05780070b5e0d9c0758497014e455c23288690d6e0f4c09783971c2102be00784af038e108c32b8001083a04a410a831b02c6018c02585310b4a01cc0d5815f01de0ca41918217074e015c331917300da02bc13182130212194409d81690d6e029c06185e505ce11b411988df11c608c4470423380562d0c1664213801e12bc8b981c702a6000420e804b01de04748bc84d91bfe12641ae8391160628c427a8374815f003c2578129065245cc10a831b02c6000403981ab038e054c2118657083a018c02585310b4a057c077805702ee198c089810702d20f4c8bc8a91059a02bc10986310d0a18146f08310842714c40008215095e071c20e83a70846126c5a2835d1686259c4ab85b512c105a611988ca825b2204096885c8253003c25781c70846085400080b501db01cc1518aec816b05dc183820c80af003c0bb80010c460c0c0918215095e071c2128ca8806f42040948fc2805b0a2439583c0801f00b402b81c7001e05dc5f4815f06060c1c31b8037016a19fc0769099201641048418f3303fe121448340ed97d212ec30940b5801e00b45f4815f060618dc2988a930d36015c0e3853309be46ac07c84b70c263e04043c09d1db901ee49688fb0b7e24fa01bc531001e00b45f48a930d36057402b81c70a6612d44d591aa805b015c0e3800f005a1ba418586cb097602d2016c16900ae071c25a84bb006e01ec04380c113c618240168c7b02ee100c200836906be0dac55581bd0b3a03b20b4c057038e12d425d803700f6021c06089e30c12003c0bb815904d202d413e408780ae0afa03dc07b18f603bc02b81c7006e05dc0b484b506d20d7c1b584bd097603040de8a3d05561824043837509e6102c76a8a91090e113c467416980f6015c0e38037097a12ec25a816904260aae030824f0d5a180a109c0b502ee00dc007821302b209a4304827d89e61b2c3094213805a015c00083ff02db136c683416980f6015c0e380370a6202fc06084b708d602d41288a17062e0b744ed40b5806e05dc756862e810f18244c5889712f2247405a85f31db501ee02b81c70976003c374830b006e05dc187406d82da05ac41a402d80ae071c25d802c80c7000411b822d00e500b60bb800f00da056401b826914b631ec0778057038e127c031807b06261ba40b4818b010e173474b802d1316225c4c7896b11d6084c4ad41698a621ab4155407b82ee003c0368159006e09a431a86cb001e01b40ac803700f5018e007806d02b200dc189806300f71b0c298859b04720954349406382ee003c0368159006e09a418986130dd2015c0e3849f0cc6018c4c58933112e263c4b588eb0da609f40b482f10a0e0b2c3608831106646543c28649042e08942a5807b0ba22622031c06d001e0c4c374803702b2018c03d8cfd02ee09a43098057038e12f405f82eb896a13ca03dc53104aa062c357869280c7003c18986e902ee01b40ac803704d218d452d835b18f603bc02b81c7000200b41eb83db010e2f4402382552342018c1b9807b05d500b631a8613093e000402683151c2a0f4c0318001009a385401688e711ba16fc47b402d86b600b425e84d310b900b60168afa862b24ec496893f111a238449582138da6141c2048212862705dc007806d02b200dc187c2690b090bae31a835b05d624a447d88e1038a3c842ad8f1c85d70d6c31a837f0c6a05dc4c5893b121a254447984eb038a0c543518f2080db003c151806c853f2684096889884eb11ac2ac4157840a080c5e640ed896a05dc107863f02ad01b602b81c700da12ec317409988163214435406d8132003c3748057038e00dc0768163062e12f403681c70182093c25d820b8c1213ca076c17717b902660078057006e05dc3068bdd1936184a01bc057057e00dc007831902bd00de01b80570132333c2ac409980ae333c04c828b052218d40308319001e13bc0604099883631ec077803705220ca418c8057001e05dc0e384b501860c3c04c80ed11be246c1ba8a61020e24540e28c2481db00dc1ec8ab700ae106c0078291053e071c1878099096a030c24f825b18f603bc000866301da)) (q (ReplayFast.packedGroup 6 0x7862b58d1e838315a41c641a58bc619e20c7c5710ffd059e25b8cd482af12d410c41558ad629620a8c5df160d0506326860305ba1b5a09cc1ed046a465a008c42500222d3209bcebb04d904be0ec873d0eb205f40c081cb072a09fc10d824305d21de2096c3b503b2443487b84c30f161e3c87887db0e7e072c1ca859102fa0604174821b05861a9413f8d8281bb15045d140278c6e12c4318400f801e12bc01340cb81423cba03fc0a11e15015e0508e3080ab255c4548055108d00a645088e700aa20f2013c00f042a1da4065807f004e00a402b800f038e04b420e80011ace0372094caf1059903762988001074e05dc10788dd120223fc485858701ba0d741b380bb01e903ee6d981d703b236fa07ac001009622fc46e88ff046620fa03fc07f019707d402b81c70906020a05bc1d703be399203fc00f00fe032c14f81c7000214c41f080b6819700a403f8027038e04b421280ca81bb03741f883ef216103ae7f183e71fb9037606e8e4e8197107406540dd81ba39840ec8e7c81bb27040ec83e71cc5032e41f88dd02ee000402588ff0d1a0dc41b781bc80ff015c0bb8001041e359c0e3404f91be218c05988e8807700ec62c85ef124501362228498807717d462c4027801e337c026832902ee0c641068027051e0a34190800f04f600a402b8531094a054c241804f0d6e00ec20e85a5083203cc04188be809f015c026832902ee0c641068483001e009c13d828d02a60a3c252851b06421ebc0658029000214c407a8693017e289c1578093008611cc04c8a31152204ba026c00f004e1ebc0bb8123004e00a4007853101ba062c17c86930d6e0134027852308461692027c1c70a2612cc511404d81ba14c4013818b05f21a4c35b869b0196003c014804d0276148c05d804e809b03ac2918001009a09c40bb8099196a01fc0e3826f091e04a203fc5310002013401d807e81bb0b9401340cb801e05dc2988cfd051609ac36e82510c5a0b743494027801e085401340b9914a244c48d886b0196113a03fc3d31b9101660bb822f18ce06e2013c057001e05dc0008027041e02ec038403b884e34d2013c02900ae000403a803b01de03ec05c805911ba228c48088fb107e059c1778509081a088c0aa873107ca1bcc03f8027111204dc06e88f9058a09dc5ff8b72826f23ec45188671c92032c0eb8e2e80b3015c02c40dd85b62ef205cc0bb001d01660008075010500ee02b800f01ba04dc02c800100ae01d4014800f1c92020c71f8e5d11ba228c47e810103b2075c4848e731b6e44cc05c803b09be108c12b413780b203ec576800100ae01d401485311c92020c71f8e5d026e2374451810103b2242473986830b4504de4a788fd0b72251207dc057001e037605d82ca80b3000402b80750052003c02c80fb15da0bfc157832305aa01341ce8001009a01d406e40fb800201d407d800105aa276415781390632012c50b8427038e12b43be40fb809a08fc06ec2cb07a636da014c00f005202ee2578c6c81731c9c04189008053003c257800f042a00a2041c0dd0175014e2b78a728053014c2cd805702ee0004038820f15da000429880530d061b8c0e3805702ee01c410782cb01060b842cd8029004a0de420e80b9001e313c2b08c93145e1ccc32e40b986ca152c19481eb0b02063c3918cac8107014c170859b0052009402b800f02ee000433180b9046a06f40dd828d03d6001c18c82910526167c10a8071226603ec36786310d0a1a0c0e3840706ce063c6568cb3015e04dc2dc80831146040447e41379156251408081c08173014c170859b0052003c0a0821500ae05dc000807101e6083c00a8aed001e00043418263038e1074024813704fa02e4222414180a6166c02b800f02ee00040a088bf041e0854038414191aa16e410a88ca80a7071c211805281e705dc0008071041e0b2c0a882811a9e068c6a8405380b200a4079865d038e101c0128057001e0004331804905be07ac10b8329046a08b407a8a2f0282014a07ac5310d221d9c349405380a60004037856102ae06940f080f512c6154473841e18cae22dc4cc88551242266c0b382f3050e01fc1648a1481eb03d449289230b06154474240f59ce2154442b80f51341069647c890b121e20fc07a88fe82af08541654053913e20ec45f88d911922354461805301eb0b242c1841081e714c434785a0805300a402cc523001d00a60f681cf001e05dc014859b047213ec61c89e9062e0b645fc8059084e07840e3851318a612cc2d7809903363adc7528ec280b314c4349869900ae003c000806f00b20e9c27f81c708061244365405980ae000408b800f09be1b2c24787688053003c66f81ed0e6614c42d082e103d233f411a83290636015c4ee8001043e01bc00782ab176204e407a802901e601640ab883e80b3015c02c800f034a014c14fc2151201069602b800f042a22aa079c1ed0a62277411a83291aa605440a98c93053d00a644f883b117e232446a88c3118e221402982bd01e613dc014854c81eb146c02b800100de003c2988367042a0de41d3866101ea227c41d88cb118e221402a80f3138503d62988001074e015c037800f15da1a0c365862d034a063c65980f5059701640ab890081eb14c400083a701ea1c743978dbc81eb16e44e180f511110aae0f685310b4227740078263053f) (q (ReplayFast.packedGroup 6 0x121478c434b801e05ec266894b0c160cb429880010752161c7b1858311da0d2c4ca86690b3e265a266c00f02f6161c196859d07560fe41c5853100020ea41d681770b4616d42ba89490b9a07d441289550ce2199c4a9834b11c613347bc8f4b1eae10ac0eb81d90a92206c6ee8f7d07aa3dca266c57502ee13340f1900321e2152487645cd8b6a0cb41c585a30b0e003c0bd817711fa173426681ff200517362da800f02f616744a4832d0716161c1d583f90bf63de22dac32d0716168c29880010752161c30586750cde160c2da859f8b3e1be22dac00f134e0d2c47b4583801e075c0ec82770742160a2d1c5871ec6133481c459f8b3a003c36284bb16390eae29880010756003c0bb830d0106083c64e890911fa2c7433a86c5122116762988001065a08541d543f9865a0e2c2c3800f02f63dd427d907b099a252a1c5c0010a621f72196c587001e05ec196838b0b3a17342cf89b507f23dd461d903487f31114256800f02ee1a041fc86c50106083c48889090cea23f22cfc32d0b3a161c2fa82150716003c0bd85cd129613ec2ce86290b3e05dc4f2844f038e168c1b581a3037a234a2cec38b001e16d427185f2885b3ddc1e8c0a11e510e2e196800f071608544da438b8b0e003c0bd84e50b6a17fc00784e50b0e16d42fa86290a920cb41f085fd1ef2336c88e432d8b0e17f4007817b07a20e2c27285b50c5216742a485ff1ef2336c2968755085a0cb22dac00f09ca05ec7bb860d0556252a2cec587001e05ec2fa894b09f60d6c25781c702ee0d9c1b281bd0b3a320c469438b87a2161c2fe800f02f617342cf84450b6a17cc3148627128a252c1c581571285189e2238445095a003c27d870f0c4d18a62c3800f02f605dc7ab8c3b1799189e2238445095a11242c3800f02ee13ec2d1853d0346071c1b38787037a19dc46945f3801e05ec0bb900120f218343408f2904de423c13089288b6b17341e8844708ee111422485f30b6a25b41f3860d8b0e3ddc15390368b6b161c2fe86770b6a1524296881b0eaa0d5c1c581031eed17ce2e6844508920f442c385fd001e05ec4a2894b0bde17ca2fec5750ae640da2f9c5b50a92161c876881b21e20e2c7bb87ab206d17be2228449088e11dc6c045b58b0e05dc80084cf1ead168e2c3903b054e3dea1e8c3d10b0e003c0bd8f7320d617cc81943d1801e0f447e284e30b690f462d1858707a217d42fe800f09ca16741b9c36f06e6071a2e8cfa9200516760bb81bd149e234a1e8c587001e27dc01a846100c217342cf84470b3a17bc2e8891f123219bc1c58925122e1ac41e885128c17003c62145fd8b0e003c0bd8d751b0e364c2f9c4e31875168e2c3800f02f6168c2e685b50be617f42ffcc3b014a40e22fec5f91ef117ee2428eee8bf3028c77745f58992133c7bc45f3806a0dc422d45ef8b3a161c007817b048a40fc61d8f7e8ba3161c007817b1296245426782451efd16d62c3800f02f63ddc81b82a712960aac4fb82851da601842da908c8b9b003c27145b5848a24522d1c00f1e96167c27289f71971167e2c3800f02f63d2c7d88c3b1f8916762c3800f02f63a7c61d8ec28b37027476f4587801e16167c180a11e69160e81e90a9054e3df22b0c1d70dc1156e10c9143185915462bd85a68a9b15ec0b98beb0b490e6e26b8447042a0e6a299c57b17dd0fde1fb81c68a0f0d740e345018a0208141018ff68a03395c0ff8e6289ff109c03944fd803606fa27dd0351eea0a9c842437d883a0df227cc35d091a071a27bc4f71c42075c7f244f783ba12846f540bb803e02ec51d44f5a26226ea1e2c1d90dc10e8e1e28c97074513be2bd80210cfa0e9a273c00f1361134e1d68146898711842ac43758f4a0dd2159c49305661a02259c54108d20fc457544b18546009a227c9e5089d12ae0518ef8894b02847954499877a1262250c1df03b2380a24cd15b070d121e79580a11ef1120e6c38d5303fa35fa239cd9508d7028c6b444579e1603ee0508f56816f03ec6da80b71c8d113e1b481c68883075c39f8ba488370214665441187963b1465a8ddf08e510361db915b1a3106a636b8a0b16b9037e255812b14d61c940d480de80d3150c2b7806883830ed488b81c08817068c51544098ad6076456a43338aee0ccc3e844018bbe15cc3ec41f1834e07c21ffc1a30a7a07f43a143f38ae21d0a1f2cdd1014237721edc5db0aea1f3a1ecc53715090f062b490f7076a2eca1cfc3f115fa063a1ccc02107310e766478285072b11dc2608a8a871b2e6c68c4383876e2ae450143818a920d4a1bac78f0e510d265c183491bca0eaa1afc8c1117e00121a0c33923590cc600e8074862b3a2c85d83e9218d0c4e2ef8b48862312bc24b423b863608ea187c019177d0bce19d8b1485e30fbc101915881b3077406c42e787ce2c3a172c2a505bf137408f42c988ba123c22042c58afa20ba157c19b029508ee11d8c0085570aac84d84cf210d0aae26584cd21210a7e2ee85e321590a060ec812084ff0fbc090427d8c9a2a5c582427b840a1b7a13bcb691bf509c61a08cb1147d09ae0d3817e84c714ec67340d98ad60362121c46b17c508fe2ec880e819b098406642398ade2cfa0f9c4fd03e508ce1f78a0e828f15cc0a342238a7628e201dc4490075004e1678012843f08d40dd421b8ada2d5210cc56b1595) (ReplayFast.packedGroup 6 0x71c1968109005a12d40b4404d80f600b40268061199e180a026c075009e0c1c016806500f6003c0e385a3054a013404b80b8809f00b4302807500f6013c0e380b9017b2e0401d80991db502e6302800f054a013422386130ba5013e03a832d020e00b4302807b00ca00040e380b90c622e04151803b00e62b5c0278eda8173019400782a5009a025e1ad8447017901d6196800f000202e408c811f18c20b5415882ff05f218c403a81c7009a11fa03ac065000201d404b404f80c2013c81f40b98172144c016807b0c06018401d8edb005a01ec05c85130c06018401d809b1e610336318860300c2003c066859f127624f4494893f122617c43348ee6819b05dc75b40b9805a01ec6678603088603e406685230c6a03a42e6832d021e0184032800f000214c41728ce3074e452403a804101720b2c40b8efe819b180c030844300ca0cb40078177000214c42ce826f0246045c3178135060a13740c583a722920114020807121ae0b2c08980cd102e394207cc32d02ee000407c859d04de045c317813b060a0c8413440f9801e148c31a80e902760c5c07c40e98c6a01841968001022e13cc0c9861280f700b4196800f01d201ec0848ccf0c06030c511828b0632337c291863501f33ccc363861280f7003c07c832d00f600045ed811e81f303e466f862e81f303a4032817704de071c026835b01f202f630980bc809b12b40264095896a030a03dc32d01d204c40998065001e0004083810f0562318418d82ff05f201d43188095059601ec23e8e7681d30f7c0e340b19e66028c84c402d801e02c401686c88163337c1058c9b0c26333c221806506b618c40dc802d01620cb40e384bd042618240748109017b3ccc05e860b131d03a600782db0d6a019419680010a62047406084dd074e16640748aec8427003c359859705c6030c279420b805a326c0bb88710416144c2db420b801e0c8414586090d6506e664d81c7095e18bc6318613097a11fa058c00f188d00b601681c6812f020c04b407b80ca01ea04bc911121a185447d402d896a025c15f800f062e1acc2f2831919360cb4304824f014e28b4032832d0d4e12bc2fe81b906620c0418486370a46184c058802c8373019418d809514ce06e418483050596148c3d441b982ee18bc13785230c260a440164097857e003c18b86b306360c6464d832d02b2071c04b84b50bfa18245258a66812f003c18b830b060e0cb40e3830319360bf40ac82bf0d660c6c18c8097095e05dc0dc849f0c621794032832d06b6184c25a86a70c12093c05380c1145a27a41098f3318fe082c65380090b06213c0d084ea84170a0c6c541f787ce2c8a0b5cd471b420edc6d4403b8076033448d41139236245447c88df038a298206fc9e7023d033e18d83230561033601d8c590be22602032c00f02ee0854032826f193a2c72064c1f71799019610a8065193a18d2032c215001e019464b84bb0d8a184a032cc9d01920b7410a817700ca325c35380b1017a113c1b580cd0c3a16d2058c1771e2a3c1c14881a306f63d1a032c4170162071c064819b05ba0f840bb84bd0d4e0dec1b5801509d601942ff87971e79019616e817709d6032410a82bb1fd201940d189b70ba902c6064893b050e1b4c16e8417042a0cb4077800f019e21b40b581c7096a1a9c498829105760a9449f811312520bb4105893713da0424114888d01620b0406f8b34841719d421590cc82270cb40078113020e2dac060820a852305dc78a8f07034235ba067c417057d032620b81c7042a033c462829106fe184c79982dd097a0324436437f882e003c28f85fd0d8d033e16e8417042a003c1bf82a5038e189c79986a7097a05dc0678861017a113c1b581bc86ff0b7410a800f0c2e0dfc41286271e66148c306861a86ff00041af850505220dfc48646278c26187c14888da8c2f0b7420b8215001e32740e384bd057617fc30986170d8e17f446b45ff82ee3c840ff8f148bfb05dc18c831b0bfd0b7610a800f05ba263c64e85fc8bff06e41bd81ba85bb085435c82dd193a184a16ec21505ba23442ff86b90c6e105c31382bf0c15189e4c2832d001e000408e8b6b17ae247416982d711d626340bc86671fe10b762ff82150d7218dc16e82910c26182c306c4bd0c950a4614887a08c17261435c8637001e182c4a48675215d182e35c8637065a003c0bb81070a4631847908f1503fe241a16ec417065a003c0bb8001023a2f5c16e8323037206ec1bd81c68bff085435c8637082e32740e38613097a12d443c89790bfe030444b80b11db917fe35c8637065a042423f45fd8c6a1b122fdd0950be7028c79745cd8c263cca23fc5231e650e5e31b82a30a4502ce29885a5072e2f9a027c04f0e9e241405988f885071d3c23f828311e516d60bb8caa8b47003c4eb459f95b63a4a2cec2dd196d13fe1db8e1085bb003c6bc42db85ba0b6c0b444198002106427f4587801e000436488251c71160e0bb8faf03fe3ef2291cc7d057621e2270c31b099b1b2457643f99ec60eae0508f18809f013c0fa81c50e9e251c059891487173e040508f328697076460f432d865a0004298834b042a148c1d3434b8696003c270832d000214c4221838b074e105c667438b801e0d2c270815708850d2e2c3800f02f613344a5834b054e0cb42ce83ab07f226141c590390753)))) (q (q (ReplayFast.packedGroup 6 0x5ac2a385e10fa2438461a81a31d663bba0b5cf7706ee35d409781f2825b3ddc2558d330a8e11b42698cb481d73d2c03480f302d603ac0968f7684173dec7bf8a4d1d3d04b65978135025907ce09a85471f0615cc07a40eb9ef201a407580f283270ddc6ba416b800220bc1bb85631aea2b8c0b541138ae614b43d1819316f903ae2718284801f27dc00740699f0201a47a58f7701d6178408981ab01e503ae0348f4b01e63ddc07581ab0212044a075c0691e9603cc19b8f7700523df44d98f91034603aa034cf8101e63d2c2fc80691ef103ae7b381ff0b7a438c72040699eee03ac034810900023ddc4d8856f06ee3df40f981d9182a35d20f9c4611eca11140f4c443021f130423b823880d300044d8856f0a8e1f443c9806903a63d94045c2e71dd901a62a3856f0fa21e4c7c58f6b087a0f9c0ff808b0c3e01a2075c00113ee26c41b680eb0bb2043c23081bd9d42026c77b410f86ba095a075c56f0a8e043c0e980eb01ea35ca0dcc4f9191d06ae00091f88327076465f881282ef15cc65d414f829e14b20b5c54703421d0c0ff8f6281e703cc7c041698a9215cc0ff83e702a605a433986770b8a1a5c3bf416987ce07fc2a48573197a0734338851882a707fc2b990e7223a19d4034414f95823e7a09dc5730ad23e7a096c12f025a3dea099c7d10f260b9c77840f9800203e2006c241001903ce07981331ead04d62ec85df1f4504ce7bb81331eea3d8c7c181ff07ce019a099c12f00022b8c19c85350ac6151c3e890e121b23d8a097c2611ddd04b62a3840a82470edc8c9408b8a8e3e2c1f3808b03fe2e5450487450c3229ea087c10f1ed5046607685c081e703cc7ab85f91ee63ddc7a58119024504a62b48f7c82473d8c7ba850b1ef9046600089b11ef103ce2fc8f811ee603cc0838f4b1eae3ddc7bd8f791efa3bbc13080ed0fcd044e2a38f7b1efa3bbc0d185691abd03e671f90f91bb903ce7bb80f901e6044c7af8f8502323e8208ec569025d0466000844b0bba0ce42a1871b22fe3e72089c0f301f23ddc7b981070226112c7bf41138ade178429f87cf220e43dc7be410f961a3bd2084c5d91efd041e000833922fd03e600083390cc63ddc2f285350052158c07980f918de31c47a98f6f1ebe3e147ce81d9025a0ed434a9141085e459207cc5e11ec6074c7be40f39eee0db407940f5834228aa079cf73067200a47be8f571e963de47b18d75034216f4076c74906e903ae7aa82611dd903a62a08a7d08d1033e3ec87870e7e1124066c17f04821b5a064c195032e07d412d80671836054205ec53f033606540cb81f504b618ca05cc3f1040a208205ac32122f102ce0008d28815f000429a409980020cf413e85350d162c1204bc4450ab2138a046c541073d022e5a481ff1425020e2f4855680f700048cd407580020cec5bc4073832a434c0a4406d840a34da032c53b19f5018e1f7859280b300041794055840a26e2027c4c1155d00ee2b483b5056500b62b58c6880570dc42894029800245fa007ce9b01363ba2004c43f146500160028001805a107403a8029001200b4032800f02ee0004298802b041e022c0388307016a2fe4191804b0b4a1ad40598e10805701d405c8083121602bc41f8065120200a40168407065a03bc0078aed017a376c45182cb11fa14240a74029805a01d420e8029004a0024041802d02ee14c401588ff13ba00ec045820e807700944e681ed00ca0cb4007800107a614544b2803b00e2041c084894312ba19bc567403b939a020c47f8065136e015405b4029804a01940078531075a00a40f685a113ba0b8427081e880530eb4015800100ca14c41d380250012001c016832d01de003c2d280b907a60dc428a8af111ea239c41e88f10052014403889fb020e042438688e311da1ee40f940298106237400080650a620eb41d3808d136e00a2015c025001200b4196800f000216040f680b30d6a145416b831707a6045c0458162801300b4032832d001e05dc0008531005601ec03a804f06de109420e83a700b2083c01d882500e2056405a8bf9064646cc2d286b501662ccc0b5800915e20b3464f405980020194016802b00ea013c212815300f6025c041851b001e22fc0398ca715da02f436281ab0e320b2c1cb8d4c809f01d402c8065001e013c266402b805a108c0bb81bd01060194007800100560d7c4128c9e805702e40bb81bd005a019407980c9083a01940bb80bd041e02d4031802d001e2094036832300760cb40008531074e46cc2d280990d6a0d740598b33059a00ac0eb80eb109102f6032800101d9026600080650a620e9c041832d001e46cc2d280f5016a00ec412832300da1ad404c40b9884a00b204cc0b302522cca041c02d00ca07d404184190b0e2bb204bc365005901ee016851b22e6333414c815280eb108c016404f805a05dc18c831b23420de40dd400990c620f400488bc809b0fa48ac402d857e00b201dc03b00ca0bec05a84be8077003c067402d993600b40bb807b00ea0134181826906420a341458623038e013c25a803a809f181476d84b5065a0264084813b088a2954257806506b63cc484090971b36121406d8878809b01d403d802d065a013408481c7009e181405e804f00ea01340e3832d0212115403d802d001e0a9404b85130132033204bc6050c260baa027c075009a) (ReplayFast.packedGroup 6 0x39b433181fd0a0a41e42a4850921160f143a987930ee20d5a284d0791cda152c2c0872703aa0d5a282c4e70d02422c794908f09e713cc5e244f985320bb6271908683ab1e5424090f115760fc42b8818f065e27fc02e85c505da07545c78773055113ce87183c489c7028c79444e1813e3b4a1c9c3e70725134e1f3856f00d112ae2558056870345341c044d18aee07321acc7a30c8902e61ac80b90e8e11dc3d18447099b130432244c78bb241ca1c8c3630721131662484771a1512fe1db89a48723124c1b58391088512ae14c83d107560fbc08144a3834608142b78742893f17842ee90aa820707f4081915100be03f407f9158820715dc3a9879d0206457223fd089156240da23ec3f1170d10460fe87470eb21042081c1030efd11e6102856f189911c62b491ec88cf11bc061445581423bfa1b7d07f1b2207641b7444f8ad61f62225c09f01463a4a217c33b000910ae0518f18884b06841d7c543075d10660d0875b21e5104608a82192139102e19d8290880f027471543f381423c921efc54907e22bf4585402d83b200b21ecc0a509490f4e2248444878b07f410c43c18a7a068c1dfc56b07890ece2b287d8875f07fc1f9403d803e00f420843a383fe0f621cfc1a3072f15ac5bb437fa1263834737830520710dbe0d08ea486cb02740508e9286bf13542238445095a0e8a1aed0951b2a06841e2435b81423c9a182c1d717e10bf6236855885e70edc23840eb8ade03aa177c57703d1043e647810f05090b8e088810f15690b861db81d7175d0876177821c85ab075c34a42778bb2048a135ccdb1ef1084e236858b1969003e2fc8f7905c6003a103c54107ce173a0a7c541139504260848f8082771e945f04133840e11e2031c53f00c5042e2208312801f17e47bc800f1ee501a6594806906a5022e2a084c6801f003c045810b05aa3dfc17084e30221042e7bb8133165e3e0c0858e3f07d215043d88a868217014419e854107ce2c8c07c400f81163dcc007810b026604d47bd8f771efa0ed45e583e71eed04d619e8252826734bc7ba410b9e963ddc19e80290cc63df47b1821318b6315c08e8f7e81173de40458f80812f15cc3ec86e70fa21fb4101818f155e0fbc725408b9ee63ddc0458135012e04ec571810b026614e429683051eed04ce7cc8ac10edd042e09d8f9b0a72053a04bcf73011604d404b8ae302663ddc597852d0eaa042a04bc00f026a022c7a58f77165e3dec29c8ae304ee025c22487868107069c39e87e1010609aa09ac4e7001e3ddc7a582f31ee5042e7ba810b1ddd04ce2a28aa481173ddc17e825f01163e544d78f970ae63e1c2a281328117097c17e8f4b001e3e047bb8b2f026a3e0c0458f750a8a100439f86e715523df20e2c73f0dce2aa209acf77026a1604597808b0bbe152c29f86bb06261f443ea873f100e20741ad81f50332065412d819b02a218840bf817d094607140f7867b098a16b21adc06707ce3dd2045cf6516ce1d540454135965e3e342a28ef909160b9c3c9823901361f442608ea3022204d213bc277165e04d429f852d224e0ecc1ad835e84ef2cbc09a853f0fb23d8c22087d10fda0ce412d819903ea439c13b829106b90d7e09a8b2f0a7e05443e8852d0fb220647d18c7518ee3dc440386e70c7a189489386bf0d7a0ebc3e487810eea1ee4268911d0b7e439c60b81d505510d7629f8f83143638fa1adc47716210bf617e8f4b1ef23dcc7bb84e7001e3d8c7be8f75076a0cc61f38335065b1e8c0aa430595823df217ecf4b1ee6003c5dc8f7705e73d8c5668f7c85d7096c0a8416f94be1d5c0b742e58a820f9c502420b8a8207a61f386e4801f003c7ab412988c607a48b540698f2a11243cf91bc801f17e4007403b88ce180a007c00f153e3de4034800f00760b940948f77165e3d2c7bd8f751efe0b543e887cf0f2644c451f820b08ee1c7a094c069001e00ec7bb8f4b03563dec7ba812903460b8419b846322d6110c260847715163df43ef80f885cb26cc01d40699ef234bc03441f388b600d20b5c56f02d506f61f385250a05003e2fc800e83271b9c52f4175866e02bc3f9846d028216545ae40eb87ce05d2007c54300763de400780eb1eee27dc59781f3037a0b543e791311d3e08040d0819283e70dbc66f8c8e801f003c7a740eb9eee06ac0f9836101d60b8e4fb82e19d3e0b7604d8eee81d73d9c7c980eb1f0d07ce0d581291e923d441b081ff1e9a07cc1f387530f3a45045648642807717e401d42db8a5a478458d42d79efe0b562ed8f82831b068c1f38ac5031a1b5201dc06900760b547bb8f631eea05a47c142d59ef2124c4da42cd892609f2162c433068900ee2fc803a8003000416242cb80022c2215fc0011a090aee00091c48567000443242a5800216a2151c001077d0a660008af28523000487c428780023192141c00117bd095e0008b6c849f000441742298002473210ac001172d084e0ec812c83e70f9c5c341a987ce07fc0c68a6c82d707643fd90e3228100ee01d8f78823b0ed4893811c807700044d88f4b00763df47bb8f73076a3d8c0ec8baf1ee900ee034816b1ee600ec7bb416b800226c47be412d876a15a40d484490782479c34e8241128103ce000833d0a6a1194088868716b903ae0ff83e71c822e1c3a940699eae3e0403480f31eee3d2c075812d165e)) (q (ReplayFast.packedGroup 6 0x18c81c86ed1c1a005c0d482cb20d906a605c80d521260a64843903903520742255c2911bf90746031841f03a211fe14c8277850610f20e8c2770172018c81c907b0dda074213bc41f017203540318299212641f4844847f1dae0a94707903b0aee0284007825919de33ac850906f213e151c13b447f8136107a21ec0a1001d107e06a8f2d083e0cf40318f190dda10de1488dd0885b47846ad441f81723caa20cc2911c11104604e8ed6857f09246108c1d231d02e60518063057e05ac05c42bf9e4a1064208818d057d0b163c482c50fa1106606a8f2c88230a6479442bf80c60a6405282bf001d0fce0d18736825b076c83d40d580c604b414180d48787026c6b443a381363c921c0ced101363c9a1b7c1c11e5104b609680d500c605ae00e82ca825b0874096806305320dbc1c08d952072421c0d0816a870336540d09087207241ec1bfc2a5070638321b7c46b03420dfc1b7816b08550dbe031842b01460e041d190f30e7a0dbc1528ac109fe449a1c0c57907010ee61d6850a874707641a582a520fd0e060598f2686ff0a642714305814635aa096c12d043b1904836412d84ba13e403180d5003a08fc002807b01de198c0c2821d20f6338466e837f1c1a0dec042835d1d521a3c0e79095023a425c7958497025a0c1484c437f80c6035400e807b05c241ea182c26f0916098449a421d89f209742bb823f01aa018c05183050a9208741d683b71ba20d7600e813115310c1606a8063057f007403d8f2684bb10ac81c423f88963b5404d8f2a84631f4488e8793086e0d5a10ecc51086610ec88641d1854a38320e6c4e11e82026c7704149839e3aa206ac0d50532003c0a4810793ee0d9206ac0d505320fcc00740d58292041c14c800f01aa0eac050833d00c60a441708dd082ff382c1e1908c82d70f9c1c085bc82cf0214524410784be041a0a4c0b905320496252800e820f0a641ad800e81ab0a6421640b98532027e052800e808704c400c84d9008616ec4084063813e397414c80630172027c7368e7302d639c204fc06301720a64255800f020e049404f814917e20f041a5909501aa136483f8f2f057e026c76c41619d86026c78c409f8a7a068c0a481fd0aee2fc420883c10e86073c1a587a3013e10ec76c8ced16f9052681e820507de0412092d08b078240da083c06301720a64255800f2112087484991572076112484e81fd082214248f090f720de118423186fc8173018c14c84ab001e02e473886a91cde455c2248c7b09b239743fc8477034626a40ff81d1020e124c73587271041041e23b853d17fe2ff43318e770a2a39d42ec823f02c208c41d140b9820e018c14c84ab001e0524092853d034615e40c2820f0ade081408a8a6d0e861d1c3a08745039e1e8c89890f1157605fc12e80b9039a0a84182835d0bda08042f484cd0d32059c12c837f10223b520b3c727080a29c45698ad90536059a182c9d1234e2e2a05cd03904b202e481a425d840a04543a28abb21e21d04898853d0ade068c3a1857904ba0c140e682a104f60d742ec8201213238543af8edc86bb425c26c83ef14ad09ee2bc86ab17163a54349841f1695097681c904109b2176428a903e824b424c81d81fd18f611dc26c83ef04ba096483e8f2d024a10f4068917084bb428428a909f0bb22c347964149820e087429e81a30ade08143a1811502921d1a10ec06303ab028c796410780c60a64255800f1cda422423f9037020e1d1c18290870eaa382c26c8c7b08ee075451f907883ab3ca415f81c181363b4a083d089034611fc81b87470e822fc418291e12262073c705809f02fe3b4c1208ae710060eb41ea8449068e41aa06ac3e90a92198c84a903d18f607f42bb8477100a2a2c6248a090f2a13a4240805f01a20872031c1070a0a0a64255800f00c60d3439380d48233203473740d581aa397473981ff03b2097420c83b51aa60ddc73440d58a92152c3318205023207040ea83c503b209743a9819100a60ee43c99151100a017c06a821c83ab198c84a8c7b08ee075440241c18ade152481e903918f602e423b81a11892361c1da8377206504662b78549170e1e743e8843b0c89018e083850500c639ac72e8e7303fe07647208751226243cc067c36d1aa5018e282856f020e0a64255800f040a018c067811904b209ec81c4119a0fe1c9c81a825d06de0ed41bb9068819f0814067811906c2070213dc36d0a860d720e0c1c1078a07643a886e7226243cc1b68d9506ea363a0e0d095214e3cbc586809b0bb23b6467590a4823340e481e904106c240cc08c8f18819f41fc81a908309e63c9a031c29900c6146406785c7038240f42a1827b076a147a067c0cf0383150c2f983c5005a1d640a4c43b06b1033e2a180cf207e177423c836d1b0d033e81e83ef0a8615bc0a48361033640cc0e0843b019d1466102907f0e4e40d40ec85430f8e10ec02940638a32018c1b08523214e41d40ec8d388a472a6c2f94063a07a41042f080630a3f0d848194519a0fe40d454d9082820f141414c81068a17442c19a41078a16041c20287270af202bc0c2820f1cba07fc481450b8af20614285834d07d210140578205041e240a28ac9d115ee2eaa285c579030a142c0fe820f015e02cc20287271205142e2bc80b3206914268a38e408a0b0a64255800f09f2136463d8477206e) (q (ReplayFast.packedGroup 6 0x3ccc0858dd0822b0ec42b680b901422b947c084f31bb902e60508f62808702e40118043200242447368d2f211e033c79440b98172008c0218fc51a5e010c7059091211e40dc2b6810a80470a6401140d18afa0592011c339000a2c4469780d10086008c79480430382455c224804319d6045412f8fc520d6364c844908f03e2423208ac48d06ce071a068cd2501730a1c00783d10087010c05c80631c92010c05c806301a23bfc1c482590879034602180b900c6034477f806307123f3c7e083ef01361c1c7538cef001d034602180b901a203b60318efe81a3010c05c80631f9e139c7d88fcb01da2f12067c2610bbe06c205cc043019e03442498ab5191e0b3405c8e311cd239c4715849308860e4422486cd1aa502e62498ab5030a2a7405c84c70ade124c55a81a3040a04543a1874904fe133205cc0b91e5903460688e771cf239242b980430a8e10043a48e3101eb177c2a3826101ea1f9c6a9836d1ce1034606780430ade150c199850707de081406890af04fe1c2c3a484e081a308142ef85c1099a1d1c0d78110819f34bc06780430a0a150c2b787d90e92034473b8e711c923bcc71840d18a86141c79684a31dfd033e021836d019e39246a98e5d15fe1092067c0cf06da010c0688eff1e6a3cc46b485430bb611e2068c6810982010c32285f70f3a03445e040cf80860f7428280430a8615bc2928e771c92098407a80ce8a4b010c283c5430fb21c2c3a483ef040a13865bd80d100bd0f7671883339e6a3ccc1f78c3685e740fc2ed904284ff0fbc3d287f71d1a191210dc2030ab5024e0ec827e80cf080c308404f87ba3d82021c0930086013c03383890a22147c5dc80cb001e2c84050873f0dce3bfc55483aa82130e2c2ec81090373028479840cb81963df2033c3391a5e019c17984e102c2086c2ec8333074606ac0dc8257214a39d456881dd04fd0cce8ab844906660f3c283809b07de38c2283c3ef1c55131e753809b1dfd086e0b085771622123410d8507074511c676c809b1e5d086e697821b09c10cce1438ad085e7455c22483391a5e33bc1148ceb05e6131c23885d91cee0ccc70a44719cea384c199c3ef079d0bce6758cef067234bc0338b1108ee0bcc83a9073206614e419942f3867208a4697806708e2410470a857705e511c619c82290a7211c4291856f012d148e5dc8e1080cf3cb4738809b01423b5c7bd8cef22ae08a483784492076383c1db83ef0a15013e0218093009e019a0a8c3651d3d013e02781508a3f3c940508f72899f02847c043b181423e0a0a8cd2f0712003c05080571e6a3ccc2b985df099e054205ecf3101363b6a027c56f1a5e013c2708539099a177c10d83a303721f3c3e887c5100e0ec404d80bd1e610ec62ef853903721f4440387cf0f8a02f476d43a387463b3a10dc53923be0edc5e18ad0809f1444697804f0a0a0444260821b20ea177c83b421b867208a42b783b10bbe3f3c10d8e1487630ce4114856f1fa2385c10dcbe10f4a1104580404f8ade34bc10d8e6920ea41dc29c87cf0fa21f1440380bd009e41ca10dc339045215bc697821b1c2a0bce1db853723bd086e29c8339045234bc8ef87cf21da1f441db91691c2e0bcc7098ab508ca0ec4088869d0982086a179c8070f8a02f204bc3b723bd013e02781108087025c021900b04b2115a021c093200a025c0e88f0b01423d5c8ab8ceb19de010c2248ff320123ff46fa85770bb20bca04bc093012e124c34084c103a2401455a8e53201a40242ed8aae812f024c80280971ca514664fb81d0812f4034574900b0a72025c7f944c7898e41d228acbb91ce5048e0918db6817b2d7c55d85df0d7602f43d345058a0a176c2ec90ae8a0b42ac2ef90ac866b42a42ed90a4835f13041ac400b8a9e002a08ec11d1d723a4208ec09b01423a72049c54b00ce04740d7833501263bfa19ac3611e49024e0d78093159a3c620d7c0931a5e0db41c48361013602840078335035e3f3c7538fb11a4633ac7e64335a06641d47678d2319d641ca0d7cacd06ea3b0c72e8d870e06010c6178dfa812734bc273836d06c21414797838901360284007903d035e41c46cc8ed90086024c19a450589ce3f2a27fc1d90e7a1d640be8b9b1c8104762a5806709ce0d8403f86630712003c7f98fa703a23ff4650900719460474675900882a7150c0a940eb8a8203aa04cc099088d13e61e5854c869310741a4423b845e08ea16ec09d05b9107e05285f884b70f2c2a8421f8526087a08dc5670b65019e08d80671fe5054620f8f3280cf39748218b111a5e0fbc0a8819903ea019c820415188ee096c0a89040883f14fc1f7911c881b3c2404d8eb487bb028478b41ef899e0a9c0f7411b87ba392477f8fd11a5e3f3c1f7820317321fd43f887091016017c06880d302350f761c483dd001e015c1f7820301422d4c79a43dd9a5e107c19e83dd081a0d84738440d87de080c206806706c24282206c36121450f76114840d1cd241d41ee9076881b15dc2068e791b6e042c73b44f388822d22206c3ef0406103470b80671c2913a6718809b1c551386799809b1db9133679a809b1dbd107e8058e53201a0f761f78c18871b0e0c8ad838c866b0e241ee81ed1c22472c73941d19e16026c75b41a9a22e0cd205cc09b1dad018e05c841f08fe018a06ac283001d02e606a80b92126) (ReplayFast.packedGroup 6 0xb462b8903283270f543f9412583b2064c227401d803a0b44151812485a3007420f42478ae247aa0b3c0bb1c19007600e807b048e08fc00e82cb08022ce41688c0f207241ec843906d1f8e0fd4042835d1d520eb40e7816701ca038c246880308920d1c28591e107c2055475f866521290fd68368e0d07ea124e1db8a8285a3091c2008b39047e007416590871f8e0b44217d06d1c1a0fd43c786fa8803007421743f380ea4252123c01d00f608fc00e82cb0802001419d83f3010a3aa40e7835d075a0cec5ba80a3048d12363478a24848f06c478c8f351e52132412343f38c822dd409dc0a31e6a374479483f3091a132409d448d9e3211046e84401847e1004114833b05a31374168440183b601b4200854108be1f6423cc42b08822ea223ac0a308363c620fbc54103ed117e2b6857120850b460988811138e02d615882d10169106e6b48dd11e5a14dc20d4455848a1bba226c0851469106e0d387368013002413e44018bc60fee0518f3487eb3834220903887e715b42b88f22836b426c2ed909680e706d41bc807287bb424c53f906c879b026c76a43c79d56026c78143b1896e18ba1a7c3e705e31504118427f869e13e421184028077193c01d411f956a11dc2d5406d9f6209fc08f83e7071215c42a08365067a01b472482031f823bfc050800f0452378c1db8d1718921e740698ade81ff03fc07e82f084ff0d94141827e874f1504269411f9f8a0d941d3827f0a82008426b8e4907e2080c2238477011a0d5c1508795023e120458b43a7803e0d941c8c33d00090e360108a80871715ec057438399e60d0a036c06d06ca04a4263406d80da3f121b3d0f10f3e063a074c019031d01b6036833701d23ec41b38a8081d301b47d88fcb098e0e0c6f183cd22921fcc2318fc7148603a477f438383ba05345cf8e4886d70f6c34f8b1286cf007c23a8e4880db0dcc1a6838900d90cce26b828480db3f14199806c86cb2dd47e3433385322d62186c1c708be3472138c52d0eaa4784138427b84f6183a036cfc5053201b47e18fc91fa2178c3908efe859b0434296406d9f8a3e9c7e38fc300da0a8c724406d9f920cf403680af0af63f2a0e0c4d7088a111c25680211a360702157c3cb06e2116c65a427f88aa3d2a13dccb10f0d097e2bd801f07ee0f1c1d34205a1e21eaa0e0c3f7074904f609e805a8323064427f418f8c8a0fbc1018bbb031d0626382805c821314f41f940c983ae11040aa83bd0f1e1fac380859100660d1c2268012812f00a401182ec80530d8c064800f012e08141b6857702120ce4114825f03820edc0c48fc90a7a051c7e8827b00523f2c21d843315c109ee1db8c5083130edc03186ed2146051c8ad8188838315dc19c82291bc6383c0318e170bc60ffc0e08db684bf41bc7e08e070a7a29d403191311bce41da102c0970192003c2158109867208a40118fc71c1a40e4376836d2125025e1b180c9001e070404b40bb876e0e3204bc1090672032400782290176025c7fe8e531f4e09646fa409786da1904102809704be39245238acd0a29097e5ba8259876e050a04bc57714ca025c29b8fc8840b0ce46f18db7040a0fbc5668a051c22094c70b42058a6e383a084c42b0177008c801906d0192008c7bc8339017608a470640bb80463f1c1db82051cde0db484985370ade477c81c80bb021108161db80231f8e40e40a1c1d70285062668c8189070507c6114800e812f15dc04b413783ae04da0e5c1d70395070600e807a835b3ee4031906683231e8c40440d98b92036205dc36b0046303c5668b7f212a02ec563868f0835042601181090fdd04560fe81e28213008c7e3802300c6400c0118bb9212a2b3481c40fb893e2bba064c0a5094a008e69780228177099c0d6819681730274007402384be1444064802301723c2c78c82831dde02ec7948f3303de03b479a40b980460a0c07d80b9022a0e2c0ff85c10e920284084826d1ef5045605c80fb01922a7405d8115099e07fc2e08749032242240bf826c832307fc2e08749014210047c1411583fe0e2c05d82610b821d143a490f10a3e04540c884d1039e0a8413d80a106ea3df207dc0c901f503462608be0819314440f880d10382008c57280c9040a06c47bb8f731f0214fc19c809705223772102c57b061903260e080d115ca097c7c18f811ef63df415780c883e30a0c01140d18382008c14180d1001d07060e081f101423c647948f3303de3cd20f8c511038202841d58f291e4a2ee47978acd1dfd070607780bb80460fec05d8b92836315bc0b241af8aca34420bfc5df212105962b88b36822b02847bb410b86ca003a011c511004503d62ec908c816715ec05940cf8452382a021c17f1da5008e08580430046033c73c8e491ca638c407a8e770d02135c41340f58a8615b42ef913f01e9033e0858043004605940d780cf1e4a150c2b681c1022a177c79981b109ae1a0208ac1151ddd07060e085db0bbe3ccc24984431e6211941b241c18a8615b487690f10f560eaa067c0cf01420acc0d8cd2f1f0106be0b28ffd1e1615b40508f5709ae1a048058ae90a7e04520b2d00d20ee3cd410280a11f060fd41d684d70d0242bc2e091a90e8d045626b83f5075a46ba085c0430046042c7e88e4916b234bc1598fcf1f62177c29f8c0919e1042e69782b300b2045479a8f190ada))))) (q (q (q (ReplayFast.packedGroup 6 0x24c83c81db20f6096470480cf97860322049c083012641ec1cc80c986b63dd205dc0831cd607dc5d380bb20fe139c09640bba0f207640ed907b13ee1dc410180530a12130414280368127076c041c1e901762ee42f2802303ee024c5d380c9212a020c83640c98ae20ce433183b9211641ac052858f0192033a0eac0591c1906ae1de832681270d8401181f706c62ee40498d95212a086c849409383ee0d8c5dc8001035617cc04981d48357422c6c982030ab60d8484440bb83d20dd41c481f700460ce41d881ab20da02ec70683cf9e5608a421e41ab804606ac1b090928357008c0d5809321290ec61ba81f707620ee619c80a3083e3c941148acd0176148a1d8c36106ea0e2404b81f70aee028c20f8f3104ae177423a437580460dd48438f2b01423de4010807a874f04dc0ea4375974e138a198d07103b20cba193c20301b10c4e40184b91b850bbe1e58aaa85d7274c20142cb80460d9213bc1d722b60cba0fbd03503df008c12e41e980461e0a0d9d0892116364c2e481a70aa9064620f848681a315dc068408b803a022c28781ef0322007423f808a832300740f4808b00da0cf421b83e7004a06440d981ab1e5d07a600e808b0a1e079e13b8f2881ab382c2bd8e108117022c00e80d5067a0a446fd40d581aa079c045801d02c215bc821903305c607dc2ed903e81ab022c00e833d01aa00120f3c08b003a074e4fb816082ab2e7c70540d5803e40da045c06d01aa022c00e833d03d20a440e9815505060f92068c3cf088211243d280d1088905562bb854107ce0b8c0f3815520e507a600e833d052207a2164c3a71e4907a6568857707ce079c1d141d38aee0f9c18941b38aee3c940d98dd081ab022c00e8129003a022c0368b7101aa07162a0810f0136133476d81558bb60bba06acf351ba215044fb8e93038a043c798408b81aa0f44036801d010e07a40508b7f0116007c077845f067a3cbc79281d902aa2f4c8f081d3089234741938d6683d3007c16540d5803a2e7c06a41d3868e0ef421b41c58bb6115207ac1d703b2375a063c01f09ae0b241fb866d0749022e12f86c90a36123c1d88d1c810f021c00e8023210640d47e181e901ea031c2ec908103a6022c0119069038a0dd20e9c0f5003a008c04390350aee3f0c0f4838916e238242308285098627dc8ab84c120fe3b4454a800e818f03d400e8023010e40d484181e903a6022e273907e810f021c00e80f5018e0e9c819408781ea00740f4806d010e022c27383968117007419e80f505220cc41d38e06810f01b407a808b03d20e2400e83b90bb20bac0078129010d0ee65b883b90662043c27390a486630eec19843b9821e384a045c0f5003a022c1c481ef85060eac00740c781ea00740948160811703d40f480c703de074c04541ef803a0cf406380f503d20a440f74397874e41c20f7c57709ce38440fb9070818f0074011819701ea15dc0f4806d16e207bc0e9852d018e38520f7c10f09ce3844377812914d107a600e802303d207bc84285df21050c4e70b81e720ed07be00e81e90a0a03d418981ef0bbe0e9c83a41ef874e41da0f4c0f5003a008c0f49035210a420c01181ef065b0a0c7ba41e981ea00741c481b10046065c0f4420b8ade082a189c023191e12bc24d4255867a02ba07ac0f504aa139c00e42eb8506007212ac01d173e3f1481b9091211e0c4c373811f1c16075c3d982831eed047e19e829081eb007408f8b9f0bca008c1dc848d211e03d481b908b0aca43b4878801d067a07641488e0b03922e6c39b41978a7e1504841411f823e423400e8023210200742878505004609542a090ad214a42ac81f839703363cc40cb848b05d509560368fde823f0954196841b2116423c24f849320d640dc08f801c893307d424c411f804641e4251800f02aa02743aa811f1da5128e63d915708ee11246c0449f84aa0cb4845801d067a008c83c8541206e15ac22782910882382a249c01d13ee11847699157017112362a08b8488370954196801d00460ee60368fd8865b143c00e417f82fe423a133c01f072109565cf801d067a15fc05741e5804601b47e14083959a421a00ec01d010626ac19c81e51e560284546800e81b7036c0f689de83cb007404189ab06722a3404f41a98496175a0ccc0a5186904ce0ec8590810709545cf801d06ca066481c907b210e0cb42b7854107ce06ac83681e71c1a079413383b9212e06a41d6813316de424c6ca8aeb010506a61f381a8877315645c584490771099e1f3854115d6272a0f3c441076e28420f2c1cf03ca079c1338bd2879f110425f42e78e2a2cf43e941b38882124a063c3bb018d066612a8365173e007420d903920f6421c2b783e705ce03ec2ac86ab0892123483683cf0a1638341d68b8b039e079c24f81b317a645ec0cc449f8ab211241f38a0d2125123600e857910450b9e84385410ade4264296875505ce3caa20dc25506ca2e7c196d03920f6421c84a83e7032238345b8823920d9062e1f3880882672dfc2bc813304e6062c33286af0b4d09560ed82550ade08241a74255973e138a11cc32d08b1082621c843b0471022e0459074833315e460886930332082436541b38d5615e4099841b0332065c10481b304aa276a20dc6ab17b20954608440185223832110c17d0442060212dc25b1dd605ca1fac0a30835) (ReplayFast.packedGroup 6 0x3240878aff0415032667784e8811b00047368093001600042a0807909ae023473480cf0f121e4c8c48446811b0e6419989f7073639d457f8e2b1b6e115472e40798f060006005807907d20324000808d025a15bc2a08068825b139c069c14b20ee15bc2a090730bb6340a046c00b0126000403c83e9011a15bc5da85410ade0fa41a98b290e2e1e54219848121e21e7c7068019031e40e2046c3e9032901e604980d301920004005834d02c204b43b8854100f22ca43ca875508922aec8ab8165212214b4221903708ee080c04686730b890586835812d8042059a069c0c90002024c005812d043a034c0b08075046a070a0b0c54102c1034e06981b50385034e2a080d2825b002c293856305a204b40b081650676049a0b0c34d0ab2058452e412d8a4e034c29383f10ada2ca462090ac81a70d340b083530f22441c1c1812c8193002c00080d30191052e17183a281a7034c2b783970296065e078903281a715bc1f4819701a642520cbc3e902960656069906c819300040058093069a07140cb81d3032a14a4064906b0ee205fc0f78b290fc211240a081b28193135c223847717461e443ca910721e2033c06441978002002c10d819503d20fc40cb4235a10e178c84841978a520d4c3c981970a5214ac16241e9a0ee178c83641c58002024c00581c503d20652110d08d0bb642420cac3f10a8206520dac29f036907160e281d3873241ac84584a3096507161a68161032e15040ca85dd214a03c481f419594a21c5a064c3312065000600580010192043c005800107d203242b782350a823cac10983cc81a7082413b4001819226cc000807505d900ee1a682fd01a50006064800b00020d340ca81c50fe605d420e8385048600ec12686b4838b112c0cbd09501e240e20cac34d032e1fbc0ca8add01463cbc2b38f3480030004005416187c2296c3b840018cc6208c0008b4f01e240da069c1cd0042136c52d857d05d5032606489f700160324069816103a60bcc26685db038a3cc20e9c0d30016082c06440bd899a176c05e416181a60324049800b09ce31ec23b8cef041614a4402879502c21434238414f87863582069c0930192002c1a6822103a608f484690910bb640dc1a68771150e053c101870900be034c79441d381260324005822103a607a619a80f105e5074e11081d3049e15fc26b81e9088d08861cc903709ce03c484540c984420324136909b0ae606d40058541178d032619b8253019109de2b782f0819309b484a80c9207109b60058221046b08242b783e905e10886049800b069a088411a823d05d9098e0eb8e0a847b008413f423585de0bb2110c21b00160884078909521520cd411a4221844240e211aca87090a3cba110c21b053e002c82183a9150d086e005821b01e22e9c845421b974e40da0fbcab5072a04420a0c64d0c06050435a41ef8eaa47846578350826715ac09941e988ee15041f88a6f029d070e2a08195973a01e20b3c57b1a75033e26b83d30689032e2a083b28127002c1fc80931c7e003c07880751ef9024e02b809307f2002c1ec8107013a15041f880fd08ee2ad42218a5d1d9d024e02b80930016032c06783d882970fa45db412da11a421c58d906a8197024c1fc800b07b2027407e84770886111c23184c11da603fc03340c981e2002a049c05700160fe41ec809301960cec07e84770cfe0e2c2a09071066a032207ec20307e21504046835701fa45c2065c00b01e20fe2049c00b07b20fe4049809d025a0dcc1fc81670296075c00580cb06be0f2c4e782211dae3b6c76f91310a760f6a0b3c4fd0195052e7088dc902770f2c4e7412d814204b41b98f2c825b069c616855b04c61ce2078c1d90299024e6cd812d012603c4686837321e2367c6cb85750bb614ec876412d83ae07646a084fd1b3103c604987b31a1a367a067c0a105923ca2064c3f100f22ca43c984490fa20c7c22f40bb8ac633fa059c5db0b09024e04e8d6080f315043eb405b834e052a017cc0d22e5002e017800b1f8500be01183650017002c02d80cf001640d470481d70126016c73580b320f200bc12c80788167002c02d833d15020084064409380160e02041ca2d177a200a03cc4c122d641a202dc00b025900be83c87710406014a005c1e900460ce4017800b079e00bc049800b805e07bc0118083001604ec0b390868017002c01180b306c241b2017c00b03de008c041836d0176365402c80230406117c706836103ae01e40e4906d0ea61d648ad91510e020eb41de805b005e42541b480f109de3de205dc1ef001602cc02c80a306d2374420f8277075a0ef42778f2e81670d84320400b80460ce40058059079e002c02c8093867202ea005c1ef012615d4011808300160cfc059813b085e421a059c1ef0126002c01180b3212638340d583f2816707bc04985e30aea02cc707847904d902ce2f183a6801715d401180b3012e065484990871c1a36540d381d700f2280c56a800b0e7a19dc1ac4195814637442ba85e303e2028c04b80791e5a002e0eb81a718461cdc39c873b0dee43c400581c903ea06540e18d15047a08d44de40b3804607dc849906d0166080c84a855b06c636520fbc5750bc607dc83781371c0d07de1b183f483e3025c23540bb814a07c2049c08300460fec84d408381060b2c7e14083810607dc73580bb20d2)) (q (ReplayFast.packedGroup 6 0x40e421580698a86034c28889ad00d217ec19b81d901ea049423687f3075a044c84981a3077e426c8438e6f057609ac2fa8b24822707643e787d9185244c43e286e70d3a049c8648113217904960da802d212604242008e6e81eb0cdc09287f3075a03d455185e3046a179c5238f35057628dc4008cda81eb1fcc1d6846d03b21f3c61491310f8a1a7407a81278346060c2ab82410c72181a092c1b5073e03d601683371ce20aec0cc409fa1e611aa034c25d06ee144406980690a8e152483f809f02ea420a04fcd9120f241ec0ec809f02dd01a60698511135a01a40ba87f3075a049c84a80d30a2226b403481750fe60eb409281270fde085407a41278fde1f6437387cf2262076487981271b5e044c6d341278fde1f3c89881d921e6364465d8d9c824b1fbc093907f212a1f443c9812508f64312093c7ef0f9e44c40ec802d21e6354a034c9ad0a22034c0da8153024e01a43e7913121e6059c6d54153842a06d40b2815320fe2a243e88793236e1d720b7d0f30e76028c3ed8f3b1ba63cfc34f84a882cf35146d68daf044e369a093c9ad02ce049c07ac0a31ada1f3c89880f521e5059e14f81d9089e1cfc8798305089e1b9c0518d7102260eec69f409f83b2027c6d18da5099205bc15082a702cd027e0d0809f0811059e0b0800e824b14b43d18125062a2c620b2c153217e3a0c5e390b6813f0a8404f816189ba20420a9c7cf2262076401690f303fe35541038d568297095c04f41358bc642a2096c2bb013d049e2ee85e321a104962648b7c8237424c7bc820516c9043e3d58f74820f0d840ed40d58ae6035207fc023213501562a1805481fb15e45ab40f180da0f1a045c08b0001021e043800080530e24014401d803a0002075c1dd023503562f182da81a707941b240cb87de054a064c1890efd02de1c3916703c102be1f4911c80cf26cc1e58cb50a66108c22d403b834e06f201ac3e90461002e0b9842304b50006005800100d900ae2a080cb21d900060158001006a39a401d8e6d00ce397203cc4071c7d019e06880c8806b1e0c000c0790016000401a8067056604d41a6872703622f0c19e85810a8202bc1a98b290f321124221844508ee130454580d5088240da03cc00b0056000401a8067056604d4069906a80cf00d4005806700f2003c06780a1069a1c9c2a08b290892110c2228477098202da03cc075000101ce2088f7a80cf00ac28f403580160d3401a80730e4e01e429480eb210e019c81c80190eee032e240836680f3002c1a680730e4e01e484385410ade1c5a03cc34d0e4e028c13b8f2880e70acc01ac1370016016403380a51ec600d46ee4067a072383401ac1d702990006015800b006a0004838903d00e6422c12c8e111786003c07e80ff08ee10c40334073a07a01641a5814c8003002c01a802b000208440cb80f1206e0ed42a084c4800300ac01a800b00020164528819700f203c402c8dfb07e20ef45e5903b174e0bcc0398b0080f3032c0ec8078819737ec2a08d651962344203ccebb019500d60158001001600d403c810720da425481c908707d208e2083c00b000200ac01a807901d714a429580a3087610e405bca8b1e5101e603c906d212a40e402c8e0d016e041a03cc5e301462e9c79a4035805600040058079006a41b484a9039210e07641f485930c76116201ac0790422028c01a407980f241b484a85c32072016470683bd07ba02de24c866a80f30cec1c6841e806b0d3c794402b866e00ac01a8079016e39bc4d9825315fd02de1298a4680f3000401586a91cde01e473983771ce2002c1a6851d0e4e10142e488b3178602dc0f68aa080f300ac01dc2b3116500d6015800106ee00ec737803506e2002c1a680791cda39c429d87270ade2ab43d18057001e2f0c4d98db71cba1bbc1c78817075a273a01dc02b0d5100d601580351cde39cc005800106ee39c429d834d08d2032c2b285c9137e1e8c37387e5007639b43938809019336dc5e188b280770acc71f8e5d03b204943d9858d054239e434e857d09aa1a6201ac02b001600d41598e6d01d638c201ac7130057000400580c9021e00ac1b881f3004200ec19b81270a5214ac1a68727006904a667a8e0c80770cdc093803b0469049e12981b48243384c2ed8e16806b084c11f402b821e0324000800b069a0acc3938121066e00ac2bf8126805700d40158c7a82430cdc11482b306ee041c104812c821f00040878129001e0f64290812082530cdc1c5410f8296043c005800f014204840948f288297043c09bc3d9001d02ce16b80b30371043e00580c9021e26cc09084631a1a110c16b82f308ee03f2090c2dd02a1043e005800106ee016420f8107a126425481c806907e20482064c10700020324010800b06ee15040678257178e422481b81371c15032600083770016043c0648211069a15043938d03025903261bb834d0e4e0324096d08921160a0481b410f8566041e0c8810f020e003a087c19100020ddc005810f06e201e2087c54114a243b48788059021e1f0c1978f62821f0eac1a5832e819f15bc2b8903681930fa42a0856f21da08c484a850d2071024e2c79086811b205c0c0407986be26cc12d86b309f20c8c36d4069894213dc82e4021804206fa000c08d0712002c000834d0e4e15042b78079012601a47344093812601e404680010016) (q (ReplayFast.packedGroup 6 0x10e56880430e7a47843d1809b01963ca2021c1d700c629d40c0824100860edc03980ad0b95010e0bf908901321b5c1bc8512806b019c0368549006a010c29687cf226202cc00d804d001a0a8c0298783008e0642029c5490fa2438487690f100c6061402980bd116631a48ae8d09039e1614153812f025a0c347c040bd8906367c0f18d74809b01b42a48067008600d405e804d03b202cc00d84710af60b3205ec40b016502ee2a480ba81670a8c04640af9c86075c6348782811b0b542a487d108fa36da026c7cf226231a40464043806a019c0368063036a010c026840b0166014e00d84d70262341a026c063036a0cfc0578edf0bb63b6a021c06d00c600d419d80670242075c02182a315fe312c18e8751048203141de838b0669010e0368063009a010c16b404d8b36176c04e8eda808701b403181b5006a050c033403580ce01b4031804d0086014c01a909100ba39b400b839105d901762a490ed21e204547bb8019008d00d6021806700da013402980250a92018c02e80bd014a0a4406a803501023de206ace2701f10296272817b001e0294155909b054e253205ec54900c61f3c898852d001a02f400c8131008e03c47378e7901aa39d2078c5490f9e44c487690f1007205bc0e7817d030e305a05ecd951b3e03546cd405d80da018c05e800f0102017205ec06700da010c026805300c60064023805d80ba05a473c405d867a019c0368043009a0a44029c54921da43c403180532122382c0eb8c690f6639b47bb828305d9014e0538063015200c40b3404380ce1524026852d23c2010c76985b12119010e11f8067009a01b402185490fa2438487690f1023e13a40fe8c6922ba34240e7805c808715243e791310086014c054c549178d014e2a487cf226214b4380805300ef01cc018405380c6059a026c06700da018c11080770166018c0da82e10242006409882831a0e2bfc26081fd00a6013418b82a102c60c3a040c3e9020501de03680630179011e098854921da43c4296870903fa31a48ae81cf0542011c1878077027900360d0800d185500c62a487cf226243b4878852d0f461c040eb873716460edc018803317c2072c8798181033a0f8c04080f709da0b1c244812a80e7075c1db803301520602033c0f101a6019c734906900e6065403a907080e7019c069806302e5019e033800b0701019e0058067136608fa033c18901e2034c2a48067031e00b40cb8063047a002c0c480f101a61524033818f005a065c27e83ff00e60ddc0854197801611c20c4c0d3031e019c0058063031226cc0e683e90a9205a4118909a831303c40c7806701a615240bc81fd00160614030820f080a1c9c55e417983fa31a40bc874280cf063c0058189047e034c031806701a626cc0318335032b0f140c9c47d0ea506260058193047d060e0c48182832715240c7800b01e2064c0fe80d300c60614030822107d205a410784051dbe42b41228abc83270e741b7418f81e2002c27440f181e205d410e4189841208d20c1c169213505d6005823e807315243e8879321c22e540fa803882171f6439f810b03ae43cc4e48180821735042c48c2a81e3099c08580631f82018c00580f08217042c0b9d06b20d205a483b410b8506002c085417197560bfc4e841018ae605c206bc30113f100a683d80291b2902be04e82d709ae111c50e844480bf008c1c0405d8aee43b43cf87d122a202bc61883e90a2e017402f83ad00ee040406b91b31ddd05be00b8a5282cf05a470b416581363c7a0a9ce170bc638320a5ce1702d2382a0a1c4d70bdd02ee05d852c826b412c2ed9048825b006c1e489fc8193385c6db81151bb9014e17981fd07d2014c08182d680a7049426080c900a601dc0a4410d8af6095205dc0bb0219049e1818026824b04c400c8bd51021046e0fe8d12821347843d180ca820f11248ab8f6281ff0eec17340f5804640d2065c3b7231a0c9204fc2b3012d002e005806980c6034a01ec06306c9002e4fb800a8043132c007400b8042002c81c40218856002e034809f07961fcc299800b013e01a41e587f3036a00f401080d306ee032c1d780a50f59027e0698069013e2ce408380ff03260424288909b01ea08d207fc125036a049c1ea80ff02360d7406540ff81fe430485c8cf7219104962a181252126068c70685611cdd049e0da81099c1a04248494125832606d473783ff2125041e04f8361210e426c07ac16920f5032e2128d94813f027c19b812c813f027c069806901961fcc0c983ad036203d452385e32122050c70b40f58a86049409340cb813e034c0da81b10296061454e8134813f034c04f821501ea032c083409f81a603d40a583610196027a005c00b0db60c8c35941358fb21d243fd812505aa36f2093c127021236ec0a38dc0824f39fc0a38e88824b0ffc63480a303ae3752065c377084a0b546a182e51a95027e16a8e1d1c32032c6dc406984ba150c034809f022704d484a409f81a6027c0348b610fb21d243fd909c80d3027c03480d303b2044c09381b5212604943f94127805a0a8c737411381a601a404f81d9022606d42f187f3214604961d681a303f1027e1bb809f01ea034c2f984251b55027e0698377013d044e01680a3054638c204fc1d901ea113c39f90f3013e365207ac1b502ea1fba04fc1d9089e1cfc04f406980d2) (ReplayFast.packedGroup 6 0xa4c061823e80ef037c09b4073866e0ce414d829d0caa194c687403d867a0ce401e8073062218d201ec29b053a2952013c33d003a0ce424e826f004e00f4013833d1e560ce40ed80ed00f1009e79980a3067a426200bc33d002e02c419e8017004e00741378339093a00f403b81db00f30cec79481771e6901de19e8f2a807b0cf419c826105ee24d2013c33d0079005e0698077002e0cf400e83390006018c03c808500de056413486c9004d01e60318077067a0074001833b00f209a417c830305bd01e60318077067a0ce400184b100f2335c06f4079867a0ce4258806300ee000c19d82df05fe009a032c33d0672000c0428eb100de01945f4802680ef0cec19e8136802f0cf419d836500c604dc19e801d066e0ce419d8017067a00741074017802e01dc03c815909ba474203cc085041a1994754802a80ef0bec39a82b080e70a3c1468a5480cf0a541498a5480cb000c180830300dd017619e833906761014661890280a714ec0294057808617240ee83bd1481014e021827a808f143c00040438ade010c22f829900c615c47da4043819e010c00e80010a1e010c00e802301162d6a021c5711fe50086108852d0f46008472a8e57072638f2010c2110fb21b9c02380210085013680e9017204a404481180651cb1011e108852d0f461f6437386450087407c7fb8501043100e623280f3028100d629b8541203100b609c804a802f102c0168017220600c620b83fc802f00ac00b402d810a00b41bd803106ba3aa401a8d2b220500d6116801680630dec01891031d620c5c18d81c703d610545b74031802e08b45b7837907ad005e0428017041a0c5c18381eb00e228a45b7402d810a00c41ae82291d5200b45149102805b00b45fa4031823e021400b8291006201bc7588be9024d00c600b802d041a08b411d8b6f14aa03941be402d86320c0418480d70db218dc327834080570ca4117844c8053077c07f400d8a8600ac0188425005a00a402c8035005600c43ec86e700c60034064809f1a8100d60068029003e01ea016c02b00620b52014c02b00621f6439f8029001a00b405181f1185605e4718402d805600b4018802900c6003421280971b3e364c0a383b7054a3502018c0290bc600ac03183fa805300ac0068023006200a484382d503a900a60158031001a008c1a68425005100c6015802d001a008c0188e6f006a421c03a9095077e0f040d0909306da365201ac00d004600ac01680311cde07f4031909b069a00a40d0811b0ce619dc119403180c6008c3f7803100ea2e4c84a849103fe0764536870f212500c6011834d210e00a40d0837e805b0034011821d001a008c0ba402b85960036015800d03b500ae2a1800d20f600e419d802b00c6421401887d90dce00d4704810f09ae0e8483f802d083239aa01cc00d03b6003483c80350a860034704802b00c600c429687d90e121e8c37380391cd6457407484fa8073003483d833d083100d601582d5006300340188fc300c62a8c83d4031801a00ac03190850bb64204018803520f100c6006802b006239ac03190850bbe420c2ed908103fa019c0068f27070202842328ab502223dd424784c1038e00e47048a2d10060904510831d0122052201cc325222a346201acf270702028408884d71ee900c60068f2701420cb2015cfc3001b019c0368063006a1794021804d001a00ac018801b047e00e40518e31008e107a01cc54921da43c484d8e6f022a011c7bc40318a9202ba015c5e505460036006802b012600ac018802500c6029406a8081001d00ae01880190056011c3c1402b806200640e6802b023100c62a48039014e00c463480a904c500c673680311b6d00e62a487cf226214b438081cd025202a403b400d80c6014c00680a50521003601c81cf001a0214754823e801b15243e791310a5a1e8c031823f15ce00341d68d951b2604046cf40398a921f3c89890ed21e243cc0be81c9030e00e4239405380a2015c69880a700a6075c6e2405380a6003a02bc54900ae075c721405781de1f3c89890ed22d243c4296870102fa06040e491eb033e06740fd82bd00ae029c1248a010ec21d8c8c0876d0ef60bd415486d119c2069466c4057839a04a403982be809b019c0368043009a015c046801b0175015e151804d8a92019c036804300c6013402b80791a06424402e836e80f3082c73640578a92015c6348d0304c5015e0918e6c809b0cf4033806d00860a4402880630506003c04e804d00a7152487690f100c647ac3d98b6900624242026c1d70295010e03680630086013402b840b00a602640ec80750225015e0368063009a060c11a404d8086016402680350a9202b400780a100f2015c0fb8f2880f3027403c80811da502b619e82290085013608f8043806a01b40318067009a054c0eb804300a602660c98c4a80a7291c73740438546010a026c06700da00d4021804d0222135c15183e503ae044426b8ab508ee026405080528133075c1ef8e3e80a70f7c718404d809a01b403380350086050c0a8404d80da019c01a804302860b72021c04d00862ad408884770982026402981d722320f7c7364099809a010c08884c100a644640f3404380860132029c06302950136031823505c2054a021c04d00c6010c0a781a10dea2b44195879b06de133433b8324809b018c76981691dbd)))) (q (q (ReplayFast.packedGroup 6 0x1ce1de8343077a4784075404d83ba0ef401583470f16478437f90f10fb600cc1c38a7703c20ba407582cf18060fb2025c011035900ae050808b00cd00565b88000802300440218001067a0a440088023206a3f0c00a906900fa01d483c401183ca0054273804b0a920034819802b05e60042015c04b001a013481d8015206615242738011160217bc13e8075098211dc007803f00560f9c6fd8e5d00ee000c6c3404d8096003400a9033031a043481b404b8a8200540458ffd010a022c273805d00ea01cc800401581121464006804d0a92002c00a82af1366139c179800f1d86012c72e816b0171005604481e51366139c026805d011a00548008cf706e64012046c00b0a9200348218ec31b0e40fc0d0806a8113008c04589f707010216008804280bb0bcc006805d2019020e26b905a810301ac714407fa002143c806406f801601ba03ec0230086034470440438046010c81a403980720e0203dc1a30446140c3c8842d0fc101e60118e6a80d7176c035407783420d4c5948791089244c406640499bea001c024407385c60742038c06919810146231844300a21112027cf17009e026c0038ec080df26cc765406580ca3fd2035cc33002d019e785800d1e3101964d9900880bf3cac0118f2680bb176c804405188ee1304015404d93ee017a024ceb701163b42021c00d1ffd001e0038ae702ae001c03581c7097a28b200cd001001f003481b400780b2001c18b831b03d601441568579061e0c2c12b878d06320c5c143825100c9001e0988019009a001c16982b102da04c400c804d050e00740e7800705420b4c1588069001e0eb4800805d0982341a007c043009a04c400c800f0571010e0268287003a04c400c800705a60ac403482a1039e341c26080e10d12136c800805d075a012402184270b4207aa02ec7fd1fe5014614384dd02490136098804d00060c3c05a82a1050e007402e8241039e01c4031818100ce1cea026c003054a04c400c8051009a071c0448b8d00910146037805900ba0b6428d805104ea12d40414071850e0d92028ca2504ae0142037c28700ba0b64092805909b9017600181311b860c4c02e9179199a0ca419081eb03520ac412f806e80bb095c401828700b901be143816080d73aa42108ae680cf43c415a8ff280cb200c02ec9f51b8501461eb8042809b058c00182b6808704c400c8049046e2b9a007c019001d0036021800c8097010c5e3404580860daa020c04304e100fe0219118807b010c220403580862f82018c04316cd00b60218a408057010c54540278086204a010c04317a5005e02187ce802b15ec1e589f102760472008c04319fd000e0018290801f000c002400782c6045a001c00306720cec0184003802e0cf400e800706720cec0018e53041e00441f5805c80070cf400e8003010a440c038830700560832003c017067a0074001800f01ca3c2c00a80850042001c1f08071060e08341168ea902bd001e0138017001e039419e801d1e160054010808500a2038c0018025000e01c44258307041a09a410b822f007a24bc03e88cd0a9609e43a58710804f0cf400e8017001e3c2c00a80e50676009c695835d09bd009e007801701ca0cf400e8f0b002a008469e85d100062f3a010c085067a007419c80030a5e0cec881806f07fa125c20a835d00ca2fa454984df09d61a6c5228986802b0ce419d8e53041e0044051805c80230fc41f79014801f0ce419d8011010a101400b833d003a394c06980910042029c19b8025002a003c02080bf01820f5c23785810bca18043b88893092a25d200ac1cf007e02fc0608241089201e2007c01715ce003a008c02100220cf400e83370672000c00a802703760df487240278022008400a855d004e029c00b833d003a0cdc001852f06760094003855f008a0124025802d026219942d0846f0d56139401a4045802a0044010855d02ae009a007c33d003a0cec03f800e806b0cf419d8171148a26444c9887b10a608ac209828900d5009e00a80a7002e0cf400e83370672000c19d8025000e28b40608a230186009c1bc855f0c06013402287bd09ca29144c8899310f625f44778853044a104c01a404d867a000c19d8025005a03f42728a4512be26444c9887b12fa214c207822b006b0a2425389ee804f087c01340218022005c19e801d0672000c19d851b07fa12ec01084b5002a28b451180c306f6003c26f86030376087c18d87cd00961ef403d4021802e0cf400e8337067214bc19d808f010a034c72984b5095e0dec51680c119121b6c01a800f02ba1edc0208f0b0b4a04fc02688b5116210d401040118022019c14b8c1280cf004419e801d18d6019c0698329002e0ce4297833b00e60a4c125828b002a16bc31a84b506f603ec51680c10db600d480187b7008216940104073812a004619e801d18d6019c039801080cf0c64001808500ce01bc6e1815e80e70cf419b829700ee119a008c319002e0cf400e83370672000c19d8081036e0a4c008837d1b86030c26f846f005a003c03981a91489020600a8091038d01ee522807280f3317c807814d1fe901de19b833905360a7432c865b1a1d01ce7298f0b02b62e8201ec3370672000c047822d004f0df40254017802e0c64013803d00d201cc3118cd700d20cf4001833b00ed01ce039833d0c6a0d040738b810b5e) (ReplayFast.packedGroup 5 0x1b481d8541000e022c0018065206626cc0b2806e80070044001800b1fea394c7fd8017201a176c2594017881a343402890008017068c00c85db00aa005c0058e5e803301a4733807100960fc408240178bb6015404040038bca004419e8003208e3fd40d18063026a005c89889bb0955000e00880030032009c7fd802905464002013c1a30016018c013804b1d9a1f7c82d809d03823dc2013c0110bb601ac00b84f51d9100666f981a30016018c6e3806b1c09000e0018019002e176c013800b00c63b347918a191b19009e0088ffb1afa00ec03f40198bca44c43e280190bb6009c0d1800b00c60804766402780223fec55f8d7c8033004400c8ffb00b635f200cc0630119001e01380191e5a026c76b80071ac5009e0158e0f00330064013802b005a00c40068df4806300cc6f9402d803200ac6fd8019004e00ac75e8cf902aa36da00cc019005a009c018808b1d7a349429d800d1ca6021457480c708ad00ce03d806c8063009c045806d00f63fca00cc08b003233e4013402d8a76009c19e802d052239d467d80591d7a415a016c02700da33e40458031005a4002018c53b00c6068c111805d002d00b6692804f0bb6014a013c0110116009c803402b8116002400890070012009e008800d207900262a0801303ba00241de802b028a009c0188347005a1e2c87883870b722c9a018c1dd077a17ac2288453016e07843f487eb0e021b9c0198a77058200c2013c01303ba0ef400481450056113c12381af004e1c0c373845108a61a840198387006304ac174919e803f00347ab40138012179401580130982150400f83bd14f22b8408382f2803f004c015803e8027004c0158f62802711141de8449068e1e2c3cf818b00120ef422483470bca478481b839905e611a2004c013207e0ef401a8449068e1e2c3cf818b008200d423283bd08920d1c8f0801300560cfc00f843f009a135426b80091ee200c47b7404d9eee01cc26c803104fa416200fc035077a11241a387890f26004c0129037088e11dc22e80dd1cba0fdc00f8349074901061de803508920d1c3c5879f03160ef401a8449068e1e243c9801300560104026844708ee15041aa4041877a004c29d8041005617bc01fcf6309ae40da01ac013077a00ac2228443098211dc01f803519d2013201ac3bd0686004c8f0878b0f3e00d422284c1007e00ac7b184450022455c03984d7028200c482c403580563db422284c109ae00d482b407389b2020a026d05309ae3da2009c3bd00560774026801300661c043f481e109e21d641c38a7705d20b0c0758c030d49004e02683bd0056004c0f091270fd1004e03980ab0025)) (q (ReplayFast.packedGroup 3 0x41fc704807d007a0ef483c87eb0266011c34f9084802b10a402f8011004626cc1bb89f7002a00bc6c88061006e3b4466380da800f021c02140038046000c81a80110006008c83f80030086008c001800720fa008c4d990810b9214dc0088fc30002021c00a8cc716fe382402290850042143c132907907761f7c06c819b03ea154a003c00300460cf400b8007004a106400040078006006403c80070022008c83f90691c1206ac83e4019800e000c008802320fe41a4704907d03ba0ef402b871508921fa43f5844502121b9c83c8a770a1e135c27d40178006010a003c0f50007022c0018007001714647fe4003801a) (q (ReplayFast.packedGroup 2 0x400280130022401c0048ff30046019c050801f01360122002c33f067a00340038015001e006c002401580020034008903d076a0f9c4cf401381160002003c001002240f481980131bf500060038043000603d400b8023000209cc00a9068802f008c00880388003008c840833d1f86000414880110046) (ReplayFast.packedGroup 1 0x1001a0012000c00300020072002c00104b9000e69390030003000c000806d000a001c0068063206626cc1bb808c800f0014009800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34172 : (runProg 6 (evenMask 217) (s34172,get4 s34172 0) p34172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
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
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h85 h89 h100 h110 h111 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34172 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R (R Z7580 u25 25) u89 89),(R u65 Z29 65)⟩,⟨(R u55 Z1163 55),Z5093,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R (R Z2027 u111 111) u119 119),Z6130,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2991,(R Z6974 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z378,Z4114,(R (R Z7702 u25 25) u89 89),Z378⟩,⟨(R u32 Z1425 32),Z5411,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,(R (R Z6356 u82 82) u85 85),Z2202,Z2202⟩,⟨Z3133,Z7147,Z3133,Z3133⟩⟩,⟨⟨Z634,Z4390,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5651,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),Z6560,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,(R (R Z7310 u75 75) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4662,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1867 100),Z5864,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2734,Z6811,Z2734,Z2734⟩,⟨Z3618,(R (R Z7442 u25 25) u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3874,Z7611,(R u65 Z238 65)⟩,⟨(R u32 Z1212 32),Z5184,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R (R Z6191 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3021,Z7017,Z3021,Z3021⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4194,(R (R Z7721 u25 25) u89 89),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,Z5484,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,Z7199,Z3176,Z3176⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5721,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),Z6632,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,(R (R Z7341 u75 75) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z992,Z4722,Z992,Z992⟩,⟨Z1917,Z5956,Z1917,Z1917⟩,⟨(R Z2781 u114 114),Z6843,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3666,Z7486,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z288,Z3998,(R (R (R Z7641 u25 25) u85 85) u89 89),Z288⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R Z2130 u121 121),(R Z6256 u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3061,Z7073,Z3061,Z3061⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4260,Z7802,(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z5529,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6460 u85 85),Z2295,Z2295⟩,⟨Z3234,Z7226,Z3234,Z3234⟩⟩,⟨⟨Z736,Z4512,Z736,Z736⟩,⟨(R (R (R Z1733 u33 33) u36 36) u50 50),Z5792,(R (R (R Z1733 u33 33) u36 36) u50 50),(R (R (R Z1733 u33 33) u36 36) u50 50)⟩,⟨(R u55 (R u49 Z2587 49) 55),(R (R Z6720 u25 25) u89 89),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3498,(R Z7370 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z1040,Z4818,Z1040,Z1040⟩,⟨Z1948,Z6036,Z1948,Z1948⟩,⟨(R u55 Z2809 55),Z6900,(R u55 Z2809 55),(R u55 Z2809 55)⟩,⟨Z3758,(R (R (R Z7512 u25 25) u82 82) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z330,Z4058,(R Z7672 u85 85),Z330⟩,⟨Z1380,Z5303,Z1380,Z1380⟩,⟨Z2170,Z6318,Z2170,Z2170⟩,⟨Z3104,(R Z7109 u85 85),Z3104,Z3104⟩⟩,⟨⟨Z591,Z4322,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5576,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6507 u25 25) u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3320,Z7265,Z3320,Z3320⟩⟩,⟨⟨(R Z774 u111 111),Z4606,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u100 Z1847 100),Z5830,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6753 u25 25) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3563,Z7422,Z3563,Z3563⟩⟩,⟨⟨Z1119,Z4957,Z1119,Z1119⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u49 Z2907 49),(R Z6946 u82 82),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3799,(R Z7537 u82 82),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3854,(R (R Z7585 u25 25) u89 89),Z158⟩,⟨Z1191,Z5137,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z6144,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6983 u25 25) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z383,Z4134,(R (R Z7706 u25 25) u89 89),Z383⟩,⟨(R u32 Z1432 32),Z5427,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z6370 u82 82),Z2208,Z2208⟩,⟨Z3141,Z7162,Z3141,Z3141⟩⟩,⟨⟨Z648,Z4402,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5679,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z6576,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3388,(R (R Z7320 u75 75) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z943,Z4678,Z943,Z943⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨Z2754,(R Z6823 u85 85),Z2754,Z2754⟩,⟨Z3633,Z7455,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z262,Z3878,Z7616,Z262⟩,⟨(R u32 Z1219 32),Z5191,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6204,Z2083,Z2083⟩,⟨Z3032,(R Z7041 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u9 Z465 9),Z4218,(R (R Z7726 u25 25) u89 89),(R u9 Z465 9)⟩,⟨(R Z1489 u25 25),Z5493,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2255 48),Z6416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z7205 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z693,Z4470,Z693,Z693⟩,⟨(R u96 Z1652 96),Z5730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2496 49),Z6656,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1008,Z4732,Z1008,Z1008⟩,⟨Z1922,Z5978,Z1922,Z1922⟩,⟨(R Z2786 u114 114),Z6858,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3675,(R Z7491 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4018,(R Z7649 u85 85),(R Z295 u66 66)⟩,⟨(R Z1330 u25 25),Z5266,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,(R Z6276 u75 75),Z2136,Z2136⟩,⟨Z3077,(R (R (R Z7084 u25 25) u82 82) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u9 Z516 9),Z4278,Z7822,(R u9 Z516 9)⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z6476 u85 85),Z2312,Z2312⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7233 u85 85),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z740,Z4530,Z740,Z740⟩,⟨(R u100 Z1749 100),Z5808,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2591 49),Z6729,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R (R Z7399 u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4879,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1954,(R Z6046 u82 82),Z1954,Z1954⟩,⟨(R u55 Z2841 55),(R (R Z6906 u25 25) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3762,(R (R (R Z7516 u25 25) u82 82) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z341,Z4068,(R (R Z7688 u25 25) u89 89),Z341⟩,⟨(R (R Z1407 u75 75) u89 89),Z5308,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨Z3109,(R (R Z7118 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z614 u75 75),Z4342,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1574 32),Z5582,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R (R Z6522 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R Z7293 u75 75) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4622,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1852 100),Z5834,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2687 49),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3572,(R Z7428 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5007,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1990,Z6100,Z1990,Z1990⟩,⟨Z2950,(R Z6951 u82 82),Z2950,Z2950⟩,⟨Z3816,(R Z7550 u82 82),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z3861,Z7590,(R u100 Z186 100)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5158,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2045 48),Z6164,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3004,(R (R Z6987 u25 25) u89 89),Z3004,Z3004⟩⟩,⟨⟨Z392,Z4158,(R (R Z7711 u25 25) u89 89),Z392⟩,⟨(R u96 Z1446 96),Z5453,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,(R Z6380 u82 82),Z2223,Z2223⟩,⟨(R Z3152 u121 121),(R Z7175 u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z659,Z4418,Z659,Z659⟩,⟨(R u32 Z1634 32),Z5686,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),Z6596,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R Z7326 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4696,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5872,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2759 u50 50),(R (R Z6830 u25 25) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3883,Z7625,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5213,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2090 9),Z6216,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7057 u25 25) u75 75) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z472,Z4232,Z7771,Z472⟩,⟨(R (R Z1514 u85 85) u89 89),Z5502,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6428,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3205 u110 110),(R Z7210 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z702,Z4486,Z702,Z702⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1023,Z4767,Z1023,Z1023⟩,⟨Z1927,Z6000,Z1927,Z1927⟩,⟨(R u55 Z2793 55),Z6872,(R u55 Z2793 55),(R u55 Z2793 55)⟩,⟨Z3704,(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z300,Z4030,(R Z7660 u85 85),Z300⟩,⟨(R (R Z1355 u82 82) u89 89),Z5283,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2153,(R Z6293 u82 82),Z2153,Z2153⟩,⟨Z3086,(R Z7092 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u9 Z524 9),Z4290,Z7847,(R u9 Z524 9)⟩,⟨(R u96 Z1546 96),Z5558,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2318,(R (R Z6494 u25 25) u89 89),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7239 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z745,Z4542,Z745,Z745⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),Z5813,(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,⟨Z2646,Z6735,Z2646,Z2646⟩,⟨Z3517,(R Z7406 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1096,Z4902,Z1096,Z1096⟩,⟨Z1962,(R (R Z6058 u25 25) u89 89),Z1962,Z1962⟩,⟨(R Z2887 u119 119),(R (R (R Z6921 u25 25) u75 75) u89 89),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3767,(R (R (R Z7521 u25 25) u82 82) u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4080,(R (R Z7692 u25 25) u89 89),(R Z348 u67 67)⟩,⟨(R Z1411 u75 75),Z5332,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2184 u110 110),Z6343,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3117,(R (R Z7122 u25 25) u89 89),Z3117,Z3117⟩⟩,⟨⟨(R u9 Z619 9),Z4354,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1579 32),Z5597,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R Z7300 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4638,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1857 100),Z5846,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R Z6778 u75 75),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3593,(R Z7433 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5053,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u55 Z1996 55),(R Z6114 u82 82),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2959,(R Z6958 u82 82),Z2959,Z2959⟩,⟨Z3822,(R Z7566 u82 82),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3868,Z7599,(R u65 Z225 65)⟩,⟨(R u32 Z1203 32),Z5171,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),Z6184,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3011,Z7001,Z3011,Z3011⟩⟩,⟨⟨Z405,Z4178,(R (R Z7716 u25 25) u89 89),Z405⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6398 u82 82),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R Z3156 u121 121),(R Z7185 u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4438,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1644 96),Z5704,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z6612,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4710,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1901,Z5922,Z1901,Z1901⟩,⟨Z2774,(R (R Z6834 u25 25) u89 89),Z2774,Z2774⟩,⟨Z3651,Z7474,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z281,Z3982,(R (R (R Z7636 u25 25) u85 85) u89 89),Z281⟩,⟨(R u96 Z1242 96),Z5220,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2099 9),(R (R Z6248 u75 75) u85 85),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3052,(R Z7063 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z498,Z4242,Z7781,Z498⟩,⟨(R (R Z1518 u85 85) u89 89),Z5507,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6448,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,Z7217,Z3211,Z3211⟩⟩,⟨⟨(R Z721 u110 110),Z4498,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5749,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6708,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,(R Z7359 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R Z1036 u82 82),Z4798,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1932,Z6020,Z1932,Z1932⟩,⟨(R u55 Z2797 55),Z6892,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3733,(R (R Z7507 u82 82) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z320,Z4042,(R Z7665 u85 85),Z320⟩,⟨(R Z1359 u82 82),Z5291,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2162,(R (R Z6306 u25 25) u89 89),Z2162,Z2162⟩,⟨Z3093,Z7100,Z3093,Z3093⟩⟩,⟨⟨Z565,Z4306,Z565,Z565⟩,⟨(R u96 Z1556 96),Z5563,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R (R Z6503 u25 25) u89 89),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7243 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z764,Z4594,Z764,Z764⟩,⟨(R u100 Z1796 100),Z5825,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2671 100),Z6742,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3524,Z7415,Z3524,Z3524⟩⟩,⟨⟨Z1102,Z4920,Z1102,Z1102⟩,⟨(R Z1972 u110 110),Z6068,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2895 49),(R Z6930 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3774,(R Z7531 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z354,Z4098,(R (R Z7697 u25 25) u89 89),Z354⟩,⟨(R u32 Z1418 32),Z5371,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,Z6348,Z2192,Z2192⟩,⟨Z3126,(R (R Z7127 u25 25) u89 89),Z3126,Z3126⟩⟩,⟨⟨(R u9 Z625 9),Z4370,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1599 96),Z5636,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z6544,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,(R Z7306 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z894,Z4650,Z894,Z894⟩,⟨(R u100 Z1863 100),Z5858,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2712 113),(R (R (R Z6795 u25 25) u82 82) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3614,(R (R Z7437 u25 25) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u55 Z1152 55),Z5062,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2010,(R Z6122 u85 85),Z2010,Z2010⟩,⟨(R Z2970 u50 50),Z6969,(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3827,(R Z7571 u85 85),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R (R Z7581 u25 25) u89 89),(R u65 Z30 65)⟩,⟨(R u55 Z1164 55),Z5101,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6132,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6975 u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z379,Z4118,(R (R Z7703 u25 25) u89 89),Z379⟩,⟨(R u32 Z1426 32),Z5414,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R (R (R Z6360 u25 25) u82 82) u89 89),Z2203,Z2203⟩,⟨Z3134,Z7153,Z3134,Z3134⟩⟩,⟨⟨(R u9 Z637 9),Z4392,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1604 96),Z5652,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6564,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R (R Z7311 u75 75) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4666,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u100 Z1868 100),Z5865,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2748,Z6815,Z2748,Z2748⟩,⟨Z3619,(R (R Z7443 u25 25) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3875,Z7612,(R Z244 u85 85)⟩,⟨(R u32 Z1215 32),Z5185,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z6192 u25 25) u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3023,Z7025,Z3023,Z3023⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4198,(R (R Z7722 u25 25) u89 89),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1480,Z5486,Z1480,Z1480⟩,⟨(R u48 Z2248 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3179,Z7201,Z3179,Z3179⟩⟩,⟨⟨Z676,Z4458,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z6636,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,(R (R Z7342 u75 75) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z993,Z4726,Z993,Z993⟩,⟨Z1918,Z5958,Z1918,Z1918⟩,⟨(R Z2782 u114 114),Z6853,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3668,Z7487,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z289,Z4002,(R (R (R Z7642 u25 25) u85 85) u89 89),Z289⟩,⟨Z1325,Z5253,Z1325,Z1325⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6260 u75 75),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3068,Z7074,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4262,Z7806,(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z5534,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6464 u85 85),Z2300,Z2300⟩,⟨Z3250,(R (R (R Z7227 u25 25) u85 85) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z737,Z4518,Z737,Z737⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),Z5794,(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u55 (R u49 Z2588 49) 55),Z6723,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3500,(R Z7372 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z1041 u82 82),Z4825,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1950,(R Z6040 u75 75),Z1950,Z1950⟩,⟨(R u55 Z2810 55),(R Z6903 u82 82),(R u55 Z2810 55),(R u55 Z2810 55)⟩,⟨Z3759,(R (R (R Z7513 u25 25) u82 82) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z334,Z4062,(R Z7676 u85 85),Z334⟩,⟨(R Z1383 u25 25),Z5304,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2171,Z6320,Z2171,Z2171⟩,⟨Z3105,(R Z7110 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z605,Z4326,Z605,Z605⟩,⟨(R u96 Z1561 96),Z5577,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6508 u25 25) u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3322,Z7280,Z3322,Z3322⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4610,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u100 Z1848 100),Z5831,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2681,Z6758,Z2681,Z2681⟩,⟨Z3564,(R (R (R Z7423 u25 25) u85 85) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1121,Z4965,Z1121,Z1121⟩,⟨Z1978,Z6084,Z1978,Z1978⟩,⟨(R u49 Z2910 49),(R (R (R Z6948 u25 25) u82 82) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3800,(R Z7541 u82 82),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3855,(R (R Z7586 u25 25) u89 89),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R Z1195 u85 85),Z5143,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z6148,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6984 u25 25) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z386,Z4138,(R (R Z7707 u25 25) u89 89),Z386⟩,⟨(R u96 Z1440 96),Z5429,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6372 u82 82),Z2209,Z2209⟩,⟨Z3145,Z7166,Z3145,Z3145⟩⟩,⟨⟨Z652,Z4406,Z652,Z652⟩,⟨(R u96 Z1608 96),Z5681,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z6580,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3390,(R (R (R Z7321 u25 25) u75 75) u89 89),Z3390,Z3390⟩⟩,⟨⟨(R Z958 u17 17),Z4682,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨(R Z2755 u50 50),(R Z6827 u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3635,Z7456,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z3879,Z7617,Z263⟩,⟨(R u32 Z1221 32),Z5192,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6205,Z2084,Z2084⟩,⟨Z3035,(R (R Z7042 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u9 Z466 9),Z4222,(R (R Z7730 u25 25) u89 89),(R u9 Z466 9)⟩,⟨Z1502,Z5498,Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z6418,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R Z7206 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z694,Z4478,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5731,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2499 49),Z6664,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,(R (R (R Z7346 u25 25) u75 75) u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1014,Z4742,Z1014,Z1014⟩,⟨Z1923,Z5980,Z1923,Z1923⟩,⟨(R u55 Z2789 55),Z6864,(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3677,(R Z7492 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4020,(R Z7651 u85 85),(R Z296 u66 66)⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨Z2144,(R Z6284 u75 75),Z2144,Z2144⟩,⟨Z3078,(R Z7086 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z518,Z4282,Z7826,Z518⟩,⟨(R u32 Z1533 32),Z5551,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z6484 u85 85),Z2313,Z2313⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7235 u85 85),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z741,Z4534,Z741,Z741⟩,⟨(R (R Z1763 u66 66) u114 114),Z5809,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2628,Z6730,Z2628,Z2628⟩,⟨Z3510,(R (R (R Z7400 u25 25) u82 82) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4882,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1956,(R Z6048 u82 82),Z1956,Z1956⟩,⟨(R u55 Z2843 55),Z6912,(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3763,(R (R (R Z7517 u25 25) u82 82) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z342,Z4070,(R (R Z7689 u25 25) u89 89),Z342⟩,⟨(R Z1408 u89 89),Z5309,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2178,Z6332,Z2178,Z2178⟩,⟨Z3111,(R (R Z7119 u25 25) u89 89),Z3111,Z3111⟩⟩,⟨⟨(R Z616 u75 75),Z4346,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1575 32),Z5583,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7294 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4626,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1853 100),Z5836,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2688 49),(R Z6771 u75 75),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3575,(R Z7429 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5022,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u55 Z1991 55),(R Z6108 u75 75),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2952,(R Z6952 u82 82),Z2952,Z2952⟩,⟨Z3817,(R Z7555 u82 82),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3863,Z7594,(R u100 Z187 100)⟩,⟨(R Z1199 u119 119),Z5160,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z6168,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,(R (R Z6989 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z400,Z4160,(R (R Z7712 u25 25) u89 89),Z400⟩,⟨(R u96 Z1450 96),Z5455,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z6384 u82 82),Z2229,Z2229⟩,⟨(R Z3153 u121 121),(R (R (R Z7177 u25 25) u75 75) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z660,Z4422,Z660,Z660⟩,⟨(R u32 Z1639 32),Z5692,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),Z6600,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R Z7329 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z967,Z4700,Z967,Z967⟩,⟨(R (R Z1897 u5 5) u33 33),Z5879,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2764,(R (R Z6831 u25 25) u89 89),Z2764,Z2764⟩,⟨Z3644,Z7469,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3886,(R (R (R Z7633 u25 25) u85 85) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5214,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2093 9),Z6221,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3048 u121 121),(R Z7059 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z475,Z4234,Z7774,Z475⟩,⟨(R Z1515 u89 89),Z5503,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),Z6432,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3207 u110 110),(R Z7212 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z703,Z4490,Z703,Z703⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2520 113),Z6684,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1024,Z4769,Z1024,Z1024⟩,⟨Z1929,Z6004,Z1929,Z1929⟩,⟨(R u55 Z2794 55),(R Z6887 u82 82),(R u55 Z2794 55),(R u55 Z2794 55)⟩,⟨Z3708,(R (R Z7503 u82 82) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z308,Z4032,(R Z7661 u85 85),Z308⟩,⟨(R Z1356 u89 89),Z5287,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2156,(R Z6302 u85 85),Z2156,Z2156⟩,⟨Z3087,(R (R Z7096 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u9 Z525 9),Z4294,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1547 96),Z5559,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R Z6496 u25 25) u89 89),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7240 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z747,Z4546,Z747,Z747⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),Z5814,(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,⟨(R (R Z2649 u36 36) u50 50),(R (R Z6737 u25 25) u89 89),(R (R Z2649 u36 36) u50 50),(R (R Z2649 u36 36) u50 50)⟩,⟨Z3519,(R Z7409 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1099,Z4903,Z1099,Z1099⟩,⟨Z1966,(R (R Z6060 u25 25) u89 89),Z1966,Z1966⟩,⟨(R Z2890 u119 119),(R Z6923 u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3769,(R Z7524 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4086,(R (R Z7694 u25 25) u89 89),(R Z349 u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5339,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2185 u110 110),Z6344,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3118,(R (R Z7123 u25 25) u89 89),Z3118,Z3118⟩⟩,⟨⟨Z621,Z4358,Z621,Z621⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6536,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7301 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4642,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1858 100),Z5849,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2698 49),(R Z6781 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3594,(R (R Z7434 u25 25) u89 89),Z3594,Z3594⟩⟩,⟨⟨(R Z1147 u82 82),Z5055,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u55 Z1997 55),(R Z6116 u82 82),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2962,(R Z6959 u85 85),Z2962,Z2962⟩,⟨Z3823,(R (R (R Z7567 u25 25) u85 85) u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z3869,Z7603,(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z5177,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R Z6188 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3012,Z7004,Z3012,Z3012⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4182,(R (R Z7717 u25 25) u89 89),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1457 96),Z5478,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z6400 u82 82),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R Z3157 u121 121),(R Z7188 u82 82),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4442,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z5706,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z6620,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,(R (R Z7334 u75 75) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z989,Z4714,Z989,Z989⟩,⟨Z1905,Z5930,Z1905,Z1905⟩,⟨Z2775,(R (R Z6836 u25 25) u89 89),Z2775,Z2775⟩,⟨Z3661,Z7478,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z282,Z3986,(R (R (R Z7637 u25 25) u85 85) u89 89),Z282⟩,⟨(R u96 Z1244 96),Z5221,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2102 9),(R (R (R Z6249 u25 25) u75 75) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3054,(R Z7066 u75 75),Z3054,Z3054⟩⟩,⟨⟨Z501,Z4250,Z7790,Z501⟩,⟨Z1519,Z5508,Z1519,Z1519⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R u55 Z3222 55),Z7220,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z723 u110 110),Z4502,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5750,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6710,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,(R Z7367 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R Z1037 u82 82),Z4804,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1934,Z6024,Z1934,Z1934⟩,⟨(R u55 Z2804 55),Z6893,(R u55 Z2804 55),(R u55 Z2804 55)⟩,⟨Z3735,(R (R Z7509 u82 82) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4046,(R Z7666 u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2164,(R (R Z6307 u25 25) u89 89),Z2164,Z2164⟩,⟨Z3094,Z7101,Z3094,Z3094⟩⟩,⟨⟨Z567,Z4310,Z567,Z567⟩,⟨(R u96 Z1557 96),Z5564,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,(R (R Z6504 u25 25) u89 89),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7245 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z771 u75 75),Z4598,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5826,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2672,(R Z6748 u75 75),Z2672,Z2672⟩,⟨Z3525,Z7416,Z3525,Z3525⟩⟩,⟨⟨Z1104,Z4932,Z1104,Z1104⟩,⟨(R Z1974 u110 110),Z6072,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2898 49),(R Z6934 u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3793,(R Z7532 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z366,Z4104,(R (R Z7698 u25 25) u89 89),Z366⟩,⟨(R u32 Z1419 32),Z5372,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,(R Z6350 u82 82),Z2193,Z2193⟩,⟨Z3127,Z7132,Z3127,Z3127⟩⟩,⟨⟨Z628,Z4374,Z628,Z628⟩,⟨(R u96 Z1600 96),Z5642,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6548,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R (R Z7307 u75 75) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4654,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u100 Z1864 100),Z5859,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2713 113),(R Z6804 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3615,(R (R Z7438 u25 25) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1159,Z5064,Z1159,Z1159⟩,⟨Z2016,(R Z6124 u85 85),Z2016,Z2016⟩,⟨Z2984,(R (R (R Z6971 u25 25) u85 85) u89 89),Z2984,Z2984⟩,⟨Z3828,(R Z7573 u85 85),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3847,(R (R Z7582 u25 25) u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u55 Z1167 55),Z5107,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6136,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6981 u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z380,Z4126,(R (R Z7704 u25 25) u89 89),Z380⟩,⟨(R u32 Z1430 32),Z5417,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R Z6364 u82 82),Z2204,Z2204⟩,⟨Z3135,Z7158,Z3135,Z3135⟩⟩,⟨⟨Z646,Z4394,Z646,Z646⟩,⟨(R u96 Z1605 96),Z5658,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z6568,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R (R Z7314 u75 75) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4674,Z936,Z936⟩,⟨(R u100 Z1869 100),Z5866,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2749,Z6816,Z2749,Z2749⟩,⟨Z3620,Z7451,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3876,Z7613,Z247⟩,⟨(R u32 Z1216 32),Z5186,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6193,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3025,Z7029,Z3025,Z3025⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4202,(R (R Z7724 u25 25) u89 89),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1482,Z5487,Z1482,Z1482⟩,⟨(R u48 Z2249 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7202 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z678,Z4462,Z678,Z678⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6641,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3454,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z999,Z4728,Z999,Z999⟩,⟨Z1919,Z5964,Z1919,Z1919⟩,⟨(R Z2783 u114 114),Z6855,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3670,Z7488,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z293,Z4006,(R Z7645 u85 85),Z293⟩,⟨Z1327,Z5257,Z1327,Z1327⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6262 u75 75),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3074,(R Z7082 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4266,Z7810,(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6468 u85 85),Z2303,Z2303⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7228 u85 85),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z738,Z4522,Z738,Z738⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),Z5795,(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u36 36) u50 50)⟩,⟨(R u49 Z2589 49),Z6724,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,(R Z7380 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z1044,Z4848,Z1044,Z1044⟩,⟨Z1951,Z6044,Z1951,Z1951⟩,⟨(R u55 Z2813 55),Z6904,(R u55 Z2813 55),(R u55 Z2813 55)⟩,⟨Z3760,(R (R (R Z7514 u25 25) u82 82) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z335,Z4064,(R Z7680 u85 85),Z335⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨Z2172,Z6322,Z2172,Z2172⟩,⟨Z3106,(R Z7113 u85 85),Z3106,Z3106⟩⟩,⟨⟨Z606,Z4334,Z606,Z606⟩,⟨Z1572,Z5580,Z1572,Z1572⟩,⟨(R Z2347 u111 111),(R (R Z6512 u25 25) u89 89),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3326,Z7290,Z3326,Z3326⟩⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨(R u100 Z1850 100),Z5832,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6765 u75 75) u82 82),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3566,(R Z7425 u85 85),Z3566,Z3566⟩⟩,⟨⟨Z1137,Z4971,Z1137,Z1137⟩,⟨Z1988,Z6092,Z1988,Z1988⟩,⟨Z2946,(R Z6949 u82 82),Z2946,Z2946⟩,⟨Z3810,(R Z7547 u82 82),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3859,(R (R Z7587 u25 25) u89 89),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5146,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2039 48),Z6152,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R (R Z6985 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z389,Z4142,(R (R Z7709 u25 25) u89 89),Z389⟩,⟨(R u96 Z1444 96),Z5430,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R Z6376 u82 82),Z2217,Z2217⟩,⟨Z3147,(R Z7173 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z653,Z4410,Z653,Z653⟩,⟨(R u32 Z1628 32),Z5683,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z6584,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R Z7323 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4686,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R Z1892 u33 33),Z5870,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2756 u50 50),(R Z6828 u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3639,Z7460,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z267,Z3880,Z7620,Z267⟩,⟨(R u96 Z1229 96),Z5203,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u9 Z2087 9),Z6208,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3044,(R Z7055 u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u9 Z469 9),Z4226,(R (R Z7731 u25 25) u89 89),(R u9 Z469 9)⟩,⟨Z1508,Z5499,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z6420,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,(R Z7208 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z695,Z4482,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6668,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3462,(R (R (R Z7347 u25 25) u75 75) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1021,Z4750,Z1021,Z1021⟩,⟨Z1924,(R Z5982 u85 85),Z1924,Z1924⟩,⟨(R u55 Z2791 55),Z6866,(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3701,(R Z7495 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4022,(R Z7655 u85 85),(R Z298 u66 66)⟩,⟨Z1352,Z5280,Z1352,Z1352⟩,⟨Z2145,(R Z6288 u75 75),Z2145,Z2145⟩,⟨Z3080,(R Z7089 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z519,Z4284,Z7832,Z519⟩,⟨(R u32 Z1534 32),Z5555,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z6488 u85 85),Z2314,Z2314⟩,⟨Z3264,(R Z7237 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z742,Z4536,Z742,Z742⟩,⟨Z1765,Z5811,Z1765,Z1765⟩,⟨Z2633,(R Z6732 u75 75),Z2633,Z2633⟩,⟨Z3514,(R Z7402 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4888,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1957,(R Z6054 u85 85),Z1957,Z1957⟩,⟨(R u55 Z2847 55),Z6914,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3764,(R (R (R Z7519 u25 25) u82 82) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z346,Z4074,(R (R Z7690 u25 25) u89 89),Z346⟩,⟨(R (R Z1409 u75 75) u89 89),Z5311,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2182,Z6340,Z2182,Z2182⟩,⟨Z3112,(R (R Z7120 u25 25) u89 89),Z3112,Z3112⟩⟩,⟨⟨Z617,Z4350,Z617,Z617⟩,⟨(R u32 Z1576 32),Z5585,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R (R Z7295 u75 75) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4630,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1854 100),Z5837,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6774 u75 75),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3589,(R Z7431 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5035,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1992,Z6110,Z1992,Z1992⟩,⟨Z2956,(R Z6953 u82 82),Z2956,Z2956⟩,⟨Z3820,(R Z7559 u82 82),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3864,Z7597,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5161,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R Z6177 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R (R Z6990 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4162,(R (R Z7713 u25 25) u89 89),Z403⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2236 u111 111),(R Z6392 u82 82),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3154 u121 121),(R Z7178 u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z664,Z4426,Z664,Z664⟩,⟨(R u32 Z1642 32),Z5697,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z6604,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,(R Z7330 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4702,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1899,Z5882,Z1899,Z1899⟩,⟨Z2768,(R (R Z6832 u25 25) u89 89),Z2768,Z2768⟩,⟨Z3645,Z7472,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z276,Z3974,(R (R (R Z7634 u25 25) u85 85) u89 89),Z276⟩,⟨(R u96 Z1238 96),Z5217,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2095,Z6224,Z2095,Z2095⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7060 u75 75),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z478,Z4236,Z7776,Z478⟩,⟨(R Z1516 u85 85),Z5505,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6440,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R Z3208 u110 110),(R Z7215 u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z6688,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3467,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1025,Z4775,Z1025,Z1025⟩,⟨Z1930,Z6008,Z1930,Z1930⟩,⟨(R u55 Z2795 55),(R Z6889 u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3710,(R (R Z7504 u82 82) u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z309,Z4034,(R Z7662 u85 85),Z309⟩,⟨(R (R Z1357 u82 82) u89 89),Z5288,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2158,(R Z6304 u85 85),Z2158,Z2158⟩,⟨Z3088,Z7098,Z3088,Z3088⟩⟩,⟨⟨(R u9 Z528 9),Z4298,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1548 96),Z5561,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6500 u25 25) u89 89),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7241 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z748,Z4550,Z748,Z748⟩,⟨(R (R (R Z1789 u3 3) u33 33) u36 36),Z5816,(R (R (R Z1789 u3 3) u33 33) u36 36),(R (R (R Z1789 u3 3) u33 33) u36 36)⟩,⟨(R (R Z2651 u36 36) u50 50),Z6739,(R (R Z2651 u36 36) u50 50),(R (R Z2651 u36 36) u50 50)⟩,⟨Z3521,(R Z7411 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z1100,Z4912,Z1100,Z1100⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨(R Z2891 u119 119),(R Z6926 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3771,(R Z7526 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4090,(R (R Z7695 u25 25) u89 89),(R Z352 u67 67)⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨(R Z2188 u110 110),Z6345,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3121,(R (R Z7125 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z622,Z4362,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5618,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6540,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R Z7302 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4644,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1859 100),Z5851,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2699 49),(R (R Z6782 u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3595,(R (R Z7435 u25 25) u89 89),Z3595,Z3595⟩⟩,⟨⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z2004,Z6118,Z2004,Z2004⟩,⟨Z2965,(R (R Z6960 u25 25) u89 89),Z2965,Z2965⟩,⟨Z3824,(R Z7568 u85 85),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z3870,Z7605,(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5182,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6189 u25 25) u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3015,Z7008,Z3015,Z3015⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4186,(R (R Z7718 u25 25) u89 89),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1458 96),Z5479,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z6402 u85 85),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3158,Z7189,Z3158,Z3158⟩⟩,⟨⟨(R Z669 u73 73),Z4446,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1646 96),Z5707,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),Z6624,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,(R (R Z7336 u75 75) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z990,Z4718,Z990,Z990⟩,⟨Z1906,Z5934,Z1906,Z1906⟩,⟨Z2776,(R (R Z6837 u25 25) u89 89),Z2776,Z2776⟩,⟨Z3663,Z7481,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z283,Z3990,(R (R (R Z7638 u25 25) u85 85) u89 89),Z283⟩,⟨(R u96 Z1245 96),Z5227,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2104 u33 33),(R (R (R Z6250 u25 25) u75 75) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3055,Z7069,Z3055,Z3055⟩⟩,⟨⟨Z504,Z4254,Z7797,Z504⟩,⟨(R u32 Z1520 32),Z5513,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R u55 Z3228 55),Z7221,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6712,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7368 u75 75),Z3495,Z3495⟩⟩,⟨⟨(R Z1038 u82 82),Z4809,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1943,Z6028,Z1943,Z1943⟩,⟨(R u55 Z2805 55),Z6895,(R u55 Z2805 55),(R u55 Z2805 55)⟩,⟨Z3741,(R (R Z7510 u82 82) u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4050,(R Z7668 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨Z2165,(R (R Z6308 u25 25) u89 89),Z2165,Z2165⟩,⟨Z3101,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z588,Z4314,Z588,Z588⟩,⟨(R u96 Z1558 96),Z5565,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6505 u25 25) u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7246 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4602,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u100 Z1845 100),Z5827,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2673 100),(R Z6750 u82 82),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3528,Z7417,Z3528,Z3528⟩⟩,⟨⟨Z1105,Z4936,Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6074,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2901 49),(R (R Z6935 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3794,(R Z7534 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z374,Z4106,(R (R Z7699 u25 25) u89 89),Z374⟩,⟨(R u32 Z1420 32),Z5396,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2198,(R Z6352 u82 82),Z2198,Z2198⟩,⟨Z3130,Z7140,Z3130,Z3130⟩⟩,⟨⟨(R u9 Z630 9),Z4378,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1601 96),Z5646,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6552,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R (R Z7308 u75 75) u82 82) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4656,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1865 100),Z5861,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2724 113),(R Z6806 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3616,(R (R Z7439 u25 25) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z1160,Z5068,Z1160,Z1160⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z6125 u25 25) u89 89),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2985,(R Z6972 u85 85),Z2985,Z2985⟩,⟨Z3829,(R (R Z7578 u25 25) u89 89),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3852,(R (R Z7583 u25 25) u89 89),Z141⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨(R Z2995 u121 121),(R (R Z6982 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z382,Z4130,(R (R Z7705 u25 25) u89 89),Z382⟩,⟨(R u32 Z1431 32),Z5423,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R Z6368 u82 82),Z2205,Z2205⟩,⟨Z3139,Z7161,Z3139,Z3139⟩⟩,⟨⟨Z647,Z4398,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5662,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z6572,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,(R (R Z7318 u75 75) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨(R u100 Z1870 100),Z5867,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2750,(R (R (R Z6818 u25 25) u85 85) u89 89),Z2750,Z2750⟩,⟨Z3632,Z7454,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z261,Z3877,Z7615,Z261⟩,⟨(R u32 Z1218 32),Z5189,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z6200,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,Z7040,Z3031,Z3031⟩⟩,⟨⟨Z459,Z4206,(R (R Z7725 u25 25) u89 89),Z459⟩,⟨Z1486,Z5492,Z1486,Z1486⟩,⟨(R u48 Z2254 48),Z6412,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R (R (R Z7204 u25 25) u82 82) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z680,Z4466,Z680,Z680⟩,⟨(R u96 Z1651 96),Z5728,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2495 49),Z6648,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1005,Z4730,Z1005,Z1005⟩,⟨Z1920,(R Z5968 u75 75),Z1920,Z1920⟩,⟨(R Z2785 u114 114),Z6856,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3672,(R (R (R Z7490 u25 25) u82 82) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4014,(R Z7647 u85 85),(R Z294 u66 66)⟩,⟨(R Z1328 u25 25),Z5263,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6272 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3075,(R (R Z7083 u82 82) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u9 Z513 9),Z4270,Z7811,(R u9 Z513 9)⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z6472 u85 85),Z2306,Z2306⟩,⟨(R Z3259 u119 119),(R Z7231 u85 85),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z739,Z4526,Z739,Z739⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5807,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2590 49),Z6726,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,(R Z7386 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z1064 u17 17),Z4854,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1953,(R Z6045 u82 82),Z1953,Z1953⟩,⟨Z2840,(R Z6905 u85 85),Z2840,Z2840⟩,⟨Z3761,(R (R (R Z7515 u25 25) u82 82) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z340,Z4066,(R Z7681 u85 85),Z340⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨Z3108,(R Z7117 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z611,Z4338,Z611,Z611⟩,⟨(R u32 Z1573 32),Z5581,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R (R Z6516 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,Z7291,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4618,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1851 100),Z5833,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2686 49),(R Z6766 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3569,(R Z7427 u85 85),Z3569,Z3569⟩⟩,⟨⟨Z1141,Z5001,Z1141,Z1141⟩,⟨(R u55 Z1989 55),Z6096,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2947,(R Z6950 u82 82),Z2947,Z2947⟩,⟨Z3813,(R Z7549 u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3860,Z7588,(R u100 Z185 100)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5147,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),Z6160,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3000,(R (R Z6986 u25 25) u89 89),Z3000,Z3000⟩⟩,⟨⟨Z391,Z4154,(R (R Z7710 u25 25) u89 89),Z391⟩,⟨(R u96 Z1445 96),Z5436,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,(R Z6377 u82 82),Z2218,Z2218⟩,⟨Z3151,(R (R Z7174 u75 75) u82 82),Z3151,Z3151⟩⟩,⟨⟨Z654,Z4414,Z654,Z654⟩,⟨(R u32 Z1632 32),Z5684,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),Z6592,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R Z7325 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4690,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5871,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2757 u50 50),(R (R Z6829 u25 25) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3641,Z7467,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3881,Z7621,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z5211,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2089,Z6212,Z2089,Z2089⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7056 u75 75) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z471,Z4230,(R (R Z7732 u25 25) u89 89),Z471⟩,⟨(R (R Z1513 u85 85) u89 89),Z5501,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6426,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3193,(R Z7209 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z697,Z4484,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2516 113),Z6672,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,(R (R (R Z7348 u25 25) u75 75) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z1022,Z4751,Z1022,Z1022⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R u55 Z2792 55),Z6868,(R u55 Z2792 55),(R u55 Z2792 55)⟩,⟨Z3703,(R Z7499 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4026,(R Z7659 u85 85),(R Z299 u66 66)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5281,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2146,(R Z6292 u75 75),Z2146,Z2146⟩,⟨Z3081,(R Z7090 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z522,Z4286,Z7835,Z522⟩,⟨(R u32 Z1535 32),Z5557,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z6492 u85 85),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7238 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z743,Z4538,Z743,Z743⟩,⟨(R (R Z1786 u33 33) u36 36),Z5812,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2635,(R Z6734 u82 82),Z2635,Z2635⟩,⟨Z3515,(R Z7404 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z1095,Z4900,Z1095,Z1095⟩,⟨Z1960,(R Z6056 u85 85),Z1960,Z1960⟩,⟨Z2866,Z6915,Z2866,Z2866⟩,⟨Z3765,(R (R (R Z7520 u25 25) u82 82) u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4078,(R (R Z7691 u25 25) u89 89),(R Z347 u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5312,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2183 u110 110),Z6341,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3115,(R (R Z7121 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨(R u32 Z1578 32),Z5586,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z6530 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R (R (R Z7296 u25 25) u75 75) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4634,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 Z1856 100),Z5842,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z6777 u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3591,(R Z7432 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R Z1145 u85 85),Z5041,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1993 55),Z6112,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2958,(R Z6954 u82 82),Z2958,Z2958⟩,⟨Z3821,(R Z7560 u82 82),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3866,Z7598,(R u65 Z221 65)⟩,⟨Z1201,Z5163,Z1201,Z1201⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6182,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3009,(R (R Z6991 u25 25) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z404,Z4166,(R (R Z7715 u25 25) u89 89),Z404⟩,⟨(R u96 Z1452 96),Z5473,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z6396 u82 82),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3155,(R Z7181 u75 75),Z3155,Z3155⟩⟩,⟨⟨(R Z665 u73 73),Z4434,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1643 96),Z5701,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z6608,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,(R Z7331 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4706,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1900,Z5918,Z1900,Z1900⟩,⟨Z2770,(R (R Z6833 u25 25) u89 89),Z2770,Z2770⟩,⟨Z3649,Z7473,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z277,Z3978,(R (R (R Z7635 u25 25) u85 85) u89 89),Z277⟩,⟨(R u96 Z1241 96),Z5218,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u9 Z2096 9),(R (R Z6240 u75 75) u82 82),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7061 u75 75),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z497,Z4238,Z7777,Z497⟩,⟨(R (R Z1517 u85 85) u89 89),Z5506,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6444,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u110 110),(R (R Z7216 u25 25) u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),Z4494,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u55 (R u49 Z2576 49) 55),Z6704,(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3488,(R Z7355 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1035,Z4779,Z1035,Z1035⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨(R u55 Z2796 55),(R (R Z6890 u25 25) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3713,(R (R Z7506 u82 82) u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z310,Z4038,(R Z7664 u85 85),Z310⟩,⟨(R (R Z1358 u82 82) u89 89),Z5290,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2159,(R (R Z6305 u25 25) u89 89),Z2159,Z2159⟩,⟨Z3092,Z7099,Z3092,Z3092⟩⟩,⟨⟨Z531,Z4302,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5562,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,(R (R Z6502 u25 25) u89 89),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7242 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z749,Z4590,Z749,Z749⟩,⟨(R (R Z1791 u3 3) u33 33),Z5823,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R (R Z2652 u36 36) u50 50),Z6740,(R (R Z2652 u36 36) u50 50),(R (R Z2652 u36 36) u50 50)⟩,⟨Z3522,(R (R Z7412 u25 25) u89 89),Z3522,Z3522⟩⟩,⟨⟨Z1101,Z4916,Z1101,Z1101⟩,⟨(R Z1971 u110 110),Z6064,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2892,(R Z6927 u75 75),Z2892,Z2892⟩,⟨Z3773,(R Z7528 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z353,Z4094,(R (R Z7696 u25 25) u89 89),Z353⟩,⟨(R u32 Z1414 32),Z5368,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6347,Z2189,Z2189⟩,⟨Z3124,(R (R Z7126 u25 25) u89 89),Z3124,Z3124⟩⟩,⟨⟨(R u9 Z624 9),Z4366,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1582 32),Z5631,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z6541,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3352,(R Z7304 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4646,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1860 100),Z5852,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2700 49),(R (R Z6794 u82 82) u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3613,(R (R Z7436 u25 25) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1151,Z5058,Z1151,Z1151⟩,⟨Z2007,Z6120,Z2007,Z2007⟩,⟨(R Z2968 u50 50),Z6966,(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3825,(R Z7570 u85 85),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z3873,Z7607,(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5183,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R Z6190 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7011,Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4190,(R (R Z7720 u25 25) u89 89),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1463,Z5480,Z1463,Z1463⟩,⟨Z2242,(R Z6404 u85 85),Z2242,Z2242⟩,⟨Z3163,(R (R Z7191 u25 25) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R Z670 u73 73),Z4450,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1647 96),Z5720,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z6628,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R (R Z7340 u75 75) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z991,Z4720,Z991,Z991⟩,⟨Z1907,Z5942,Z1907,Z1907⟩,⟨Z2780,(R (R Z6838 u25 25) u89 89),Z2780,Z2780⟩,⟨Z3665,Z7482,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z287,Z3994,(R (R (R Z7640 u25 25) u85 85) u89 89),Z287⟩,⟨(R u96 Z1247 96),Z5230,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R (R (R Z6252 u25 25) u75 75) u89 89),Z2110,Z2110⟩,⟨Z3060,(R (R Z7071 u25 25) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4258,Z7798,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5526,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z6456 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u55 Z3229 55),Z7224,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z735,Z4510,Z735,Z735⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u55 (R u49 Z2586 49) 55),(R Z6715 u75 75),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3496,(R Z7369 u75 75),Z3496,Z3496⟩⟩,⟨⟨(R Z1039 u82 82),Z4812,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1945,Z6032,Z1945,Z1945⟩,⟨(R u55 Z2807 55),Z6896,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3756,(R (R Z7511 u82 82) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4054,(R Z7670 u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1378,Z5298,Z1378,Z1378⟩,⟨Z2166,Z6316,Z2166,Z2166⟩,⟨Z3103,(R Z7108 u85 85),Z3103,Z3103⟩⟩,⟨⟨Z590,Z4318,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5574,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z6506 u25 25) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3318,(R (R Z7247 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4604,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u100 Z1846 100),Z5828,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2674 100),Z6751,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3533,Z7421,Z3533,Z3533⟩⟩,⟨⟨Z1114,Z4953,Z1114,Z1114⟩,⟨(R Z1976 u110 110),Z6076,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u49 Z2904 49),Z6941,(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3795,(R Z7536 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z377,Z4110,(R (R Z7700 u25 25) u89 89),Z377⟩,⟨(R u32 Z1424 32),Z5410,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,(R (R Z6354 u82 82) u85 85),Z2201,Z2201⟩,⟨Z3131,Z7146,Z3131,Z3131⟩⟩,⟨⟨(R u9 Z631 9),Z4386,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1602 96),Z5649,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6557,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4658,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1866 100),Z5862,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z6807 u25 25) u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3617,(R (R Z7441 u25 25) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u55 Z1161 55),Z5072,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R Z2025 u111 111),(R (R Z6127 u25 25) u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2988,(R Z6973 u85 85),Z2988,Z2988⟩,⟨Z3830,(R (R Z7579 u25 25) u89 89),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34172 ok34172)
