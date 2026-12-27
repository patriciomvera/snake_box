import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 9224281854147646013476) (lf 90117)) (node (lf 3288719405) (lf 9371909846634584522782) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1098966829160628236) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 135255768875116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936845490254913676) (lf 7895981161854204739600) (lf 9003056050843736145988) (lf 936845490254913676)) (node (lf 93696104730989123407855638) (lf 9372080991117006307372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14631469267) (lf 1157559254988521498) (lf 14631469267) (lf 14631469267)) (node (lf 16175177937) (lf 8560235083095773691916) (lf 16175177937) (lf 16175177937))) (node (node (lf 10478164998020239958028) (lf 7379409283991684235292) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124085) (lf 8043708259921224646714) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1126007669787672644) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 9224416950041839468558) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15503532199) (lf 8855401011470265925660) (lf 15503532199) (lf 15503532199)) (node (lf 1450145) (lf 9298276025712291807322) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 134150485868566) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 7748371185964799000602) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 8560090982201348735014) (lf 5033287691)) (node (lf 16174686381) (lf 7822239234749645635624) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 909815644944941070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 6124994649384040972300) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47282624069655) (lf 9372062961325334003728) (lf 9224471026222716846154) (lf 47282624069655)) (node (lf 9076653869361651826838) (lf 9298113871936450363438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 1157552658589745188) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 9076473702282449567758) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52231030431767) (lf 9297915703657241051164) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091061) (lf 7822347338732888768584) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1157562557281550418) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 7231862349700968775702) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128105521160359) (lf 6862963501421172195358) (lf 128105521160359) (lf 128105521160359)) (node (lf 13691846853) (lf 17248141326) (lf 13691846853) (lf 13691846853)) (node (lf 14967038111) (lf 107763145932836) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 8707664928194223816730) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 64325255864371) (lf 9371864816135868874792) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966972559) (lf 747686058896179222) (lf 14966972559) (lf 14966972559)) (node (lf 139104127393965) (lf 6125057699778824273932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028833030774806) (lf 6862963498122637312024) (lf 9076897092324469669996) (lf 10330573028833030774806)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 7986683991) (lf 1157536166049300518) (lf 7986683991) (lf 7986683991)) (node (lf 567519531733008438) (lf 6567788565847425204238) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 9371900864724097204300) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 91268860657676) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672121417788) (lf 7453286328980669349910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3892690954) (lf 7379535385880762466334) (lf 3892690954) (lf 3892690954)) (node (lf 128107668906181) (lf 14093533217) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 137450094542886) (lf 1826977) (lf 1826977)) (node (lf 3506473) (lf 9224434971037418749978) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11745353871) (lf 6862891436130552741904) (lf 8707809056576439468082) (lf 11745353871)) (node (lf 16443187381) (lf 7896026213243641315372) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 1125988427595989014) (lf 14027448465) (lf 14027448465)) (node (lf 17114652879) (lf 7231925394598193938444) (lf 17114652879) (lf 17114652879))) (node (node (lf 405355854314037258) (lf 8855364980474223640600) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 67623924949019) (lf 9298113876334496874550) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 1062947379399721010) (lf 1777753) (lf 1777753)) (node (lf 1144050110474928310) (lf 9002893891570336563214) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 28589986979844) (lf 8043681221830785957916) (lf 28589986979844) (lf 28589986979844)) (node (lf 466993) (lf 9298122900026426048596) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 111060204470286) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 9002920917566147346454) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1062946280693858444) (lf 9298059819944828796958) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1053962173398221003) (lf 639588121557712908) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2023655) (lf 115462277578826) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 8560090981101837107236) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 4630814725) (lf 3539291) (lf 9076743930354720194596) (lf 4630814725)) (node (lf 3288703017) (lf 9371927861033094037534) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 1157507577135939598) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664621465800) (lf 5682236762817187397644) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14295670941) (lf 9371765723749927010320) (lf 9224434994127162933316) (lf 14295670941)) (node (lf 135802102669491) (lf 9297978763947629002798) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610195) (lf 747687700647411745) (lf 64327403610195) (lf 64327403610195)) (node (lf 16174948529) (lf 8707908114877520871436) (lf 16174948529) (lf 16174948529))) (node (node (lf 121506572230797) (lf 7895918118056491204636) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074925) (lf 8855401027962940342330) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1157552661139882058) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 9224470993237368012814) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 26940786663461) (lf 9150566931048665137180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 91269800181786) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 9076536759274302636058) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3408249) (lf 8560172046994641551398) (lf 1155085)) (node (lf 1466419) (lf 9297978760649094119464) (lf 1466419) (lf 1466419)) (node (lf 44535523139599) (lf 1157540562485264398) (lf 44535523139599) (lf 44535523139599)) (node (lf 68177238007884) (lf 7748308127873434304524) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 118208171548823) (lf 6862891440528599253016) (lf 9076843034835289964626) (lf 118208171548823)) (node (lf 8120639543) (lf 9371909855430677545006) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 1157560355171254308) (lf 16443416787) (lf 16443416787)) (node (lf 138555110105300) (lf 7748326143371455447054) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 86441664369572614550765582) (lf 8043555121041219354652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 9298113886230101524552) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1126027460996972648) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135045110511911098) (lf 8707601875600417259542) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8560118009301034123428) (lf 6862972508620426952734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5772001352) (lf 10805788698) (lf 5772001352) (lf 5772001352)) (node (lf 778333) (lf 129753378816036) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 9002893898167406329882) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112161730035853) (lf 3441023) (lf 7748515314347014651954) (lf 112161730035853)) (node (lf 64325524299813) (lf 9371873823335123632168) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 1157522970835828758) (lf 5436465225) (lf 5436465225)) (node (lf 1135037413930401964) (lf 7748371178268217606156) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 972878685320454294) (lf 9297978751853001097240) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 1157552658723962918) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 9002758783581515202574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270353) (lf 7527109337371195686940) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9372026965513663807564) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 115458116829196) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527069) (lf 9002812831175090257942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7315234853) (lf 7896044219945569435678) (lf 7315234853) (lf 7315234853)) (node (lf 127557845983428) (lf 15570575464) (lf 127557845983428) (lf 127557845983428)) (node (lf 1810593) (lf 127555295051826) (lf 1810593) (lf 1810593)) (node (lf 3506479) (lf 6567788577942053109796) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1187857) (lf 6862900443329807499280) (lf 9003056040948131495986) (lf 1187857)) (node (lf 9002857885867424759972) (lf 7527172396562072010796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 747686059164614682) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262452797646) (lf 8707664920497642422284) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 120409073901723) (lf 9371900836136794882072) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393267) (lf 9371909859828724056118) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401625) (lf 1157560356110778418) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 8560199055398266290190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98967590600869) (lf 8043699236229295472668) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 134149948997646) (lf 8389369885) (lf 8389369885)) (node (lf 17114783935) (lf 8707809041183276679190) (lf 17114783935) (lf 17114783935))) (node (node (lf 1433647) (lf 7896134291938117009438) (lf 1433647) (lf 1433647)) (node (lf 128657491869899) (lf 738678858970333196) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642313) (lf 135253487173706) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 7453367401470543560740) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1368215) (lf 3473761) (lf 9224416962136467374116) (lf 1368215)) (node (lf 7583703081) (lf 9372080983420424912926) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 738668412871671822) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621220008) (lf 7453124193896525578252) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14228553884) (lf 7896107262643771342864) (lf 8707809069770579001418) (lf 14228553884)) (node (lf 100617327796375) (lf 7600959373956556062766) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200349672429731908) (lf 801730902282879012) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727597867093) (lf 9076861010750892507148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 9297870667660967264284) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9371927876426256826426) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1107996567665557578) (lf 51133398278171) (lf 51133398278171)) (node (lf 68177976049722) (lf 7748326147769501958166) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 57728185999399) (lf 9372026939125384740892) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412128261) (lf 141300398063649) (lf 46734412128261) (lf 46734412128261)) (node (lf 6375989279) (lf 115459056353306) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 7748380193164053757978) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 8560199068592405823526) (lf 42333143965709)) (node (lf 3892756531) (lf 8855274917277769089064) (lf 3892756531) (lf 3892756531)) (node (lf 6375989263) (lf 1107963581577830414) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873101) (lf 9076473701182937939980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282224791) (lf 6862900447727854010392) (lf 9224471030620763357266) (lf 12282224791)) (node (lf 8120639529) (lf 9372062977818008420398) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 801732003941990438) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982617780) (lf 6567779558648170446862) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 105014032031887) (lf 7822203199355556839452) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 9150566955237920948296) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 1126029660020228204) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 7231871356900223533078) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1044936280432255140) (lf 8043591150937750011934) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 704590) (lf 11140382753) (lf 704590) (lf 704590)) (node (lf 761937) (lf 97867675353126) (lf 761937) (lf 761937)) (node (lf 3522845) (lf 8707809043382299934746) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43432789811215) (lf 5756068777307456864272) (lf 9076680887656518287410) (lf 43432789811215)) (node (lf 12416622771) (lf 8855401018067335692328) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 1157540563022135318) (lf 7583965261) (lf 7583965261)) (node (lf 17114734823) (lf 9224110704167666089996) (lf 17114734823) (lf 17114734823))) (node (node (lf 50029859676187) (lf 7822320290746845429784) (lf 50029859676187) (lf 50029859676187)) (node (lf 8254890043) (lf 9298059833138968330294) (lf 8254890043) (lf 8254890043)) (node (lf 119311441748119) (lf 1107976778603741222) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 7748434229762512535566) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319057) (lf 8043618171436002656284) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 8855392031758801862734) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 135249326424076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 7748515298953851863062) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130304007577765) (lf 9297996769550045495326) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081294923) (lf 16375881844) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 137450899849266) (lf 2105553) (lf 2105553)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10035389090458612408334) (lf 7895918111459421437968) (lf 9224471013028577312818) (lf 10035389090458612408334)) (node (lf 65424767508531) (lf 8855401020266358947884) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033618231379) (lf 882794047985975322) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262184165550) (lf 7453367388276404027404) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 119859250954395) (lf 9372062965723380514840) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001528610971) (lf 9372062982216054931510) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 1157536168062566468) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 9224281842053018107918) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368103) (lf 8043708243428550230044) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 9150666042126304673878) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 90170020102166) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 9224416954439885979670) (lf 1056893) (lf 1056893))) (node (node (lf 3154436111) (lf 7896161313535881281566) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 882794047046451212) (lf 42336231399437) (lf 42336231399437)) (node (lf 65978214719560) (lf 134154512400466) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539273) (lf 9002893903664964468772) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106507) (lf 3375473) (lf 9076897052742051069988) (lf 106507)) (node (lf 11879702673) (lf 9150368779262130241576) (lf 11879702673) (lf 11879702673)) (node (lf 130305886822541) (lf 1157516373229092878) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 9002650696090946486284) (lf 2056427) (lf 2056427))) (node (node (lf 47830836387863) (lf 8855391997673941401616) (lf 9224416983027188301898) (lf 47830836387863)) (node (lf 135801968320663) (lf 9371846805035894243374) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 1157536165915082788) (lf 119311307530437) (lf 119311307530437)) (node (lf 68177774944340) (lf 7231799294908138962958) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 34636696870927) (lf 7600815248872875294748) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 9372062984415078187066) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 1157554860700041298) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067163867) (lf 9076491721079005593622) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 97318121824421) (lf 7822176178857304195102) (lf 97318121824421) (lf 97318121824421)) (node (lf 46184589205508) (lf 10805673996) (lf 46184589205508) (lf 46184589205508)) (node (lf 17114587355) (lf 135250265948186) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 9224119719063502241818) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2804103272981491433476) (lf 3416479) (lf 9003056034351061729318) (lf 2804103272981491433476)) (node (lf 12215287987) (lf 7896107275837910876200) (lf 12215287987) (lf 12215287987)) (node (lf 14027448463) (lf 725164212468531222) (lf 14027448463) (lf 14027448463)) (node (lf 130307900154029) (lf 6567734521552385032204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419859607) (lf 7895918115857467949080) (lf 9224435013918372233320) (lf 963870386419859607)) (node (lf 12416639129) (lf 7527172400960118521908) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 882796795087323174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 8560027918612425900046) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191075032088930599054) (lf 8043591149838238384156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 9372026963314640552008) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 78074720927756) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366109) (lf 8707610882799672016918) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959808011) (lf 7822239229252087496734) (lf 3959808011) (lf 3959808011)) (node (lf 7047094345) (lf 13154656324) (lf 7047094345) (lf 7047094345)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 9003056027753991962650) (lf 3490079) (lf 3490079)))) (node (node (node (lf 351306061715726346) (lf 7895891089861657165840) (lf 8707773027779420438578) (lf 351306061715726346)) (node (lf 134702322573477) (lf 9298239969427482083368) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 1157559254720086038) (lf 7583965201) (lf 7583965201)) (node (lf 17114734767) (lf 7748380185467472363532) (lf 17114734767) (lf 17114734767))) (node (node (lf 50031738740763) (lf 9371846792941266337816) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254906427) (lf 7896134305132256542774) (lf 8254906427) (lf 8254906427)) (node (lf 1108007568621101266) (lf 1157536166854606898) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050661371723958) (lf 7453367389375915655182) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 29139809902597) (lf 9371783744745506291740) (lf 29139809902597) (lf 29139809902597)) (node (lf 499769) (lf 9372026966613175435342) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 90169483231246) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577273406) (lf 9224254824853300346902) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 130303739076749) (lf 7896107270340352737310) (lf 130303739076749) (lf 130303739076749)) (node (lf 49483124137994) (lf 16778535034) (lf 49483124137994) (lf 49483124137994)) (node (lf 1917158) (lf 129755526299716) (lf 1917158) (lf 1917158)) (node (lf 3391803) (lf 9224119724561060380708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 114910844559501) (lf 7895963147455695224848) (lf 8707809066472044118084) (lf 114910844559501)) (node (lf 65424633258023) (lf 9150666019036560490540) (lf 65424633258023) (lf 65424633258023)) (node (lf 6040502355) (lf 1157540563290570778) (lf 6040502355) (lf 6040502355)) (node (lf 13577380161132188794928) (lf 7748542315054057996300) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029082) (lf 9150485882748046737466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 1157554859760517188) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 9076743918260092289038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3624255527) (lf 8043735265026314502172) (lf 3624255527) (lf 3624255527)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 111060741341206) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 6125057707475405668378) (lf 2105597) (lf 2105597))) (node (node (lf 12819226791) (lf 9371900839435329765406) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 1157540562351046668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 134155988795496) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 8560199067492894195748) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 81924) (lf 3424599) (lf 8560235096289913225252) (lf 81924)) (node (lf 3288719401) (lf 8855419026968287068190) (lf 3288719401) (lf 3288719401)) (node (lf 121509793849541) (lf 1157559254048997388) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 137454792163436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147990681) (lf 7379481334988652527632) (lf 9076843027138708570180) (lf 12147990681)) (node (lf 93696104730989123407757334) (lf 7822239238048180518958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14631485651) (lf 1107974029354909722) (lf 14631485651) (lf 14631485651)) (node (lf 16175177905) (lf 8707809035685718540300) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537361549) (lf 7526983236581629083676) (lf 10537361549) (lf 10537361549)) (node (lf 4094124077) (lf 8043735281518988918842) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1157562556342026308) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9076861011850404134926) (lf 2056315) (lf 2056315))) (node (node (lf 12282355879) (lf 9298122869240100470812) (lf 12282355879) (lf 12282355879)) (node (lf 2105521) (lf 9372063002007264231514) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 135249997512726) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 8560027925209495666714) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 3506545) (lf 8707664934791293583398) (lf 221195)) (node (lf 11879653521) (lf 7896026211044618059816) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 1157536164438687758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 6567716507153875517452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47282624118807) (lf 9372080975723843518480) (lf 9224480033421971603530) (lf 47282624118807)) (node (lf 3825655861) (lf 9371900848231422787630) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 1062939682818326564) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 6051225688587089690638) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664234464075638292494) (lf 9371702679952213475356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12684992669) (lf 8855365006862502707272) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157554862176436328) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447770) (lf 7453223278585886048278) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 128104984289445) (lf 7527046288075924013086) (lf 128104984289445) (lf 128104984289445)) (node (lf 14228717765) (lf 10805755926) (lf 14228717765) (lf 14228717765)) (node (lf 17114587343) (lf 111061680865316) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 9224173762259030786074) (lf 3490073) (lf 3490073)))) (node (node (node (lf 94568470151309) (lf 3359103) (lf 9076897053841562697766) (lf 94568470151309)) (node (lf 64325524299827) (lf 7822347321140702724136) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 747680010172940310) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135039063399416012) (lf 6567779557548658819084) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1261056277933719577) (lf 7895981166252251250712) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416524441) (lf 9372062981116543303732) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 1157540564095877158) (lf 65427317907539) (lf 65427317907539)) (node (lf 65978684325942) (lf 7231871352502177021966) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 270367) (lf 9297978754052024352796) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 8855401037858544992332) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 97865930522636) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 7748434234160559046678) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1417261) (lf 7527109338470707314718) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045380) (lf 14094180434) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810649) (lf 107764085456946) (lf 1810649) (lf 1810649)) (node (lf 3522857) (lf 9076897047244492931098) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13892837519) (lf 7379400270195359711248) (lf 9002956961756329164850) (lf 13892837519)) (node (lf 12685058213) (lf 9371765739143089799212) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 1157562553255018518) (lf 14027432137) (lf 14027432137)) (node (lf 17114652847) (lf 7453286323483111211020) (lf 17114652847) (lf 17114652847))) (node (node (lf 102815008792731) (lf 7896161310237346398232) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 9371900852629469298742) (lf 8254873627) (lf 8254873627)) (node (lf 5973401685) (lf 1157554858552557618) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 9076680867865308987406) (lf 2039929) (lf 2039929))) (node (node (lf 28590255415300) (lf 8855337961075482624028) (lf 28590255415300) (lf 28590255415300)) (node (lf 1056825) (lf 9371909876321398472788) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 115458251046926) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 9076707893861119770646) (lf 17114816735) (lf 17114816735))) (node (node (lf 1062952877965025420) (lf 8043699237328807100446) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 119860593524939) (lf 1157503178955145228) (lf 119860593524939) (lf 119860593524939)) (node (lf 1892519) (lf 127556905664586) (lf 1892519) (lf 1892519)) (node (lf 3440961) (lf 8707664933691781955620) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1170973288927690757) (lf 3375457) (lf 9224317882944665042980) (lf 1170973288927690757)) (node (lf 3288702993) (lf 9298239963929923944478) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 725164211931660302) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621465768) (lf 6051171644292049518604) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 12080873624) (lf 8043618164838932889616) (lf 9224471022924181962820) (lf 12080873624)) (node (lf 135802102669479) (lf 8043618181331607306286) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 747687708901818404) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856689) (lf 9003056020057410568204) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684861581) (lf 8043492070646436053020) (lf 12684861581) (lf 12684861581)) (node (lf 4094074909) (lf 8855419042361449857082) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 1157554860163170378) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243499579) (lf 9224480000436622770190) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31338833174565) (lf 9298140883638609985564) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 9372081032898448162936) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 97866870046746) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9224110711864247484442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559941) (lf 3424633) (lf 8707745999584586399782) (lf 15944059559941)) (node (lf 32439284441139) (lf 9371765736944066543656) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465167) (lf 1044923633766301710) (lf 5436465167) (lf 5436465167)) (node (lf 68177238007852) (lf 8559964867118130970636) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 12282175639) (lf 7822122132363240767512) (lf 9224416987425234813010) (lf 12282175639)) (node (lf 3825639449) (lf 9150666020136072118318) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1125990077601628196) (lf 134704738771141) (lf 134704738771141)) (node (lf 138555110105268) (lf 8559982882616152113166) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 87421577519247) (lf 9297933718055750565916) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 8855401035659521736776) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 1157562558757945448) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052309766652090) (lf 9002749780780306956310) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1044931881915957412) (lf 7379481342685233922078) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5772001352) (lf 10335821850) (lf 5772001352) (lf 5772001352)) (node (lf 778329) (lf 134151425392676) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 9224254827052323602458) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918828892453732493) (lf 3473791) (lf 8560172053591711318066) (lf 918828892453732493)) (node (lf 11363716799950966136882) (lf 7896161319033439420456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 882794047717539862) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399170220) (lf 8560027917512914272268) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 1269787) (lf 1269787)) (node (lf 4094124083) (lf 7896107283534492270646) (lf 4094124083) (lf 4094124083)) (node (lf 7986667543) (lf 1157554857747251238) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672183) (lf 9076545759876487626766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319071) (lf 7600896313666168111132) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9298276018015710412876) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 127552744914956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 9076599807470062682134) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7315365933) (lf 8043618172535514284062) (lf 7315365933) (lf 7315365933)) (node (lf 127557846040777) (lf 15570313320) (lf 127557846040777) (lf 127557846040777)) (node (lf 1777873) (lf 129754318340146) (lf 1777873) (lf 1777873)) (node (lf 3375413) (lf 7231871364596804927524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 26939175854093) (lf 7379409277394614468624) (lf 9003074055346641010738) (lf 26939175854093)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 747682209196195866) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262452797614) (lf 9002812825677532119052) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 102265185861787) (lf 8855401009271242670104) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001394393243) (lf 9371927874227233570870) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385289) (lf 1125997774183022642) (lf 5973385289) (lf 5973385289)) (node (lf 66528305946681) (lf 8707773007988211138574) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11544101029) (lf 8855355975473992138780) (lf 11544101029) (lf 11544101029)) (node (lf 1564857) (lf 9372062998708729348180) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 135249460641806) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 9002956946363166375958) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288719399) (lf 8043708244528061857822) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 747686058225090572) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 137452510462026) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 7748515306650433257508) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11141300366) (lf 3490145) (lf 9003074047650059616292) (lf 11141300366)) (node (lf 7583703057) (lf 7379481348182792060968) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 747675606019481614) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941739) (lf 7748272099076415275020) (lf 1941739) (lf 1941739))) (node (node (lf 116560313417880) (lf 8855337954478412857360) (lf 9076743951245441122378) (lf 116560313417880)) (node (lf 135801968418983) (lf 7822320302841473335342) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262711230546) (lf 882795697723179044) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867061) (lf 9224470992137856385036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17044242358287) (lf 9371657643955939688476) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107741) (lf 9150666026733141884986) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 1157560357721391178) (lf 51133398212635) (lf 51133398212635)) (node (lf 69277487677498) (lf 8559982887014198624278) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 57727649128485) (lf 9372062967922403770396) (lf 57727649128485) (lf 57727649128485)) (node (lf 46184589230149) (lf 141300800765985) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523603999) (lf 127553684439066) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 8560036932408750424090) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217707533) (lf 3539321) (lf 9076707902657212792870) (lf 42334217707533)) (node (lf 102816619602099) (lf 9150422822457658785832) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322848423588720623630) (lf 1107974028549603342) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057873069) (lf 9224047653772882788364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429708439) (lf 7379409281792660979736) (lf 9224480037820018114642) (lf 14429708439)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 1157522971909570598) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076303) (lf 7895990175650529263644) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 9298140907827865796680) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 1157562559026380908) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 7453232285785140805654) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959808045) (lf 6863008537417445982238) (lf 3959808045) (lf 3959808045)) (node (lf 1646665) (lf 11141390374) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 107763280150566) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 9076743924857162055706) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43433863553039) (lf 6715299469142098378768) (lf 9224254840246463135794) (lf 43433863553039)) (node (lf 103915996995749) (lf 9150548923247225389096) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 1157552657650221078) (lf 5436448785) (lf 5436448785)) (node (lf 16175128783) (lf 6567788564747913576460) (lf 16175128783) (lf 16175128783))) (node (node (lf 50031738724379) (lf 7896107267041817853976) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9371846809433940754486) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 1157560355305472038) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 8560090969007209201678) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 8855274910680699322396) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 9298122896727891165262) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 137448349712396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 8560172038198548529174) (lf 2089087) (lf 2089087))) (node (node (lf 130304007577741) (lf 9371783745845017919518) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081278475) (lf 17248977012) (lf 50033081278475) (lf 50033081278475)) (node (lf 1712289) (lf 111063828348996) (lf 1712289) (lf 1712289)) (node (lf 3424567) (lf 8707610890496253411364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10035389090458612408332) (lf 8043492064049366286352) (lf 7748542345840383574084) (lf 10035389090458612408332)) (node (lf 65424767508519) (lf 9150548925446248644652) (lf 65424767508519) (lf 65424767508519)) (node (lf 49483795300435) (lf 1157532866709061658) (lf 49483795300435) (lf 49483795300435)) (node (lf 1144042963649282222) (lf 7748515293456293724172) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 119859250970779) (lf 9372080980121890029592) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001260109979) (lf 9372080996614564446262) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 945863684692525124) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 8560235084195285319694) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724216359) (lf 8855364982673246896156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 9298239994716249522262) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 91269531746326) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 9076897045045469675542) (lf 1056889) (lf 1056889))) (node (node (lf 11142112670088899641358) (lf 8043735266125826129950) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59929625469003) (lf 1157532865769537548) (lf 59929625469003) (lf 59929625469003)) (node (lf 65978214719528) (lf 135254024044626) (lf 65978214719528) (lf 65978214719528)) (node (lf 3391821) (lf 9076680879959936892964) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 5033271307) (lf 3408241) (lf 9224480012531250675748) (lf 5033271307)) (node (lf 16174686383) (lf 9297942731852075089960) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629901) (lf 801729253887852558) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925323) (lf 9076437672385918910476) (lf 1925323) (lf 1925323))) (node (node (lf 47832447000599) (lf 9371900831738748370960) (lf 9076861044835752968266) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 9298086850338686091310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 1157540563961659428) (lf 134704738771155) (lf 134704738771155)) (node (lf 68177774944308) (lf 7453160223793056235534) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 8855355999663247949896) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1157559258746617938) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067163835) (lf 9224065673668950442006) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 101716168335525) (lf 8043537107742221467678) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 17248124940) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 137449289236506) (lf 14967070879) (lf 14967070879)) (node (lf 3375385) (lf 7231925402294775332890) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 9076843010646034153510) (lf 95118293082253)) (node (lf 12483723443) (lf 8855337967672552390696) (lf 12483723443) (lf 12483723443)) (node (lf 14966972619) (lf 1157509776696098838) (lf 14966972619) (lf 14966972619)) (node (lf 139104396091597) (lf 8559982881516640485388) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 9076897090125446414440) (lf 1253401)) (node (lf 16711622839) (lf 9371846808334429126708) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 909818389160312865) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 8707601871202370748430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140627843104918) (lf 6863008536317934354460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 9298276015816687157320) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 82472767504396) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658419804) (lf 9076545764274534137878) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3892690988) (lf 8043600158137004769310) (lf 3892690988) (lf 3892690988)) (node (lf 7047159881) (lf 17248583748) (lf 7047159881) (lf 7047159881)) (node (lf 1827033) (lf 129753513033766) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 9076843004048964386842) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10671497359) (lf 9297843639466133225488) (lf 9002920932959310135346) (lf 10671497359)) (node (lf 16443154611) (lf 9372026945722454507560) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 1107967979624341526) (lf 14027448525) (lf 14027448525)) (node (lf 16174932143) (lf 8560036924712169029644) (lf 16174932143) (lf 16174932143))) (node (node (lf 50031738707979) (lf 9371864807339775852568) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624193450011) (lf 9298086854736732602422) (lf 67624193450011) (lf 67624193450011)) (node (lf 999917878962176150) (lf 1157540564901183538) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1144050661371592886) (lf 7748515294555805351950) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 29140078338053) (lf 7600959364060951412764) (lf 29140078338053) (lf 29140078338053)) (node (lf 499761) (lf 9372062995410194464846) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 91268994875406) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893308837950) (lf 7748542320551616135190) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 130304812884109) (lf 8043681222930297585694) (lf 130304812884109) (lf 130304812884109)) (node (lf 49483258355722) (lf 17249026170) (lf 49483258355722) (lf 49483258355722)) (node (lf 1908967) (lf 134153572876356) (lf 1908967) (lf 1908967)) (node (lf 3440955) (lf 7231925407792333471780) (lf 3440955) (lf 3440955)))) (node (node (node (lf 936836693155233932) (lf 9150341744470226436112) (lf 9002956971651933814852) (lf 936836693155233932)) (node (lf 65424633258007) (lf 9372026947921477763116) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 1044923634571608090) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161131920359472) (lf 9002920912068589207564) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10478020867438799962124) (lf 6641539521041959993372) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1126004373065261210) (lf 9371846811632964010042) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 1098986072023400516) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 9224317870850037137422) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 9150666044325327929434) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 115458787917846) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 6567779565245240213530) (lf 2105593) (lf 2105593))) (node (node (lf 11745419407) (lf 8043744273325080887326) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 1044923633632083980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 135255500439656) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 8707773020082839044132) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 2483134469) (lf 3539287) (lf 8707809048879858073636) (lf 2483134469)) (node (lf 3288719377) (lf 9150566932148176764958) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 1125988426924900364) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 137455329034356) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295474329) (lf 7600842263873569800208) (lf 9224416979728653418564) (lf 14295474329)) (node (lf 101717107957927) (lf 7896026214343152943150) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1125988427864424474) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 9002956940865608237068) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684861595) (lf 7600770212876601507868) (lf 12684861595) (lf 12684861595)) (node (lf 4094124061) (lf 8855392020763685584954) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1157540566511796298) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 9224434964440348983310) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1035927981531660455) (lf 9371909845535072895004) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105505) (lf 9298276037806919712880) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 137449020801046) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 8707601877799440515098) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033385995) (lf 3539313) (lf 9076599816266155704358) (lf 5033385995)) (node (lf 16174686377) (lf 8855256902879259574312) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 945833992576573454) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 7231799293808627335180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 5829873772398985314328) (lf 8707908153360427843666) (lf 10671562903)) (node (lf 3825655849) (lf 9150548926545760272430) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 1157554857613033508) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 6567734522651896659982) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572614550798358) (lf 6862963500321660567580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 7896161336625625464904) (lf 16980091053) (lf 16980091053)) (node (lf 104575551798932480008470554) (lf 1157559260223012968) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052860663447738) (lf 7748371183765775745046) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 128105521160357) (lf 7895981169550786134046) (lf 128105521160357) (lf 128105521160357)) (node (lf 14228750533) (lf 17248206870) (lf 14228750533) (lf 14228750533)) (node (lf 14966972575) (lf 115459727441956) (lf 14966972575) (lf 14966972575)) (node (lf 3522841) (lf 7748515301152875118618) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112160656195725) (lf 3383707) (lf 9224480013630762303526) (lf 112160656195725)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1157516373765963798) (lf 1712209) (lf 1712209)) (node (lf 1135039063399415980) (lf 7231862344203410636812) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 12416393367) (lf 7379517368183718068248) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 8043618185729653817398) (lf 16711622825) (lf 16711622825)) (node (lf 7986667603) (lf 1044926379994693665) (lf 7986667603) (lf 7986667603)) (node (lf 69277219209270) (lf 8560036925811680657422) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 270365) (lf 9371765730346996776988) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 8855419052257054507084) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 107761535320076) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 8560090973405255712790) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7315267629) (lf 7600896314765679738910) (lf 7315267629) (lf 7315267629)) (node (lf 118761216090308) (lf 17248698450) (lf 118761216090308) (lf 118761216090308)) (node (lf 1810641) (lf 111062620389426) (lf 1810641) (lf 1810641)) (node (lf 3359023) (lf 9224470999834437779482) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13892968591) (lf 8043483056850111528976) (lf 9224317890641246437426) (lf 13892968591)) (node (lf 16443220149) (lf 7527109346167288709164) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 738678859909857306) (lf 16174948557) (lf 16174948557)) (node (lf 15503843503) (lf 7748434228663000907788) (lf 15503843503) (lf 15503843503))) (node (node (lf 120407194837147) (lf 8855392002071987912728) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 9150548930943806783542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 1098976176418750514) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 9224254820455253835790) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413531813) (lf 9298059818845317169180) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056817) (lf 9371927890719907987540) (lf 1056817) (lf 1056817)) (node (lf 8389369933) (lf 127552879132686) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 9224281846451064619030) (lf 17114816703) (lf 17114816703))) (node (node (lf 1062952877763625100) (lf 8855355976573503766558) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128656686547147) (lf 725162012774154252) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577781927) (lf 129755928952906) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 9002812838871671652388) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1237135) (lf 3408225) (lf 9003056033251550101540) (lf 1237135)) (node (lf 7583703085) (lf 9372026940224896368670) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 738668406630522894) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110232232) (lf 6567680478356856487948) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14228357272) (lf 7600959357463881646096) (lf 9224480030123436720196) (lf 14228357272)) (node (lf 105015642841255) (lf 9297996778346138517550) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045651) (lf 747687706754334756) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445818463007429755056) (lf 9076842996352382992396) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832345229) (lf 8855148809891132719132) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 9150566947541339553850) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 1157559258209747018) (lf 1794139) (lf 1794139)) (node (lf 69277555056730) (lf 6051225692985136201750) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 57727112241189) (lf 9371927859933582409756) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336097181701) (lf 88520082333708) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054815) (lf 107762474844186) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 6567788572444494970906) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740152582149) (lf 3449251) (lf 9076680881059448520742) (lf 24740152582149)) (node (lf 3624304691) (lf 7379535391378320605224) (lf 3624304691) (lf 3624304691)) (node (lf 6375989323) (lf 1157552657113350158) (lf 6375989323) (lf 6375989323)) (node (lf 61579966644268) (lf 8707538819708075819020) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 14429659287) (lf 7895909108658213191704) (lf 9076861049233799479378) (lf 14429659287)) (node (lf 8120639541) (lf 9298239972726016966702) (lf 8120639541) (lf 8120639541)) (node (lf 14564368581) (lf 1157562554194542628) (lf 14564368581) (lf 14564368581)) (node (lf 136355885252788) (lf 9076491716680959082510) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 105014032031895) (lf 6862972507520915324956) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341807) (lf 9150548940839411433544) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1157559260491448428) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 9076536757075279380502) (lf 2072701) (lf 2072701))) (node (node (lf 1044936279962468516) (lf 8043564129339985739806) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 639048) (lf 17248239642) (lf 639048) (lf 639048)) (node (lf 778321) (lf 135250937036836) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 9076707896060143026202) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171471) (lf 3506559) (lf 8707746006181656166450) (lf 1171471)) (node (lf 11363716799950966136868) (lf 9298113868637915480104) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 909815645481811990) (lf 5436465169) (lf 5436465169)) (node (lf 17114734827) (lf 8707601870102859120652) (lf 17114734827) (lf 17114734827))) (node (node (lf 17044376608779) (lf 8043618169236979400728) (lf 17044376608779) (lf 17044376608779)) (node (lf 33539064487963) (lf 8855337975369133785142) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215151126) (lf 1098969576328445985) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440087) (lf 7231925395697705566222) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1319069) (lf 7822257242551085383708) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9372062994310682837068) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 129751768203276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 9224173760060007530518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7315234829) (lf 8855274911780210950174) (lf 7315234829) (lf 7315234829)) (node (lf 1044953874766045380) (lf 17248878696) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105561) (lf 134152364916786) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 7453232293481722200100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 44531361898509) (lf 7526983229984559317008) (lf 9076861031641613434930) (lf 44531361898509)) (node (lf 31339772796967) (lf 9371864818334892130348) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 1157516374034399258) (lf 16174948497) (lf 16174948497)) (node (lf 1080992568866095278) (lf 9076599801972504543244) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 119857371906203) (lf 9298239960631389061144) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911276699) (lf 9150666024534118629430) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 1157562555134066738) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 9002920913168100835342) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12080971941) (lf 9371864809538799108124) (lf 12080971941) (lf 12080971941)) (node (lf 1564849) (lf 9372081013107238862932) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 137448483930126) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 9224317875248083648534) (lf 2105473) (lf 2105473))) (node (node (lf 3288719375) (lf 9298086841542593069086) (lf 3288719375) (lf 3288719375)) (node (lf 59928820162635) (lf 1157516373094875148) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 127557442535506) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 8560172045895129923620) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1006739467) (lf 3514795) (lf 9076861023945032040484) (lf 1006739467)) (node (lf 11879702701) (lf 7822203205952626606120) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 747686058359308302) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 8559928838321111941132) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 9150485859658302554128) (lf 9224317903835385970762) (lf 1237015)) (node (lf 135801968418967) (lf 8855337970971087274030) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509879364) (lf 909817289648668705) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 5682272792713718054926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870935) (lf 6862945485923151052828) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107381) (lf 9298239979323086733370) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 1157562556744679498) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 8707556839604143472662) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10920940896786848227366) (lf 9372080982320913285148) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 41786274258948) (lf 141303619682337) (lf 41786274258948) (lf 41786274258948)) (node (lf 14967070935) (lf 129752707727386) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 8707610884998695272474) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217674757) (lf 3375485) (lf 8707809049979369701414) (lf 42334217674757)) (node (lf 102266796671155) (lf 7527172394363048755240) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448523) (lf 1125988427059118094) (lf 14027448523) (lf 14027448523)) (node (lf 139104127639757) (lf 6051225687487578062860) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 7600770210677578252312) (lf 9003074085033454960744) (lf 118209782210711)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 882796790993436705) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511255) (lf 7453223274187839537166) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122608365592731) (lf 8043564128240474112028) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228309023) (lf 9371927884122838220872) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 1157560360539963508) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 7748380190965030502422) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3154485259) (lf 7379517371482252951582) (lf 3154485259) (lf 3154485259)) (node (lf 5973286981) (lf 17248337958) (lf 5973286981) (lf 5973286981)) (node (lf 1056857) (lf 111061815083046) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 9224317877447106904090) (lf 3408159) (lf 3408159)))) (node (node (node (lf 43433863667727) (lf 7379382255796850196496) (lf 7748542335944778924082) (lf 43433863667727)) (node (lf 12685058227) (lf 9298122875837170237480) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 1062938032812687382) (lf 7583965257) (lf 7583965257)) (node (lf 16175128751) (lf 7231871351402665394188) (lf 16175128751) (lf 16175128751))) (node (node (lf 32437673615371) (lf 8855337958876459368472) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341811) (lf 9371864823832450269238) (lf 4228341811) (lf 4228341811)) (node (lf 122609976631447) (lf 1157562554328760358) (lf 122609976631447) (lf 122609976631447)) (node (lf 135805189939383) (lf 8707664921597154050062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29140078370853) (lf 9150422815860589019164) (lf 29140078370853) (lf 29140078370853)) (node (lf 516145) (lf 9371909873022863589454) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 82472901722126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889002893577470014) (lf 9002893895968383074326) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 103915460010125) (lf 7600959365160463040542) (lf 103915460010125) (lf 103915460010125)) (node (lf 49483258363979) (lf 16510099574) (lf 49483258363979) (lf 49483258363979)) (node (lf 9445732885817342951584) (lf 115461874925636) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 9002758795676143108132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 97316511015053) (lf 7379454313390888255504) (lf 9002920942854914785348) (lf 97316511015053)) (node (lf 65425170161715) (lf 9298122878036193493036) (lf 65425170161715) (lf 65425170161715)) (node (lf 5772050515) (lf 1157536165243994138) (lf 5772050515) (lf 5772050515)) (node (lf 1974385) (lf 8707745985290935238668) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 6198817663272125448220) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 8043681238323460374586) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 8707809036785230168078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3087335463) (lf 9298086840443081441308) (lf 3087335463) (lf 3087335463)) (node (lf 1548465) (lf 9372026971011221946454) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 97866601611286) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 9224470997635414523926) (lf 1056881) (lf 1056881))) (node (node (lf 11879702695) (lf 8855392005370522796062) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710733) (lf 909815644810723340) (lf 59928551710733) (lf 59928551710733)) (node (lf 61579698176040) (lf 137453047332946) (lf 61579698176040) (lf 61579698176040)) (node (lf 3359055) (lf 9224254832549881741348) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1812062219) (lf 3441009) (lf 7231925408891845099558) (lf 1812062219)) (node (lf 11879686313) (lf 6863008542915004121128) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 882794047180668942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250187) (lf 9224011624975863758860) (lf 16846250187) (lf 16846250187))) (node (node (lf 47832447049751) (lf 9298239956233342550032) (lf 9224434997425697816650) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371873826633658515502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368595) (lf 1044925280483049505) (lf 14564368595) (lf 14564368595)) (node (lf 65978550091828) (lf 7748308128972945932302) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 52231030431771) (lf 7895963154052764991516) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1157560358258262098) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067032763) (lf 6125057705276382412822) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104447402149) (lf 9150341752166807830558) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 9529729038) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 91270471270436) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 7748434236359582302234) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 9224416963235979001894) (lf 112710479126669)) (node (lf 12483739827) (lf 9298059825442386935848) (lf 12483739827) (lf 12483739827)) (node (lf 122609439694991) (lf 738678859641421846) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091565) (lf 8707556834106585333772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261038684137005078) (lf 9297870665461944008728) (lf 9224471042715391262824) (lf 1261038684137005078)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 5973401683) (lf 909818394999078950) (lf 5973401683) (lf 5973401683)) (node (lf 69277286588502) (lf 9076536752677232869390) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 8191210140627843104910) (lf 7822239228152575868956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 9372062992111659581512) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 84671790792716) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419772) (lf 9224119716864478986262) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3087368202) (lf 9297978755151535980574) (lf 3087368202) (lf 3087368202)) (node (lf 12101532535098593321028) (lf 13557309514) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827025) (lf 134151559610406) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 9224416956638909235226) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11745239183) (lf 5829873768000938803216) (lf 9224281861844227407922) (lf 11745239183)) (node (lf 12416622757) (lf 9372062974519473537064) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 1107974029086474262) (lf 14027448521) (lf 14027448521)) (node (lf 17114685647) (lf 8707610877302113878028) (lf 17114685647) (lf 17114685647))) (node (node (lf 261225272941174794) (lf 7822347312344609701912) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 3959840795) (lf 9371873831031705026614) (lf 3959840795) (lf 3959840795)) (node (lf 9076798002144061571222) (lf 1044932980890206258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 8560172033800502018062) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 28590255439909) (lf 7822320292945868685340) (lf 28590255439909) (lf 28590255439909)) (node (lf 499745) (lf 9372081009808703979598) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 97866064740366) (lf 6241869853) (lf 6241869853)) (node (lf 17114816759) (lf 8560199059796312801302) (lf 17114816759) (lf 17114816759))) (node (node (lf 846773498580074636) (lf 8855337962174994251806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 639588115115261964) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577798375) (lf 135253084520516) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 7453286336677250744356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7674638256168252850316) (lf 9297915697060171284496) (lf 9076743947946906239044) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 9298276000423524368428) (lf 65425170161703) (lf 65425170161703)) (node (lf 119861130461395) (lf 1157552657918656538) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279994892218925104) (lf 9076707888363561631756) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10478164998020239958042) (lf 6715326497336932417564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1126003273486450842) (lf 8043699252721969889338) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384921) (lf 1157559257807093828) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 8707908115977032499214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11745435815) (lf 9371900838335818137628) (lf 11745435815) (lf 11745435815)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 127553416003606) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 7231862351899992031258) (lf 2105585) (lf 2105585))) (node (node (lf 12819226767) (lf 8855401012569777553438) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 1157552656979132428) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 137454523727976) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 9002920925262728740900) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 4630618117) (lf 3359067) (lf 9002956954059747770404) (lf 4630618117)) (node (lf 7583703087) (lf 9298140884738121613342) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 1157562552583929868) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 137455463252086) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295670937) (lf 7896026197850478526480) (lf 9003074065242245660740) (lf 14295670937)) (node (lf 101717107957911) (lf 9150404811357684154414) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 1157562553523453978) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175145137) (lf 9224317869750525509644) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832345243) (lf 7822131141761518780444) (lf 14832345243) (lf 14832345243)) (node (lf 8389107771) (lf 8043744288718243676218) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1044946175029739594) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 9076897040647423164430) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1384489) (lf 8855419025868775440412) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9372063014101892137072) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 90170288537626) (lf 6376087583) (lf 6376087583)) (node (lf 3490053) (lf 9002749782979330211866) (lf 3490053) (lf 3490053)))) (node (node (node (lf 614411) (lf 3375481) (lf 9224173768856100552742) (lf 614411)) (node (lf 16174686353) (lf 9150404808059149271080) (lf 16174686353) (lf 16174686353)) (node (lf 5436465227) (lf 945844441963970574) (lf 5436465227) (lf 5436465227)) (node (lf 68726792233005) (lf 7453160222693544607756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 9003056058540317540434) (lf 100615985504407)) (node (lf 3825655833) (lf 9298122879135705120814) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1157559255659610148) (lf 14295916741) (lf 14295916741)) (node (lf 139104664330421) (lf 7231817309306648477710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798350) (lf 7527046286976412385308) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 8855392028460266979400) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 1157560359734657128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052860663316666) (lf 8560027923010472411158) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 828759099802173604) (lf 8043555122140730982430) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839118409) (lf 10335035418) (lf 5839118409) (lf 5839118409)) (node (lf 17114587295) (lf 127554355527716) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 8707745992987516633114) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112161729937549) (lf 3408255) (lf 7453367409167124955186) (lf 112161729937549)) (node (lf 64325255864357) (lf 9298086847040151207976) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 801729254424723478) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 7453223273088327909388) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14563877015) (lf 7600878297068635340824) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 8855274924974350483510) (lf 16711622809) (lf 16711622809)) (node (lf 5839151127) (lf 1044926381672955942) (lf 5839151127) (lf 5839151127)) (node (lf 140204444672231) (lf 8707610878401625505806) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270361) (lf 7379535384781250838556) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 9150666036628746534988) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 111060070252556) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 8707664925995200561174) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3020201997) (lf 7822257243650597011486) (lf 3020201997) (lf 3020201997)) (node (lf 127557309112516) (lf 15570108449) (lf 127557309112516) (lf 127557309112516)) (node (lf 2105565) (lf 115460666966066) (lf 2105565) (lf 2105565)) (node (lf 3457327) (lf 9224480007033692536858) (lf 3457327) (lf 3457327)))) (node (node (node (lf 927837191354318991) (lf 6346391609265000529936) (lf 8707908135768241799218) (lf 927837191354318991)) (node (lf 16443154597) (lf 8043618180232095678508) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 747682203089248282) (lf 14027432081) (lf 14027432081)) (node (lf 17114456239) (lf 8560090967907697573900) (lf 17114456239) (lf 17114456239))) (node (node (lf 120409073885339) (lf 9298113859841822457880) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399648923) (lf 9298122883533751631926) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 1107983375673507890) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 7748542316153569624078) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 98967590600869) (lf 9371846795140289593372) (lf 98967590600869) (lf 98967590600869)) (node (lf 96718788214909369626001440) (lf 9298239993616737894484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 129751902421006) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 8560235088593331830806) (lf 17114783967) (lf 17114783967))) (node (node (lf 8707709976289488437388) (lf 9371864810638310735902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491853515) (lf 725164211797442572) (lf 128657491853515) (lf 128657491853515)) (node (lf 1908841) (lf 134153975529546) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 9224173767756588924964) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1368207) (lf 3440993) (lf 9076843009546522525732) (lf 1368207)) (node (lf 3288670225) (lf 9372062969021915398174) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 738678859104550926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020816129196200) (lf 7231763265011608305676) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14228553880) (lf 7822320286348798918672) (lf 8560235117180634153034) (lf 14228553880)) (node (lf 135802505322675) (lf 9371783754641110941742) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158341) (lf 801730896981164065) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 9224416948942327840780) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939724) (lf 9150296715071022415900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9298140900131284402234) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 1107996566926999585) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056698) (lf 7231817313704694988822) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 57727649128487) (lf 9298239962830412316700) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734143692805) (lf 88520216551438) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604047) (lf 111061009776666) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 7231871359099246788634) (lf 3375377) (lf 3375377)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 9224254833649393369126) (lf 24740957921293)) (node (lf 3892740147) (lf 8043618178033072422952) (lf 3892740147) (lf 3892740147)) (node (lf 5302214671) (lf 1157559254183215118) (lf 5302214671) (lf 5302214671)) (node (lf 68177036410924) (lf 9002686724887965515788) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 118209782161559) (lf 8043483061248158040088) (lf 9224435001823744327762) (lf 118209782161559)) (node (lf 3825541145) (lf 9372026949020989390894) (lf 3825541145) (lf 3825541145)) (node (lf 16443449557) (lf 801731996492808225) (lf 16443449557) (lf 16443449557)) (node (lf 138554908508340) (lf 6125057700878335901710) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 122606218076311) (lf 7600842270470639566876) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 9298122893429356281928) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 1157560360003092588) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 9224110709665224228886) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1044936280432255142) (lf 6862999530218191224862) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 704584) (lf 11007172644) (lf 704584) (lf 704584)) (node (lf 761945) (lf 137449960325156) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 8560235090792355086362) (lf 3490077) (lf 3490077)))) (node (node (node (lf 25840603766799) (lf 3539327) (lf 9002893911361545863218) (lf 25840603766799)) (node (lf 101716973740197) (lf 9371900844932887904296) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1157536164975558678) (lf 5436448841) (lf 5436448841)) (node (lf 16175161519) (lf 9076536751577721241612) (lf 16175161519) (lf 16175161519))) (node (node (lf 32437673631771) (lf 7600959361861928157208) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 9150485880549023481910) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415315) (lf 1157559255793827878) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440055) (lf 7453286324582622838798) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319065) (lf 7896044218846057807900) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 9372081008709192351820) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029675162) (lf 134149814779916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 7453367393773962166294) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318390243469) (lf 9150422816960100646942) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 17248911468) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 135251876560946) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 7748380198661611896868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 82209907429036952849072140) (lf 7822131135164449013776) (lf 9224434984231558283314) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 7896161321232462676012) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 1157522971104264218) (lf 1728595) (lf 1728595)) (node (lf 1144046262452601006) (lf 9224173754562449391628) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 981886983952629915) (lf 9372026936926361485336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610995) (lf 9372026953419035902006) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 909834887673495620) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 9076707889463073259534) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12081004709) (lf 7896134290838605381660) (lf 12081004709) (lf 12081004709)) (node (lf 1564833) (lf 8855419057754612645974) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 84672461881366) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 9076843001849941131286) (lf 1056895) (lf 1056895))) (node (node (lf 4228243495) (lf 9371873817837565493278) (lf 4228243495) (lf 4228243495)) (node (lf 59928551710789) (lf 801729253753634828) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 129756465823826) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 8707745998485074772004) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1812045835) (lf 3539297) (lf 9224434976534976888868) (lf 1812045835)) (node (lf 11879702697) (lf 8855220874082240544808) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 747675612126429198) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 8707502790911056789516) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 9371864802941729341456) (lf 9076843030437243453514) (lf 30238650343447)) (node (lf 135802505322663) (lf 9150485876150976970798) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230532) (lf 909817293339967524) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 6051207674188580175886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915351) (lf 7379454319987958022172) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107373) (lf 9372026955618059157562) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 1157552661676752978) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140443) (lf 9002704744784033169430) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10920940896786848227364) (lf 6862945487022662680606) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 46184320770052) (lf 137449759055994) (lf 46184320770052) (lf 46184320770052)) (node (lf 14967070927) (lf 134150754304026) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 9002758790178584969242) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217805837) (lf 3391869) (lf 8707908129171172032550) (lf 42334217805837)) (node (lf 102266796671155) (lf 7600959370658021179432) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300559) (lf 1157562552718147598) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 6125012663782550487052) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429905047) (lf 7822131139562495524888) (lf 9076861061328427384936) (lf 14429905047)) (node (lf 12416639145) (lf 8043618184630142189620) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 882796797234806822) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511223) (lf 7748371179367729233934) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7010483411371519295630) (lf 9297942725255005323292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341879) (lf 9298239987019668127816) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1157562559697469558) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727731888189) (lf 8560036930209727168534) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 3959791627) (lf 7600878300367170224158) (lf 3959791627) (lf 3959791627)) (node (lf 7047028805) (lf 11946696754) (lf 7047028805) (lf 7047028805)) (node (lf 106390194915959185433296928) (lf 115459861659686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 8707908122574102265882) (lf 3440927) (lf 3440927)))) (node (node (node (lf 351306060776202250) (lf 7600743184681767469072) (lf 8560199075189475590194) (lf 351306060776202250)) (node (lf 12148170917) (lf 9371909852132142661672) (lf 12148170917) (lf 12148170917)) (node (lf 5436416017) (lf 1098966829831716886) (lf 5436416017) (lf 5436416017)) (node (lf 17114734799) (lf 7453232280287582666764) (lf 17114734799) (lf 17114734799))) (node (node (lf 50029859659787) (lf 9298059816646293913624) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341787) (lf 7822347328837284118582) (lf 4228341787) (lf 4228341787)) (node (lf 135804116164759) (lf 882803394304573490) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050661371723990) (lf 9076599803072016171022) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 24741763391493) (lf 9297996768450533867548) (lf 24741763391493) (lf 24741763391493)) (node (lf 1056831) (lf 9298239990318203011150) (lf 1056831) (lf 1056831)) (node (lf 6241869909) (lf 84671925010446) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 9076680872263355498518) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130304812884133) (lf 7822320294045380313118) (lf 130304812884133) (lf 130304812884133)) (node (lf 42886054371338) (lf 17248993398) (lf 42886054371338) (lf 42886054371338)) (node (lf 1925351) (lf 127556503011396) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 9076545771971115532324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 114908697059469) (lf 7600815242275805528080) (lf 9224281871739832057924) (lf 114908697059469)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 6040485971) (lf 945844442769276954) (lf 6040485971) (lf 6040485971)) (node (lf 62129722695729) (lf 9224254819355742208012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537051025421) (lf 6346391615862070296604) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261234) (lf 8855337977568157040698) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 1062957275004371012) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 9002956941965119864846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3624206375) (lf 7896161312436369653788) (lf 3624206375) (lf 3624206375)) (node (lf 1548449) (lf 9372062999808240975958) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 107762206408726) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 9224480004834669281302) (lf 2105599) (lf 2105599))) (node (node (lf 11879702671) (lf 9298113863140357341214) (lf 11879702671) (lf 11879702671)) (node (lf 59928551661581) (lf 945844441829752844) (lf 59928551661581) (lf 59928551661581)) (node (lf 65977744687144) (lf 129757942218856) (lf 65977744687144) (lf 65977744687144)) (node (lf 3457359) (lf 7748542328248197529636) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 122891) (lf 3457393) (lf 7748434242956652068902) (lf 122891)) (node (lf 11879686289) (lf 7379517376979811090472) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 1157532865903755278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613))) (node (node (lf 47281013456919) (lf 9372026932528314974224) (lf 9076897073632771997770) (lf 47281013456919)) (node (lf 9076653869361651925142) (lf 7896161322331974303790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 1044925282161328164) (lf 121510330785989) (lf 121510330785989)) (node (lf 68177573347380) (lf 9002686725987477143566) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 34636696838159) (lf 8043537106642709839900) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 9298077857433082495048) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1126015366369067090) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578660539) (lf 6567779563046216957974) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289447) (lf 9297915704756752678942) (lf 128104984289447) (lf 128104984289447)) (node (lf 116561924391109) (lf 10805690382) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 97867541135396) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 8560090975604278968346) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 9003074048749571244070) (lf 112711552868493)) (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 747680004065992726) (lf 13893197967) (lf 13893197967)) (node (lf 132507057627309) (lf 9076491715581447454732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028833030774806) (lf 9371657641756916432920) (lf 9224480049914646020200) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9371900851529957670964) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 909818392851595302) (lf 65426915254355) (lf 65426915254355)) (node (lf 69277286588470) (lf 9224110705267177717774) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 8191210140627843072142) (lf 7896026204447548293148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 9372081006510169096264) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 90169349013516) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658288700) (lf 7231925400095752077334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3892674570) (lf 9371765731446508404766) (lf 3892674570) (lf 3892674570)) (node (lf 128107132035269) (lf 17248632906) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 135251071254566) (lf 2105567) (lf 2105567)) (node (lf 3457321) (lf 9003074042152501477402) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13892722831) (lf 6198808649475800924176) (lf 8560235103986494619698) (lf 13892722831)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 1157560354231730198) (lf 16174948559) (lf 16174948559)) (node (lf 17114685615) (lf 9076545758776975998988) (lf 17114685615) (lf 17114685615))) (node (node (lf 405355854179819530) (lf 7896134288639582126104) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 8254873651) (lf 7896161326730020814902) (lf 8254873651) (lf 8254873651)) (node (lf 1108007568621101206) (lf 1157552659529269298) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9372063017957162926262) (lf 8707745986390446866446) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 24191940468740) (lf 7896107269240841109532) (lf 24191940468740) (lf 24191940468740)) (node (lf 1056829) (lf 8855401042256591503444) (lf 1056829) (lf 1056829)) (node (lf 6241820749) (lf 107761669537806) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889951) (lf 8707773012386257649686) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1062952877965025444) (lf 9150485867354883948574) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129207314784459) (lf 725157614727577612) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257831) (lf 137452107808836) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 7748434241857140441124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 936845490254913678) (lf 6862963493724590800912) (lf 9224317900536851087428) (lf 936845490254913678)) (node (lf 65424633159703) (lf 9372062976718496792620) (lf 65424633159703) (lf 65424633159703)) (node (lf 14363033811) (lf 1062938033081122842) (lf 14363033811) (lf 14363033811)) (node (lf 16175177961) (lf 9224281840953506480140) (lf 16175177961) (lf 16175177961))) (node (node (lf 85837127663781805736280076) (lf 6862900449926877265948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004372998078618) (lf 8855355991966666555450) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 1157560357318737988) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 9076842997451894620174) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282306727) (lf 8043744272225569259548) (lf 12282306727) (lf 12282306727)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 129752439291926) (lf 1826911) (lf 1826911)) (node (lf 3391749) (lf 7453223280784909303834) (lf 3391749) (lf 3391749))) (node (node (lf 855780697969049742) (lf 9298122870339612098590) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 1157554856002420748) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608430249) (lf 134156257230956) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490133) (lf 9076707901557701165092) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c32286430bfe2ba42d785b309da13c427a8ae315a6232c1cd84b90d1e02144a283130e8620dc3c091bf10362224575c2130cf92ba62ff877d0ef2184c32191c30c3e1ddc3bd8af115e61db42e685c70b7e473434786910d262b8c55a84b9010e022420288cb128a051c2b4831315d21e043d4883701fa1d04065854d15d614842918d0495d31ddc3bd8af10566051c3b685cd0b7e1e7441480bf0dde025426586b309ba2ba28e6d1c30c3e1ddc3bd8af10efa2bbc3bc8af30eda17441c28383239a25140a285690626472c3a18361106e20fc3c0878910361ebc33e810108b200a40408888a39b470c30f87770ef62bc43b691cd0de220a441887810f1220dc3d191d1119647560a380c2a3a7084c22c867ca3a31de43bb8af30eda02140418ae3156a15848e7c30d0e85473615982ad1196020c55a51cb862615a437887431052471e41c88368bff1ddc3bd8af10bfe28ac158846f0ef2470c579876d22c6471c57151c9810e232a8dfc5d1070a0e0c8df51c78efa1dec5e684a721cd46fe01f8080a2c71a4427685610de2333e24991631051329e00483988bff43743bb877b15e217fc56984f10efa061c3bc86130c8a070c8e18af3237e2ad40b285d9199e1a4457180870112232c4a28ca702ba3282653c7790eee2bcc18985690ef62bc415981470c261df4322816501861e743c087a9020200a46534ccf9a4a177c0bb8ccea38b143425d8482a37f1ddc3bd8af10efa1de48e18af30d2643ec69245ff8c2646fc2ff85d8a37f1ddc309877d0ef2190c8e291c30ef62bc45798d250d2646fc55a51c58ef61de42e885cd0d5217641cd85ff0785470e3bb877d15de1dec57885e915a6179c8e0c5d10b9a0f2a8dfc77d0ef20e0c1bf91750c8946f6416883a8f4b1e2c3d251bb82ca06a28dcc77b0ef246de13386aaa36b12dc35451b3801a44a28d8c0fd235f1ea43c0879d018546b62b48100a35700241ca4ca78eee1dec578877915e61df42e885c707060de40ee86450c96175c30b8609083e0e6c3548ae30d22329a338cbff038e3292337c6710bae19ba653cc030eee0e0c1bc8ca703ba071c53151a985e608f28d3c02107ad46963be87790c26190a8d1c5e10cd1468617980eaa33f040c09580eca33b1dec3bb85e10dad466e1c18371002200340ff51998c061c028cbc21d02ca069a495d197060e0c0c4955197924a0c444ab51958ee6139c2c085b6a307118c8c15193a2ce04028b9c5bf0eee45ca8c8c3710b7e04f28b2c5570b6e459424b518f8b6e1d5c8af880aa31b1f34126518b896e023a8c4c47f0a99461e1cd8090a30b08540f1518387360f12548c45d0b2e45ec54885d507ba460627f83a4a2ff2fc45f98386a2fb16fc2e083868d1b1df4346517b8ad615b41d251798fc20d9a8bbc26b04592a4622e844293ab0f7422149ab93aa014c02889aa93ab27540278a90a2c345841b3517582ca06c28b9c4430c3619aa892d1250dad45c611d829aa2df1e2c40b516d8f0620aa8b3c5b70f5220e4406513f8aae459a07dd13f01f5459e2c09166a2d705f40ff5169829a15ec020810ea2cf138c23885b709224596406916390721fea409c789102616da8b0c7df22bf2114421515da016147c800515b90721f328acc5050dfd455e30a8648a2ab12dc13451538c0e1c028a8c21d063a05940ee4cad995632b41c3514f829e44a42e68386a29b040412687ab229720b43e7514982ca451e18e8268a28b177c2ec4137829604da8a1c39b0799450630a85d8a27f1ebc1b387890fcd44f600083d8a2770ae4045513984ba44de0cd816ca25f022c8978090a26b0b0c8975133838606f2898c257047544be2819128a25b095c045512b829e141c0645129829e0322893c14b068604da892c5e50025448e1899116a24317842ec511f84ae08e288ec75d0bc21b8288dc8450fad446630c85d88eb71dbc3ad51178ee215a41b381010fc2445641c87a8a2271dd433d911186ce207c41087e4a21f1dc43ba862a9853129c2404801908a20023fac8450fe928ce133816e946307c40ba4a2d8efa1dec5198a2d0bd228c25d6c1710efa1ddc1c183710c322eb4334866b00ca07fa5d6cc291759443600f910b83e20702884c25702d930a630c87790eee1c94164877d185219bc0f490c6a20f17bc1d74c299852109430c87790eee1c8c28687250592176c0b8838306fe008c0df9107038606bc0b551078efa1de40df83db0386326432281c91a15441621283da9853178430c87790eee1c8c2868c2921e22f5a629c00d18a52dc63be877b16e130a630c87790eee1c8c2a1872505921df401181c103d207c4337843f1851440e212910189760ec2070c11301c143fe21783daa1fb0ecc1d650fb8bb61822576c77d0ef617b42f78aec96e317b42f78b70a1f313141d850f78012058a876c77d0ef243b287ac407074943ce2478476a1e3131423c50ef85ba438a876c4050c8543ae0c68176a1d31dec3bb837f06e21b5c36c84d70535439e2e885cd078a1842872c27718bd438e13c8230a1c3091411750df894e024286ec77b0ef212a435450db838606fa86cc4a70749435e1f590d495631aec55850d5804e0f62869c77b0ef2096435550d187de0f62867c39b0839433612d86aaa19707340df50c9804e0702863c023038143162f286d8a187115410885ed0cf5) (ReplayFast.packedGroup 6 0x1dec2e685d1078a18443bb87ed16792af63be877b0ba217341c1837f034e2af487383cc957b0dfc1c181a70efa1dec3bb861114da188455e8b3d14ba2bc62f68bcc957b0dfc1c181a714da1df43bd86110eee1db455a8a3f12ce23641588a638bd6298a55ac5e9179929b63be877b0c221ddc5c38a5b167217bc5e64a4199d2439466949e78c42189c53d49bf8ef61de48ee80890d5525b63be877b0ba217341c1837f034e0f142ef8608911312dc1d247cd8d260c3412586f10f9a20e4414411f8eee1de45a7811f234a1df45a488890c4626fc5364889a34a1ddc3bd8b4d0ef22d3c4448b410d2247746964889a34a047c65284851112329c67c4889a34a222408f877b0eee2d343bc8b4f12da2af434984b71a5925b61bf837922a922263388029234a1dec3bc8ab5219a34b23ccc78b0f3119c61c1811f0eee46943bc8b4f0efa2d241bc81e714da188c338411f823e05ac4b68267111125b60e1877b0eee2d343be8b49023e29042f591a50ef22d3c4b689e71a461cbc69591190ef21ddc2eb87250e460b2428681bf21aa008c684854918f9279e3bd877d023e236a4b6c77b0eee2d343be8b49023e29042f58d2511b7176c305488982da047e44487770ef62d343bc8b4f023e1a4c3488abd1682059444bc0890091047e444802902a61dec3bb8b4d0ef22d3c08f889711b625b402485690626059455e82ad028a453246dc889234a1ddc3bc8b4f0efa2d2401d8af0823f46943bb8779169e1df45a4811f02ca29b431182671a59047e3be8777169211641098149111200a40a9877b169a1de45a7876d157a0c34156811f11b609343e687cf0f021e0c3c887e10f5601bc1b389e7235a25b24f3c04d0ef61de43bb8385020602148c886b113ce0464640411f8ef61ddc5a684f5055a1de45a7830d0efa2d2422c82130292222401481530eda16fc1c28371049a1f343c087910f3a1f8403780bf06ce013404a811f027e279a578ca6d0c4628cc6964889a34a1dec3bb8b4d0ef22d3c3be8b4915e22af45da8bbb02ca2224536896d0c4634b4044869116812eee8d2838306f2078c0b54bb58eee2bc41338abc91131ddc5788abd234a1de45a7877d169217441c2838302ca29b40408889112d2e963be877b0bbe06743054af1a34a1dec3bb8b4d0ef22d3c11f869315e21aac6964af18eee1de45a791a50efa2d241c183790c46078c5364a2b8bd62f32325c7790efa28ac3254ae98ef61de43554ab58ef61ddc5a68779169e1a4c3488ab515792b563d488390f392b4e3c2881e956b2d04044808712da236c0a285690626040427a82b3235d298e27a91ca94570e0c1bc81dc937f0e0c1bc81de911303d40e18623005e012c5ff47f18bba177c5eb8bb504fe00345d247ed97760edc5e647c390421fb22ffc38306fe06ba090c77d0ef61de43bb876d15e62bbc57891bf15a6115427885e9137e232c0a382b30242298c10686230cfa470c40e41218eee1df4577877b15e246fc56985e90bfe1de4579838306f246343498ab502422b543108d2303be1df43bd81650c2104863bb877b15e226fc46582b3028e46fc56984f10efa2bbc22a87c30052010401f89451112084c57487910f261e543c087830f0a1ea43cf87e51022048406047c38eee1dec578877915e646343498ab5137e232c159877d15de46fc56985e909e211542ff85d10b8e0e0c1bc842303ce0e240a98165077a28ac3f88211032e1e2c3e1518d8eee1dec57889bf11960acc8e4877d15de46fc56985e909e211542ff877915e61db42e885c71a5a1bc4310882f15aa1e143f683bd23c60e2421149bfa3a21ddc3be8aef0ef62bc48df8ad30bd213c42ff877915e61db41c1837923c2477c0438085156a251418682ad0de226fc41481e70f02054c8c651dfa3a21ddc3bd8af10ef2477c57951e1a39247443bb877d15de1dec57885ff0ef22bcc53186231a5a477e34991e0a39347443bb877d15de1dec57891bf15a617a422a877915e61db434786ab2392298c1068623062219f440d8781106e1d0c2b48089128947268ef877b0ef21df48df86ab0c221a3c8e885ff0eee0e0c1bc816503ce47248f1c0290eee1df4577877b15e246fc56985e909e211543b682b30de220ac3c189bf028e1e4c4a2803b1112084c03949bf80521ddc3be8aef0ef62bc48df8ad30bd213c43bc8af30eda472c4df8621111200fc56a51df8d1e47443bb877d15de1dec57891bf15a617a427885ff0ef22bcc2e885c71a46188c3108a6315aa477c2118029007e01044448945137e0acc15688cb23c3021c55a51df896e47428eec77b0ef21aa28edc5cd0ba20f124dfc7790eee2bcc18985690efa2bbc22c821302921dec578876d070a1bc4414882b0f021e0c3d48793101e03fc03785b70196046c0269191137d476603991d78f26470e3c1879f0185048604a87790eee2bcc3b685bf070a0dc42b483130b6e03fc1b38121019604ec4df51bf8bfe1ddc3be8aef0ef22bcc2e885c72386188c3108a6315aa47448df8423005200fc0208889128a0524109856906262ba43c887810f5204028e8c7770ef62bc4571877915e61a448e6c6a917a52ba6014803f1112052457451c38bfe2f3a8dfc5ff0eee1df4577877915e60e6c56a8621179d2ba622c80728bff470c309861f0eee1dec578877d15de1de4579876d0b9a)) (q (ReplayFast.packedGroup 6 0x1ddc3b685d10b9a0e141c1837f12da469420c918301022da45b1889b02921164109867d1036207440f87810f061e1441b879f10561f945078abf16321bac4fc82b3055223a409080af225127e63bb876d0b9a16fc37786b309be025405f89f911d11bae3bb876d0b9a0dfc27a86eb11d244a44fcc083015202bc4be89f902420c4c19a836696331ddc3b68a0f157e2d043a1835906261bc44be84f516312d063bb876d0b5e15a4378897d05662c6604188e8941f1a4c1568a0f0b5e1bc2575c313020125b609385e70b9a25b4574d183234928ae3be877708a2111c5ac496d89761df43bc87770eda17442e385bf070a0e0c5b483a5080a1064040889b02921164109867d1036207c3c087850f5220444b68b6508fe152c2a686150e4a032c073897d0ad20c4c07e4a0f8d26473a4b6c55b23291ec63bd8779236a1dec3bb85d10b9a0f144b687ed167a25b41c1837f169a17342e883c512da1ec2478c789028e1e8c0614127824e1a4457548a1835e1ec65e684918efa1ddc24885e9169d12463be877715d22ce21aec38306fe45d2106ca2b147d049e1ae91a50ac212143be877b0eee17442e68b8709221ec447884ef011a023c872812700521034020803d020629fc450820d141e003c89283c5168217fc2eb8608941f1dec3bb876d0ba216fc1c291910886283c5ad859100a216dc03787951021049e872877b0eee1db42e885c7070a0e0c1bc841f021e185c065912516ee01f41f48b5b114203940738a0f16321644028832f0b6e049c5cac7b310152dde3bb877b0efa2e1c3b685bf070a0dc41ee8b83172a22841098679103e1e1440885b70b02161c5bb8a0f016604fa892c77d0ef20dfc0078b41232e19125cac5d1070a0e0c5ca50e58eee1dec3be8b870ba20e141c1844b08b243945ad88a1081a2e5602f807c95871e7c416880e8f6312443bd877706ba46942b08ac313260c4c3d88aea8f2b1e143ca47b18ef61ddc4c9877d170e1db42e885cd07060dfc1bc837121ce283c1e2914f167a02b4275845516ee16348c98029172a1ec2873c5cd06fe45325cac5d10b8e107c3bd87770222439c07683dd16b51ec62e885c7083e0f3c3bd8777172a283c8738b5b07ba2e0c068858718e603f424787b10a4a20263c58808a1cf1dec3bb85d10b9a0e0c1bf837906e20f148a78b3d015a0e9c5bb4b958b7e0e141b880a502752bae3bd84850ef24732561c77b0eee26fc0418ac30d2e2f4a248c77b0eee05140a3899311e226fc0418b950d2e2b0a1aed1a50ef61ddc2e88385070610641ae84910292020445044918ef61ddc1ae84850746469420c85cd06fe12442d585b309c613bc5bb88f115d6032c89487770ef61df45c3876d0ba217341c28383012a02bc05480810796048450788a10bce0cd48734aeb8eee0d743bd849109c62ddc27788f10b6616ac3be8b87090a0e8c8d28419080a15843b685d10b9a171c2df838507060de40878993062644942a887030e8220dc3c0881b01020f2c45085e715d544963bd87770b9a16fc5c191250902136a892c7770ef61df45c3876d0ba217341c28383012a02bc05480810796048450788a10bce0cd406890e7842619f409288190f6721143d9449186ba469420283890ac21db48739125092243942db4491a34a0e24202835d21ce12141d184190b8e0e141bc85ad227e043c248513f8ef61ddc3be85d10b9a16fc89f8b8322aa283c2c88b5b0886184c032866b0bb60f2a8aac5cd06fe0394046914d814a44a289fc77b0eee17442df85830b0e2d6c5078063088512462b0877b0eee1db42e385bf227e2e0c2a6855108de1c0c2488741237a1ff289fc4850ef61ddc3b685bf070a0dc489f858716ee283c09d80a9011944962b0877b0eee1db42e685c70b7e202c406880f0f1a1e043c187b30f521fec41b879f092e12443a0869708de1c0c561854b17061c24290851d08e2146458c80fd18ea2ddc4c980e309b6020c507809511e204941a980bea1cf1dec3bb85610eda17342df837906a20c4c183831113262c6453f91690196039c0718b83141e161c87285b7227e202c4068b770f1a1e043d987fb024a124404a846f09b543963bb877b0efa2e1c2e885bf089611645ad88a100be110a1aec485234a1064202838907d615843bd87790eda1a4427684970ff61ff43c08783101a20ec3a1835d0d521db46868c0300360f5c213842d0b6d298e3be877b0ba2173453150cd81862b540804bff8ef61ddc36b84bb08e9279e68c84c51a5d25b62e685d1078a1df43bd87790c2246dc4b648d98efa1de43bb89e711b22e225ddc2df045d2ed63bd877921992d3e2f78a5a969b46e40d84b4999fe0fbc6894ae98bd628fa4dfc77b0ef2021404186b08c9726fc3254abd8d722dd2540c77b0ef21ddc5c586b916f123663128a808c9723643bd8779236e192a531c3c50c11192e08f8abd008a192c5314abd8eee1df42e88385070601fc02e805f0cdd298e3bc87770efa2e242e8838507060de404081e711462a04019862517fd23668ee88d915d1279e3be877713cd259e1c1837f06f20dc4008914e91b312a4444868f023e1dec3bb85cd0b7e0e0c1bf837104ce096c0438abd0022003c26d9125053e048446c896d036123662e685d1078a1df43bd87770eda1844536862116820aa43f68a3f12ce298c46c4b418efa) (ReplayFast.packedGroup 6 0x2dd4273835d0fc21de45c48313028a00ec3b6837906e20d9c4b686ed0d7204840538a0d065e2c5c11982f50196048c5cd435d8efa1ddc1b0820f0416296c53d87770ef61df45c3876d12da0d7437840a98eee1df40358ac110521f843bc8b890626051401d877b170e1db42e88385070602a40578a0d02420aa419a836712da021c0408b69113e13b4107820b0de2296c53d835d8bce0d72035c7e10f6a1e743bc87770efa2e24189814500761dec5c3876d0ba20e141c182ad15d223bc1e685ab09ce2dd447480a9015e2834090833506ce04a4026807d113e2bc43be87770b9a0dfc1aa806b025228340549128824720343da87790eee1df45c48569028a00ec3bd8b870eda17441c283830d7204840538a0d0b1a16dc091804d00da01f444f43cd8eee1dec3be8b87055a1de45c486930eda20a437686b30de21e7457488ef15e21de43bb877d17121dec5c38693047e0dfc1b883cd18b21ac42548abb02422ed44b3829a879b179c3bb877b0efa2e1c11f80f5007617441c2838306fe020444f80310ce20f342488011035d0f362e885cd230e0f32578c03b17352ba6156814509ea02fa3dfc8210f7d2afe0a390cc957b1de43bb877d171215a42b0899101122da255dc7770ef61df45c385cd0b7e317c26e8abc955f1dec3bc84a50d512a661b380c10fc61e7e416879e94571f8c1b349f98efa1ddc2e891730cdd049e3be877b21f500ee3bb877b0efa2e1c4fc88ef056613d4014877917120de4093835b06260c444c88a7b020645a401d811f113e114c3e641278eee1dec3be8b8713f223bc15984f500521de45c481270b6215a42b28991023e010401e8a7b113e082c3e6c14723b119963cf882d0f25049e3bb877b0efa2e1c4fc88ef056613d43b68665024e003c41585e70f9a1bbc37886b30d1e1e1455747cd8eee1dec3be8b8713f223bc15984f5028e00a43bc8b890eda17342df838506fe0dc441488310f021e243d487a315d602fc4c881030276283404c809716ea048426d829b08de08a48b187cd141f2da40448ac0905717442e6838306fe06bc1e58a6c8f0b1df43bb85cd0b7e0dfc1b884df05422dd404d8120824f19943bb877b0efa2e1c4fc88ef09ea051c014876d0ba217342e385bf070a0dc409f8a0d141e20ac54c809916ea110c26d84df16b21acc86e81270f0a11ec2538b7f083a047c1e88a2b1a16308c8c988d900a2264401d889e8f0b27e43bc87770efa2e243bd8b8716d2023434881031902044c61741278eee1dec3be8b8713f223bc15984f5028e00a43bc8b890eda187c093878516d12a663bb877b0efa2e1c4fc88ef056613d40a380290ef22e243b685c70b7e313c05f8aaf0f3a1a3c3c087a9106e2bac39f89910e06040c2a88c3b14d7148c5bf482b8eee1df42df866506e20e1409f8a0d0ef62e1c4fc88ef056613d40a3877917121db455d840714d62dd404c8c09017e2abc3ce879f0d1e1e043c1882b0fc626440818041007a30ec53d889f0232082c1b34a6b8eee1df42df877b170e27e447782b309ea1db42e684db09be11bc3598a6b0d1e12a43768ccf16d11ffe3c487fe94d716fc2e687770efa27e447784df0d66136c3bd8b87056613d40a380290ef22e243b68a6b09021e1606187850f3a1a4c54c4abb8eee1df42df8371070a04fc50689f911de192c557809916ea29ac30d83e6955f1ddc3bd877d170e27e447782b309ea051c01487791712316405f86910d261e745b48a9995821e0404487a915d62642535c7770efa16fc1b88385027e28343bc8b890ef62e1c2e684db08f615145b48691190230bc0898c58941f1ddc3be85bf06e20e1409f8a0d0ef22e243bd8b870ba217342c385910b1a2dfc5ac8b7509b6110c23d854507ba2da432586911902046c61746658eee1dec3be8b8713f223bc15984f5028e00a43bc8b890eda17442e685bf070a0e0c04a800d017e01fc3ce879f113e1e043c187a90fe61f8c4078aeb1322040c8c88a0d141e16dc2c385910b1a2dfc5ac8b7508860f7405b83cf023e04841fc833507120d9c1e2820516722abc3f686650c11283e3bb877d0ba20e0c1c2807f113e17342df844d08ae114c5ac8b39023e110c20383c493f31ddc3be877b170e23a405580ad02421b6c5ba86b917ad25b63bc87770efa2e243bd8b870d221a4c5b4808715811f563c587d48fa321143e848e987060dfc1bc8371229d22862a787030e7d226e8b380fe90571db42e885c70f5220dc57587430052207e30f84228f63136c2638b748f0b0acc37680c310621bae40a87a2841b1df43bd85d10b9a1bac1e290fb0b9a174437583c50efa1dec3bb87ed16722cf410686eb0fda17342e883c50eee1dec59e87b10f0a34943498abb0efa1de41ae86130c891e1637587b10b9a1ddc2e883c50fda1dec59e838306fe12440d881af0ef61ddc59e84910efa1de41bc837117a61a4c3728abb17ae059412b85e514d6191436c861502f60bdc54c81b315f51bae3be877b0eee17442e685bf07060dfc37583cb074210143c28b87167a2bc452e81af0c26178c40f84430cd11e162e885cd0dd60f2c1d084050b7e0e0c1bf87850886184c450881f8efa1ddc2f181fb0cd51e162e883830b9a1bac1e5877d0eee0dfc30986690bc62282375c77d0ef643ec093877b0eee17343758ae916d51bae2f381270efa))) (q (q (ReplayFast.packedGroup 6 0xa6c57987a301362de426d84df0bba43a23d1c4f50566051c3b680bf189231143d18279102a20c437747b18ef21ddc3bd8b8b007617442e68bcd0bd20f2c59f47af82920acc27a91d700e11ea615881968f1b101c02241278f521e3409347a98eee1de401d877b17161e3455a8b3e8f1b1df42e885cd0f1a0f2c2ed91730efa1dec2e885cd07060dc41e5916b0c151e363c6919b0eee1df4337478d8ef21ddc5ae878d11460e142df8371027e28440288ba08f2f20543cb478d870a17441c1807e8f17084c22c806e8f131dec3bb85dd0dad1e1625b83a28a531b6c294478383923282338c56915d619c43a145298ef21ddc540852916f11e062b483130e8603f4338c83f0c9720543d745298136317a126c24d131a256406c8912849b09344e980d1162114961cd842287f30fe417182dd19d9125e3c587ba87f3321c16f8c6e86bb444433e424d81a6033c504420d85c606fa066c173199101b66648d2704f2337a035c26703b900ee126820d00761ddc3be85c70ef22e243bd85d100d61ac425b80cd084501ae3be87770076171c035899101122da455e877b170e26fc47782b309ea0834036877917121db42e885cd019a108c1c4849707461fec1e587810bce20a4378424d80da2f4a106c06d0c962f4a036c7770efa01ac4c8877917121dec5c386910d26283a035c7790eee1df45c483130ad21dec5c383f916d201ac03688ef09ea0832036c06b00da1de43bb877d17120c4c2b4814500761dec5c3876d0ba2171c1c1837912da021c56080fd0f561ebc3c187890f9e20fc126874302a6187c0f3835c80d701b4035809500761df43bb85d10b8e16fc1c28371019604ec50680cf01a22c5c5bf85510a9a1c843da88ef12da43742538c0319fa343420f83f1023d0fe6036806b012a1de43bb877d17120c4c2b4877b170e1db42e385bf070a0dc434884ed07f2032c09d8a0d01a22dfc2a8854d0e0611bc39f883b0f061f821fcc7770ef61df45c384ed0ef22e24348806d062615a40a2803b0eda17442e380fd0f561ebc3c187890ffa20fc24b87430712107c08f864b07ee300a106c145056646c2036c77d0eee01b4035820d16fe15143bb877d012a17342df87b11789083603580950eee1df42df838506e208342c1858716b22834031813e841b143403680f501da032c1e7806b0ef21ddc3be8b89062615a40a280fd0f4e1e34403852508de08342eb85bf012a0dc41c2813f0efa1dec3bb85cd21ce003c47784db0dae1e12106c5bf00d602541b8838500da03d4076813f00c60fa2066c61f041901b61e7806b012a1df43bb85bf070a0dc409d8a0d00da2dfc06880cd11de1ddc3bd877d170e0acc27a877917120c4c2b48145236103363bb877d06e216fc0358095070a04ec506858701a21de45c483130ad205141bc896d01fa32043d3878d100e14a43818709162e2ed417c406d8ef21ddc3be8b89062615a40a2803b0eda17442e380cd07f223bc4b680fd19021ebc3258789107e1d0c036881e87f303343bb877d06e216fc0358095070a04ec506877917121dec5c385c70132025c5ba812107f219c45b4847b0a9e18743924671856613d41898569028a1dec3bc876d06fe0dc42428691190203f4358825b0f5219c414f43f980d61ddc3be83710b7e02541c2813b141a02643bd8b8709ea0334286877917120c4c2b4814507f21ed45b4869101fa1eac3c184790fc31ff424940cd8eee1df41b885bf00d602541c2813b141a033c58b83f901991ed63bb877d06e216fc0358095070a04ec50685cd0132025c5ba812108f6137436ac6d50bb119c63c086b310521bb21fcc37906e2187417d40cd8eee1df41b885bf00d602541c2813b141a01ac1fc877d0eee01ac06685d107060e1401d807d113e044c5f1802b00050fe604a877d0eee0e0c1bf837906e2003c8a788ef10561e141e6c5dd0bb102a6002800280db0c4c2b4876d0b8e16fc3478aaf114101ae3bb877d00760e0c1bc80a900d6077453d406b8ef21ddc3be8b890ad2051403587810f522bac01d85d1070a0e0c017806c86bb108446c811e849b1a4c156824c815301ac3c087a90ef21ddc3be8b890ad2051401d877b170e17441c283830102227c1e6869315822bac0178a7b02ca29b401d87770efa17441c183850102227c3bc8b890ad2051403587810f522bac018867106ba2da42e680a922850f363be877700d61e041ae8b69106e1ea43bc8b89062615a43b6873f0e86187c38187770efa17441c183850076020444f877917120c4c2b481450b8e16fc57580fd0062032c3388423096e129c2a78d1b0a422dfa1aec7770efa17441c183850076020444f88370ff61ea43bc8b89062615a40a2877b170e1db42e3869109da1d0c30f8aeb092e00c41c484230ce10aa618981238ad2029a054cba50eee1df42e88383070a00ec040889f00d61e043f987a90ef22e241898569028a171c2df91db07120e6c08f803108a603fc5f683f901962eb41e78c070aa229aa053c145020101ae3bb877d028a1dec5c3879d00d623bc27a82b3017d01ae1c1837f06f20dc48a7803b0eee1df42e88385070601ac036c081113d01ae3bb877b0efa2e1c0548b7509ce20343da8779171215a40a2803b0eda01ac1a982a90242029c506858d0b6e04a40368b9a80d720a43bb877d00d62b043bd8b870152) (ReplayFast.packedGroup 6 0x33405b838306e201b402681ff0efa1ddc2ed866f114229ec212899d02424404560438584d60b2411e40b7816e179c1c1837100da01340ff85e119a607c48e08836816f01b402688a1133a033435985e707060dc4036804d03fe17342df83851582137c8e08837142e02dc06685e7238212442a28a1f0d6e21ec06685450902129c3f6487b8ef61de459d870516610e162f3838306e201b402681ff070a17441bc919105f6470441b8a1700fe21ea50bc1f119a921ee41b877b1592285c2f485ed10f5285e56484910ef61de444a8a170bd61c1c51e4a258dca1b0a50cc54507d1267606685d70ef21ddc2a1872290f72674027887a819b178c06648378ef620da50bc77b158e28b2509ca251a6d277e21283b0819b1784066806d19a607c41c18371009a07fc3bd85db1a4e2aec2ff8837942e2aac50c85e91425033603685cd0b7e13642ed8abb019a09ac2ff883713be28fe0f8817893bf13146614837906e01b46648a7b02f120de3bd89df15cd033655d85db07060dc4036804d03fe20dc55a8a7b143e28fc0664a7b83e23322529c1c9037d28962628d2093bf1dec5128b7114f522564ef8a97009e225251fc77b09221adc35d8a52819b1dec3bb8ae90922033451f4ae98d6e1aec5964ae7944a2cb42f58a3895b31df43bc803b16fa1c1c5854acf8a1a11e2566c72f0e21285e3be877b142d2b1e2f58af894bb2b1c52e406d8bc2178c0364a5396e2294a563c4c509963142512c77d158d287601383da80db01b456687770bae1de4391850d0e4a28941798bad19a62b3c2a18a1c959f1ddc2eb87790e4a0bcc5d68c6d0e4614341648cc1004e1df43bb83db218e29062128a2783d219ba512c5db0eee175c3bc87230a1a1c941bf837906e20a7417a8547238217fc5138a1f001a28946228a4104f632ca566c7770bae1de4036872318322eb42a488a0959312443be877b154a1c1c5168b130bde2bda552c77d0ef61de45524ac794a22dc45954a5d9a3a131c62f44918ef61ddc01d849114ba17b459e4ac3898e0ec2555c5eb0bda2a5a50bcaab142e17bc54a4ac18a8a120a55ec4cb0761283e09580f293ab148423c406d8bc617842ed89d50bae1df43bb8ba1087e19bc1f481e90a1a01b42a28a0f19a628768788cc2941f17342df84d9238217fc50e85d707d21434507800d0efa1dec55e827f18a213140ba8b71165617ac5964abd98be3474535c4c708f1283e1bf8371141e287e3be877b143e2bb456685eb159d2876693817904fe314a036c06d0bc617841bf837906e20bec53541219a5626fc63e406d8bae10fc1f4850d0bc617842ed837906e20bdc0368545144e003450e8c4519aa334c659827b024128762f185e1144a176c2f0850d144e1df43bb866f03d22af4090c5e10b9a16fc26c85e306e20dfc14e87790242287416f870719d2336c2628ae6957b34dc4158cec944f349c8788d1680db178c1b885e106fe0a741bc82f70efa1ddc33781e90bb60fe40368a1d144e431c6364a1d8bc6176c3be877b158e2b242f585ff1439289e2f085e3001a2896520827904fe3122036ccc900da05e250fc77d0ef6289451385e9143d2aee2ed91c0956b178c2ed85fe94bb1dec3bb849114b92ac616f8a8784ee08c2542c4cb04f62b6241bc77b0eee20dc54386b70d6a2a12543c7770ef620dc09086b9155127564ea8bbe94f717a452949d593aa07a445085e10bc6176c0138a8714f60702540cd351a3a2abc67f4a7b94da47042ff80270bae1df43bc82c905be29ec6598cdf02f243540de83eb1562190c5404a878bc633542f08d37004e20ac6768a7b0592070253dc37f06e229aa4eac9d5177d29ae11e8a0f801a0a824eac77d0eee19bc21285e30bb6009c4ea8a6b14f62a1c2ff8a0f07b60f5c0df851d23822ac468c910109052ac63be877b0ef2189c3128aa5970a29642f78b36941f283c0df4a878bae1df43bc898d0c852a066658d2f04f2338a53dc02707b629b63858709019129ae013850d07b5283e0e18d23039205ac65049d58bae1df43bc85d10b9a0f5c1f586431a660fbc4b68d02937f0b8c8634991804e44ca4c6c02711b125b61e583a092cf008c0df4959804e06fa479c3ef18e523be01383d691d3299443fc925006221fa46cc3eb07ad228e0288053135922862eb85d10b7e110c3be877707060dc433786690bc607fa3cdc76f0f36211442187588187051415780c2913f1dd410885ed0cf901f610f807c906f2a1c5588aa4905709e40bc43c988da089c03f43c7878e172c1e4482988b6275240fc4630ada175233dc7750cf520261038678900f1a9c2ba874c8ff71de416086a30df91fc610f81e28fc30c4c3a047cf8c2619ca3ddc5b7172a04a23dac77309da16da293c1250a4e20243dd47b18c820e92080c1490062159c08047a3828a0c3c01781008f1312a42404127856613d405fc5b7158602fa064c0c9024e1df43bd87790eee17442e6837f06e2003c00683c5167e1fb430485dd05421fc4579452983de444a064c38506fe049c00685cd0192003c3d8877d0ef616fc1c183710f4614a415085dd0c161e240d384db04ae129c04745298eee1de41c2837f024e00342e680c911e61ec43bd8af30a521dec3bb85cd0b7e137c2ee86d88f471ddc3bc838506fe049c00685cd019223cc00787b10bce1dec5c585bf06e2)) (q (ReplayFast.packedGroup 6 0x1ed601387030d8a1b0c3da876f0dd20b2417981bf038232bc0e2833b1591283e23c8475090a283a59fc84d084e204a58bc02708f211d42428a0f07ae143c28b8619084e2c5c59cc22f037e08fc598c1c302dd2c5e23c850d05920b2c16a87b50e521cac13d82710e5a1d4c6218c3f1661283e1f583ef07a20e9455e8f30861313140138309162e0f5c217800d1d82283c8d486e504d61b0a507cec11d92096434a43098c3213140138b1707ae283c118822f037e070413a827106120714006842f182e304c0f987c78f8e1dfa507c02707ae11e428682c905960b5450784790a1e145c286842f084e305c60987290e561ed4396875304e22cc631486bd0cee1b9c3e24b2d8206012258bc47907a20ec241cc1cd07ea18ba0f6c19308de1c0c0f68839162e3de241cc61905e646a41358838832b064c7e881952042095c34a8f93162f13143eb469585e608ea0cac4c5032a1f5c7c94195a06e1a5401384c508ea11e428b8cc7198a1c0c118827504e206fc11781c50396065455d86bd109e1d62588c3ab156b0f5c1d983eb07411a5626284790a1a11d4164869504f63cdc5078af91d891f6e34b822e8d830fd41eb4695859218641168195156a1b020cac23f090a1b8c34a86ad2071064e0ca81932046186426287d71f2a1f2e17991a90be709ac3da4193832a009c38181c90f9609ac0de81bf221e13143eb8b11162e064c0ae847907620ebc1e885ed0c59064e19982a306021f6c17286e522362b1c0c982070be52c663a986bc962f32bc8d48c668fb70c0417287db2296092a588d02123523e4a3e5c1c9004e1f2c0df4afb84b608ea57bc23f04751f5e28f8478832b06543eb827b1e72009c262847508f21214286851f1f2a2bdc1648a0f1d8e2be621783b095ef06fc11781c7047e3974578c10301212bae33c8ad3101920e626287b58d8a11e43a9850d0e55065601381c9037a1f5c13882750392009c0df82c904560b2c0ae8203032a131423c850d0a2e20e43da86bc90731d4c51647b5a21e17ac37286e70f6a18b2416c58f0f35149e0a18526904305148c940fb828a03ea093c147024d19c60a28670902f051488b4781828a1e023f5c145224503363f580cc818713bc06148098eea20223f0c7710fc120560a28aea90231dec8cc480f8ef6454a378c7730de11bbe3b986ee81ff051407f40fd828a03f23abc76f0ead1d663b787588eab1dbc3aa46ed8ee61bb239ec7710e7901ce0a4807280df0524037467d8eea19f205ec147017903060a380c08e7f1dc439f47438ee21d0a39dc7710e751d063b887408cf31dd433c4787902a1e1a3f7c8150fdd1ee640a87b88fef20843fb47c790421f1a401c82d10051ff641687fc8fa720b43e9400b9072002a3f9c8390fe51f6641c87d88b6f205c2db480d902216da405c80f0b6d1f9e40685b68fcb202c2db43678fce0d9a3bfc7e506cd002e3bf800a8f0f1e1c0054aed8efa01b43bb8668824b050c0924071829201c2094c1430251227e22a889e9053165c41448078ef2201a574c77b22b101f60a8807c94f70c5c8c2478b82921e2a4fcc77523a5267603689f8908b0af48cb4843857a4522040c151010101ee0a8807a80ff054403f410f829a043a3f5c06d21d104fe0a5813e8277052c09d47e98eea430a3f1c61721d91d463bc87508e031dec38046ff8ef61bfa37ec77b0df904e60a58138827b052c09e476b8eee1daa3a7c7790e9d1d363bc874c8e971de43a543c982a20f223efc32322d106566628cc7032a0d9c3f187bd905a1ef23eec72d0e511ed61f983eb07da0fbc3da87c586ce16dc8b787e88f6b32d44448ccc83db009c7e88fcf1f923f4c0f681c1037a0b2416e81cd1ef2390426284790a1a10a608180f083db322464680270fae09d413881ed038a072c1b387df0fd221143f588430f8a205c0f984c508ea11e42ab85170eb21af43da842907da0f5a0f6c27b1e3a09c413a8c89191a009c0df82c905960b747bc87dd1d5e07b41b387df0fd221143f58843102e2104262847508f2155c28b87590d7a1b943da873f07da18ba3eec4c5159e283a3ebc7cb046112fe25f8dc510561f5c13c90e3037222823ebc2791fee438c3e5c2c914f512fe4ce84bf20ce3f8c0c6817503e23b540bb827f0abf00347a344bf804e12fc82f8fdf039206f487581f104fe3b440068f42897f009c3e584bf098707240de44bf804e323c64881bd038207140e5817904fa09cc1b387df0fd221143f587d7102e0b9428f847908ee435426184bf0abe0fb42db47cb804e07bc0f88ae9039206fc576827304fe05cc0ae87cb1da600347a247cb8602131423c85170a3e0b943ee87d70fd6211442787cb04961b942f986bd0eea1d62576d0eb1b912ba60f881ef03d63f8475884c508f22ba413f8ae695d318646488c8f0d8a1b0c3748ac895cf003478f4ac98ea6009c28685170e561d641648843037e21140e58ac78fbe0d9a55dc3670fd61fa255ac7530e552aae0068f28933b09e44ce8da521c60b2413c8a7a952f04440794a7ba1e214345168753098a1b12516c6190e55287e081809101e2285e242850d08ed267601388a182ee08b40ac800290f7008487f4837908a1f1236fcd13098a3412248c18d195904860c680b6819b01b43bd87770b9a16fc1bf83710536136c36f40b7848a0572036cab50bc6) (q (ReplayFast.packedGroup 6 0x298e3f1806d14c506560e3819497e72fcc810c019037917fe00785fe9f2f001c1ca4f1f800e3b261db83949d8f01b43be87770c2619aa760c6130cd134de30b83e49a570524406880b0f2a1e7c038836123a9349e087831f011d349619181e2983f307460f85d49a3b151c2404d1b8766183268bc18702cd33b68e3917899d30fbc671c39907b2337e242850d0901336e0f88c0c99a709e40bb4ccf84fe05da666c48508fd332e1d284850d3d330e2a38482995f08740f14bf9863a08541c343ed8e561c942b783ec97ef2fe45fb838698f331e463b8386993f1b942fb4c9d891e1a7a621c2790459304e0e181cb02d530360e58c0c982311943464c0d804e44cc0b54c0784f2300e0bb818718da05b25f1c26b02ed2ec62868c58975b13141d74b11a2c21d6255ac2bd035d097e0d2825f02d901f6233807c8e371c6c357482d894e11fa3f4cd8905ba36c2362c3ef073118b60f481c089831cac391831b0ea10fb61908750876b0aec37e42b187d62f5a0c9c6e9032507be21781ee84fb178c2ec41ef956a0eb20e5c18702e9064e01387e9105a2b24217842703260fbc1ec850d0b0610941f68619175a07140e5827d02f205dc26081ef0bb61c0c241862d0976327464f86c50d861d64158916084fb09fc139827d076a14341f7848309760ebc1db8abd182230343e291130ab618a2316c483090212ec24286c3180e0e4a260c619090612ec31643b5876a13041d7482d87da064c6d087e907da44642ed8cc9162205dc6ac800d105a2ec46b8482d9e4e132c1d783b3094e20b25d8c4cb18252c4613f8c42957b00346b8482d89020e7428690d683270fb40c98da48fd30fb46ce46bd89760eba316c1790d8a07a441645278b0e149a25fc4a309010fb6013870303920fb400483ef07b218bc31683950732058c0af8557061a1a5c3f443ed8392009c35984bf07da1af40de81e903e2330c6af800d0c32176c6bb827f09962c4235ec4bf195e36ca1f6c02707da1af40e481bd03e2357c6eb800d17611af601386bd001a2ec430c8be307d62af25d8d0eb180609fc13c8d74957b35f42658b7e8d7b07240de81f11aca43ac60182791ab90fb66d9802707da0f641f9c50d18510fb61f683f307d61c0c6648db91762356c0068d7309962af41d7842d07660eec1cf86bd094a1b946de4cc9885e21ec663d1c50761331625383a2897f328401381930c3e0f3c3818db7097e300c6f64cc38392009c86c83eb07b218b45f1850d0cea175c240839b09321294306860919670b1437e4caf894e12042868cada1aa0fac1d247c3877a1f0c4064ca18c3230ea643c52d0a721752640c27f21d531f6252847e98e701d402141ed820610a4076808d01220bac178814b03d931be013800298db08fc1164c6b85e610a2633c3b307393166164842898a703b40a681090ba9314637e8610989f147c1ed41938dd2064a5c5c4c5171611d2624c48508ed311615987c497c707240138be2988735c40068d58987f009c0de41938c32064c61dc5db0bb130be3dc836698330fac5bf47f78fee203260bc47500060e3c1d74af7848a058a564c3ef07ad206e27d86fc8fd31fa439f91c7103517ce0048db283271864237861f079e1c0c0c984bf0be6009c60184c50fae2b2460b826b23522bdc0068f0c982f13140bb8c13a20e1b0a564c6190e0609fc05180a1159205e22f9c4c50be51f2e1d98485074517ce01387d70be61f2c7c145f3839206fc16485f304792b2636286c308f2050c19e82b303d61dbc5644c098d86301e2f78176980706340e490eb02ba06fc1358bed847e08de164823697c72eb45ebc50d07b12f4e0e48162978b07c40de4bb5876e0eba35ec6c30d7a1dbc19b87b50eb12eb60df862f05921f725d0c51f21aa2e6e23b8b9587d62e2e24283a4970f070c5c3818702d52e1e1f5862507420ecc2fa474796ca1d1a5c2c42f07ad2dfe1d08b7d87660eba5bbc2e904752d961758b648e8f186439587290eca1d1c1c34b7584be44da5b8c1e903792dae233807e96cb0bc41c34b5b8a12023a5acc26302dd2d3e16481be969b105c1d24b41868e04fa59fc42f15792cc62628af8962f08fc1174b118d8a1d4c4ef867295ef2be47514a0f84b61a52416c7530ce51ba62f191188dcf06fc0b1851785922bda184c207145509c6122822c83db0afc1c34195800a057a0c9c193032a07b47e984c504e21f5c7ca427585ba2ce2138c271204646a434a826b04b2289481f4271804e09c41eb8703085e3b1c0068f3904f608c436286c301420b5437386e9105a4752138c3eb08ea11e424283d107560ecc1db839d205507b60ca81ed061209c401384c50fae3e3413a851708e919de18b81e28a2f1f5c24285171f2e1b94361826b223d145e12c86af0e5a2cc4317450f891e11d213ac7d707d60fbc7c783a5090a11cc1e88b1084e30c240138703098a1f5c23a847918ce31ac28b850f04e23e5c3728489091e1b0c35e8f8f04ea1d6459f8b1084e30c2426287d708ea11e428b850f090a31ac6338619004e283c1eb84270cee09c437186e70dd21aa435685b70e5a08fc317822d039609d455d42718e061b0c35e827504e22b2233bc677038a18b2507c3ef07a22c447c747b590262132184c309098a2c5c50790d50c32009c23a84850f6a09ac8d48003075e0e3c1d983a32039) (ReplayFast.packedGroup 6 0xf0c06485f1004e1de43bb8a410a1a06fc1648a6d0e4e0e2a312c065075d17c63be87790c4903263f1877d0ef61de41c1837916362c7c58e85f10d2617ac53480c9157113c603283af0b9a17442f384f107861f8c1ea8d2d00760194036877b0ef21ddc25d86d71a5e1b9459e8b3b0bb218b430c8d3289e31f8c03285e700da1dec3bb83af09761fb42e885cd094e0f2c1d143d587aa13c455786df0e661f8c036877b0eee12ec3f6c6d713cd1cce3bd877916fe0e6c35446df87aa13c455783a3090a1f8c68c806d17fe279c23a44f187aa01943f18cf90ef61de4354848523722ff465243d580ca179c3f1877d0ef217442e685c707aa13c4557841d078617c4312c6250c4e2cda2f8c77d0ef22c6c3118b1e89e31dec032806d0eee13c401d83d50ef61de43548485039217c48698ca9193618a626284748be31214013877d0eee171c2df837906e217c4212866f15da07a430c854b05ee07043148a6d179e189456c46299a42284c23a45f1804e01b43be87770be2186476381e90cd517c62df85cd09b21df43bc837906e20bdc1eb86250c4e0f6c5b98b1514da284a1ead0dd0ef61de435484850076009c032877d0eee29fc0de81bf148207a4164850d0cde1c9c21283d707560e2c1ea8a1287530fbc1c940c988aa28d201dc0650fc6342c1d484250c52344c3bd877907060de457686191a2a00ec686872f0dca1a6c2fb823f030e05b40ef8c99039229f201dc0650c52344c3f18d0b075210943be87770cde00ec57686191a2a07a43bd87790b8e16fc35484850be2032431086230726047c0dd8cf107360b245368aaf0a962cca2f8c1e91a261ccc2f88c2303f633040bc86bb075d17c63f18d0b0ef61de42e885c7003e0ebc0e081bd0dbe1c1c3128aaf083a2d2a01dc03b0be21cce35a83ae8c530194036877b0eee13c635e86d6875301941d640ff8d6a0ea2032c06d0efa1ddc2e885bf01fe186433580650cd111ce13d86c288431acc3ab40ff81fe2f6a1eac06d155e45221c5cd1507de340a07fc3b30fc61df43bd87790eda17442e385bf0e06108401d8b810c521c1c38287330e6a1cbc07f838b09e211cc20e8b4515fe154407380e9019625ac4f285930fda0f543548d0c87ab05141ec83d50036112444d47ed8efa17442e387e3083a2d1401d806d0ef61ddc242914b0dae2d0c35a8cff1a2644f41cc4473874623cc3f6848507122abc50e84bb08e643546824a1d807601b43be877b0eee2dbc35a86d708ee2a02479c7030b8e16fc2a58aaf0fdb4354686438b8fc61df43bd85d10b8e16fc5bd8b470a96331420e40ff970218a4397842100761c1c38183b30efa1dec1f5862701fe2c4c53c83a10fc60e0c1bc837105ee077c86987ec81ff18a4210803b0e0a1c0c2e385bf06f20dc407f80cb0aa20bec56c40ff876610841f58629074200ec07f858f071600ec50e8cf087172e042f383b307d60e8458240ff97020ecc1f58629074223cc55284f1089e1ccc3b687e70716445407f4aa597220fbc5c948f391e631d207fc703076610845c0803b0c521c143998735154a1cbc2f380ff160b0fbc68440ff807601b43be877b0ef21ddc6788cfd07ea1aa407f914b0dae260435a8b48954b0fac3be8987074203fc1fb83f519e10e2e5c086290e6613c43b6844f0fca1ecc409872f08422a943148b8107d6108401d870507661df42e685bf0716038c0738a03067a04941d0809516921ad426f8b6e87170fac5c086290e5e108401d87050e0e1c0c1d9877d0ef61de456c83a116921ad4584914b0d522c141c58cfc954b20c4426803b0d661bb41a9875a8fdb34341f78cfc8c5310845c086290c560ecc55285e707060dfc3f68b8703612e063f18b811a1518b601387070efa1ddc50e84250c592e065e783eb07661f8c1db8b808843108453f8b830c4a2f3e3be8777004e23bc86a842514da18b6316866e97071f8c5e74b81874233e253fc027220e29063be8777004e06f452083da93271094337445582ca077a210c5e71a121f8c6858b930bd2115438183b30ef61ddc3b685d10b8e16fc5c086230e661cd43978621229e343453f811f155e0e8c2108d050a96121401480411706264c290851901fe11d488a84e50fcd2e063f18d0b0bd21c0c1d9877b0ef2171c2df83a3090a1a646868aaf0a962e0453683a107d618bc0e1915302de434c11f822f19b1454e3f18d0b039232628a7c7e31a161c143978d0d155e341462483a29d8f1de43bb8ec6a27f06340ba4ec78e4a0b2486447e38fc63b1c2e885bf227e01960328442a297171c2df847b0a9545265ff8d20a27f01b43be87771d814336135823f04712cd630985d896671de43bb8af5166a1c1c5994bfd80120e5a5f9d0cd0cf1298e0e181ba8fc72fcc3f18a630c2e3b1c0f4877d0ef2190c32283eb081a070c8108bfd037a00041ca4bf38fc6185c76381e90efa1de43218645081a070c5f95137881a0772892c3b70759448e03685d8a2370074001511794da0702888d1c70fcd443e28e8478a20f29b40df50fba252023a876c3dd0a9543a616f8230a1cf123c1cc4737840e202440c8823104a457c55d88130e6e1d62872c2df037d4336569884aa1871e4c3cf91d491e323c41b34a1d8e0a2872684cd09076e33c25fec38306fe0de41b88bfd076e45fa81fc0091d9140de30b840d07c9))))) (q (q (q (ReplayFast.packedGroup 6 0x22a66cc37706de0bda26cc4d9017130de00c8c3698bb11e426284c718b933561bb838103be330260fc5cf0b82174c2e4801f183d31de00090e697ef05340a5837706de2a9251ac2c901d51df651a814b029a008c00c8bf71982070c66a8c7701d60b243be4cd5804615145d44bf786fa0ddc1c0836f17ee15145f34cc182a205340214ca98046302a652c027003e308264dc151029a011264cc6f30d55321e013801917e931d6397862e946b009c5de477d86fa0ddc1c0836f0032007c2a28bf7184e1df43d3c1510296053403383dd008903f607e81250f661e9a1a8c35106a628d40534c6386261cfa62fc5cf0b82179426f4c538de6183a61bc01f17bd30b60ec816e83cb21c404b885883c307841ba81e498470ad40b64c0d8426116433d4665856613d4060866500e12ffe02783390251085e15b821702f606ba09ec2b30dd902d605a823d224e0d0c09e84d517fd02d61a380b5027a2ffe2cd848297f3148423b41d7880e0e820e8c1d703a20bfa5edc1cf03aa0bfa5e7c321100d2f363a28724977f099c0b647b18f621ac25d2c5e50bb12e4e30d843f07c92e462638474970f1214046407b833a177c1e4807b08d618325c1c19d0bbe05ac1e481cf0c1a2e06235807e96ff040c0754b7d881a07640234b7b869a169c09e4b718ade1d3a5b7c74f0d5d1c7e2cc871f0ed52d9628285010745086e334867304361a325a5c595070e13e427b83a296930e941f383a109fe165c2b5845d070d2bb62ca8aec968f0fc41ca4b45a2221cfa5a1c51d08ed2cf60b782bd02d52cee27b84de966715cc1c34b1f84c6290258ec16b063a05b258dc6d90dc22c5627d8700962714741ed4b0989a6120a582c3b7072d2bfe2a1848295db13e43f14ad9856e2b6205ac347016a168409f4ad9843a0c5c17f4ad5833a05aa55cc14d029e44b2557c01f00052a9617b80ea952305340a7808c951f0c8431d880707492a36322864706422a062bc874c94ff13dc53ec59d070d1b5e2f0875d0dad29e61a1859b01d204ea35cc3af0d7205da53bc27702ed29d630e83e694e70ed4367914094e313ec37f480f89ae11fa349c2c5101d0a8e19582a322f10ab615686930dd929b62028d3694d30c94320874e94c3089c0404a5d8c9e19542ec45fb8d1a1d3c2fd91189483042c0454a3595aa030250ec5090e01284e19085d90c321d3a4f3c54307cd279620c83a093a719fc2ed89a7069619a24d3c5db0cfe19b24d2c56d0ae612024cec049008a087c03f496d8b8604344b5c4a3124f024404682bf225122b633f8646914f186c20583e4807700ec5fc41ed807607b23a3c03b0e8d220601d8c52905b00ec643481f80762d923f1c03b103d175601d8a90870f00ec2ea42ff80760e1a17ec2fd06d20bfa1d5c4c5075502de0e480b68efb07a40dd477b87d61de621283e48eef1434566476d8fda281a39ac0d112ad005600a80028c4f186c2ec45f18be22a322ffc2df038117c65478705151500ee01d861b224517460c3816c8b9b073481045bf8b260cf48c743f9867a1d621c5c909012e22b21c1c8fd0132229a1bfc96913c6033c57e43798a8e03b21b8ca65124e033c4d141a791ee269c06989a0819b06fc313871080db09dc116403b819a2efc01d81e9132100ee01d806d0efa1ddc0d3866b0cde1864031805f07060de43f180cd03c6070c5df8027037e29041eb82c90a1a29b41f580f307160e9402283f9011208ea0d3c77d0eee264a01dc37106f20e0c3f180cd03be2efc2e885cd001e2e9401d83cb185a348c21788ef07d60fbc1d08cf4819b069c1bf80cd0b7e05aa066c37f0076069c066806d0efa1dec2f8860b0b7f05f44ce437f834e0dc61c1837103fe26720d3c0cd00da1df43bd800f0076069c0b585ff0b7e2df430441a780da1df43bd838306fe17c40d3860a8b7f003425d919d14ba17442e6877d00da1dec0b585ff0c1220b41e240cd80da1df43bd85d10b9a25b40b5816f12d6003c00685ff0c120f1406680610b7e12ec8ce876c8b7f17341bf912900da1dec3bb85bf0e6a1b6426f89a514ee29cc4618a61012e1adc62f473586fe0dc412b829a819b17444b585cd0efa01b43bd896d02d617fc30483c506fe0034894803b001e05bc3bb89d30cd619bc30c806300be1cd412b80cc8e6b17342df837f06e2137c15087350edb20b452e47358efa1dec3bc87770eda26944408a7714ea29cc53888c314c2050c19e859308b2084c27a82b32226025c39b873518c5274e61f8bbe92db01b43be877b07060dfc4b5800f0076069c3058bcc92d72efc0138b71133923ce0e4815e91370b7c88647ed961e033c4c5438b8fc60e2c69947838a460f62399c00902c11b7e28f84768c5b45b44054625891e0e5a2f8c7e30f06348a02bc01f00ad1326264847881c3007407045c78a8a0f9a278c9c91366026c458411f8e0a274a064c40707c90196254847e8077179c2e885cd00760324032811f07d625b20fdc42f0759047e3bb806d0efa19a430c866f03d207ec248811f186d124621791a683f71ddc036877d0cd2186433781e903f6047c66a838306fe0de41b88c0d092205d2032c06507ab10941d6411f804e445c1ec40c9807613c41ea80650bce1f8c3bd85d10b9a171c20e83c30c4a12ec0648cfd07de047c58e86b5233a34d2064c5d10b8e1f8c20e85cd0bce) (ReplayFast.packedGroup 6 0x2ffc0278ccf03e50b3e0a6815110ca0e042e98357131622ec4c482b309e21a344c382130ee6052c485832f05b605041268593059e2c42278c5c906ee32843a744ed8b820dbc38a83cd1a250d5e0a5814d12160cbc45d830706ae262415984f509da1cb427846ef822e0302276c771029a0544432814b12160b6c2e081410ba60e041b78d3109da1dac12685930dde179c346898704262c42377c14b029a242c2c9877102a221940a086ef130e084c22c8abb0f8a20cc39c86f08ddf052c0a6890b0b261dc40a8886502821d64424884d109e45b455d86f1040a1ce449a88130cb611344b844ed8ee205340a8886505b6052c0a086b309da179c37788271066457c55d8205042624d44c386590eaa0932276c6b305b634c43b8814d02a221942e7814b0282174c2e483810d1a34a44c382130bd217ac31086231576258448f837f1252213c41987550dda13b4156824d0d1e25e449c8843073612e411e86d309050d5e39683570a371c9c28d45f18d4a25e228dc2db17b10d5e39685c106de0d5c3b584f18c321ca21abc14b029a242c45d82db029e1b2c36489410172025c3ae8c6085032b1c3e8828085b717041b787030be21dac16d86cb0d920d5c171814b029e02e42e483770e061d3c0a88141029a174c1c089cb11162c3c4a888cd160e2b143b8856906260274274858d054e0cd462a872f18ae1bcc3468b0b042611643e243578e0617041b7876b0d6617241bb874f029605040a785150a42146c1ab88a90e6a1dc439880d11a6613c44e484e91016200c26647318296053447f893b129e025c15384e9099a20143d280c086af052c0a6873085b717c42e483770e061d3c0a5814d05b60d5c398c0d901a61c2448843578e0617041b7876b0d6605440a690dd06ae1cc469980d110c2116422689530cae252a398c8a909ea0acc2e483770e061d3c39a87710a3614540a88141029a174c1c08d351026179c418868d0dda1cc43e290d301a221841098952a1a705440a58869042627321abc5c906ee1c0c3a78735115217041b7876b0d66434c1ab50dd829605344e780d112a91cd60a5814d0e69434e0a8814d1a66034419c8861125a116432c89529a6705440a5886908b211344e68657138922a60a5814d029e22a406888b086af0d541a983570a3614540a58141029a174c1c084f51a6a204c2f3883110461a34376872f0cf22734068895285b71c0c2e0836f0be21dac35985c906ee1d3c0a8814b0282174c1c0814f1a661a3488382db1396222c58788cd161a2c2c3b88313056613d4109845921a61e9455d811501810b6e0a8814b02820b4c16d88bb019e2814503887321ba280a883c151028205340a789511316262443288af130e0b4c16d90dd8ee20acc27a821308b22aec869c833104a1bb439786789a671c0c2e0836f0be21dac35985c906ee1d3c2f382e31a653b1e4c480cf140934de0678569140d22ee0a5814d029e22ec06788ae9a6b1dcc15984f50c5a1bba699c151029605040a6814f1396222c5878951119a2c343b88569056613d4377882f10622b4c6068b0b0cae2c042c8844d102517c62e483770e061d3c0a8814b029a174c1c0814f049a1dbc69187051396222c5878951119a164c2b48d330426083c1028b0b145e17c434686030c0a196c5868af5160213d422b80511a5534ce0a689510b920ddc381874f161e15a4189814b1396164c19e814f119a0544445876f0282174c1c08d3306ce2aec427875b0d6634d4585868d1a6e2c343008af508ae13cc3e24d37829a25442e483770e061d3c58785690296272c2c9814f119a0544445876f028213d44098457089a03fa69ac141157620940a788cd02a2222c2e7837d08b230343e285e709ea1bfc5864d338296272c2c9833d029e23340a8888b0ede173c1be8141055e0a9c15982ab145e2b145868ab71a5e2c2c22c8d330dfe343435986d116061d6c58384e30f6934ce2f386070cf62bd441184f3102534be2e983810c061a32696c0710f2a1dfa617c097054e30bc0944d238296053438587070ed91c160a5814d0e0a1cd639a89d09a430ad41504d1985ce08ea348c01f178913b627686910dd934562b8810e9a2732843b54d0d85821a943804081843e0202258c503097112ae25584b1070d342e20283e69a13008c0014c4f804a313a682c325042a0772681c6150e5533fe1f3845b07d133f630a87450e5133e600c90ca951f076461684190c8e2a3c3244cf5890a02425a5c56d0746118c5a54cd984760ad411e4ca9880e0f8a260c61d09812b6619f816f15b205b253fc45b134a120c53f848098f712641d14c37893a134423e4a638c360fa23beca6d0b2e0f9a1eec50d0efa0f745318027186d31360ce860c986f00345358c4c97f7174c2e4841d1935298e65283dd82a2053453183dd008a2fec61b4c1fa1fa0e825fdca6307ba05340a88045001a298c212877d0762131c6544a6394c605440a68c1f0f1a2fea62ec75d2345307e00c8b9897f72ee430d83e507d63362531c1510296307c03381e90c3631740a68023003231ec5fd80eb19820b245314cf1859208ba60fc01f0c360f941f58151029a30dc3c68c1f18ba30ac66cc0011d9132a600c8be498bb1df428683cd18ba0f343be846f0b9e17040a5814f09b2007c66c800d195133660a6814b029e15240758cd90466)) (q (ReplayFast.packedGroup 6 0xabc8ea412381aa052c0a6811911fe15740a8886911520b6c2e7837d06ee172433a82130a361a3c3a887010dfa1cd42f385dd0fc2188431189c3034e065c4e385130296053447f831303ce00a409141e786ee174c2e4838103ce108c0b2839b0c19065e0a5814d11fe0ddc1c08697102a26bc01481e702a605944cb82af032d146e0a5814d11fe0ddc2e48c6313a21d443518513935e0aac8ea411981aa05341bb85c9029e146c3a881190126437208cc5c906ee146c3a781190e5618742eb87510d1e05440a680d501a22184302895308b2052c126876f0b0e22a42e982b309ea1cc428985e9128e197c0a680d501a218144a9858702960464126876f02a2218422c88a909ea0b6c0a08813109a0fe2289c1411a0e1bc4289862c8e631b8c0a8814d10c2254c22c81410ba617242f386090de220c4409865f8ab2155c4a490cf1299146e08c851a8c0b046416d85d307021a34278872717b104660a8814d01aa034443082db0296174c1c0811912a61a3432c8657125a019c0278ca11869046608c814d01aa034445482db0b9e17041be814b06de053c32f873121ba1b2c364893b0172025c630875d0c091cc60a8814d01a22184496804f08b2084c3ba85871152050427a873110261f943e488230f6607cc33d8bff0bd6025c0bb4731829a173c0a8814b06ee174c2e4855b0aae14444ab894d0e9e1d4427887150bb219840338c2b184e17a425283c3128d197e32f86630bb106f62db879900e104660a8814d01aa034443088a902960d5419e8119022a0ce419a824d125a24ec32c86cb12a6437422c866481ab052c0a680d513961cc458581bd059f0cf419c824d0cb22a2a0dec14d01aa25440a589cb0ba60e043988b0b0d1a13c43f683130ad2053c46681bd161a13d415982cf02a2222c16d81410f1609342c98759109a213c4098abb089a08143dacb010cb62a2a3c5c1511116052c4e581410cb2195c5458b01040a164422687c487f3164c1fc4731829e035446681bd161a13d415982cf029a25440a8888b0296272c0a0821308b21cc408e80f70f991cc60a788cd02a2222c0a589cb0ddf046408a8664823b047422c82130f8a0d9c07c87970dd61e2c08980c0823b084c08e4127842613d41598313024e047608e81171531049e189856908b2084c27a82b30f8a045409341bd859e03540a788cd029a25440a8888b0296272c16d85cf06fa05041bb85c90e6206f415782a7055628bc5628ab71a5e1b2c585824d08b2164c37787510dfa1a4c3f686b315ea15a427985be8ddf053c466814d12a2052c4e581410d1e1a943518b030fda158c2778b44859f03540a589cb05b605343ba876f0ee22e5c585824d0fda1c5432885d8837b03543d48731037a053c466814d12a20544445814b13960b6c2e7837d02820ddc2e4838106ce45e451587970dd61d548e387bd15ea1bbc51780c316060b3c3a887010fda179c30085690fc2065c585815308b2188c0398a670052079a377c0d50f521cc40de815111160b6c69786ef08b22c2a3d4c14b1396053419e8335049a1b2c5624731829a03544a8814b13960ddc2e4830b06262adc39887ec8ddf053c466814d12a2052c4e585cf02820d9c8bc86eb238e1d5457a8693059e2c0c2b184ef0dde1f123aac6eb06af13cc8ea42cf8d1e1a843f685690e7d06f60a8888b041e084c5178d2f1615035616d8151029605040a688bb01aa033c1828873037a16ac2da85af09de13a427984f513e627ec4ed8a0506ae1b2412684550e722aec107821313360b3c50147398b9e052c15782ab133626c4352869288ab173c1be814b109e21043ab86b30dfa1a3c35084548d93173c2e0837d06de1b24302435782960534195833113760b36365824c837b052c06a80cf02a221cc18288bb02820534166899b041e0abc1ab824d0e72280c3ba8459037a0cac4dd86cb140a17ac3e682af041e052c0a68377070200a401781a723aa079c3d081530f7e1ea20dec2af03791ce60a8814b10e6050432b865913d6019c4d6844d11460cb45c78d2c86af22ec15781510296033c439830502821dbc19881bc859b052c06a80cf02a221cc45d82db028205341bb85c9059a0d5c1a982a705660aac4dd8a05136234bc50184590d96093439486b30da227ec2c58757109a204c69b87318d461d42394c14b019e054443983050b9e0df43fd86ff076a34dc50385e70d1e1cfc41e8ad318191b2e2e785c106fa0dbc36586059a261bfa1abc2d701aa033c1668151029621cc16d8141029a0ddc2e48357040a084c4d68a030c9e0b3c32d865913b627ac126872b08ae163c3a787591a6e1ed222ac73f140d0d5e0a080d5019e0b341828a2b0f3e475445d42cf8ba60e04302868c859b052c3ba8773140634bc50240d5829a0ddc2e4814f06ae262c3a880d501271a8c3508092837b083c47840d58b920ddc0a6835713161d44347814b12160354197815110ca22ec2e9838113120acc27a84f10d1a261c1098459059e06f41818301059a24a449c8455123e17ac3788cdd105e09643ca81e7005201ca22ac377070211520dec14d02a2219422c821309ea0acc3b9868f02822aec5638367106620943d988370f2e1bc409e85eb0cf206f40a6815110ca052c485811b00e106f60a6815110ca084c0a5890b0e5224d40de8667039a25c4028878a8e53) (q (ReplayFast.packedGroup 6 0x3542e783770b921a3c08a8b0f0e9a029c15382b30cc629cc33d40a782a2222c0538a67041603dc0a788cd01de05041a885b50b5e13d43d1867b0c961ea41b3435182a2222c0538a67005e082c0a788cd06a216c43e6435182a2222c0a788cd014e299c01780f7157d04560a8888b014e299c017820b029e23340a589cb01de15a433c867b09ea0acc3f5811506a119e634781511116029c533820b024e2c2c3b880f7029e233407785cf06fa050438087a9102218045178af5055e1d541b340a78d1e03dc0a8888b029e23340a589cb01de03542e7837d06161bc43b885690ace0d841078213145e2c2c408863f0cf62bf427a84530062029c41087ab022e1e7c060456786161bc40a8888b0296272c06a8127161618fc57e84530062159c3ca806f009e01443da456782a2222c06a830b0de2049c585863f15fa03dc3d68100824f15a43b880f702a2222c0a788cd0296272c07780d50c3e173c1be8141029a049c22c867b0e021ea42f389f910462094569879715761cc41538a2f0cc61a4c3658af5049a13cc2c9880c861703dc0a8888b01aa18f43208b0b15fa00c42b3830b0f5a029a185c1511116116410980d50c3e2b4c33c40f781de03541ac835b061e03dc185831314ce2adc587863d161605444458459029e233406a861f0b9e01cc3e6879709de13d44118b030cf619f42f38d0c8f831d0c229911086bb084c22c835c8f7f05340a8886512a203bc06a820b042624a431e876c8f3317041b786050ed51c5631d870487f7114c01887e70fe60fea049c0ef0f7a035467e868f0c3e052c0a6814f0e2a0934049814b029a23fc19e85870e6a1c142ad87990e751ef606a8cfd0d1e03bc30f814b029a034c06c8715049a1c2c2c283310f162444183873d0f3320d48af87588f17053c0a680928497052c0a680ef01aa33f438a824d12160cbc45d868f02820b4c69182e10d4624e4155917922b6092a3b6c14b029a261c0678a028e7f18143934731855e01cc07b8aba8e4f173c1be86ff0cfe035238ac5c106de1dac3638b348cf703bc33d8b0c8de303bc0a5814d0ed91ae619887568cf7052c0a68ec68cc703bc0a5814d158a26cc068893a8cbf0f9c1f583988c5b184c33f85db0cd5188e3098c3a8c4310fc53146058c2644822fdc2130cf117ae109845915d5144e27a8c4489db08f42ec84830522317a196c2df003206fa16dc617081a0f9a156c23b100e1202091c4a50901035606a80ef829605340778ba8823f1bcc305411982321c243838a088233047c4e540d58b9e0df40a8814b028205341bb85c9029e0b6c06a811901b2034c452885d024624343ba821308b20cb4156824d145a0cc43a787591222211c425915f0ab60c1c8e38ad30fca1cfc33d84f50d1e179c380890e855b0cb40a680d5023203640a8814b01a62174091890d08b21dd40a083770b9213c428982ad181a208c409855b09da2442156c0d50232036406984f1065a05340a8814b10ba048c486845904261dd40a788a505b6173c1be814106ee17241c085e70bf61acc3ae874f1a6224442ad83070c461f9c4058813034e471c8b6873f0d1e1c0448782b30bd60ab41b388f511f60cac0b2884311fa0a4c0d445fb8a2617041b791190ed5144e0a68151029621742e7837d0bb6178c2f086630cc21bfc47c8067120a243c0298c33185630542f485eb0d7113c60a6814b029e229427484f512121b2448744ed8e9e1c542ec432d829a035408c80d301b2052c2c189050b0a09342e48661065a0c1c1808911142623ea196c11901aa0364069814b029a16141268583120a199c47c832d029e22942c089090d92243c15985ab02a22174091890d04261dd40f3c14111e1048e06a811901a603640a5814d024616142c1824d0cae2412091c0d50232036406981e70246052c0a685d307021a342788911060e156c3b882db0b9e0df40a088130b6e20fc3d2873f0d1e13b448786fd17b21d7439344ed8296053c0a688a5056647520f3c14b029e053445284f309ea24040f3890e824704640a580d501b2034c0a685d307021a342788911060e1dc40a8885d029e229416d81410b5a113422b89051202195c32d81e7049a23e44878331040a0acc588411981aa0b6c0a8814b028205341bb85d30b920e04454811911fe21a4276812321ba0acc28985ad08b2113422b89cd138a270432b865b0bf609344d48735067608141898b108a27052c08c80d51152053447f812321ba0acc27a84ed0aba0504289824d0b0a149628d85b68a27052c08c84ed01aa22a409190dd09ea053447f855d0282144c2db82b30a371e948ea451381aa052c08c8583138a197433085d8861b18742ec412389da052c08c80d5029a144c18681230b0216144e486c9049913b60a5811905b605342e983810eea1dbc3b88b97139a09344e884ed0d190c360a58119029a23fc06a88a90b9e0df427784e909e6271c4e489c10d9209340f390d30a36149437f87011a1a1b4435089af13661cd418682ab066e205a292c1e721a6052c4e6851302a221a42f380730f2e208c33d451b82960544434814d11fe174c2e48029006214944e141e78ba60e040f345138296054443485d30702116422b89cd1382079e300868c824703540a5814d023223fc2ae88a90282204c3f385b7107e1f0488a87a5024627346978997032f) (ReplayFast.packedGroup 6 0xdf40a8814d014e254443280cf041e084c48f876d01ee19ec30181018c0a1bfa07bc0d5014e033c077814d12a2054443282130eda082c4948633041e247c102893506c2052c485814f115e0df41b784f501ee030404a8097013225044bf817b0daa0a8207bc0a7019e1efc378814d02a22194105892901aa03bc4a882130eda18fc4b4856508a60d6c1b2814b1216187c0a0879d0f3e471c40587410b2204044b840bf8226046c05f40cf82960534053890b029e22bc0a8886512a203bc07b80cf0226013c028893512e2199c08b8359060224e408e867b09ea03040a680a7019e052c485815110ca013c49a805112e2199c4a880ef049a049c08d832f0f35045e0a5814d01de029c07b80cf12160544432804f126a01444b88667049a1dbc093811b02262544197814f115e173c1be8141022e19ec08c8ac71456457c3cf875701821acc27786fd0d4225e2093c14d014e052c48580cf01de044c07b8951065e053c45780d502820ddc2e4870305a61d343cc824d0ede092c33d811789ea0acc54c40cf81ee033c0a680a712a203bc0a5890b065e053c457815110ca03540a083770b92045c38182d30e9a1e64126876f0496049a08bc0f7019e053405389510296242c197815110ca03542e7837d028201c43cb8117059e19ec37e81190ff633f449c8b9706020d9a167c14d02a2029c43280cf00e21e5c07b89510296242c197814f115e03542e785c106fa05041b78773056619941b38095012e0264181894112fe24a414f82a109ba18dc2764117829a05440538865019e01c43c7915f0f2e25440a5890b065e053c45780ef0d660b3c33d8665012e026408b894112fe1d5c369824c859f03dc0a680a712a2052c485832f01aa050408c82cf06ce0c0c1808929127218dc0f3811c859f053407780d502961dbc5cb824d0c2a079e36385d88233053c0a680a7115e0a9c155894112721b2c08e40f7819e0534053895101de052c485832f02a2219407b85a90232079c12682cf00e21e3c182915f08410c1608c814d014e254437883070ee2052c485832f029e22bc06a861f0b9e0df40a087910f2e471c1b3873d05661a3c37e867a859f029c0a6814b12160544432805112e2013c49a80ef03ce093408c80cf12a2035430f865b07f22fcc3b641e7829a052c053890b02a22194167897103ce013c333893483cf029c0a686f101ee052c2d48951060e1dc4067890b065e053c457815110ca05040f342cf829a029c37880f7029616a44a883070ee2033c485832f029e22bc0a88865028201440f3cc2f12821b2c093c67b056634b208cc14d014e254417180ee81ef053405389510de20c1c3b880cf0296242c197814f115e054443280ef028203dc383824d020225c40288591185e144c4a086cb0cf5040638185c106de052c0a680ef0de2029c4a88707049a1dac2f0865d0bb103de0a680a712a20c1c3b880cf0296242c197814f115e03bc06a861f0b9e0df40a08741106a20fc420915f15760a9c15982ab128219ec49c86cb049a164c3ab88130d6613bc2f886fc819f053405389510296054443280ef01aa114c22c844d06fe1db44b8863101f1029e07780a70202033c16b80f6819f05440a580ef014e033c43980d5029a1dd43b8876d140e18ec31e89e3009600c45c6410182a2052c07780a7019e21cc1028213135a1db432c8151029603bc05380cf10e6084c3b680d5029a082c0d3863f13c618f469b86f1060a187c08c87e1107e192c08040f7829603bc05380cf060a22ec0a0814d06ee172407b85ab0b5e13a427784f509e627ec4f9867b13b61b2439c824d157611543818d230d421d3207bc14b01de029c06788bb01aa187c0a680f7054e0acc15589bb0cf626c4365824d023a1bc469b8d230fc220fc41a915f024e162c4fd86d10e4e1ca43b6412782a2052c07780a7019e21cc0a0881308b21d5c3b686b30e4d047606a83770b921a8c08acd030e9903de07780a7060a079c45d40a781de03540a8814b028205340a789cb119a222c07b8115024e19ec3b984f5059e33f43cc824d067a04745858613014e2c0407cc6530bb1029e0a080ef0296272c0a8888b029e2334093867b0ee613d408a80f7029a03541678cfd0f32093419e811d1616164c053861f089a014407c820b14ce18f43788569102620fc3a140f98efe1f143ca80f900dd0b3e0a788cd024e19ec27a8773022a03dc0a8888b0296272c0778141059e2c2c10984590dde0472167c14b139603bc0a682cf024e19ec3b98115014e03dc0a8888b01aa187c0a0814d06162aec2b3884114ce00bc600804b0c761bc41a8c5690e850c2e0a788cd024e19ec27a8773014e03dc0a8888b0296272c07780d50c3e05040a6820b040a299c545830b0c7e19643788afd049a15a43a184530b264442093c0a717a203bc3d48115014e03dc0a8888b029e23340a589cb01aa187c0a0814d19fa1e64126876f024e2c2c109811d157616bc277884116061d0c3508b0e824f1cfc06a4115814e03dc0a8888b029e23340a589cb01de035430f8141029a0d8c15382b30556198c33d8ab70d9609342c981150d461a943788b030ad213bc3a18671107e00bc018881314ce0dfc22c863f161504560a788cd056619ec1538663055e28bc1b080d50b9e0df41bb85c9102229cc585874d024e1bc2053c14f119a)))) (q (q (ReplayFast.packedGroup 6 0xc0c1058aba819f024c07780a7005a034c0a5814f029a036445282b309ea054442e877301aa187c0a083070e822aec41f82130416204c48681a708a618fc4814073812603bc053802d01a6052c0a7814d01b2229415984f502a221743b980d50c3e05043858585066201cc488855b060e1d0441f884110262aec22984590416240c486863f034d01ce0168331014e024c07780d30296053c0a680d9114a0acc0a8885d0ee6035430f85cf0282174c03985590aae240c483863b0c8224340d38303017f0d742f385e922862402039c0d501de029c01680d301b202f419885850e161d4c049814b029e053445282b309ea1dcc1be814106ee0dbc3f285b722be1e943ab86b30d6e1ad447e8909017e030404a8072817f052c0a7814d114a173c2e084dd012a030205ec14d02a2052c42e845308b2240c31d890c80e70a7c68182ac805b024c3b980a701de03540a8814b0282053445484f5056600b467e807301a215744348799049a161406d80a70296053407780d5005a33f403980d10f3209342c2815110d215743478093115213d43b9861f028202f422983fb10260f4441880ff027902f605380ef00e603440a5814d01aa00b467e8799049a16140a888690aba024c45482b309ea1dcc4e18101029605444348141019e2732039c14b029a03bc06a802d19fa1e6412680a711fe161c0a888610d1e024c45482b309ea1dcc30f814100e602f44a980bf06b6082c492863f0c7a25243e08734817f05340a088a902a221840a588ff0b0e02f44a9833d017e114c08a8715129102f61098459017d01ce07780d5005a33f405385150a221e2468f402d812603bc05388a9056613d43b980d502a205040a680bd0b0e034443080f712a6084c22c802d124a02fc2ad85590e6a19044a4402d81de029c05e80d1029a054443080f712a6116410980d7012622a415984f5022e044c06087a10f2a01cc0168002822f05440a6886108b2084c3d740f7814e03bc05e80d10b0e024c45484f50ee603540a0811701ee16dc3d288a9056613d48ea40f7814e03bc05e80d1029a0544430809311520acc3b980d50296114c2268949129618fc49286570416093419e80f70229045e0a6855b0ab21cd431d8948817f02fc0de411582a20534430861f028216c422989490c7e18ec4958735157621043a041018c7e069c187802f157d02f60a5815110d203bc06a814d017a434c1058205034e26a431f89c308a6196408040bd814e052c0a688ff0aba0544434809301de22a4159877301aa187c0a080bd049a03dc080845308b211344e189cd138a18fc31d865b034e1cd44d4830f0e820cec676410181de029c0a5814d049a03dc2c288ff0aba024c45484f50ee6035430f814106ee1724409883f0fc2045439a40f786ee1724381874d0e09036e22b8524817b029c0a5814d11fe157404980ef11520acc27a8773017a05046998524819f116429240bd829603bc05388a90126035430f85ad0b06271432b89cd0296054443482b309ea17ec28d88248127029c07780d50c3e173c1be8151029605040a6814f012603442ae80d310d222c44e780cf01b61a4c38088111382179c05e89cd09e61dd44fc88230eaa204c1538585059a198a06dc0a701de024c068814b01a6273c2ae80d50c3e05343478cfd0f321e2c12687350b0a1c141898743106a457c06d83550eb1036e347809301de029c06980d10296273c3c587350626157406a861f0e8620f4569883522be053467e8799049a1c142c280cf02a221a42e7837d01b60d4c3ab86b30dfe179c30180bd0cfa273206dc68f012603bc05380d301a2052c4e7878b0e6a0c4c2ae80d50c3e1d0c41f80cf0296053c45885cf06fa1d544e086070201033e05380ef012603440a580d3139e03540a68997019e33f43cc878b049a1c145ec40cf81de029c04980d3029603440a88869041e273c06a861f0b9e0df40a686fd0e02177405e80cf00e600bc01881a7138618e42ec40cf82960544434837d0b9e1c0405e85e7029e22c410782af0f261e5c3cf88230cfa27343008357138102f622c8457139a18044e04093814e03bc06a861f0b9e0df40a8814d022e024c38080cf01b622a443080bd01ee116422b89530c02251a07bc151029a218448a820f01ee01c205ec151029a218448a82af029623fc1be85cf0e02179c30f81130cfe254c4fc88230dd602f207bc151029a218448a820f055e0df42e787010bce1e4c3cb879f104619f44a9860106ae251a06dc37d0b9e029c04987010bce03dc35980ef01aa052c0a680d9023223d406d867f12190476861807081b7052c0a7814d01de029c06c88a502a2217406a861f13f22064411915f01b613c4126870b0d71036e3758196819f03bc053811706fa173c04987010bce035430f80cf0d26036c0a8814b02820534454886111fe254c4a385870eea084c22c89f909e6208c3cb87ef102601cc1de85590aae001c1cc40db86fa173c05380930e02179c07780d50c3e05440a5814d029e036c06c885d114a2434480821308b227e427988230f2e1fbc03983bd0237001c0014119814e03bc0a5814d0b0a160412686c91211045e0a5814d21ba036448740f7814e173c1be80930df9033e05385cf06fa0534067895501262042067c0a701de173c1be814b029a036448787bd1021029e07780d50b9e) (ReplayFast.packedGroup 6 0x193e0ce85df0c9e0612230c6af0d52141416086fe80bf0114230805f1339249633f891f8c8e190c19285750e99159630c8564922b15ac27b8595070d23ee47d83a2921f2d6c356490d80360fc41ec490b88d2190a480c34305ed1c3628e870c91ff0bdc1a180ec91f70e94576848091f30e8c1d084f7166523d616488728fc31f8440848f180c603ca466c1030cb10ab63ba82ac9177001c5a342a78ede0a9a1dec61d077922c65a583a484971dc412541bd8c2e06f221ac61b08691cde3b88736915f0b2407948a9857e09a2451c2c9152d13b605084ed0459222e081808a90e715242144869885e2b0a432cc6d02dd218610e832503c5212e18b82f490831d14391483788460f8a3dac2770f6920ce16e822e90631f8468440a384ee131c23c80a3150d13b611f84ec905f143453148218e8a455a40bc67f0c111ef61d687bd02e920561b682f48eb318743ac46c98c3a1b22408c277000608c4406c1b902f1028e06c80a290171b8c3074807898a0ebc1c78474900b2c5c0e5816c900705b40b7819b17b51fee21f81268fc3131c3f084748fe7186c89047ef8c2e0f323f6c6f30d511dfe117877f0e211f861c786708f9b184c32447c98a3e00943d4c4770f520f623e3c1d914651f06111807e8f7f19fc30647bd830e346a3dacc6d18591ebe16e8a868f5b1d1435747ab84f228fa3d4c39100051e9600c8e108f4715bc32146b7847e1adc35647a185be43223cfc72d0c910be628e90f2859f0dbc2e4837705f20b3a3cdc2e322191e6608980a28eb7001c00b44978eb604a424b884e8f271bcc3564109821226723c8c6f302de1ab406ac0d50d551e3e16983870a660f8a3c5c2df1f3117462e881768f0f09dc6014781858229c23bfc72d047e1aba20dc46b0089104e209841a8efb152416d477986da077a3b6c1f1227d1d662a483e68eab0c94392474380122aba3a0c34302750f4e263800315860f4c23c473f8b7604fa39ec4c70fad1ce62178c4e8e6b009c1f783d9182e11c419741b7836e08ba36fc48f0dbd1cc600c80231c711b2e08986ca8e53001438347278eba1caa38fc40309811c560c681948e17001c383c01900051c161fb83988de3090c3e342e18a420b8456646ef8f4a210236ac48f1609005e00b80028da7345c0bb46d1835e059a365c4cb01451b262a483e88d730fac3bc83ac8d6f1b8c2fb46b585c6259a351c1c90b691a867d582dd20a51a4e242839e86cf1e1c1b3445388a62b0a33ec3b71b4d0e7e87e839e80d30fac034467b85261b7233cc0231b1901a60e18069008d19c626383ae8ccf0bfc8be85cf09b5106e20d83868ccb06346b246638206023232ec4b91521196e2e28573133919660218b6b0091195e18e81de8c830b04380463d857e13f4894463b81ea037a31bc3b71ac918ce0fa81848b5b0c5411e431f863e0c742d68375063e0c7403f80428c630f5481b45fb852606122f8c01117223a7a2f5c72f05c61c422f4c72f0d3d16fe0c681608b6f106c086c10d009116d601182dd037d0d861f783608b6310744ce45ad8092119c02145a9867e0bfa169c40105a511ce37284728b0f34246ab4585830619ca2b3c3e919fe29f22b2c75d0e451576251810d0121156e0a7814d0115155e26783868aab1a1423186108aa703ac2a8452583b6074c17f451b80223a5a28ac2930471144e2b5857307cd1446012800289eb091462144f189a2127423f44ed8176023a274c0ad011d10d621a840107c911561d88453884a2b3c1f44421876e327a205c6bd19990fee1db8bac877b150c08b8a7f07d10dfe2478628836b0634004913f0006057e0da815e86c3147c01283d880db0914036435d8ea61c4a1adc48508fe0d6625d8bb486af143486a4355804e0d4e00480028677131c5da432f87de0e641c9800115920e9c60b430f87d62cb2185cecf07de3b52183c3b717f90c1616f90e085af002468442d388160e1a167c54f00590b36263850e856711dc653850d07d60f9a0f7c02103dd09d60118274855b05242f542a7828616fa03dcb8300f50a8e18082a2849b2d241f2424b862619c2069c5db01a5081615b8c22837b10143be41ad8c3244820d5c7710f01069e22c85fa823f177408f41978c2e342a0bdc1ad06f606aa0a0c61918b904f61e08c7a824f184c4d341198c26274a08bc61d13cd04562b487e08203140468640ff8a0a1a4a07bc2c7143903be2368a6081b70d1438f40d78af229a206ac3250aea1d3a069c67f0c1503462aa85b90aa5033e26583ae817f0a5411c40bd8ade1d32053c21503fd024e0ec816a80e7175c1fe83a108ba0f92016c14b029a03bc039824d014e00b406c80d301aa02f40498583120a19848a08798817b1c0c3cc409381de00b416b814b029a03bc04980a7005a034c0a780d9114a0acc27a815110ba1dcc06a861f0b9e05042e980cf01a2069c18180bd0ab615642ab89111206241c31d80bf121902f6420861f029605040a685b70e8202f448840d1829a05440a5885d028203442db845308b2240c31f890c81a3052c0a680d6819f024c07780a7005a034c0a5814f029a036445282b302a221743b980d5028203440d380cf01af156c2ac89110c82240a067c0ef029a052c053802d01b20504049877301a6054442e814f114a0acc06881a709ea035430f80cf122218f42f5890c81a3)) (q (ReplayFast.packedGroup 6 0x9f466086c11895156e14e89ad053a24bc61c855b047e2ae44198c46925f0a742ad892f059226ec58b8c4693770a7444283dd157226ec61e49e7829605344f380ec935b30f4002855b047e26b40b149bb8296053407582c90d4d00560028014935b0a740e38c3c8e97001c3a54905884a2862391c54511091b063c6804e81c30a746388c1d01c2312a26cc01b0d8113060c6815c853b0044260829d009e136401682c919822fac886800d17bd1306006829d0052321c26084d9005a0b2439186a7181d1c8e2608011053a00a464384d9005a0b24353910d19151a9e0e381be898313640a5814d01da1364482802c853b0a7455c84d9005a0dbc1bb814b029a03b417d861d07ce30ec1f584c1032e26b45dc44c189b200b41b783770296053414e80ed05f618741f389bb1982173c2e9800d07d230ec1e580110b92108c502866107461c8c26086a7047209ac50189f31829280e14e84d9005a0dbc1bb814b029a03b417d861d0ba60fa450286610e4617241f389bb1982108c2e78c3b07960e8c26086a7047209ac0088a02940b1364016836f06ee052c0a680ed061a0bea501ca3f176527ae50d8a4700aa267a26cc00d053a00444f584d9176615141b783770a860bec11e826b13e527e61358a3e89b327ac0a785cf0b82052c4fc826b0fe613624fdc6231c9527e64f98011176527ce51f8b9e93d70a742e0814b029a17244f5854d2342152a4f5cbbd001a27ac1ee850d21fd27ae027850d0e4230744f5890d17bd27ae0a8814d21ae012a4f3c5450a920b3a4f1c14d029e3124046429d853a2eda13eccc104fa326a4edc78d138b013c66049c386ee0dbc2a1802d13960bd214ec9c3053a052c0a6814f138a09ac636855a938f013c02549c5938a02e24e1c22906ee0dbc016888505e91c860a6814f094e0232333c40507410a7611485cf0b82052c0a7829d035a08a4167429d89b20df41b780110539197628680ec8c9b1c842ec46098b9e172432e42cf97ee170416745538bc21b64326860885370fd41ec404f809e270c0d68ab90aa5013e027800f053517be2a580ec8537271c14d44438bc62cd214dc04f00222e7c14d842f17790a860ce85df03090a6e2e085d30886173c26f836f06fa0a7c5db8ba3150a2f52027c04f001a070c15089c71962154c14d85b518d10a6e6208cb106fa0dbc14d814b029a0ddc1c089cb0cce4474668827b146a08c2150cbbd0542052c0a680eb0592274a150cbbd0b9e17041be85d307020dbc4e486190bb2176c2f081af07961bfc15084df13a60b2411e89db0bde30e416e8c468bdf132c13f8a2315962b942f78bc893b7339c16e8c8293a7070c4ac404f838632940278c21178a32f2027c9c306de029c2e085d30886013c0e18959059224bc60582dd1572306a497c14b029a03aa482c37706de0f7a442c14b029a03b2027c42f110a23bc02781c307d6326c018869117d5013e0a5814d125e013c482488582a222140f888ef07d6326c5f583f1183e32da4e4c5c106ee17241b789c8939f0b244ac49cd84f643a24e5c14b029a0ddc1b783791549272617d85510059271e55c89c28aa717040a5814d06ee17241b782f70aa600b24e1c9c307020ddc64d81dc938b11ec04649c38c720e041bb81df03ba10645dc49bb86ee0e0489b81de936708ac0bc49ad975e40fc5e4489585ba038231cc3eb04fa18e47cb8b988f4f1b9444a4639935a09f41c483770702078c31c863f135e07743d385cf06fa174c2ec85dd078a31424d7c38106ee26a60ee8bbf0f4f05942ad43df95720bd213ec3eb038626a40ec838917f60f7c13e89b3029a053c55c855b011a26bc133847b0a8626ec3d381e92242270c6728ce118ea33aa4e1cbb310562f524ddc37d02960dbc0a780130172448414e49b3871226c62e7814d0b92053c2ad808d04ce12e213ec9a9071207645fd83df04f926b61db8bc887bf173c2e0814b06ee174c1b783df0c3a26b24d4c9a906ee0e040ef840d177926be2e785c102960ddc2e9836f005a220417a49ad805a220417d49a983860fac4d483cf194a06fc1648bd7005926a60e181510296263403381e9187d2636212898c934f031c257808c933712b42598386932f0b144c5c21d035d26261a282fa849f066c127816c930f14045ad40f781ee1c04280808e927312dc356474b87e20e622fdc343127116b614985ad0a290ed628283b48aeb17942fd452d8e961d442968575090125fe0bf816684b325fc28a810104b22c5423f497f8dfe29c44bcc50108fd12863a58b7109421d3a4b8c4fd0a0611fa320d0c50dc213ec320468d8c0a1a324b4c2e305be3dea4b3c3210e99086610c866e92c3175c3214957864607724aac33f054124b601e892c92a7087469245a98466120404480f089431284240410d99820e1c169810c856b0ad42d449518c261a0c546494f8e8a185467e87250b3215ac2a64577898a09e46048bac85130a241288238821f022c0478577021d25360e88a7a833f07d40cf81849297252c7c58f810a3a3dfa4a5d15d0a4614847fb480f901e135c14a80bf010e02e2370c2930bca1b824a4c23d1a4208ea143c28704a208d24a3c6730cde25062ed868c927703ac49cc347047924d60408066909f40bc397902a8afb15f408747d58faa213a496c57b021d24ae12c823915b208ea494c19d02d9) (q (ReplayFast.packedGroup 6 0x20242ec46700551aee35d875686131dd418440fd8b1a027407e46af8d5e03fa429c70102f606bc10e8a328e230c541a0804e8d2f08bc23b86970e2120ce33f8ec0812f29b40cb80970ccd20b60e688390e131c240df481f88ba0f2a401c09707cd1f8e30d87bf880e052a3cfc4990a0e0e8a3c7c0071a7d1d6e2ed87be8e8f141422e80808e4f11ec3574723876e370a390c67d1b411b066e183b71b9119761be83a28c730b747c545318a620f9a304c5830bab111c1e884328ba7071c72e45cf838e072471e45c9894e0e1a2d4c547235216a434a44d7901e135c01b80e909051706076831905ed159e01380191cad156e2cd85a10905155e6c78de51b461a8c6e245258c321c9a26ec59d0742116c1c044ab894a0e1a087c373057a043a209cfb505be3e721efc3b707250f7601083bd885e2c4a1c3c38708fd0e2e21a85310101005e00b892a870f005c47d4381802e23e21bec01713350dde00b856686e3005c48a436f802e253215ac01705690bfe00b880285a7005c20942cf802e1e3a14fc01707790a7600b82d284fb005c292424d802e12aa0f2c01717b5074600b81d082a3005c576414f802e22c20a6c01715b1052e00b824c8077005c01d4117802e1d1a086c0171059038600b881e81bf005c3f14097802e1752040c017070d013e00b82fe8097005c1f48cff090610ec2ab4037852a08f2015c03f0101005e01583dd110a005c0a6815100961e3401b404b938a00de0158023006d00c663383ae805700ac001402d880a185c321402b802e05340a889db006200b45cc80170ab60a742e785c106fa05440a5814d06de053c3908ab9012e0a7c26e804b009e02641c1802b10a5025e55c80170e4206b4167404f82a2053449f802b110d012e2ad8151029605340a7809d071600ac0f2402d802e2e643908bc30ab60a742e785c1098e136c0164031975e00145cc402f890a2e42016c15102960534438802b1211005e0178017005a18e42e785c10ba61724018810d084500c60178017081a00b40188007173100c6016801707d600c201bc01917cd00be00b802d0b92174c13e841e805b005c2e985c9009600dc001802f0a1a00b41bb836f012e2fc43ad804e812f005c2068cd5012e2ae466b4097805e1434016837706de08a4027c9e705e900de011803718e1012e4e2841e806f1974017403387d2440c241402f802e00bc5f88cc1009e103467b81c313c633cc1f5814d029e02342548cfb18ea34044e18ab919a900be01789e319e617242e980170052107c21186170a862bfc25d89df07d100be2e485d3002e00a420f89e319e61c8c360883301c10076254825b0d5d005e00b88f7012e00cc3ac802f06ee0e041b78029003a143401683df03b9007600b801d19ae005c01b809700661d6463882dd01c1007600b8037183a025c019875918e200744334037972600ca017c017012e00cc3ac8c710ab600bc0898b93183900ce019801702a20534027804b17e21d6c67780370a2231c2017c01702a20534025802f17e100de04b8033029605348d04033809e005c08b8bf119ae33bc0a8814b029a0ddc1b78033006e31c417a82dd10fe0dc201bc01719de045c5f88033003600dc67d88c1000500de04b868f0c12151c5a7802c8067005c04b81cd19ee208401989cb0c1100ce00d8cd706ee0dbc63882f505ba00b428683d9006e037a00bc017000e00cc5cc811782a205344e34033802e001c0a8814d0f3e025c4e18017000e002464d89b117d1005e04b80330eb2156c1be837707020dbc00b8a75022e14345358c78802f005c04b803319361d646848be6806705440a6804f0096321c0014031829a053c5c38398805f00c40a8814b029a00cc481802f10d900ce0a8814b029a00dc019885c8c9314741ec40978c92025c47bcc9b17e1025e32480970032219e3ad800289931474264403182a2052c0a689a311ee00c4433475b800a1d6a419c01902a2052c4d081c08c931c2c3248097029605344198aaf04fa2f7c49789a903820f7401180ed17cd26a60a8814b134307a421f8066925f05440a589c917ea321c442850d038207a48828066906705440a6879f801201143cf465d8296053432e479f95722fa23adcab91925192604b82c9029605340758c9b1572192436080090eb61c1c5f3475b85c61ca460246c198e20b8c680464999560b8c632409786ee0dbc17b814b029a03ac41989c90f3e17241bb80970e9a0dbc17b802d0a1a1d6c67d8c711a021b045668cf70c2e1924474c1c30b691d6e3ad8ba88f3f0ddc1b782f7005a0f7466b811b0f3d025e1bb836f05ee052c0a680eb012d230600380051466324a04bc097106720cc5f3827d18e120ce0a8814d10660114602483382a2053435a81c300962e623cfccd704fa2fba04bc37706de0bdc01683dd012e046c66b4097939200b428686c1012e31c4642879f0e5a1c423cfc02d07ba436c4198c7f0c2e192204bc6c1139200b428688c11a0223a404b87110c2e1e7a474c029135d23064e486c100520ddc1c088c10c2e26a4360802d0a1a05440a686490e5a1c4449781c711d124be5198caa918300a41bb838103c620cc2da81c71466328a419c3f7039a299204bc55b0296053c67b81cd0462268404b88c08d830b7416f8c848d271a4c23b435786ae03b22adc29d0ab62f9414e8151029a) (ReplayFast.packedGroup 6 0x282415081c3047e44bc6b289c501ea2ed46ab809d01b904e60078183000204e46b682df045e06fc11f81c3185a27146b38d570a46434209cc00f000206046b390d10a1a120c30c84bb228a2ed46b24113801e358a07bc00f1ab9012e03d81830fb203dc2c2804b047e044c09c8dc5053e0b6c6e88dcb0e5e1a7c242838f0d7a11f209cc8950272372244ac42f0306000456a81d91592372a089c18301ee1614025809512da01ec000850d022643fc6e241138d1e0a7c4b38112827310bc89241139ba2013404a85370a8a04e46c582fd02260b8c4e8872f02fa372a025c0f70306161404a896d185a24a46e58dc9135a37145da84bb0996373c025843508fe14dc4d0458584ae25fa09ac11313a103de07b8135125201ec0c180011376288c1db80cf11b22ed46f484bb09060eb428684250b0a22546f545858bca18643ae85852239288e00088d91bc526ee14f89bb1bfa0b7c8748acd04f614340258dfa937702544b68bb5097626ea4e4c2751b3126ee23f8483093a14dc21a8080912b0b7c56640f7826a24a40c18c2d00f61a3c0008df7076e033c70085e503f6379414f8e0313920b7c1358bb5038212ec0f486dd141203da09ac183009a240c09a89c51376022423f84810976143444a4181812606048a04895976a22546c94a1d8b2a15424e4d0e91c05271608189bb8cb206640b541359206097404a8183038607640f28a1b138a04d46fe8e03000223645da8deb09762b0209ac10306f2330c09a89ba938b286c00089c50b6a366c46c829f1b1d240e12e818315aa070c0e781e5143623a448149c58b6a3652481c5b51942366a474c25d02060d241508873867e0d1c07543498e220d2407547d9830621cc6e387d9047e01340c188e91bde076404981990cb2040c13a8d9091d3000446c8de1139208ba3ecc8731b8e00046168def11b237844e487d890e7095c28a89291be637b409bc4cb176901ee0c1813700f628cc1338b7510e600446bd88e9002e371a474c09511d23644081912e90e701ec1338929030628cc0ec8b75120600448978103002e21cc4e28dcb135a2eb46e287f31b9d27164e28a1384ea35ba4e2c4c7106227065da8d9290e70edc4e288311af901ee03d89291bf204dc6f8833b0022360203dc1371be2240c02681830002097412b8dcd002236044188d9702060cec6fc8ad500f6070c0e7804514360fac70280e1085221cc28683d91bcd240e09b8903001e35a217fc2ff130f098c02749039206060a344cd630d123552481cb7504ce0044007912f1aaa358c08186899062355a09bc011001e04dc12c8d68826f060c09b8689185a25fc48184a90d59240e6ff8dcd0fe226b44818e0492ff093c8988239067e07944bf47f185be1f62344c1830022097413382571b9a1fc46fc8689011212144c3804907d60f7a4c3c0010386076450d8dff1c0a2364481c29f1bcd1fc656a81c31942286c70246899b021a2404687a792e244a2380c27b04591a260008700826f003c0088183000221fc09b825704ce37346c08689011a1c0607a81031b2e044c16e80dc8d13099c12e849d02021bf456a819d078f177c34481e503f2061209bc87f163e0e244948987011e022c1e384a90206365c6c087011bf2044c1b5824f076e04dc6e682f505ba27020c1c0070022284c0c18d4f04b3099c25486ad10fe023a0c1c007001e34e40088a13143a352c1db8389078e288c6a1824f04ae44c412c82390a2a44bc18c8903067e060c4bf8d5103a21fc43d34a238d1e001c0078d390022284c50e8d4b076e34ec00080cf1aa217945118d5305be43a45da81c104d612ec0f4847f0dba282424e870094470a7c8a08d4711b2353250ec00712522b5412b81c31a86286c6508d52943700048724a13800e34ec6a4833b1a9624a413382cd1a9d28262f2819b0516061246cc3ef17091f660008b3882fb184c81b840d03b22df421f83c90c8d059e898834b049e07d402783170e2205f40b34301885e0084172c8d907490a8e180822b05461f64172457d8632039c2be42b5862a0ad2503c59708b60202502c5050df9280e1b4837503fd19ae2f0866a87ef0fdc0e6862e93e7120423f852b099e02024f3c4c713a9278e2d08ac085770aec36785fc93b71ab43c2808f04720b1c055912a8bfb17f457449cba06e103402f49c985920b7416f8d9110e637d2344c28b052e07920a0c75d0c32050410d86891821271e16181ae938b0edc6c949bb801e040c4dd847b138703b443880f09377040c31e8af0872f12ec666839693630dd41bd8268935f0fbc76449ad87de12424d4c18d0e651dee1d6877b0729268e16f80cc93431274040499b80ee011225fc52f097d25362538d1c925f12a468e48299a4e023231ec63d0119203e27e808c80bf040c02f44d790520e92025c61b07ce269402540b589ae02d4407492b87ea31d2436c34d10d91aee2c586ba8cd71d7430c866a8a631874298491581622d02481c0e3224d0a0e15281730505125e2c98055092d23ee006887e91f30cd42c8812891ef0d2c3b5449f893e0e921b2c6431a0a191a1b1cd2b06c60d9408e435186260d42460c1450ad2444408a48b18c022ba210cc2270431221e1e083a28b9f173c71a81cd1f0911360a1844d00a222162c887ba90ff0b1c284912890e30d0c09f486d8b4e04ea433c57308c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14410e821503a61d1435486f50d661854321861f0d1e1c0c36386cf0d9a21040d4833d0a6a039c50380cb083e11140748b61165e2de41fc84eb054d03a60a181ab123a257c4b7893f12ee26044998985054a13ac2c883350e6d037e041805103a61d1435486f50c2a190c30f870322821b1c366884103520cf429a80e901ce281c20f89fd13d2242450089d913fe27c422287750b1e13ac46040838e8a1aa430a864309760cf40f380510e8a1aa468e80cb043a085437a86150d66190c30f868f0e06210410585350a82039c0408a0701be111404186cf0bb1020e24984e301fa125409283370105125627181430b1a02741888ad1074e2b6a07ec4e301fa020c0a1858d06222b6c544822515e5020e04188fc81fb03f40928337866e1aec42391c706be27841d389ec86bf158439d4125942206ac48940fd89c6050c2c683350622049404d87b30ac603f41af87e48927124c2c68495013a0cd409287b70f721f4c42686bb149e0a0c5514495927a06ac5704493920e06ac4fb43118ee21584188433d80a2074c3a286a90c2a11fc2ec833d0d8e21021e1c5c30b96107a0d4c1a908c6242a1c1c25b10950cf62b6854d0b7a107a188c7e7238e1cea17ac34b00750aa630a87450442038402782658eca1c92105c6150e8a1c94420856d0b3603a42a642038ada165404041a98a0a0f0a028c6150e8a191435480510bf24502028c0510e8a1aa43d682c1035a1bfa04dc975132a244449b8943066e125a028c7450d52208404d88410c2a1c94028846f0c2a191423285090b7615b40d4854d081a20a204dc6150e8a191435487ad0582026a028c61500a217620d4c54101ce0204284808c81371d943418265009d014630a874500a2194439240518e8a1aa430a86450bf2208423287ad062a096c0288509058e1b1c346884106da15b4040854105e9014602884bb08fe1eb413383150e8a1aa430a86450bf2208423282c1047e187c38181a906da0d1417883430d1a194c42088cb0bc61bfc2b687850b7615342068d15067e12ec05c809b1e4a3d9c79a89a91ea106a63d683150e8a1aa430a86450582205204dc4e10a0a06a404e809b116a22cc452806f117906a61c180830b1a026445f88c5118e23243b784491181020e4db89b5137a01be2c484490ee22302028c6150e8a191435487ad058209940d484e100a2210467e8345009e1a2c0f386fe80a306a42d785ab09c21eb413288210c2a1d1432284650d520b0430f868f0e0615b404085990b3616540288b6113e22d8c39d85d9106a17e48af86ff0d660cf2028c46509c215b4040853d0b2a166c2a08a070b6616bc347870309d613bc101873b107620f441f87fd0f2a192c24a8389083e00a41548311010624b446188b911be2164028820b00dd0c464af86010785080e1608b2f112a22c20d4c7ad04b609943b187ad04ce099441086150e8a191423286a90582187c347870314ea15b404086f90a1213ec23f85d90ca21c9453d854d081a178c34186551a2a06a402783290686080c18883f98ac615844c1431187f2124a101ca9f116e2d844f88b631496238c53782030622164c157894087f31fe43ff915f107e1cec4ff83f916f129ee073808c8ca318543a286510c8929d63d682650c2a1d1432286a90582210467e8345102b1a0c0274763902a1d8c42048158b76208430a87450c8a119435487ad058215042cc87250bb217e437f88150d1929ce6d08dd7031a36ca538c53b010129a62ca84df0b861542297c52f094611f2533c10505ce03aa31ec63d08fd299612d84a9011d298670581cd1d7528d620291810ccd06f62028a6d037a11761d283a108ba0df235cc3b70d723b224e2c5bd0c362712516c46b074128ae29f8ca89447040c02148cb9942118207ac7450c8900e601c839901ea33d245fc8cb013a22fa4e8c5bb0b8643b245bc143028e22da4e2c43b0435089619c8496835308940d449418ede2c42163c509058e1bfa31acfcb076e3f42236c5790c6a1d3a19ec33d0ead0e062368227128105460a8859508220e024ddc5bd0b96136a4d0c01b07b1265e1fe80808e4f1c9c898497f8bc21b72420c6151081259e29b85bd0b7228641f18617084520de29b85bd0b7200cc24186170b3a20da419c5db1065240e1338a33177e265c35648e984aa2dda393c257029a08e209ac72f02691c7638e872691b30dac1b9825105ed22561e683ca8e0b001c38247db8e5a18643ae85650e4a143416487db08ed21c61db839717691fc621b83e48fb31684438476986ee120a365c05f07c91af612d82388b0b096c11d82c922190bfe692912e83071da414b8b1a8303210c0c24113863e09a2025c011009600240078d590226368c000842f07ae0e341d641138012012c08987f31b59044e02580090226368c09cc5e30c4d044e02580091ae2003c59f8d5880f709ec365404b8096044c166807a82270044025807b091e060c0078d55022635f44948ad52272095c0e181cf03ca35d447485b51add044e1db81fb1af20edc23b850d075a109453140dda2720bfa025c183009603742c280f7802235d206ec04b01ba00440078d5501ee35f41db81fb1af20a7c3f88d8481ef240c49440dd809600446bd404b812a060c000804b0b0a03dc089800f0272358414f8d6d05be43a40e0826b04f607a46b581bf045e) (ReplayFast.packedGroup 6 0x12560038d3a892700246b84469800e34e20afc15f02e91186247870488af08f418a8238881316644e243f78e5e0fda157c537055d0ffe20483ff0101086e22b821a88b31a8417182df1f35115e47b876b0cda0db4608444d9a8a00146d04449a30a078c110866c888b06640cd804e88630fbc317442b8ce21f2c5c8415b82b608ba20fc1c31435103e0e4815c88171ccc866817686b70d6c18342e98a4a1594174852c841f096c10743f9a21a0e1451f43c5898a27521e1c2551a310c062538300836f002400181b721ed080e27e820280fb00fc03e438b857244a21c1c2df1da90dc6782842f213906862eb801103421bdc36e80f90c1e0dbe27c84da86c7175c0d086f70c162974504435f824e26341a8c61311590d2e2068b9286931094417433d93a6010a071c067001a1d04071804486731b9435f433799fe0f9c2048080866b144c27f8329887a0202189c40717250c460028d428613143431042f5810e097489583a2858f18f404842af8a560202156c68711b5047e37985dd023e183c23483c485530edc20583de854f0db41a442a3929e00aa141c4af121d05062f0814084cb0b14429424b85261902112c6131249084e01287828423009c261420f896e276a105c53d0715079e2f2867a83570bb449d41a986820dba0d3c5df1899067e4e8811c82931514614414780121e3a0a2c5db102d04a612d8938824b177c0cf411d8ada281a08ac4ff10cd03f637986a906421e4a07cc6dd0b3e1b62074c9bb06e1037e27d80808187006c32440c18746107201ec03d0845026e53081c70392385a04cc4f7101d01562c18054812b12bc015408d8e8a1aaa041c43f0d9101c60e48e4880df26c4897406b86560a8a02ac5d50ab21fda028c009102100ae30a802b01f2014401587ad063a1d1435482c10442013c03783451082185403582a900aa1eb4028831d0e8a1aa4160802b0442013c0378345108217e4326406f8c2a1d14132406b86960d0439240558f9e178437f87810b8616ec18e826708fe077481b854c8057188c0154053868200ea015c7450c2a190c3d680510d520b0430f868f0e06020c37f82c70f0211842e584e100d60bd404a8785011a103457f86c90fbe00ac029915100dd014e3ef805500e2051c04d8099018603042c484490622014c44e40c192e603045ab4053828e1624188898f155a158c0298362818726045b980c181861bbc08a4099913225ec5b38b5f16a2115c3b8809881370abc2f6889f1bda364c6eb882310621bac06040718136115c03888ab11ca239c47188dd0eea02662c488c080e3115c0a4807111da23ac06f88e080e3115c10781490eea17b444f8dfb1bda375c411848b0f2e204c038843121f101563ef80550136234446b88d311aa233c0a480e880ab051c3ef80fd00aa21b40068b7a80ab0154593888f164a2c845948a9313ae1dd42b4809880ab158c02a889316562cdc5918a9513ba1dc404cc3390132113202ac775023a220c446886b08960ce402a8891028e162404c87ba823b084415789ab08b2047207ec86312c6256c4af896512ba03a622c80df8b12037a037c12500de21d451e8a39147628dc2b480e880df01bc07e84570ee20d44460883d15a6069c5288589148901be43c887700de21f2092c919122e217c48d891d124216242248149062103f65268a55148e29642b180e98b120ab204dc85910a2215c42a806f10b50236028878507860104046409580d6198459a406b8e8a185439288410d521eb416080830dfe172c2e184610f02190c028806b06da074c1c185490f0a107a035c7450c2a1c9442085bb0b861eb435482c101c201ac206918880d71eb4028831d00d5020e3a286150c861eb4028831d0d521bd40748083012a0b4c03540958f5a1d1435482c100a218545d286430dea03a404191bb063a013c3b0872505e21f7c420856d140e0d0c38882b506521acc30f868f0e0615fc2ca80fd024a06ac0f381a90136025443f409b89c6026c0a28563041604a45088ab3171201543ba844b110904a63b78757109a1ee4409842b089604a4505420b95b62d7454d87570faa0a0a0d4c4e306be20d48af87b30fa21d5c10581a9028602740948311050610ac54e41a98ee2244c50681a913dd082e3b88add128a06a457741e7863a0b0402783290d1e21fc04a81e706be20d48af87b30eae2d545008aa900aa04a20f3caa713fe2de41128b5283570c74160804f06521a3c0f381ab13e22d845af8adf12ee050c3b8835104220a941898cec83cf079c152820b0eae25f45518b6d16d20c4c14187d3028a0c22105c8471092471c3e982831262045455041e795c626e4541822515ad06ae18e82c1009e0ca4347826703ba00a401f81ab127a092c57041ab813a0a94437890713ee27d410987ea824b06ac5258a211332027409241ab83561d5c423884d238e1ee41af8a551452267c4f58a47013a23e20d5ca5714be292452d892309c61dc40d4c44b118104965278999142a089452140fd8f5a1d143548051063a0b0430a86430dea03a4041804f0ec21eb43a286a9058218543928051063a013c17887df011903a61ff8409010214f43af8840810701441b687450d521bd430a86430f5a020c20a840f01021d7c39288410a820e0a041c7450d52185404181e70e49037e2718310810718542ec80df0106)) (q (ReplayFast.packedGroup 6 0x1dd43c0439f895a0e7a3c0c2d70c3a00347908453898e114a0a0c72108ba34243c082d7089a18740de81411b5a115626284548f03187461d472185ae1c846d2477f801a3c92390c38908ba0b5c6508d09001a1c84338849288bb0b5c6ac845d05ae367a3b7c42515851176011838583e228fc1c281c085af0a7c16b845d1a1200243b74775880e03242568425073d1dbe30e87bf1ba914c630e853107ca0fa429e829c8a6310f4192829d0a611c160e486911ac5117622e86bb80461dc227ec48508e213f222ec45d0d761b9e2638acf0c411aee16b845d0c3a1aec20380c90fe2109421e837d073d1aee22e800d1a1200246bb445d8d760b5c203861d01920f9c29e845c8d7734240048dc307f2357a349c405032e29b42d5c50d084a1a4a16bc76f05ae0a7c6a442d78ede0b5c2d586bb037a00346a58d3b031a333c6a88141972610fc0a042d785ae113468445ab80461b9c2d5876f0ee238322d5c6e70e0a008c0f885ab227e399c3b8c2dd02b51b9e01182d707f21b9c70787710a86384a3b8c3f905ae008c3738e0f0fe61d3e2708e1a8dcf071c00286e68a87150c61447058c3a1c143a783cd0ede38348778e1a8edf0014684474f8c3a0f3438285ab1a861eac6a8471b8f56144c74847058d760fe414f8d628d770b5c30e80230006001422683cd09c23542068c5e101a1055e0ab8690866b0cd4346c1d7080e200c064433583ae43d4064807306690a8e05b871b0e9202dc3a782a30d1a362c6c8818d02ee15dc13b85e10e091a367c08f7b0bc2178c7c485771ef10a8e37780b70ed617847dd86ef0e9e3e7c3a48faf1f06363c34682a30d751dae2f18f928ebf1d4c4c947499b1e361c1aa85c91b191c6e2f18d88863700743c48afb0e360c6c5b8471b803a1e24032874914391c3e0e386e68ddf176c05b467780123632172c021085e0b921dec4cb144905ee16f815a816f05ec05b86771b1e009c0078d9b077a355a35bc1870ae905ee0d6817a8cef1bbc05b86771b210b9625b82e48cef363c00783011aad193616f802702b5190e265864c8bf719dc3c2417b8d6e02dc6c7817b0c863f1c0138b13001e17ea321cd8f098a443c6cd417b8d6e1bbc05b817b0c863eca0bdcd8f0d6e1bbc05b864300223c442658af902f5190e25386428ddf1bbc6c6415b8006056c0df46ef9b1e02dc013804b0005190e00886ee8a2f10941d9864286bb08fc11a42fd804e071c0df851721ed05ee0078ea8816f02dc6c440d18eba18640bb817504d607a488e91030ce502de384835d1b1e02dc88c846f01a21c3c38d818d05fa05ec6cd851d145e0b7c6c5471b88de363c7bd8f8b1296435416f8027166a03347c2470f9f7a14745358f13001a3ef41ee8eaa8dd710641d2469d896e096c38d8afa86bb1c3c38480b70d3a363c6c38d93041e1d7c6cd86eb0a3a09ac144823d06ba2c6a3afc70322822eac5d38d95004e01aa018c4a7185211fc25d84d3006102de3ab87090e9e363c387869d035a1d7c013876b016e14743248d8b05be43840668fbe816f3f047d180b71f891dae6c780271b3619241f58763844a0e923afc1ad08db0f3444484b701fa11b43f647578e121d3c6c7870f0d3a06b4237894b1ef606b47c589690eae1a5c7c34757a1aa0fac444474f8e121c3c0d6874f1b1e18143ab8d9b0e6e35ba3abc0370592365c6cd8d950a3a2b323a7c20f0d390d76164835c8723009c324800307222d0a035c18d039205d40bb81eb098201ac0df4741847e02fa39dc6e30d3102de122822d016e05cc1084719879a12a43c487190fd91c3e3878d988e6f131c88747338c922e545a14145874605143ad84ad19651c3e34e84e10e131a742e48d908df3009c37c90d4806315444d280308e0b3c643b6800d1d591ade6cc8d8f22821ada37fd0cd02c11a7634e8d8c8df3072437bc7090c5d1bd6262910e8ddf1204534847e8dd743ac6c946e585be2562367c2df0f4206fc0f481c306bd1b360e190f68d8f08fc2df46c384d643aa35fc02707de0024671469d8d3a361a35dc1931f6d1ade0c98d948d43109432142a388de0a8c16490e28d3b0d546c7468d9f3e13d47dc4553896e00aa1b7c613151d079e1338a33096e1ec207cc6f30bca0a4c00881e701f20dbc2a9468b97fa121435b87328d071cb438743b58eb60ed4069467b98ea1cbc1f58cca89c31384314467787662eb232ac373225d194e11f87008ca30a840298ad48c9b0ebc1d98cc48c97061c40586c28c87051441986e31631190624d858c8b9b07c42e640df8b2a037a31ec0270c9117062e080f28c770db41ba82f68c030c5417b45fb9d5a10bc7d645f985ba1e2a2eac1c9038e39a22d9c51d0a463e722d7c5af05be0b747e045afa0de0b8c7d045ab838e1a422c9c48f0d3916465dd90468b1f37b40c68da48b1b27cc29b848088bf10941f144378a1a1dfa05ec45f14d900b630b802d032e02f432343298c2e247a192c437065102f619280bc89f313fc27c847e8aff417439790588ad3158437f837305822dba2b0c6ad0ac21aa22b2c067001a17ec09d456389320aba190c0d70e9e0c840b7456186421d3a2a6c0711d06071c8024071839a01c2296c21d0ced144e0e4869089fb18ec04844ef8806265a275c3ff07c9138e202845d206d13863e58bac8987147423b851d090a32b224bc1c90dcd) (q (ReplayFast.packedGroup 6 0x1b0e048869582da254c0b745b184ba05b22d1c31b0b1f1e2400e83c316e1162e2548af088631cbc2184579930e05ba24fcebd03263aea246c27b0f31097e133825f09520a0c87d447b8346233202ac44700a9041e2e18106885b054c2c741458f0a0512016c4050059068614581a0830717940c142a786d60a9a087c2c3021d109e000842687170ff41d243218af20c8219bc617066d00f62bd803c8673100c24f433181560e2a07ac61501e903a623d80e88487141c8a640b18b4602c201bc153006d00e6003803883070dac0c14107820e25aa120c5bd0b6106ce13c822d0462289419c817704860904198858b031e2502094cda5006f06cc216803702510d6e130912a836710b40d9812986b604a436180090b92370a094c35b0252371a1adc35b091a1a5400486c70b9232040d68ddc8d8f32842e48dd6891b04a46508ded031a32040688df286b7123465087931afa17241ad8d768bab1c5482f448d82521e4c6bd4489801a35ea094c129085a06cc2168129006f328401b800d0f1e35f20d9c18d000206ca216cc6f0f2a000c213c18d02bd04a63638ca1025237240c68ccf01a2373a094c5d50d8e01ac094818d084e05dc135873d23520a8a213c18d190203446f44129871232840358de3098e2f2c5e381291bf22b0c23a842d084e123424487c30ce11b0e035869518de371234acca100d61a546378de28bab1b1c65086c30f660024825818d02ee09fc2ea47b398de1eda361c7b30f721b0c8d447b98d8e1edc263806b0fae0a8a3dbc6c70f6601ac19d8dd28d2b01ac00180230d291ece65087b30012375a3d9cc6f0f291b1e01b87b304561edc0c686c7031a01ac151851f0f26034423c84c51b051ede6508037001a35f23d9c06b0f2635e23d8c00d1e7d17562ea90508f5b00347a046c797c646a234ac2a30d8e1a523cbc00d1eb91e56650806b1bc51e4e00680368f1f09dc0ac44ed84ee2282017c02f09d91e2e0068d788f072dfc3c0c05b14451dd62708dce8ee300347a84755835609f4639804e8e9f150409980ec8e77070c51147398012375238dc00d1eb508ae0068d74819700246e94037819600dc39c80010e76359433281b2819701ac06582a30e721cec3a78751020635841158d67032606b46b5422b93ca106438d41b382b605d40bb822b036613023a8c0091abd1d3e39d86a50e711cee39c815783e2055a39ccaaf00d61c866378d608e3b19940ca8d388e370efc4ce46d7858a1b622dfc3b30dad142e081854719860de421480b30fb10e162428662806f0e146ae806b01960a8c01b83851b8a0c440f8887b0a1a142a1c2c03700d6032c151838523520bcc2df86a5800a34e22dfcc6b16fe150448a453d95e2222c20c84b0806f31bc01b806b0b7e14f476745bf80d6032c1518695235208fc13585bf147e3ba2292c6190eba1d5429243b5885e19fc2ed81f10f7900de637806b01960a8c01b85a91d9e188c2899058806f01ac06582a3155e3b9c767869523520bcc11f8161030e00dc5e98eea806f1d6c06983b30d4a0ed433880371d351a96352802a870b01ac06582a313f246a2065c0cb070a1c6c00485c91abd1c6e03583850a22358234ec78900ca2bec12d871c870b032c88d800900d633242e48dd28197032c1c28d628aaf00043b8438581963424004800100d635846af851f05772e6c1ec412982521a7435e878505761762065c0cb1a1201ac6f0887b03e210bc000805901b207020abc15702e9032e39c806b01960e1411487ab1bd217848a08556870b01ac6848001070a3712292c75d0c3214942b7c7250ade1d4236bc5dd18a51756825818d01a114f63b6905685af1cec36b414187da08ea035c29f00d5028e1e081d680d701ac6d281410106028a0a0c29f05ae01ac6c840a3853e01ac6b1806b05ae028c3a18fa5012e144c7d840a38d921524212801f028101ae051808300d5142e00f8c59038101ae03580a30a16356447a910c8a1701ac05180830a1514c65618d768a171d64203877d0a16357c2898dd88a171d641f5903f0e8632846b244e3801211765578d5c873f46ac65383b3090a142a051c39f0146361a1cfc06b0c3a117420380c9084a138c1cf853089c71874035845d080e0f9c29e80a309c6355c2898d9488bb028c22e8d8d001a35bc2ea84c7138117562f385d488bb028c33b80a308b917566508d9288bb2abc6ab406b88ba020c03545cf915e08c2226c147089901ae051806b1b0d117603580a30c3a11747058e3503e202c4721882b2242393a22ec06b1ab2117436484250a9200640a0445d814601ac751845d037a173c348445d80d611747058e45003e051c001445d8032000c003844c828307c40e088a3028101ae035808308b90566116815902ed168e2a486c905e623c222ec0a30e5234f2035c0a30e5211743ac80b10b4610142ea87210e061c6c3a78be117ba385c0358e148e9f144c6a6471b8c3a0f3438d874e8bab38342ea86908b471ca42d180030e43007c69c45a38012113222ec729014638241fc8e3908ba18741e687ab1c7d11763b68e3a81631524364861d01620bcc22e85a30e5511768d482f3168203ca0a0c01f03e20162058c54923520bcc05880f2814711bc0a082d708ba028c6b8445d88de00340a082d71a12356416e80012215050616b8da508ba1c840a085310c3a) (ReplayFast.packedGroup 6 0xa543e783110b26044c6e28dc7085e1ba437942958136002407b8531052a1134008850b0206377c45a806f083e2332298c09b00120a5439c88c11ba610bc008853091830024458c14f118122561ad88b08fd710644f282bb020601bc5c08044852b07bc04d80f70dd20a5444a8deb00220d6c1828de6852b026c002800101ee1fac14a8593115a354a3f5c5931aa60c146a7476388321d8a22ec2d92225026e04d845c8cab0fac397862e864f19fc30983510c8a2a3454083270ca91bce5898dd0813731bc04d86f301ee2abc3f58d608de72abc6b08aaf1ac62abc122c61b174a114c22a82448d5300446aa40fd8de61aa407e84a08a2f131487c8517175923060088d768e4300446c145f18446288a122c0111d41026e04d8aaf0e41026e04d829f155e1dba0cbc3051b09026e04d80f7155e09141678ef71e12223c70c8197047e2bc424285f0848b35a412281b70c3a3b6c46084551dc5230630e8ba4832f2eec784409b955e03dc04d8197048a1ca45dd85931c39065e784888f0b26386204dc5490eb2065c203809b15ee1c1c70c476f9ad20b3e1828d6c81ef0b3c4608d8b1aba1f3c18880010ede371407b83011b8d03de43480f68edf101c3b788c721b2371a463c8c70c3a08346e848c7802223162298d748b1b163401948c1859e22f66848aaf1d491dbe0e4876e844b0ca411280bd817a0f2a3b7c0971b950b3e16788c1000a000433b888d117a34f43b7817b1b351dbe30e854301921dbc6c842cf8aae230214ac295059e3532461c40521b123065578586917f208400148bd802235ba19ac5d7066922e6081854501e20d0e0768343110522a633188a915e122de30d868c86b712dc3c28af106b6198a45ac4a9058d22ce2a28863020603b44f189c2916301bc46688af83be195c32a406f86f601ba456c2df14a522ae28383ca8f4b009c3d244fd97f213f44ea446b93ca1064081804508d62672452caf10a06222a451c4050eb122862a486c901da16944e1489f8012001473b489d825603aa44cc00d10c922560028d46811b09840464893800a3522448c821037d160e2c191648c5f07243174105809e038408241c7838e3a22082c10501e10aee20c8888804b009415d4319863244ba447c2df0d4d22362f180b681870fc406148858266152a441c2f7062a1952353c0190d4d1c3e00c870e8c17182c306487d89de0f9243dd05f1d92412236ec0270db921e672381cd1ff521de67c8fd28fe310043f845dd8bba183243ac1291f9d21be2e185bb0a950e361c681fa815f1af403280af14c90e5e1cb83ae90db226c6d7486b89022cec24148678a8a120c25d8481090a0e6422fc3b107d6117a432c5450902120c27b84df0b3a259a268c48309761354268829d13be0f8a431c545020603b40598ac090bf070c639485b81d2137c2d080ec90af331c1ed478d91364002089c4ab094e2bc433182bf02251b7600c8e468d3b13847ff43f387e62b32315c019039a439221ec72f0c550b3e202888883af095489740a3880e028c0eb859300be0efc21e82ce8b470ecc0eb443d887a28aa2c9c40702061e34516899c869325c424e8251011d0a5625b90f4817f02fc6d140ef8d3a168a05fcd9f06923f4407788570c6a3f2c19d8f1d175a0ebc7eb84bb0bc202fc14a86dd047e096c37185931fa9215e3f9879b89c23f5a1a4c0ef06920fe46d3861b1b420cec55e885686930fe4035861b069213145d683b1076610943c28667019235645c9800d029e0fac3cd8d3a86931fcc1a4479b9e5e3cac4198f2886933af40068f2d029f131c561834908f103be0778fc91fbe053c7f08fdb076e186c3e7877a829f1e6c0a78eb08f3701ac7f3861b10b61e6c7bd485b8a8a286421284a70fdb1fb41d846418c3610d40198641055d03be42d90031fa201ac80883f91d72188429b850d087e186c3fe8f8305c626fc38981e90ea61594337867307020d2c077485b90b636722c6c2af093a163242dc85f10b636941fc8d8710c62e4c1f582a91b41218e01187510005217e6d283f91ab2053e3108b9307fa158c0a7847e90b7186c3fe8da490b3003479148579d661d4435c4855801a3c8218dc69d0635214e25390f489d7185c19284ea903f29b451a881f0ccd105e0e186908213105c084430f83860c3a428c17b1be91b0e13386c2909b07c42ff480583e22012411c2771045212e0068f569093001c637468b831a1a2a423c7871d39210600480071c81192e1d9864a907f0734495483d85c633e241dcac91fa520d60ca8d449067073463a483187e2001c1cc8cdf1341192e13f864b199d20be16f82dd1e3520ae09388f71065208e4c888649043009c0118d8e86cb0d945408644902f30fc8108e62902b009c00c8e7c9027022434a480f84ba013a405c0071a8d200e0258aae8fff3fd40038e508ffb151401947f987f23f323fbc9cd1ffd1fb625d847c8fd715143c4460b940a182a3f3cf23006e3cca3eccfff0f563f323ebc2230cb11f563dd8dc28fa73f2c0028e548fa31e546d947cf9b8600246cf47cb8be63672234c4691abd1f0e75780091d851d463a88d588d4b1a946ac47bf84f2219224ac4951aed1eee0038d428f73377c0038d528f6f12a448147b39bba001c6a84799a05a001c72f4795800e012c6a0415984f205623c9c2df21c51b1e0b6898b02dd)))) (q (q (ReplayFast.packedGroup 6 0x221c0404071a00a01c434840fb80b207741118101034213145988c9720023f747fd801f03e21cbc0e08a3f175a1a441e282c905a20b641358273076621e40e681c50eae08d407d83a1074610a40818151179e260a0eec05903ba088e8048fff07ba406a0eec613006201640d08c3b036104060808ffc83632cc405f41a183de3fda091cb3120050406598900680b301640808543020201640d881230fe60682091c4a502460e2c19c856101be31f20d0c1a1006206c40808059029203647e98fd91faa17e41f941b18202230c02c41a18202186c1e78031028730ec05f402d8cfe00b2080c059006204040d081ad0285068618087d88287050c0b0c1ef0f19050e0f78fcc820300c402c810103de04961fc8fdc820333247e640f98996192c067409d8c4602fa02cc03100b206b401880590bc2007c04e810101f207c409285ff0c4e4002092c6271fb9040601883f901f3027402c80e78fe63f3204ec101003e10bc07c80e703e202742ff8ff51592405a04ec42f003e027207cc42f0202007c07c41018c0a01660808059028604940358cc902723f72092cfd71fa6064c09241438202367406c8d9e813b3f6c5648fe280b30164311809d00d6332405f81398f563ffa04ecfcb1fa244945da842f09762bfc7e640598202016404e867f0bb6184c00f813903e2036488687bd1fce3f744828968827319fc3098fd91f920b7c2ff81bf03d2070c31686450ea61a0a04ec059017e027406cc01f03e21eac2ff901a813b3f2c31a8fcd075a109481b8841072d0166080801f00b20ed47ec86cf1f910166217801f08de2be41eb83db0b0215640fd8635089e13940f881750d2244340bc8059054a0824181832b0286036404e87c50a4e226c6484125853e3f32080c3f91b3903e61fc80e790763f2a03dc61b0ff900c605a8d59024a039c0188101006201ec09280e7016a1fcc149823d05da0b2422b851508861ba407c86bd0512092c027875303ea15d4111821d144604e47fd8cf91c8d04e600f842f027213647248e510a3a1c4a09cd0051626405a092c5c900f702d46ac80b500f504061498457047a1ba400885e513120bec36c86e106d60db40fc84fb0aea136c0d8859d0c0619ba074cb31175a3fa41db8ff881cf02d40738eb701d23ad40808ebf0e6e146a080c5e3016a450424f40e9816a039c75b80b5029e146a073c0e7016a3692073c0e7016a36b2073c0b50ac62cc46d140b58062068409285150b5a0a4c11e80e905da040409281a10062145405a80e909a60a4c073823c824b04e40088d55034204e409280e90bc605846af81dd1dde1afc59a8f0283bb132c6b086bf176a359c3118d6482c315142418481002213dc35b885a81d304e409287510b0d039e0ee80e901ce0b1a09cc0310342007c3218125027210bc42b413982720a4c11e82c90a2a08fc06581608c87190c0d08139155e33240654643834204e40088643199235e2321c1a10272190c6648de88623377c1888dd8824b17240d0410188fe25fc1608125020107760ee84808d6f040c43246a5800a1c3a2d1c28d050a05fc156804e848b040c42d41dd8112270a0d0c1a1001231bc0ee8d6103ba358c12281dd8e86068601881a10b46077476d90730d4a0a4c28a823d047e0b2439c802102c11a9635b86a520f91ade0088f508d4b2cfc83941dd8b4606840ee8ed90ea200441e98e9883bb168c0d086b70dd2077435280ca8d6f168c0d08aaf01962cc46ee46a5885e00045898dde8b4706842d18edb0e722aba2d1c1a1116115c630d84531aed0496092804e8ac7186c22a41a18342158c6b1857103de37822b8c563116e224a2b1c5630ae2358400886e91aaa1cdc6b645718d4a00446aa85a30ce1158e00080310ac6004414986e9088604e42b8842f15862c4c6c245718002379426e823c8ac7158c37484e11bd20f7470345638c361154229872089bb0b2452941a18ac62abc6b140ff8c523c2c5fc8eac81f30a4c1e681a1024a03e411c823d08ae1c440278575068a1b8486280ff0c06137433741dd80620a4c11c823f03ba08f2204c4c5183231d210dc61b14c60f9420483fd0435158e55780110a6310ac6aa41dd8592077226bcaaf18de3bba112c59b027d077600f8161838205840f486b683af166c2a5409b92ae07741b981d68063026c6cf809b00623562089d125201d00c604d803100f72abc0258da08063004429882250226026c37484d7044a22340f7803100f514c600884d70dd2026c298860503de40043fb8f228a63135c374809b03de4004723862b1ff5135e112861b0a62101c21a80c907ce158c26b4531844a0524112861b094e0ce441484a71852135c3cf853710f9089604d8da50022026c3748531044a2abc0008571085e21a45898f2e8ae3026c8008f2313ce223408187eb112914c63748225080e186c21a80c907ce267421d85710b26153a20fcda9032636b203dcfff00f63c8a112c09b1b4a107c1128da307ba36ba112c531080a199c51a8889044a0e92298c09b0c3614c404d8daf0c5636a220fc41f0136368c379c1ad166236b2298c01108a6387a20fc09b0c3200442298d7086230b8c529420b8c3a082c1f383e908760a72167c7071cc10a567a583fb1e8903de19d82cd20d1026e07b809b052a3574352875100220d6c6b486e9059d0a5604d800101ee) (ReplayFast.packedGroup 6 0x2aaa012c1710c3e0904012820905360b44139836686071e1c13a83211e2d072e0f481fd03ee013c0e58b1c84e705c430f820904e6003418183b506560fce3c3848886571884286831305be2b34535832a876b371c1c5c42b1ae90c0e16c830286cf187c168817104120a6c1398d6d1aba1f8c1b2c62b1a710cae67c8e2e86430b7c184c30915990bce63a83eb17250b460b8861f041203a414d42098412050214dc61f05a20bcc1b2836706060a6c30f836505e60d9c168830306421e1c83190550e5e0cac41c825d1cca05b41c2c2c311150d9e0b8827286cb0b44179872706060d9414dc29b04350d9616882f30e4e0c0c092832106ca1e1c82a436595620cae831872f10723994081912f047e0bd41c2869e86433d0c7ad8f6b05be009c3978acd0a1a20e40df8e290386040c214816f01da0c544804303a0ca1e1c7b642f385a20bcc2618301885635e2179c2d105b10b9634a912e85b310ac6c242d185a200346b142d7801a3bea168c2d1001a130c6b042d1801a35b214dc2750f0e3c4210dd06320aa3e7417185b3159900960108025001a0b4410d900b0fe60a6c804421b9112100c3c284b70042187c16b87f3087e086c2b085690df617f216bc021001a1e141d9888908da0774310853f0ce23c3479783c51e590b460108025001a0b5c168802085af0084803900b06262e4c72483eb10650b4616883130c362e4c1f584531e5620cc70f42d1829e3cba012c021004a0a0407c800d041e0b447928ab11fbd0b46010800d054b05c426180bf15623c8a07cc281004211b407c9009001a0a6e1078f25139a3f7a07cc785076603e45d68ffe81f31e141d980210a3a19c400690f11e590096012802102e236bc07c82a5017d03e66d78da50042003439b8d70804b009414d80f90d3a3fda07cc021098640242ed80f90efd0a6e80584e120350096010802505020a6c2618fdd054b0b7c5438858853700847ef82df150e1dfa012c021004a3fdc2158858804b0a04144829b0eae252c01285eb200d0a6e01083c3001a130c803872f10723924081912f035608fc027885f0cf50a06010900b08560034797414194662efc0a0821d138d09ce12b816f02da1b1c10e82b705860dac1b981e3046a222c17d423782ee2b34135823684830134111c1f10041082625b8785177e2224133860706421ac20f8c1f118261a420e0c47b02d506c620b816e8037006c14d41a591263692084c5c50211068644f87fe832300c43e1418f892635da0b0c8410fa5057e2d4858e8287007c3d2414184ce462a01ec467007904e60918fce824b06942d840b582a602d2091c00f0061044e000815e82030064416409d84520272010c0211ab103ee09381191406029c1b240e785be147434b40d98b720902064d0d117620702034c2df0d2d0166114814280af0bcc0a0402d882a12cc1d2402180b200c401680211f9e04a47e780c90b0a3f7a01ac1f10f410086018802100ae00d430c912101f5015e0108031006a0f747ec40358062008401680e71fae17ec0344021805a00d402b842f05ca00841d884c5085e3fcc89283b5201d015e0168035035a015c1ee85851fcd015e1e782e500ad00d6016803500d6040401a806b027206b401ac031006a036405f80e90ff23f7201ac035005a044c3f9810082271fcc02b4035805a00c401a80bf01d204062c28fdc81d3176c3134035806200b406c87f30f1a11b405f402d80b200c40168875006a00c407440fb96623f5a01ac035005a03ec0d6810100430084217811316622b247f94101876a0402089cb31202904062178b3102263fca07dc02d00d60494016806b006a3ff47f4848f01f618a47ff40fb80d63ff424784750fb612ec16b4035805a016401880351f9e01ac0d04035806200d4074c02d01f63f5c0748b311f9903a630c8454806b00c4016803503de03a207dc1ad005903a665080be806b00d4379802c806b00d401681f10052007c0358c95192e0e2430c8c3b1ff2000c0e0817505960b540c7819106cd00d6016801f01f610bc0d680e9000610bc1eb80350d2103ee03581ad027103a687c8e4e805b00b401880e900d3007c3e5800280af007c426800300ae1ffa016c02d00b200c40348fcf0193226c8054069805a00c406481611fb20f747e64057803e213480081f10d2210bc248806900ad0326016803101d203ec0648e4081f73f6416f869310ed032630d8407019216ac1f340e990da00b2038c5e10ece2712016c059006200b4359807101f603a41e780bf02023f247ed8c91191e3f947f381f1003e05d40e0869105a20b6410482cd147e0a9414041018fde04041fc8fcb1fb23f4c166872f1e3a1d0464e410187f23f52074c0e91fce3f7428e8fdb21e63f9207dcfcf07f23f7a038c02d0bc200c4038862701d23f9c1ee8fdc81d31fe4217802116260fe47ec4071805a178402c80311f9e2cd403888b7034100b602c802d1b4a158c6d640d3887619fc30d80d30eb614143a383ff0f460cda016c02d00620164111810101d206c407d40e981d23f3c7f58ff7085e0ed4892812283631314598850f1fd103ee7f58ff7135a4012074c51701d100b6018805901f63f647e78fd51fae2cc40d88fcd116e00b47208fd3039a102207dc03100b203ec1e7861b017e1a34016807109c240542e68e4e83bb0ff420181c586fa)) (q (ReplayFast.packedGroup 6 0x940de8025002a025c01a802d00db1e1c0f88489108d00b60168dc6806b009400a80970c4600b401a836f0f0e0b6416f822f047e05bc0e181bf0032009c71340358c26079c2158f411e9a18f41f583a1006a0e92016c727002b00540de8024802b00b404d8025002a03e4051806d01fe193484787151cf103fe2ea8e6480db42ac38a8e86802b00b404d802501f200540368189031606548748277111e055a036c9e50dd6106415d800d0766121425680ff00da2fe46c7810308360f2a036d0a120ba01b47b240ff9686003407f41959cfe1c5484c418989861ca46a940a38c2627943758419057600d625680a2802b00b407c809b006a050c0c4801502f6062e82b87151cc5062639981ef1e021c5470e4035804a026c07c80350dd612142358d8f17f23bc43b69098806b1bac24289e5076611ac01a85e1174202da07fc6711b0903ee3838e7e81f3188c01240159de2005473f402d804a06f407c802d013603ec07f87151a9103fe740842d032903ee01280f9005a026c07d8605085603fc38a818907662eb46a8418987420fac0a2863d02af00347134145801a38ca07fc0ff07662eb4090c00d1edd03fe1d083eb01fe18f43cb40ff801a3dc207dc605017a03ec1f583a107662eb470d87151dfd03ee0a180fb0e2a38443248e1c81f73ba43248f0081f3009437584ad13ca1064016820f0c26028e48f8681079500d607f8bad0eda07bc84b402d804a083c0b88763005a00d41d983d50cfe184c07d40358c0a0512016c00d0059009601a8153004a03e201ac09b0146062c0ab8207006a048425b90f5038e00346fb871506410486194800d02421c540a783131c59055e0c580a3006a026c0ab842d0e0a23cc18981a482af07242898287001a062425b87851112118c1f583cb0c5e141439686b1047e13040ab418b813600d4051818b032e37dc38a8d4c832f062c6fb876d0626359a0c5c3010a260a940c68665001a055e2158d7c8147028c04d8def0856084405ec01f02ad028e05180350136062c05e8dc71bea11b416f90e31be5062e28981890f0a11b41d9829b0ce22eb40068d82831310ac0c4800d1aea065c6c041898ede3572051c0350136028c6f7820f017b07242898df11bea0bcc6b140a3814610ac6bf800d0179028e0e4820f0a260a940c4818b085608ac051800d05e63602051c1c90d6a144c2f38b9d1ad2355c21e8c750cf6028c22882491a721174353422b877e35b2103d0a520c20a048574121a172419c18290b4806b081c01a809b024237bc21688f3000221446e34121806a048425b87851112118c1e585c30a0a1582090c207006a026c12381c90a260a1c1ab822b1bc6379c0908dc48457009c529873705be08aa1abcdd11c0a04846fe4207806a026c1038def060310b4152c11302ee294c1358bed081d081e1078207048f37940138e030e6e2c4c217821187fe359a103c1c90422378c21384dd040d08460e480270422294c0f482c9040e37e46fe843d0e5e2c4c33a875f0e19081e87584c104d60d7201ac09b048e081c2368785076622241f58035054a37bc04d8247040e11b43c283b311120fac01a8409054b0a946fa86f91bc10a961808bad1b9e20540bd8e06806b0a6c1d68371054a3bd4830803521210a961ab8bad21350a6e2898d5d1ada1e4c6b54207848e026c10383fd040e00341b382a520c20a6c8574367860237c46fa83051b8d081e1b38207041237940f787331e09091e107824701360ed41fec3fd0a9a37bc6a48df11bea24ac6f043fd87fa102621583ff801a35fa1fec3fd08561e2a1fec42b077e1be41fa83c1801a34ea1dfc00d1b090ed605e82070135091e123809a86af082431e837107ad091e123836706ae07246f743579bc237d41ab86b50ddd0d9e103909103de3bd2123c247054b003418082a5076a0d5e013810306ce0b240df81c3165a288c1f5805b06ad0c0600681c90602009c0df82c906ce0ed65d086ee86cf10a45bf917b1109091e05e82078bce07242898d691ada2e746b0843d18ea19ec1088451040e09241238528865708e44aa823a86530ca43b682868653419c77e889b21710a1e6b28d6d1aba0a06213817a838f0a040e38665032a385a0e3c6910eda071a140c5130e39055e0ab8002817b0fe46b340978c46025c0f38405146a199c1d280bd0651025e3118097001a0dbc0a18287050207c40f381711da20b7c0df81c302d605bc4a88ab4850f0a1c193c1f11ac10b460f88ece850f0dbc0a18cdb0e6635b204bc62306de003404b800d0286095c0b8816f03861b1c5a782868503425466d8efa83cf12dc5198785177e222413381e701ae1aba07cc0f90e4e0a041684321885638b2168d06108563d1a07cc727001a03e416882df100a359a168c1f11e090a962158f5e85372ac47b442819c062ac46bf4273828606fa104c027003e3baa0eec1f11ab903e60f88ed481370084012809b037a401400686e71e51026e120828101360a946d2409b8042009404d81bd202e40140068f290c422e4c26381dd13aa14fc7c2409b81f200946d782090ec6026c13982d103860a6a168c0251b5e0824120832685370b7c36e81be84e700847ef8fdd0e6e2b9a04dc0251b5e08240108241005b00b43b18605028a0efc1e08327013602040fb8441024d09060068020841300848028ffb0e6e) (q (ReplayFast.packedGroup 6 0x422c827907b20ea147416f8a6b100a3d540068ee0812f015400a809720a6411c8248247001a1cdc79f40e7802a41240068f3f04462b0a04bc055002a025c7388e7301ce39da04bc055002a07c4124809700aa005483f8ab10ee1025e00a805503e2092400c809701ce005402a87b90005025e00a805520ee2ac404b42499dca3b640738eda844710941078126834b00347ac418ba2a20bfa068c21d03c621841b98c99035d015602a829f00aa03442d48257104208e4135913105920c0207bc765054903460688dc501a2015465081ad01ee446430c8dcf1b920edc5da82a9224a033c25d83eb07de109423f8483093a04340ee855f0d02191c4b081c303b21c5c513881681ef09b4068c17100aa32840d687b701a23474661849d097603dc0c58bb51bf609e451f81a5001a216c04485d0834b3474242850b0e9638520c5c055194206b40b887b71a3a330c07b84bb176a32846f140f78976005407b818b04f228fc0d28a251bb5069624e80151dba00347a984df10b6208c2de84410266040c3df81e91269062e66d818a81ef00546e940d1835a301c4e44097801a3d3a02ac72700aa025c6e340c98faa000a04bc727012e0b54124805502e2009c66d87c9023603240d2817901ee088c049818701a2003414a42239cce39ac15d9124834b3b4c1a783fb0126069476b40c9844603221abc04f01c204160988b7e81933a9470681d90381026e2178003071a0f5a04bc2d50492015406480550492025c39a90670676157a04bc24900aa1f24092802702361cd47d08e69013628cc5df81cf03ca061c07081310eca025a04dc735079e072c04d906b06fe41b2064c0c9004e04142178ed501463b4a082d1251592419a064c1250f92009c66d811b1daa3a9470690d115920324286842503d204121a7c1f10e1638320d2c18703490cbe82b832986761eb216ac2d500aa0ca430e800d11890ca602a8dc486430b343d6420b84ce0a0c10542d580aa0772124c24905aa095c89882c9047209ac0138301837e070c36942d580aa09b600a8dc2849309b402a801504910b2e22a8ddc84931c9c124426d80aa1c9c00a82468493411c30e800d08a63cfa123c1f11d9908460f88ee6840f007c00c8e0e83d707940b5410f821e06ba051c3b7135e2ed4000824680ab015465080a3040e084413a81f10f0e08fc30f8c07045e08b438582c905960b541368249224a0edc0f58187012638c40068e1a83d705d42fb85f503d61dcc2258809104a2aec618800d18b509267468f6f1dfe3eec0958b7e8423187c0b6816f030e070c348878702ee05d41368279024244941db8bb50b1217dc2fa84e70896202440c881d0fea20048b68433099a0aec3764179977e099c3a2802b0d5612bc13240a380aa18546508179014608fc133825d0f0e07c40688187012605ac0e88cf10ec21c943968211176a12ec124830104d6300a180c23f0db61b8c34d8df0849308fc64e870b1c5e003470c4211847e0844779800d1ecd084664e870b1d15028e051816c82f301543c381f101a2061c049816b0386300c00a81732042383c0068e2480ab01546508178834b05dc1358359223905e65df81871466070c133868f034a1a440bc81770f0e09b413c8121224a0edc5da85f70dc61ab424283df1be612f437688270fea182423b412182423bfa0d2cbbf030e28cc0e180150d2205e4669818b84923b8a0bccbbf0147061c068405599420844381820701460154310800d0a1a06943f0817921e63dca02ac0a3009a3284108820700aa1c0c0d2405582f2062c89283b7176a12f402a8027048e430415dd0f3091e0f441ef4247875211c486840559a1e344484f848f21e601541ef418ba16e42ec0c590968147328410882070e06028c0d281791bf6449421286c91ad6298c886850d05ba43cc7e140a3994208441038703048e0aec3d580a285773be484989ad2159091e0bc8247076e37a40fd8f0305763c1a123ceff216e26b484b4207840e091a16cc25d018a222a123c015048d05e613c90e3175a18a40bc81b9071e000a15dc48f0751084665085e10eba0844164822f046208fc135816d0dae2c6a152c56f0e550a6e095889d16fe1a52143c125226a44bc4458694820b176c30c866d0ce61a1c3b281048137084433580d105921a1c0c380e1013605aa140cc071b05088e09282230eca07440b5816f0346261a124c7871095091e0f881c68447083c31642118eba18641f6852502dd083e09281fd03ee07442bc4207802a003460387871ead071e6038ee28317123c19740ff824a07940e0402f83e23bb200ac5c9002a00bc07f8129006e10ac55e402f8e4e00bc0c58dc6838b33e4164861907ea268441c850d0fb9062e0c58727005e03fc006842b09c23d2a036c1030e9e065c1be8b4d0cc60e8c0e288aa805f005403680ff001a00bc09441b3801a040c3a7819706fa00d20cbc411133500be00a80371ae209dc263802e80db03fc006819700d906966f98bc11be206cc6f6419781fe0034270818b0856360a0cac1cf03ca03840968b7e8313021405c40ff831603fc0c48d62831706b400a418989c235aa07fc015006e088a07cc1f104ea355a051cef31dee30940d9409b8386224204bc17702ea09ac0f4834e806b198c17a8af0805b43640b787df21bd00562e48014804b35fc3c38dca802b) (ReplayFast.packedGroup 6 0x9dc11f8f5500d214840938f0e831735dc13b881121d21ee208cc20702320ac47724119900a0b7c6ef40d3802a015407d8039001a04640c5817d03e23b9476f82df05c208bc0698ea68317081c00187b9113611a208cd08b11363b8207dc0fb023237340a2c2cd1ae9046600681dc81f700e407d811902ae00e43f08055002a07c413a814521e6143416d82231e363c541818e94828b3dd478b82df162e049a08cc0fb02ae003402a81f104ea35a4879850d0446355a07dc7e100aa005407d800d0fc2046424790f30a1a062c44d814508d2185c32f418b8f722abc115414591360d946b341199ad2226c70240fb892a000c00c8d3a81cf0dd41b9826303aa1b42069c23f024d030e10787fa812f034c08c4039812e005c0618055012e28cc01c81d903860054073905520924194830802707de1bdc86840e78186015404b8a330072055c0e1826701ce009c13a81bf0592051420940e78186084206ac6c712060b1406a40c380aa025c519803903b2055c0e18267002a030c34880e701f6009c0df82c9028a11642d783ef06c218f47d1414595e2088c5bf84b503ad03ee00a821b208d039e02a8a3303b2070c133801501ce009c07d86e504ea06fc1648a1f0e6a3f0207dc0271466070c13386e504ea3eac0df82c9143d039e02a815704ea363c5788a170445030e02a8097146600e40ec81c304ce1e4434880c31b8a009c0738dd10a3a434476a906d0992157a073ca3303861a4402a801520a641440738ecc8187015404b8a330072076413387910386030c3728c071c0d030e01c80971466049402a81d904ce1e440ab80150186072c0818af1044644bc25a854b001a0362061cc07214500e601c8dc7012e28cc0e180fb004e4394124403981f6025c51981c30072147406186e5121a350a061c039012e03ec51981c30d22005437280c31d99039e26487b0818703ec28e8015001a29ac79f403981f6009c04b8a330386099c02a8015018639bc01c90528187025c07d8a3303861a44061805501ce062c7478e1d067605120c5ca330386009c133803987e200e2073c097177e061c51981c30d2229dc0d240c381f6025c51981c30d22092428e86e501ce030c7068a6b001a388a073c09704ce005451981c301f609243728bbf0d22049410e8ecd0d6a3e6c073852d0536062a124c0fb004e015400a82491cde046c829424980aa025c00a87b91466070c34888110455069602a8015034a3b9210dd05706523b3a07dc097177e28cc07d8dc5030e070c16f8273037e00640068a771c4d072e16f81ca81f7005402a8a330386086c40580fa843739c4823832d20ed072e41084fd1b1d049e578888b0a0612e42b585730446075459640978e4e0aec0938295004e072c124809702ae015410d906103b216dc3a682d1054a3e72168c21307d61f3210dd0d1046e086a15dc29504920ade01382b185be2ce2152c22305622cb214ac1cb0423084482a41cb824e09241c881270492025c0e58c2d047e0a545dd905a852b30b411f8bbb03e20c8476741cb839600bc82d8787001a3d820e5c1270492025c02a8015091e2fe46c782950afe0b4464e823f065e072c0b7429583e2055c02a8787052a3d7c0068eea8493025c09380550492425483282a5215e015483287b519b60b5c7b642a5804e01543c3827519b643447b68fb505763bea124c127012e0a941248093030e015415b90710f6a3dd4518800d1e110ade02a848f0dbe3744616823f00aa11dc117850d05920ada124c097024e0a9402a82d520e2336c3c3824885ab009c02a82d5037e070c0b7823f045e1cd483742d585921b7c247805508ee143415bc4291b350a9602a90a100aa417402a827503e21e1c8798d8f1de20aec7b2429585c211dc6c782378a1a088e08188ff0851055e13181d502dd049e0ab8055012e05c41118127046e07646168093167a06be4a881ae846f005411b907b20f20b543939048846f005402a81f1004e05c428e8649046e095c0b6816f038606fc1648235056e1b1a11bc3eb054a01a414a904d04ba2b340b6838508b1049e1118015012e08dc17f9079185a095c82482df0f6a44340938f5085ff005483d81f11db60b54824825702de070c0e586b51f490b5600a81f11db60b7c3c38275159a3d447d282bb8a1a467a11bc22302ae009c04b823703b219241f58350846f055c111851d002a025c15d8257221205bc0c381c316861ad42428af11f5208dc7d342bb82ae088c28e8125004e005402a809703e219241f58295054b413c4d19086852b01a48268ecd159a0b2422c8b7f165a04c40f24223802a015439381f11dca414c3c381a482af025c00a805520ee05c40f88ed902ae05b40b781c30d6a363c44581cb039e271a0e5caf11116040c09281e5026244bc06384b90ad603b20abc23f04ae1642093c00d1db5025e3938157012e049c82d88491cd5049e02a801503e2088c82a90651cca3b4400383f1134221ec4778101024a109483081cb024d088e2478b910446009c17c811b1cdd088e3d68ece82af025c0ab82230e163a12111c05502ae025c111870b07223a4a124cf09001a3dd2111c70b1cf5055e04b815703e21e1c3858e13001a38a2108c7870e3608420abc055091e055c0138b4319b61e1c08d81451c39055e02a870b1cfe226c3c381571c21025e02a8015012e))))) (q (q (q (ReplayFast.packedGroup 6 0x546af8025017a0082083c18d0dfe43aa07dc21f024d006e00d8015020e03ea093c1df0cae0c5c11d4107820e37540068570820f374c0068dd5006e35dc535851d1bbd03ee00a817480af18643ae8056803709b404e801a81bf18845c9834b086a14dc295829d093611fc06f8560815f13ac2958336813b12a412d8a65015e21fc356401b84da006c07d8015020e0274012806b0c360d2c3fe8d8d0cf20c42083c02500d602740d28837089a186c02a87fd0cf2049a04ec02500d60f3c0b88ff11fea186c310809d0ffa14340838fee81f7006c00a80fa824f1a9409340fb82ea00dc07d800d0286188c6e98dd9004e125c0d1818b0ced050e012817114e605dc6ee827f1aed03ee0ba81a50c46009422680fb006e049c0a18dde834b00940b88a731069057e4fd8e4c81c71a9469d40618512151406983c30206120c2148b09009e03b4267807500c2018c14e80e2805f186c01741078bd63df200dc7f300360054066c03702e9006e2f08b350bc2006c00a80cd004a041c41080ef209a3f6c22c8a52820f057c6e140cd804a370c08380b710420c4406641a394a60b8c6ef40cd804a3fa47f780cd1fe9041e08380271ba5041e00681071bb2062e0e48a531bbe376c164810318ea2dfc1f5818980b60112083c0251fe23fbc7fa8289020644bc163823f020d006e302801a82eb00946d0401b82ea00548238e61209a006c829417581de005401280fb089a049c0a18ff5092e42220a1c70f004a3fa47f8883f1fdd049e0128e45092e39d208cc24d0ac1043e16f8f70820f12142f441019b16041c6ae40ff8bb6068c1568687140a183207bc2ef0c3203da07ccdf11bde31d46fa40e7a2e208d2072d17b0a95035e21c80d583ee086403340d3851e034a066c2e30a46033410940d385da08f2045d0b90c0a42fa034c6170ff9015621f882a804b1c9c012403981aa0962017c4350b19009601280151b8600bc0b8803901ae034c012805500d2022c0498c2d03b209740c3817102ea07a46e2835f035d022e01c80d700d2055c017817101a6009402a8dcd1ba2372c6e28431004e0fbc0e18213054a362a034c01500aa009401780690faa37146a1802707e222ec3028ec907ae0ecc1d38dcf0d423722034cdc51ba2372c6a1801b8202006a017c1710072035c0698025005e0154034815702fa022c6e68dd11b96362c1718308811715141114069802a015401c802502e2035c069802f01ca185c3ea877b0e4637240928069011503966e68dd11b960fdc6a140d384be1eda012c015004a1e1c06b8d76804b035c3c38a130f0e00e402a817101a6039407382230a8a143406b8d7901fe009c1ec83ef0c0a0092072c0d701f2035c01780390f0e039401c81078a8a188207dc027003239c2069c0d301ae1e1c00a8d7681a7034c06b80f98f0e284a06bc00d005d034e02a803901ae00bc0698157044614ec092800d020644bc07c83cd01fd03e6081800d020e175c163849d010201dc51180451086118c232860c81a700e4017800d020e034c1e680f901f503fe3c3828081f700540068787092a000c603881481f3151450c8425064a12743f640d3807200bc0068107002a034c01c800d0f0e03966bc88311a75034e00681250c2e15144328b0909061204267832501020f8c23284630bba068c14382630112013c09880ec8187135409780b8805f005401781f11abd00be0ee80f9005e030c01c805502e2039c1118545064e009c02a8171005e030c07382230a1a4344013803900aa088c2a2850d03e20a941ed81c303b20dc41c181be805f00e402a817101ae030c0e080ff02ae088c0e181d90a1a1514009812d16fe0b244ac8055005e1a447788acd1dd5030e01c805502e2034c06140d781aa097a061c143002a07c406140d58952099c274806481a715140098c3701aa0cdc06940b38a5e15ec05980ec81ab151426a89e308fa170407980ed067e0622069c54501a3120c24080b3102603b2045c61b011500e63938038818711a400140978daa3592045c00d024a05bc8978323172610fc06185db0082112201cc0391b8e00e41f9803900aa358c44d8df480d319fc30d8a8d02ca025c0e84039807201a40458bbf030e099c02a801502e203440d88ecd001a3cfc0938c2d01a6333c82840d1977e061c1338055002a05c40688c2d0362035400680d319a629dc7ab40d58fe6071a068c01500aa04645df818702e200340688cd31eae1ecc408408b80d200e40458bbf030e099c02a817101aa035c61680d31aea333c6e740d781aa2efc0c3805502e203443dd80d70e16333c73640d78e0e388a06ac267001a06c46ae408b80721f840348bbf030e099c02a81710116035461680d319a6360a06ac7e11466070c02a817101a2301c7bb832d1c6103465198bbf04ce03443f782830c2e240c13284b50d56004c19280d707c9022e0348267007201540b8800d011630b406981b1180e35aa069c267177e28cc3c880d48117003413381b11466070c02a81710116301c785832d1c35022e5198bbf043a099c06882830c2e1fbc13286c7021e1aac10282c301ae022c1f383e501ca109488080b880d303ec00a806901a63cfc02a8015024e055c82989e7098e3e6c11b8478824f1f5416740d3802a03ec034800d048d01a606980fb00aa00540c58ddf00aa005416f90e9045e) (ReplayFast.packedGroup 6 0x20c2f18db50036001c05585e10bc61f8c2708e5e81571c9c003801b0bc617842ed814101563624071902505ba33e4349904081c71fa45c58cf9080a36ea055c5490d921d6445186610e3d020e00d85e30bc2001c2708082814700346b9408383de10ac041409b89c236fa041cf3b001a3b2a00dc5e31b6e0054003c007004a020c051801b01c63faa00dc0a30106001c2f080ab0036026c0ac81428037001c04185e1014602ac01280210aee006a055c0251fe600dc07e40a38106001c01285e10bb6420c7f6803701de4212041c0070bc2176c04180a3006e02ac85590a901df1e4c02640ab8156001c08080a3810603bc0034083800e00942f08083014600246d640a38106001c2f085db0bae028c012900f004a1ae46378ffe8147020c00380ab0bc2176c05180f91bf5028e01b80a302030edc34540a3a17e425c1ee83d30241020e00380250bb6020c004809b809a09e4001880d21c5020e33e8bac800f04042f085e3000e40b426285db205232d465c80ab0d1e020c1dd83b90c5211e42c183b0810704042f085e3000e2eb481640078202176c2f185d7000e020c26288070dea18a4557848b090e11e428685191b720edc76483ab07d61094223860907c21fd465d8cbf0fc9020e2f085e31b7d001e080809b014602ac2f085db0bc6020c81d80f9000e002472f820b1fad03e62eb86b881070fec07c85db0bc63424557876b01063b1207cc5db0bc6001c0048e5b04163f42051c5e10bb6178c051409b820217842ed85e30136028e82283fb2079026e08085e10bb6178c04d903307f640c204dc10101f2147c28680ab0bc2178c05182a3013600ac24286291b7d026e013810701360584001409b8206288c07680030136016c0c841078386078462c81be8147040407c851f0a1a02ac2ed85e3020e099c5198bbf022e3e540518f92822f087408b83730586222c65741078156176c2f1817881f3009c3d48100815702ac07c81018bc636da07cc0ab01f2178c6d940f98bb6178c07c9039076e17842f18bad208503e62f085db0bc6123c07c8629207503e62f085e307f636fa055c0ab0bb6009407c8ff1210200dc069908a81f302ac07c85db004a3fb42f0908309ea013207cc0ab004a03e46d040fd81a6423207cc0370156034c6ef40e3806e034c83f40ab8bb6009405580e3214e401c01b80d32161038e05580250bc2176c07180f9076e03f45d6901881fb00dc70240f9804a403401b90bc81c737e41db8bad004a034c80c40ab8156038c2478307004a00842f083b7075e19c4262800d1e59038e01280ab0bc2369401b818d084242cc069c42702f60132055c0ab0bb637b2055c5db0bc20dfc6fd409d885635ca047c4a90e3203f2038ce5b224a395202bc6bd04b62bec19f8af10122042c17d404d8286015c038804d09c6023c0068dc7029e35d2026c14300e2015c04e804d01a602ac1a940d38a8a120424184850976117c653404d813a01c4026803701be050c038809d009a002402b838906a6109c08987311b92061c44c85bf072d02ae00f80231d4901360a18071001200dc02b809d009a02ac05e8d5c815700346ba8dcd059a34246e388b91b1501360268009015501360268dc71b9a00340a2404d809a0024684810081572abc0ba409d828601c402b808f86aa3712038c02500ae367a02cc103001a22d202bc143004a015c03580590012023c2c286bd04b62bec08382c9067e1a9c038809d01560bec1ba810b062e1962055c171111602ac009409d81d23852038c009013a038c006817700e1023e0478009020e0fe40748d64811f034c0d1800d011e047c07c408f8012041c012806b072e102c1d98187034a1fc401982af12e21274047847f047e12ec87b83b10392109481b8d091b2906962eb86171a12366c6cb8d931b2a18340e486750879068e06980090e1e03ee6848d3c81a7002443380d30346002401283f90206358c6b4848f07320fac3658b2d008a185c07d41a381a60fe43528d3881a7034c006817782060f0c0d5817704a244ec11c4177a25e013c11f86cd18e5047e0048b930696053c1f58d7f1b0231dc24b40f9804a01ac5c9834b07d637bc0e480f881a7002443380d30e1e353c16683c081c7034c006814f01c5034e3528d4880e3188421f8b9301d20d2c45383eb0a9e0e642dd8071090a15a202cc02500ae0f3c0b8861b00b1015e0a1805701a605dc0d183531042007c2138113030e0e246b08de3034a379c12d828315e2047c24286291bd10696166878a834705dc1a98821003e00240818de11ac212fc00682c7090a12741cc83eb008a062e02d807714e203b20bbc3530032351a00ecafb04b6007425487890afa0242094c25b0b160c6a069c14306aa015e0a180d300ad046e012812881df00946d240d3804a188c33e8021001a35c406786051b59015e012814300ae03bc6d1802502ee40143e4875715f6283c1649017004e046c0df8649061e393202bc0250286034c02b8ff7004a00847fe82cd10b1015e0128177200a404c3e4837f05f21d5c80a8057202d05de01287351b49034e0a180251b4636a41c480270042434467483ef0a1a120c24080d302ee1d24109841f1b5d05de24e800d048a1132069c2e901a61d241098dae81a70a2401080d3078636bc2268dab009e01d439d8c7482eb1ca470641438036)) (q (ReplayFast.packedGroup 6 0x22ba060c10300b2128c24e805f03160114006805316fe0de4076811d00ce0d04441408388520c54111405f8106016424e84a3094e040c009805f01b2020405f81c3018200940e781d501e204b45a78b7e825b0294096880f1115030602c849d0946129c081808300be036404080bf0026142c25480530182222c4d891470582050c42185550d0a01145c086108287017c24e84a3010202fc28580130182222c11f84a70042070c0a140c180a602945bf83170ef20bda02fc0130a1612a424e84a3094e014c08180c103b6074c111874d0a760b4c022805f07922e044b08159025a2dfc1a28ec082b3076401081d303b6070c029804f018a222c11f8843058205463088143a1ee29cc0ae40c18a16014c59688cd05a60db429d812f0b81020e01880c101060764073c36d11990306008850b00b212a424e84a3094e040c06c808100ca02fe51184671659019601885e300a6040c0ea806106d621cc0fc8181225d01665788663057e3474029810300b2288c59681cb07d6119c5bf80ed0406180418a850d00ca0db44548659004a02b60078079a1aa36d202ccaf10cc60afc02981c300f2003c02c80251b6a079409889cf16fd01e6081807900220b1a03cc05315e20c740e18663002602940568b7f00ca0b2445480250361018617b80ea80a708a40c680790382014c2a280610901014e02989cb038d014e0c6805302a20da41b9825514ce0b9c52080a501cd014e03c818d04520704114804d031a056405f8b7f14ce0b2417680530042356c06081431b7a094402781a307d606ac3e581c92056439c81a40c184b60302029c10301da14cc058800d00a6222c897811505721af2029cb7f05da040c0768a6704a2013c0d18c7300ea067c0298066822b2bc4258888a817f0304058818d02b208fc12d8dbd03a2198c24280bf14462cb402d83eb0042329c427869e817f0744331818d04b6095411f807902b208a40e181df037e068c10e82210a66166c25c81150a0202fa0e8c18d02b20954128823f00f208a408180a50486072c0e181df037e0db410e822114f203ac47d80bf8f9618440b180be839702940818a2300b61964894836d0e7d071e03c818d028a36d20e0c04d1b6906fe310842903860b240c681b19ab606ae00f81be82a301e40c68159020600546da8407036104fe006912e80f301e4060c23915e2222c281833080f3040c12882550356013c0d1836d02a201e404383cf020607042e185cb0b76031c28381c7027e31cc0e980c0838f16ec2e191a10bdd070603c80870382040c07680a50206249a0e0c3eb0a1a01e4043818d028a040c493800d035f356c00f83d882a301e4043810308fe02b4163407984aa0944081866302a212740d5804f034601e4169855b0a7603b203cc25504a2040c0a881ab009e068c33184a3094e12140c68145047e0f3c0ac841d00f2010c0e187cb02c63f2c3628fd282a3198c0a8825504a205640818573165a068c0d5827d03bd0546331825504a20f3c081815103821d540d741c184aa094408184ad032e02043a78133032203b41768597009e01d4639821500cd06be12d825504a2040c25c81ab0b96013c0d2c41d03450546331825b04aa056408181a5097211ac0d78151036301240d181de82a3040c2088081025e2dfc076823302a202e20d7c18d002506960c681450cc6040c2e584ad133a0fac6d986630a0213dc0ac839f0041068e0818045043e2cb20c8c10308522dfc2cd854b0b8615ac33180a5124d06360ac812280c3127408185451166218c241806110b501665788663057e0164454914702f30c543c140f1801a03c20bac51102e903e607c912882ef07bc6ad4175853e36d20b8c1c90ba504a60068d5a803b04a400e4167955e356a0acc10304ae05b4445816f058607941768873046903c600f8d5a81d703c411280ea812f012c04b40179ac61aa40188017098e35a423a850f090a0ebc1d983a31abd052e31b8d5e810744e40e880828287040c578888b0a0612e42dc85c50a66220405289c28243050c15b81208287045c6ae4121820e35b208bc1210286052c018819d022d050e0a1814b828a356a0a1c1210062093c0a185df033a4514305814b1252193c12985a28297206c4bc86fc824317240a28d5b0062447c0a28d5b028635a413582910526048476e8e99077a3b8a090c1451ab60a4c1488120828b08a402641438452050c0268d5a8287005c018414180320ac2028c051009904866aa8d6b026e359208fc727004104660ab8222822f093c14985150aea005c11e81670ca2092a083c6e91ab6040601280370041020e041816a81fb3b340fd904681f30afc161816c81c7111488440b78e92001c05b40ab880a12641ce40a9804a01aa02ac7f30c4214dc02a4083888a07445ac4073806e002400a8dde803700547ac4007800e0054041801b00e6175c22a40738bc2178c0038083066a397c00c80a900e5020e003801b0106178c055407380e6006c00385e30bc21e6a039c08300e6178c003801b01571784270903280e7001c07c80e300e619742f185d7003617841d980ab0a1a0fa421283ab1b7d02ae00380ab01f2038c03981bd0bae052c20184ef16ca04641f587e30bc2178c07e8e5f2082410c419904481fb43c400d40f98156006c2f085e31b1237041e28dbe81c710ec29f8a628157) (q (ReplayFast.packedGroup 6 0x2cb401d85490a1a0fac01f8485024601bc01b8078807f00d40298007017e2cb401d856d0a8202042a48045083a025401f88a502f222a2022c06d007f001c59683eb006a048c01d8549020236d428681ae8077040c076805b08520bc41758007007600fc02280350246001c596846b00b602fc511805306fa12dc1cd85a70b4a26c413481ff057a0b043378c110702183a02dc007017e2cb45118af1111622942b98081026604bc03f837b225100fe08180ed000e00ec01f80458cc6010e15f81ca807f10a417882eb020603b400380bf165a288c01a80530ae600fc0278269044e12bc07a8081083a1694364403f800e0dec466403b820603b43c0800780a6001c1b4803b08520bc4111403b807600d40e18123008a166c5bf82c90086016c01a81c3007601142cd8b7f059201841f580070682165c01f806706d20db40ef841915e2121401089590196329c5578ed880c3001c022859b16fe0b242dd85bd007600d4081836b00c2222c8d9899c80c3070c11f812312b2017e6da822f0099011602285c30b8a15ac2b68103124e00344ce405b962e0132022c03b006a001c1b4836d03be016c178861516fe04c41a6846b179a0dac1b4803500b2014c1348114807700d4003836906da272c0ef400780a6040c003804501d60c5c17b88a1008a040c0038053006a048c0e180eb05920c5c01d82f6808b001c0228061063e017a030c035000e00840e180590246040c030823f108a018c1bd80c5058209840ef866308d6196c25c85cb09fe267431f815080c700d40918061008a001c0538053020609a402789a703460884097829d0206018c040865b014a198a031c0590b8a116c032805b80b2014c02d4061808a017e052888a80b7152c1114045806a048c00381c300a6040c5bf80ed05920c5c17b8549007704040214007801a018418e803500a6040c0038b7f11061d3c01d819706b60df4454403b8206001c076805316fe220c29a8059006a048c030823f038600ec02d80370be6058a01dc5cb00ee249c02284b908b6098401d806680b7040c00380ed00a62dfc44185350e9e15242868059006a018418e808100c60254454848500dd001e081800700be0622003c13300b20184081805b000e249c040819700ee12e4022826108b6119401d80658c320192003c05b012601842e580630c2a016400385d880df048c23b887480cb001c3364063806a014c081806f0cae0d6c0d2405b8266016401a805300c20c7408182230a96016c0318045206e0a7403784af0cc614242b04061806a014c0818af11116229403084b5001a44bc43f837b06e6077c04682f716fe027c09984ea80c3003401a805900a6040c03781db00c2017c29e406195e2014c081804500ee01841be805b0e9e0bdc5bf4061820601145788059114a12e42b5805b01d900d6029810300c200d421480ed026204ac4418065039e07940f6825d111644d40b64065806a10a4081806101da04c4029812b11060bac0d98059165a31cc519805f009e097408a403580fa0184012850d006a2cb41f580ac806b00d42cd8b7f059201f403080250386003c021c9591b6900d60308103006a170c2b5800d124d00d60218b2d00c200d403a806500fa01642a58081114a0974070810503c9010e030803500ea01f402c856d10ba152c0ab8b3d06ad00d6032807d0206010c02281d90ada00d420e406580c2016408185c50b96065c03b8045001a116c49380650972222c89a8bbe80fb018408180990a7e01f4200899a80fb01f404cc06100a6040c07681190127018c364407d80c2003c029817d004a040c28685490a660204452823f04ce36f4049807d0089024e030800f004a22941338dbd0a92014c02c823f0a1a05f40cf806500fb016c5bf82c901750196081804300c209740f28131054e019a030c05900a6040c049807d008601140ea822300c215b42de84010a950186081807d008a014c049804303aa088c2b681cf03b2030420e853f053a026403080c7025a222c5bf82b501710186081807d0086014c04981d5002601841b5912f04ce019203ec0d900fa119c07840d9812601640298b2d03460754111807f0b8a16f421a854a817708bc05d40938182040c06c80e50b86172c4ce80f91386152420e81d901261f5c51140f981ca172c16c8195144603c63e0816a81cb036408180e505b2065459680bf010215cc2b68663039603b2072c0c100b2040c49389c30ad612e41338bbf11160b0c89740d98182016408185b90b761504076812f0b4a249c36484b90f8e0362060c10302ae030408480350b76150421480ed05e204bc07c888b04ba079402785f103d500d608180e506fa020433180c7006903962088a2d008903062c9805302ae01640c882f706da088c07285bd05920094081807f01e200d400880c081e3014c0ab805903220bdc1b688cd0206088c07285bd00fe0b2401284b70182004403240c1867a36d205dd023159a409a04fc05908522dfc2b5888480bf170c2b9892680b3014c0818059053e1514431834308510166029810300b2128c24e84a900be003c006818b008601140608111026204cc16980f108520c5c111806f198600940f284bb04ba222c05d809f1ae503c608180590946127402f818b008a030409982d307d6010c007800d09521434029810300de009403c406f80de) (ReplayFast.packedGroup 6 0x181404581b52119030e302862305be034c8718dfa817f054c09180bf02a6048c6d840bf806a370416f90e1018636f201ac5c90069002e0058dc4806b00d4393829f0c2a00d42ec80250bc636d46d88051004a332409440a980a236c201ac035006e048c02180bf015100d601a812300423f2c059c0a1009900d609180430e0611bc14f8709016600d402687cb0a220212059c241024600dc004804302ea02a6237829f0e110286006805080cf0044028c0350246019c0058051033a2b541e68363078d0146005803500ce006c0c1812302ae44e401fc44503d5006e3208050801700fc00d8035001602cc13d800f014202a42558d69007643a478040a98142006c01a800b0166003c0a580ce807f006c01a800b04f6132c007829f020e123457c8d8f1a3a151c66184f709be16842e7400b8016328401a8123001606740b6823f001e02845dd8f0a801700d4033800b001e00fc42984d6807f00d4005800f007e02860058aae807f3bfc4388ee2801700d4025812300ce00a40a9801b007e132c13d80a9075e028415584f300161e748ea403f806a012c033800f1bba35ac429803e80cf172403380350002048c06682b10f71033637480348167048c0ce865302d902a6380801a80cf000c00c806681070a8456a81e92265019e0018035003e003c69c40358036019c01a8083016602a401284ed156218e454340b3804a15142768054810700d400d8001012501563108020806b019c00d80b301a20364461861702c20154041816105be1a9c01a80cd079a21c472d40558c2e230c0108fcb053e015435c8fd081b30f3c06c8e411fa618ac04240d9810605c416f86a7060a36f43c485450b6a38da068c0b300ce034430b80d90282020a057c537015d03663fe80d881a302cc033808301a205240a080d984ea38da068c08305be350400c870b219640aa066d0e904f6397c3cc8706818712a421b87888167001c0338d8904ea02cc6c48853017f1f2c68440b3805202e2033c01b00ce014405f8811000202ca05fc27704e200dc87490a10f1e31ba059c02504ee43a4001823105ba01f46d7894d00d5019e6da80270006014400d80671b7a1f2c6da81ef016602dc6ce8729017102ce16e85570b6a431c118822f191a3224100833303e609bc37840679b6a006c2e482b71b8232840d680591b65006e00d8d7900ce35540598803017d02ce05980bf80ce004a059cd77024600b60a48339094e00b442982f51051019e0078067004a02cc14f861b087e286405f882f01863d548708f2081870054033c29f0c3610fc50c80bf1e62230c1898066817f35cc01284931a1235ba059c29f01d22e4c06f83eb0166361425582a91e62009406980be81673cdc715810f004a1a9c79340859b6a020e14f8dc08037009c001801b0096020a00dc01b004a35ca041c5c91aed006e00d83551ae1006e091801b0b923cc200dc027017e00dc0bd801a81030a7c2a28c370106171c67f80b306ee020423e89e301e603b431d80bb010a030a059c5450165020e00385450c2e034203fd0d9094e04f43ef892680a300e403f808300a1023e00381a08107009c255800300d7001c2264051895600e403f80cd1b6a0134035827721d2020c49780512001020e7f4803720ed01ae0668db500723c8c0418f6501de3d8c0358605011d033601c812280ff00e4255846f0e1201fc0108031019a01346848009003a4072066c6bb004101fe007846f0e1212ac03f87cb018314446da407f88de1c24684807f0181032e0a28fca818f08a402682fd0d7e3972062c1171d9903060128015031d02fe00a8f2081770ad40a640b9800e3502056ce5b000e3e4a053c4f1055e1da2052c0630005026604c8f90813f1c9c6d84099800e396204ac3391852129c0a4853710521e7c27790d881272044026408d86f603fa043c36901ed020e03a87e680ff1ebc026407d804a1d5a03ac0251b69005e08b801680e3009c6da406f800e3e52036c55303cd01ae7b280d31eb9019e79e8f390c563882032c0071ca9018e003816080bf017c8154061853e33246da405f80461a8c80e85f3092d016e2708d8280b336fc09b8db880a7008c00c8e36808732843748059053e014c02c8d1d053e010c0128037000e3684242861f004a051c58283991ff20fc40af40598dd2010c02c8db300b21ba4029877d0086016c3858e5a80b71d641f586c9084a3c7c03840598086046c0668025006e01ac02c83b7224a2ed46d180270f5211c41e8839280b3009401b806b1ff221240038e4a80a7001c0218567008b1f440014043802a011409185c9114636d40f780431ab501162e480251146110c6da802502ee0094021cdb70856028a01fc1ef1bd100ee2658472806b3f2c3538e54800f014c0038a23017e00ec01f80351116016c5bf863b00fe010c1b591b2808700d40038a230206016c05f805300762dfc31d807f001a220a01ac007007e2cb402280bf0ada02042cd8b7f006a14fc164850d047e0fac09190d500bd00fe003803500a6229401f80430cc612bc4d888cc808701645bf80070086229202cc03f0076001c452805301ce180201fc03b000e2294022803500a600fc3c1866311b20c542578268808b00ec0298082807f1424452808700b200d402980070b8600ec596886f081a1e0c18a8561115100ee01a8059000e)))) (q (q (ReplayFast.packedGroup 6 0x36ea006c153001a187c017803f00c600e2006c03d008a00346ad81ef116e36d2022c03500d2350201ec09d006700146db402f806a054c1c487cb005e370401e8496805f072487b823f02a60e243e588f3008e00d401780490e061ad471b804f1b7a2bec35e849700660cfc00f82fb008a042c09f404f8d6a061c247872f087a189434c86750bda0ecc37186110159011e00380491a8100be0028049008e407c002802e808f0014024804700460262023c1530712011a024c15307121f2c02c8034807f017c7c7403d804e008c6da80b11b1100e6001801900c900d66d880350e52350201ac6bb0063001c6c4402f8d46026200bc00f00962abc00b402d803e005a014c7c91b65004e09180130541006e002801f0d11004e0fc80aa801712dc03686c2800b001400980bd000a002c0098031003604046b6400b803600a400281010026002c08b8ed51e0a0e0c0698efd01d208240ad400b802602f4002c00500160252002c013005a0014000800b005e370452982e3011500be005801b00c2356a016c00b0036059a009c01b004200940058013005e00b46da402f8016006c010802502ee004e012800b002600f46da40138016006c00987270102002c012829f1b821c9c01a823f007213445dd802e8073002c0128727009200e46de8777007d012616f82e31f1900d630d8035086a15740534035804a1c9c01a8275005d00fe0058025012900f600d8cc91ab500c60e4804d05be22b48748113003b05cc0dd401b8166002c0148dbb001600f4018801b003a00fc0248dc1032606b47eb404980163904255883f1b7900fe00d80310016007472081cd007a12ac6de8db505e6021200ec00b007a12ac6de801d1b6a021432a8b92803b00a4005801b02e200c423783cf004e0074384803f041a370201fc00b0062064c00d81ad038a397a00ec03d0036007400584ab1b7a16a46e0872f1072350201ec00b003602840178031007e032c01e8019008f1f2c24b403f8e1600f600d80a1005e002c01887cb0052395472080c71b6a01ec0298496806b002c71b870b1f1d00c60508030805f002c017901c806300c41c384a70063006c0058029006236d404286210a8a00d48158e55107a3e3a01ac00b006236d45c9802900361884295842308ce11942a28537053e10fc30d8035005e006c2b2803303fa07dc47b804f0cd2094c22b85db0476085c0d48168806b002c0188db5172600a400d86210a56108c23283eb0a8a10fc30d80850fa217841e6866d03d2002c76489bf1f2500c600d800b005200c472e8831205500c600580391b7a006c0188e55039a24ac0e28dc08063002c3858d40805f002c3858e52803b0034018401b805e00342e4803d005200742de855b088200d424084830b3e035400d8727024d006e003801b001600a402480470112017419589470c3200ca01ac4410ab6001c00d800b005216542cc853908fe035401987270656049c44b401d92da001c01a801d0036002c014886b0aa2021c474813b1292036c01f847f0976137c1a4804f13be035201fc01b10d6002c01a801d005225b40038551010e252406d82c9027600f424e810d00ee035c02381c3024e256403a403d806a006c005802907d6269420e85bd10d614340a28078806b006c00580290c422e4c21f8435062614dc2a282af001a12740178349058e0cac01e856503fa07dc3888948805f0034028804d0069006e017801b001a00943938030806b002c6d8401b8b92006a018c00b0151006e003800b001a006c01881450f9500c6006805108de1c24005804d0181006e02887cf117d002e007800b00ce0044018801b05160a5c3d38b1f007d006e018800b0022019c00d8035033a066c0cc8183009e1e9c58f403580ce00c42f1818503f207d406e400b806a048c01c800b19420674007808d0052019c0088ad5163a02d402884a105420374003807f01760d1c047804b1179023e02880291e7e3e6c22c80c520a6413409a904e80cf00d4007808f0b92019c10380c8811f00d4033870b1a85002e008800f006a048c028808f1b9e002c0288dc8801701446ba8051019e002c391408f805200d41e7808f0d8203f40fd804b06160e5205ac1f503f2048c014816b163a03748c24035824600d4142828d0022095c057c23b0632038a055c00f0062178c2228633009d02560148dba805b214c04a400b805a002a047c1ef0241022e05c8d8880d3001402cc019092d011605a8d5a8053181401440358472095c091403386d60dcc17d8cd88053172402c8035028a36cc0148035018600d40a28cc9088636d2014c059006a051446180290066023c6d94033806a230c0a284431ca900a60148707000a0112014c0190052185c01a8145006602bc27c80ab0006003c3e840598e16022c0348059006a05143ca80fa8117110c02c8035028a36d44248d4080b3022c01a83b70bce051422186311b6a332408b800d00b235ca045c6230115030e0078116811f05f4091408b806a05142218db8808b047c01ac03500ce023a01ac08f00a2022c2e48045006a090205fcdb50f9631ba01ac075004a00d415b8dc0808b0284010802502fa02846ad801f0089023e02684431b61022e05f804d00a202fc2e480c30116023c1a981b7037226ca047c1530b9200d422c808f155e0034772408ba1c6188c06180350c3e) (ReplayFast.packedGroup 4 0x3c0258aaf012e35a200cc26716ea0b92009c011001e012c009400d801e012c008800d0027000c0028019003e006c0038e12801b00440ce8bbf163a012c56a8929024a34240098d8b000e00ac0064013847e08b41358012804f008c00880290066009c39e8d76804f009c001802f10d200c2017c02f092900ce6e980051baa186c3f982ca8063003c6af402f800e3c3a015c1e30ce208841d981a6805300146ea4023804200a413a8023004a00c2014c025013d008e01287d1000600646a040218046048c05f8005004204e40a78abc8047008c0028da4804700ac0148fe9004201542868022805701343f08abd004100a61e78da100521f2403e402980d631ba011ca6b10a900367118f4708c23d22004c03502a600cc0048db5001a008c01480b68047008c0a9800d0149008e0048070801b00246da8177001236d40198153001a2e8405b400d801a00246da80330086370439b80a2801b00346dd4009804600bc00482db0a1a185c01990f31b7a0acc242802b00ad008e00481bd1b650026004800d005e008c03740098012000a017c00d005e1a9472e402f805e002401c87070066395472f84c5175a0fec1d883b30d42396a01cc617005e00243f786a51cb61ae472a402f8012003401787071cb900be3498032801300246d9800d037a)) (q (ReplayFast.packedGroup 3 0x12dc5198267001601040484007800a048c0098011001e006c00f801703de020c0108d751af635e413a8019103e35bc2f2830d1afe001c6c2862b1a750086002812300260044007801b003e005c04181ef0856371c6f68df11bc209d401d881f1b2237cc6f780070bca0c346a4862b1be9006e00285311ac5004e09182570026003c0164013802e048c0b6801302dd005e00b801b05220a643ba80208037005c00d838b004300146e3401b824644e412b828d015d0066215805a802f048c8bb823f02fe05b2009c1c302ca2d3c11a400d804600840138443002e0044002800d000e012c0078aaf0d110036009800d0032) (q (ReplayFast.packedGroup 2 0x24002800702b6000c16f80728017001c01b800480130134003c00700120012003c12302a60016002800f001a001c0088075004a002c0d684c31b810016002800f004a00340038db680231fcc005400f801e0032005c00d0016003e00a800d000e3672005c005000e00946db80250136001e00381231112) (ReplayFast.packedGroup 1 0xe001400580bd000600040048093045500260048005000e000c16f8113177643a40aa801c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h119 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7545,(R u1 Z4 1)⟩,⟨(R u32 Z1203 32),Z5302,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z6090,Z1954,Z1954⟩,⟨Z2671,(R (R Z6876 u4 4) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R Z405 u68 68),Z4807,Z7756,(R Z405 u68 68)⟩,⟨Z1383,Z5508,Z1383,Z1383⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6340,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2869 119),Z7016,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R Z697 u10 10),Z5063,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1520 32),Z5727,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6566,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z7162,Z3104,Z3104⟩⟩,⟨⟨(R u67 Z972 67),Z5179,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u96 Z1655 96),Z5866,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R (R Z6776 u4 4) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7404,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,Z7582,(R u1 Z207 1)⟩,⟨(R u96 Z1242 96),Z5356,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨Z2748,Z6919,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4902,Z7816,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1411,Z5570,Z1411,Z1411⟩,⟨Z2168,Z6380,Z2168,Z2168⟩,⟨Z2984,Z7066,Z2984,Z2984⟩⟩,⟨⟨Z743,Z5086,Z743,Z743⟩,⟨(R u96 Z1558 96),Z5761,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6652,Z2314,Z2314⟩,⟨Z3151,Z7310,Z3151,Z3151⟩⟩,⟨⟨Z1024,Z5211,Z1024,Z1024⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z5960 u4 4) u68 68),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R (R Z6796 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7439,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z293,Z3879,Z7625,Z293⟩,⟨Z1311,Z5389,Z1311,Z1311⟩,⟨(R u119 Z2023 119),Z6242,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2780,Z6946,Z2780,Z2780⟩⟩,⟨⟨(R Z590 u4 4),Z4955,Z7846,(R Z590 u4 4)⟩,⟨(R u96 Z1452 96),Z5649,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2197 35),Z6420,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7096,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z777,Z5133,Z777,Z777⟩,⟨(R u96 Z1600 96),Z5801,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,(R (R Z6718 u4 4) u68 68),Z2337,Z2337⟩,⟨Z3182,Z7345,Z3182,Z3182⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5258,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,(R (R Z6001 u4 4) u68 68),Z1858,Z1858⟩,⟨(R u112 Z2476 112),(R (R Z6817 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3514,Z7482,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4757,Z7713,(R u67 Z343 67)⟩,⟨(R u74 Z1349 74),Z5448,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2065 112),Z6290,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2830 119),Z6982,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5032,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨Z1485,Z5691,Z1485,Z1485⟩,⟨Z2242,Z6514,Z2242,Z2242⟩,⟨(R Z3051 u121 121),Z7134,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5152,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),Z5841,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R (R Z6740 u4 4) u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3250,Z7374,Z3250,Z3250⟩⟩,⟨⟨(R Z1144 u85 85),Z5275,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1918 u97 97),Z6031,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6856 u4 4) u68 68),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3615,Z7516,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3741,Z7550,(R u1 Z45 1)⟩,⟨(R u32 Z1212 32),Z5306,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,Z6108,Z1958,Z1958⟩,⟨(R Z2675 u114 114),Z6886,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z4848,Z7762,(R u74 Z504 74)⟩,⟨Z1390,Z5530,Z1390,Z1390⟩,⟨Z2139,Z6349,Z2139,Z2139⟩,⟨(R u119 Z2876 119),Z7022,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z706,Z5067,Z706,Z706⟩,⟨(R u32 Z1530 32),Z5739,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6608,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7171,Z3115,Z3115⟩⟩,⟨⟨Z990,Z5184,Z990,Z990⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z6780 u4 4) u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3859,Z7591,Z247⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨Z1981,Z6144,Z1981,Z1981⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6925,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z545,Z4910,Z7821,Z545⟩,⟨(R u32 Z1420 32),Z5576,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z6396,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7075,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z749,Z5097,Z749,Z749⟩,⟨Z1572,Z5772,Z1572,Z1572⟩,⟨Z2319,Z6670,Z2319,Z2319⟩,⟨(R Z3156 u121 121),Z7315,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1037,Z5224,Z1037,Z1037⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R Z5970 u4 4) u68 68),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),(R (R Z6801 u4 4) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,Z7450,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3883,Z7690,(R (R Z298 u66 66) u69 69)⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨(R u48 Z2035 48),Z6252,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2785 u114 114),Z6952,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z616 u68 68),Z5000,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1466,Z5660,Z1466,Z1466⟩,⟨Z2205,Z6428,Z2205,Z2205⟩,⟨Z3031,Z7104,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5139,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5813,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R (R Z6724 u4 4) u68 68),Z2341,Z2341⟩,⟨Z3201,Z7350,Z3201,Z3201⟩⟩,⟨⟨(R u21 Z1102 21),Z5262,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R Z6006 u4 4) u68 68),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2480 112),(R (R Z6833 u4 4) u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3542,Z7490,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z353,Z4773,Z7720,Z353⟩,⟨Z1355,Z5464,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6298,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2834 119),Z6987,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z660,Z5041,Z660,Z660⟩,⟨Z1499,Z5697,Z1499,Z1499⟩,⟨(R u48 Z2249 48),Z6528,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3061,Z7146,Z3061,Z3061⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5160,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),(R (R Z6745 u4 4) u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3255 119),Z7378,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1148,Z5286,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u97 97),Z6046,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2645,(R (R Z6861 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3619,Z7523,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3761,Z7556,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1219 32),Z5312,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1963,Z6115,Z1963,Z1963⟩,⟨(R Z2680 u114 114),Z6893,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4862,Z7798,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1400,Z5543,Z1400,Z1400⟩,⟨(R Z2158 u10 10),Z6359,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2958,Z7029,Z2958,Z2958⟩⟩,⟨⟨Z724,Z5071,Z724,Z724⟩,⟨(R u32 Z1534 32),Z5746,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z6623,Z2302,Z2302⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7300,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z998,Z5189,Z998,Z998⟩,⟨Z1730,Z5914,Z1730,Z1730⟩,⟨(R u48 Z2410 48),(R (R Z6786 u4 4) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,Z7416,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z262,Z3863,Z7606,Z262⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5369,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1995 35),Z6161,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2763,Z6930,Z2763,Z2763⟩⟩,⟨⟨(R u67 Z555 67),Z4926,Z7831,(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z5585,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6406,Z2179,Z2179⟩,⟨(R Z2998 u114 114),Z7084,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z764,Z5108,Z764,Z764⟩,⟨(R u32 Z1576 32),Z5780,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z6686,Z2329,Z2329⟩,⟨Z3165,Z7322,Z3165,Z3165⟩⟩,⟨⟨(R Z1041 u68 68),Z5242,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R Z5977 u4 4) u68 68),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),(R (R Z6807 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3458,Z7469,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z309,Z4733,Z7695,Z309⟩,⟨(R u74 Z1336 74),Z5404,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),Z6268,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2818 119),Z6958,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z622,Z5014,Z622,Z622⟩,⟨(R u21 Z1475 21),Z5670,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2219,Z6442,Z2219,Z2219⟩,⟨Z3035,Z7121,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5143,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5819,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,(R (R Z6729 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3210,Z7355,Z3210,Z3210⟩⟩,⟨⟨Z1134,Z5266,Z1134,Z1134⟩,⟨Z1873,(R (R Z6018 u4 4) u68 68),Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R (R Z6838 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4778,Z7731,(R Z378 u4 4)⟩,⟨Z1364,Z5495,Z1364,Z1364⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R u119 Z2838 119),Z6993,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5055,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1508,Z5706,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6540,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,Z7151,Z3078,Z3078⟩⟩,⟨⟨Z936,Z5167,Z936,Z936⟩,⟨(R u96 Z1647 96),Z5857,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),(R (R Z6765 u4 4) u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7387,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1160 21),Z5292,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6866 u4 4) u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3660,Z7528,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3826,Z7564,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1235 96),Z5337,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6898,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z519,Z4885,Z7807,Z519⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨Z2164,Z6372,Z2164,Z2164⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7058,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z738,Z5080,Z738,Z738⟩,⟨(R u96 Z1548 96),Z5751,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,Z6636,Z2307,Z2307⟩,⟨Z3139,Z7305,Z3139,Z3139⟩⟩,⟨⟨Z1016,Z5201,Z1016,Z1016⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R Z5954 u4 4) u68 68),(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),(R (R Z6791 u4 4) u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,Z7422,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z3875,Z7620,(R Z272 u134 134)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5376,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u119 Z2013 119),Z6234,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2770,Z6935,Z2770,Z2770⟩⟩,⟨⟨(R Z561 u73 73),Z4931,Z7836,(R Z561 u73 73)⟩,⟨(R u96 Z1445 96),Z5608,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z6411,Z2183,Z2183⟩,⟨Z3009,Z7089,Z3009,Z3009⟩⟩,⟨⟨Z772,Z5122,Z772,Z772⟩,⟨(R u32 Z1580 32),Z5785,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R (R Z6713 u4 4) u68 68),Z2333,Z2333⟩,⟨Z3175,Z7327,Z3175,Z3175⟩⟩,⟨⟨(R u21 Z1056 21),Z5251,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u35 Z1824 35),(R (R Z5990 u4 4) u68 68),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2472 112),(R (R Z6812 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,Z7476,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z4745,Z7707,(R (R Z326 u3 3) u135 135)⟩,⟨Z1342,Z5413,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z6284,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2822 119),Z6964,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z634,Z5020,Z634,Z634⟩,⟨(R u21 Z1481 21),Z5681,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2236 u99 99),Z6504,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3047 u121 121),Z7129,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z897,Z5147,Z897,Z897⟩,⟨(R u32 Z1632 32),Z5834,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),(R (R Z6734 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3235 u55 55),Z7361,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1140,Z5271,Z1140,Z1140⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R Z6026 u4 4) u68 68),(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z6843 u4 4) u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3591,Z7500,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z395,Z4793,Z7749,Z395⟩,⟨Z1375,Z5503,Z1375,Z1375⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6324,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2864 u55 55),Z7009,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z680,Z5059,Z680,Z680⟩,⟨Z1515,Z5714,Z1515,Z1515⟩,⟨(R u112 Z2273 112),Z6552,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3092,Z7156,Z3092,Z3092⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5173,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),(R (R Z6771 u4 4) u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7398,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u119 Z1192 119),Z5297,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1946,Z6076,Z1946,Z1946⟩,⟨Z2659,(R (R Z6871 u4 4) u68 68),Z2659,Z2659⟩,⟨Z3707,Z7540,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3719,Z7546,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u32 Z1206 32),Z5303,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1955,Z6092,Z1955,Z1955⟩,⟨Z2672,(R (R Z6877 u4 4) u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u74 Z497 74),Z4816,Z7757,(R u74 Z497 74)⟩,⟨Z1385,Z5525,Z1385,Z1385⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6342,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2870 119),Z7017,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u74 Z702 74),Z5064,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1521 32),Z5733,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6568,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7165,Z3105,Z3105⟩⟩,⟨⟨(R u67 Z979 67),Z5181,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1656 96),Z5867,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R (R Z6777 u4 4) u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7405,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3831,Z7583,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1244 96),Z5357,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨Z2749,Z6921,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4903,Z7817,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z5571,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2169 74),Z6382,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2985,Z7068,Z2985,Z2985⟩⟩,⟨⟨Z746,Z5087,Z746,Z746⟩,⟨(R u96 Z1559 96),Z5764,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6656,Z2315,Z2315⟩,⟨(R Z3152 u121 121),Z7312,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1028,Z5213,Z1028,Z1028⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z5966 u4 4) u68 68),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R (R Z6798 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,Z7443,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3880,Z7630,(R (R Z294 u66 66) u69 69)⟩,⟨Z1314,Z5390,Z1314,Z1314⟩,⟨(R Z2025 u99 99),Z6243,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2781 u114 114),Z6948,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4960,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1456 96),Z5651,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z6424,Z2201,Z2201⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7097,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5136,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z5803,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,(R (R Z6720 u4 4) u68 68),Z2338,Z2338⟩,⟨Z3184,Z7346,Z3184,Z3184⟩⟩,⟨⟨Z1095,Z5259,Z1095,Z1095⟩,⟨(R Z1865 u99 99),(R (R Z6002 u4 4) u68 68),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2477 112),(R (R Z6829 u4 4) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3515,Z7486,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4758,Z7715,(R u67 Z344 67)⟩,⟨(R u74 Z1350 74),Z5453,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z6292,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2831 119),Z6984,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z647,Z5036,Z647,Z647⟩,⟨(R u21 Z1486 21),Z5692,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2243 48),Z6516,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z7135,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5153,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1638 32),Z5842,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),(R (R Z6741 u4 4) u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3251 119),Z7375,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z1145 u85 85),Z5280,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6032,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6857 u4 4) u68 68),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3616,Z7517,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3758,Z7551,(R (R Z61 u4 4) u10 10)⟩,⟨(R u32 Z1215 32),Z5308,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R Z2676 u114 114),Z6887,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4854,Z7767,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨Z2141,Z6350,Z2141,Z2141⟩,⟨Z2879,Z7024,Z2879,Z2879⟩⟩,⟨⟨(R u74 Z714 74),Z5068,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1531 32),Z5743,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6612,Z2292,Z2292⟩,⟨Z3121,Z7172,Z3121,Z3121⟩⟩,⟨⟨Z991,Z5185,Z991,Z991⟩,⟨Z1723,Z5872,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z6782 u4 4) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z7410,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z258,Z3860,Z7592,Z258⟩,⟨Z1255,Z5362,Z1255,Z1255⟩,⟨(R u35 Z1984 35),Z6146,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6926,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u67 Z546 67),Z4914,Z7822,(R u67 Z546 67)⟩,⟨(R u32 Z1425 32),Z5581,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z6398,Z2176,Z2176⟩,⟨(R (R Z2994 u114 114) u121 121),Z7076,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z761,Z5100,Z761,Z761⟩,⟨(R u32 Z1573 32),Z5775,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z6672,Z2326,Z2326⟩,⟨(R Z3157 u121 121),Z7317,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z1038 u68 68),Z5225,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R Z5971 u4 4) u68 68),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u48 Z2457 48),(R (R Z6803 u4 4) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,Z7452,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3884,Z7691,(R Z299 u66 66)⟩,⟨(R Z1330 u10 10),Z5397,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),Z6254,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2786 u114 114),Z6953,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z618,Z5001,Z618,Z618⟩,⟨(R u21 Z1471 21),Z5666,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u35 Z2209 35),Z6432,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3032,Z7105,Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5140,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5814,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R (R Z6725 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3206,Z7351,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1104 21),Z5263,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z6007 u4 4) u68 68),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2481 112),(R (R Z6834 u4 4) u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3563,Z7491,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z356,Z4774,Z7724,Z356⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6299,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2835 119),Z6989,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5043,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1502,Z5701,Z1502,Z1502⟩,⟨(R u48 Z2253 48),Z6530,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3068,Z7147,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5161,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5851,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),(R (R Z6746 u4 4) u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7380,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1149 21),Z5287,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2646,(R (R Z6862 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3620,Z7524,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3762,Z7558,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1221 32),Z5330,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1966,Z6117,Z1966,Z1966⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6894,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4864,Z7801,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1401,Z5544,Z1401,Z1401⟩,⟨(R Z2159 u10 10),Z6362,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2959,Z7035,Z2959,Z2959⟩⟩,⟨⟨Z735,Z5072,Z735,Z735⟩,⟨(R u32 Z1535 32),Z5747,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z6624,Z2304,Z2304⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7301,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1002,Z5191,Z1002,Z1002⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5922,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),(R (R Z6787 u4 4) u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,Z7417,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z263,Z3864,Z7610,Z263⟩,⟨Z1281,Z5370,Z1281,Z1281⟩,⟨(R Z2001 u55 55),Z6162,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2764,Z6931,Z2764,Z2764⟩⟩,⟨⟨(R u67 Z556 67),Z4927,Z7832,(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z5586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),Z6408,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨Z765,Z5109,Z765,Z765⟩,⟨(R u32 Z1577 32),Z5781,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,Z6688,Z2330,Z2330⟩,⟨Z3166,Z7324,Z3166,Z3166⟩⟩,⟨⟨(R u21 Z1044 21),Z5247,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1818,(R (R Z5978 u4 4) u68 68),Z1818,Z1818⟩,⟨(R u48 Z2465 48),(R (R Z6808 u4 4) u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z7472,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z310,Z4739,Z7696,Z310⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R u48 Z2045 48),Z6272,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2819 119),Z6960,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨Z1476,Z5671,Z1476,Z1476⟩,⟨Z2227,Z6444,Z2227,Z2227⟩,⟨Z3044,Z7122,Z3044,Z3044⟩⟩,⟨⟨Z883,Z5144,Z883,Z883⟩,⟨(R u32 Z1628 32),Z5826,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,(R (R Z6730 u4 4) u68 68),Z2346,Z2346⟩,⟨Z3211,Z7356,Z3211,Z3211⟩⟩,⟨⟨Z1137,Z5267,Z1137,Z1137⟩,⟨Z1886,(R (R Z6020 u4 4) u68 68),Z1886,Z1886⟩,⟨(R u112 Z2485 112),(R (R Z6840 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3575,Z7496,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4779,Z7741,(R Z379 u4 4)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6312,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u119 Z2839 119),Z6994,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5056,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1511,Z5707,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z6542,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,Z7152,Z3080,Z3080⟩⟩,⟨⟨Z941,Z5168,Z941,Z941⟩,⟨(R u96 Z1648 96),Z5858,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),(R (R Z6766 u4 4) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7395,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1173 u55 55),Z5293,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1932,Z6064,Z1932,Z1932⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z6867 u4 4) u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3672,Z7529,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3827,Z7566,(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z5338,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1970,Z6126,Z1970,Z1970⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6899,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z522,Z4888,Z7810,Z522⟩,⟨Z1407,Z5564,Z1407,Z1407⟩,⟨Z2165,Z6376,Z2165,Z2165⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7060,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨(R u96 Z1549 96),Z5757,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6644,Z2311,Z2311⟩,⟨Z3140,Z7306,Z3140,Z3140⟩⟩,⟨⟨Z1017,Z5203,Z1017,Z1017⟩,⟨Z1749,(R (R Z5956 u4 4) u68 68),Z1749,Z1749⟩,⟨(R u112 Z2431 112),(R (R Z6792 u4 4) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3432,Z7434,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z287,Z3876,Z7621,Z287⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5378,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u119 Z2017 119),Z6236,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2774,Z6940,Z2774,Z2774⟩⟩,⟨⟨Z565,Z4932,Z7840,Z565⟩,⟨(R u96 Z1446 96),Z5616,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z6417,Z2189,Z2189⟩,⟨Z3018,Z7090,Z3018,Z3018⟩⟩,⟨⟨Z773,Z5127,Z773,Z773⟩,⟨(R u32 Z1581 32),Z5786,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R (R Z6715 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3179,Z7330,Z3179,Z3179⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5253,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 Z1826 35),(R (R Z5992 u4 4) u68 68),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2473 112),(R (R Z6813 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,Z7477,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4749,Z7709,(R u67 Z331 67)⟩,⟨(R u74 Z1343 74),Z5414,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),Z6285,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2823 119),Z6965,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z638,Z5028,Z638,Z638⟩,⟨Z1482,Z5685,Z1482,Z1482⟩,⟨(R Z2237 u99 99),Z6508,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3048 u121 121),Z7130,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z900,Z5149,Z900,Z900⟩,⟨(R u32 Z1633 32),Z5836,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R (R Z6735 u4 4) u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3236 u55 55),Z7370,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1141,Z5272,Z1141,Z1141⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R Z6028 u4 4) u68 68),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6845 u4 4) u68 68),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3593,Z7512,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z401 u68 68),Z4796,Z7751,(R Z401 u68 68)⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨Z2110,Z6326,Z2110,Z2110⟩,⟨(R Z2865 u55 55),Z7013,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z692 u10 10),Z5060,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1516 u85 85),Z5716,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z6558,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,Z7157,Z3094,Z3094⟩⟩,⟨⟨Z967,Z5174,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R (R Z6772 u4 4) u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7400,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u119 Z1193 119),Z5298,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨Z2660,(R (R Z6872 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3708,Z7541,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3724,Z7547,(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),Z5304,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1956,Z6098,Z1956,Z1956⟩,⟨Z2673,(R (R Z6882 u4 4) u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u74 Z498 74),Z4818,Z7758,(R u74 Z498 74)⟩,⟨Z1388,Z5526,Z1388,Z1388⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨(R u119 Z2872 119),Z7019,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 Z703 74),Z5065,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1522 32),Z5734,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6604,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7166,Z3108,Z3108⟩⟩,⟨⟨(R Z984 u81 81),Z5182,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1657 96),Z5869,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R (R Z6778 u4 4) u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7406,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3832,Z7586,(R u1 Z212 1)⟩,⟨(R u96 Z1245 96),Z5359,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z6141,Z1977,Z1977⟩,⟨Z2750,Z6922,Z2750,Z2750⟩⟩,⟨⟨(R u67 Z543 67),Z4904,Z7818,(R u67 Z543 67)⟩,⟨(R u32 Z1418 32),Z5574,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z6384,Z2170,Z2170⟩,⟨Z2988,Z7071,Z2988,Z2988⟩⟩,⟨⟨Z747,Z5091,Z747,Z747⟩,⟨(R u96 Z1560 96),Z5768,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2317,Z6664,Z2317,Z2317⟩,⟨(R Z3153 u121 121),Z7313,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1030,Z5216,Z1030,Z1030⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z5968 u4 4) u68 68),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R (R Z6799 u4 4) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3439,Z7446,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3881,Z7632,(R (R Z295 u66 66) u69 69)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨(R Z2782 u114 114),Z6949,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u74 Z594 74),Z4992,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1457 96),Z5658,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2203 35),Z6425,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7101,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5137,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z5807,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,(R (R Z6721 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3189,Z7347,Z3189,Z3189⟩⟩,⟨⟨(R u21 Z1099 21),Z5260,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z6004 u4 4) u68 68),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2478 112),(R (R Z6831 u4 4) u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3536,Z7487,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4763,Z7717,(R u67 Z345 67)⟩,⟨(R u74 Z1352 74),Z5455,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),Z6294,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2832 119),Z6985,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z648,Z5038,Z648,Z648⟩,⟨Z1489,Z5695,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z6522,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3054,Z7136,Z3054,Z3054⟩⟩,⟨⟨Z920,Z5155,Z920,Z920⟩,⟨(R u32 Z1640 32),Z5846,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2362 48),(R (R Z6742 u4 4) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3252 119),Z7376,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z1146 u85 85),Z5281,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6038,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z6858 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3617,Z7519,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3759,Z7554,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1216 32),Z5309,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6113,Z1960,Z1960⟩,⟨(R Z2677 u114 114),Z6890,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4860,Z7768,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1397,Z5540,Z1397,Z1397⟩,⟨Z2142,Z6351,Z2142,Z2142⟩,⟨Z2892,Z7025,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z715 74),Z5069,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1532 32),Z5744,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7293,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z993,Z5186,Z993,Z993⟩,⟨Z1725,Z5879,Z1725,Z1725⟩,⟨(R u48 Z2408 48),(R (R Z6783 u4 4) u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,Z7412,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z259,Z3861,Z7595,Z259⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5363,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1988 35),Z6148,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6927,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u67 Z547 67),Z4915,Z7825,(R u67 Z547 67)⟩,⟨(R u32 Z1426 32),Z5582,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2177 74),Z6400,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7080,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z762,Z5104,Z762,Z762⟩,⟨(R u32 Z1574 32),Z5776,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z6680,Z2327,Z2327⟩,⟨Z3158,Z7318,Z3158,Z3158⟩⟩,⟨⟨(R Z1039 u68 68),Z5230,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R Z5972 u4 4) u68 68),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),(R (R Z6804 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,Z7466,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z300,Z3885,Z7692,Z300⟩,⟨(R Z1333 u10 10),Z5401,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2039 48),Z6262,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2815 119),Z6954,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z620,Z5007,Z620,Z620⟩,⟨Z1472,Z5668,Z1472,Z1472⟩,⟨Z2212,Z6437,Z2212,Z2212⟩,⟨Z3033,Z7118,Z3033,Z3033⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5141,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5815,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R (R Z6726 u4 4) u68 68),Z2343,Z2343⟩,⟨Z3207,Z7352,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1105 21),Z5264,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1870 u68 68),(R (R Z6008 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2482 112),(R (R Z6836 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z7493,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z357,Z4775,Z7725,Z357⟩,⟨Z1362,Z5480,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6300,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2836 119),Z6990,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5052,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,Z5702,Z1504,Z1504⟩,⟨(R u48 Z2254 48),Z6532,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3075,Z7149,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5164,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5852,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),(R (R Z6747 u4 4) u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7382,Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1151 21),Z5290,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1927,Z6052,Z1927,Z1927⟩,⟨Z2647,(R (R Z6863 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3656,Z7525,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3763,Z7559,(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z5333,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1967,Z6118,Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z6895,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z4865,Z7802,Z512⟩,⟨Z1402,Z5547,Z1402,Z1402⟩,⟨(R Z2161 u10 10),Z6369,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2962,Z7053,Z2962,Z2962⟩⟩,⟨⟨Z736,Z5077,Z736,Z736⟩,⟨(R u96 Z1546 96),Z5748,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z6628,Z2305,Z2305⟩,⟨Z3133,Z7302,Z3133,Z3133⟩⟩,⟨⟨(R Z1014 u4 4),Z5192,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z5942,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),(R (R Z6788 u4 4) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,Z7418,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z266,Z3873,Z7613,Z266⟩,⟨(R (R Z1301 u73 73) u81 81),Z5373,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2006 119),Z6166,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2768,Z6932,Z2768,Z2768⟩⟩,⟨⟨Z557,Z4929,Z7834,Z557⟩,⟨(R u96 Z1440 96),Z5597,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2181 74),Z6409,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3005,Z7087,Z3005,Z3005⟩⟩,⟨⟨Z766,Z5110,Z766,Z766⟩,⟨(R u32 Z1578 32),Z5782,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,Z6704,Z2331,Z2331⟩,⟨Z3167,Z7325,Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1045 21),Z5248,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u35 Z1820 35),(R (R Z5980 u4 4) u68 68),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2466 48),(R (R Z6810 u4 4) u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7473,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z320,Z4741,Z7705,Z320⟩,⟨(R u74 Z1339 74),Z5406,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),Z6274,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2820 119),Z6961,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z632,Z5017,Z632,Z632⟩,⟨(R u21 Z1477 21),Z5679,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2228,Z6448,Z2228,Z2228⟩,⟨Z3045,Z7123,Z3045,Z3045⟩⟩,⟨⟨Z894,Z5145,Z894,Z894⟩,⟨(R u32 Z1629 32),Z5827,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,(R (R Z6732 u4 4) u68 68),Z2347,Z2347⟩,⟨(R Z3233 u55 55),Z7359,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1138,Z5269,Z1138,Z1138⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z6022 u4 4) u68 68),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),(R (R Z6841 u4 4) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,Z7498,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z382,Z4789,Z7745,Z382⟩,⟨Z1373,Z5497,Z1373,Z1373⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6320,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2840,Z6996,Z2840,Z2840⟩⟩,⟨⟨Z671,Z5057,Z671,Z671⟩,⟨(R Z1513 u85 85),Z5712,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3081,Z7153,Z3081,Z3081⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5170,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1649 96),Z5859,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),(R (R Z6768 u4 4) u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7396,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u119 Z1181 119),Z5294,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1934,Z6070,Z1934,Z1934⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6868 u4 4) u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3680,Z7530,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3828,Z7578,(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z5352,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨(R u113 Z2724 113),Z6900,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z531,Z4899,Z7811,Z531⟩,⟨Z1408,Z5565,Z1408,Z1408⟩,⟨(R u74 Z2166 74),Z6377,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7061,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z740,Z5082,Z740,Z740⟩,⟨(R u96 Z1556 96),Z5758,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6648,Z2312,Z2312⟩,⟨Z3141,Z7307,Z3141,Z3141⟩⟩,⟨⟨Z1019,Z5205,Z1019,Z1019⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z5957 u4 4) u68 68),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z6793 u4 4) u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7437,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z288,Z3877,Z7622,Z288⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5380,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2018,Z6238,Z2018,Z2018⟩,⟨Z2775,Z6941,Z2775,Z2775⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4935,Z7841,(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1450 96),Z5624,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2191 35),Z6418,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7093,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z774,Z5131,Z774,Z774⟩,⟨(R u32 Z1582 32),Z5787,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R (R Z6716 u4 4) u68 68),Z2335,Z2335⟩,⟨Z3180,Z7331,Z3180,Z3180⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5256,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1844 u4 4),(R (R Z5998 u4 4) u68 68),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2474 112),(R (R Z6815 u4 4) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,Z7478,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4751,Z7711,(R u67 Z332 67)⟩,⟨(R u74 Z1347 74),Z5416,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z6286,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2827 119),Z6966,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5029,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u21 Z1483 21),Z5686,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨(R Z3049 u121 121),Z7131,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5150,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1634 32),Z5837,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),(R (R Z6737 u4 4) u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3248 119),Z7371,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z1142 u85 85),Z5273,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z6029,Z1899,Z1899⟩,⟨(R u113 Z2603 113),(R (R Z6846 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,Z7514,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z403,Z4797,Z7752,Z403⟩,⟨Z1378,Z5506,Z1378,Z1378⟩,⟨(R (R Z2131 u73 73) u97 97),Z6328,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2866,Z7014,Z2866,Z2866⟩⟩,⟨⟨(R Z694 u10 10),Z5061,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1517 u85 85),Z5720,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2275 112),Z6560,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7158,Z3101,Z3101⟩⟩,⟨⟨(R u67 Z968 67),Z5177,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1653 96),Z5864,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),(R (R Z6773 u4 4) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7401,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u119 Z1194 119),Z5299,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨Z2662,(R (R Z6873 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3710,Z7543,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3733,Z7549,(R u1 Z42 1)⟩,⟨(R u32 Z1210 32),Z5305,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨Z2674,(R (R Z6883 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u74 Z501 74),Z4843,Z7760,(R u74 Z501 74)⟩,⟨Z1389,Z5529,Z1389,Z1389⟩,⟨Z2138,Z6348,Z2138,Z2138⟩,⟨(R u119 Z2873 119),Z7021,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 Z704 74),Z5066,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1523 32),Z5738,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6606,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7170,Z3109,Z3109⟩⟩,⟨⟨Z989,Z5183,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5870,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z6779 u4 4) u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3336,Z7408,Z3336,Z3336⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3858,Z7587,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1247 96),Z5360,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1978 35),Z6142,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2754,Z6924,Z2754,Z2754⟩⟩,⟨⟨Z544,Z4909,Z7820,Z544⟩,⟨(R u32 Z1419 32),Z5575,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z6392,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2991,Z7072,Z2991,Z2991⟩⟩,⟨⟨Z748,Z5093,Z748,Z748⟩,⟨(R u96 Z1561 96),Z5770,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z6668,Z2318,Z2318⟩,⟨(R Z3154 u121 121),Z7314,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z1036 u68 68),Z5217,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u35 Z1770 35),(R (R Z5969 u4 4) u68 68),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2437 112),(R (R Z6800 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,Z7448,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3882,Z7689,(R (R Z296 u66 66) u69 69)⟩,⟨Z1322,Z5395,Z1322,Z1322⟩,⟨(R u48 Z2032 48),Z6250,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2783 u114 114),Z6951,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u74 Z595 74),Z4994,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1458 96),Z5659,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u35 Z2204 35),Z6427,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3030,Z7102,Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5138,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5811,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,(R (R Z6723 u4 4) u68 68),Z2340,Z2340⟩,⟨Z3191,Z7348,Z3191,Z3191⟩⟩,⟨⟨(R u21 Z1101 21),Z5261,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z6005 u4 4) u68 68),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2479 112),(R (R Z6832 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3540,Z7488,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4769,Z7718,(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),Z5459,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6297,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2833 119),Z6986,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1498,Z5696,Z1498,Z1498⟩,⟨(R u48 Z2248 48),Z6526,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3060,Z7145,Z3060,Z3060⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5156,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z5848,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),(R (R Z6743 u4 4) u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),Z7377,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1147,Z5284,Z1147,Z1147⟩,⟨(R (R Z1922 u69 69) u97 97),Z6042,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2628,(R (R Z6860 u4 4) u68 68),Z2628,Z2628⟩,⟨Z3618,Z7521,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3760,Z7555,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1218 32),Z5311,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨(R Z2678 u114 114),Z6891,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4861,Z7797,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1399,Z5541,Z1399,Z1399⟩,⟨Z2144,Z6357,Z2144,Z2144⟩,⟨Z2946,Z7026,Z2946,Z2946⟩⟩,⟨⟨Z721,Z5070,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5745,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z6621,Z2300,Z2300⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7297,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z996,Z5188,Z996,Z996⟩,⟨Z1727,Z5883,Z1727,Z1727⟩,⟨(R u48 Z2409 48),(R (R Z6785 u4 4) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3392,Z7413,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z261,Z3862,Z7596,Z261⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5368,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1990 35),Z6160,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6929,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z548,Z4916,Z7826,Z548⟩,⟨(R u32 Z1430 32),Z5583,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2178 74),Z6405,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7082,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z763,Z5107,Z763,Z763⟩,⟨(R u32 Z1575 32),Z5777,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z6684,Z2328,Z2328⟩,⟨Z3163,Z7319,Z3163,Z3163⟩⟩,⟨⟨(R Z1040 u68 68),Z5236,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R Z5974 u4 4) u68 68),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),(R (R Z6805 u4 4) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,Z7468,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z308,Z3886,Z7694,Z308⟩,⟨Z1335,Z5402,Z1335,Z1335⟩,⟨(R u48 Z2041 48),Z6264,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2817 119),Z6957,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨(R u21 Z1474 21),Z5669,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2218,Z6440,Z2218,Z2218⟩,⟨Z3034,Z7120,Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5142,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5816,Z1624,Z1624⟩,⟨Z2344,(R (R Z6728 u4 4) u68 68),Z2344,Z2344⟩,⟨Z3208,Z7354,Z3208,Z3208⟩⟩,⟨⟨Z1133,Z5265,Z1133,Z1133⟩,⟨Z1871,(R (R Z6012 u4 4) u68 68),Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R (R Z6837 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z377,Z4777,Z7726,Z377⟩,⟨Z1363,Z5488,Z1363,Z1363⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u119 Z2837 119),Z6991,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R Z668 u69 69),Z5053,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,Z5704,Z1505,Z1505⟩,⟨(R u48 Z2255 48),Z6538,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,Z7150,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5166,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5853,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),(R (R Z6764 u4 4) u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7386,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1159 21),Z5291,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1930,Z6058,Z1930,Z1930⟩,⟨Z2648,(R (R Z6864 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3658,Z7526,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3764,Z7560,(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z5336,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,Z6119,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6896,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,Z4875,Z7806,Z518⟩,⟨Z1404,Z5548,Z1404,Z1404⟩,⟨(R Z2162 u10 10),Z6371,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,Z7054,Z2965,Z2965⟩⟩,⟨⟨Z737,Z5078,Z737,Z737⟩,⟨(R u96 Z1547 96),Z5749,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,Z6632,Z2306,Z2306⟩,⟨Z3134,Z7304,Z3134,Z3134⟩⟩,⟨⟨(R Z1015 u4 4),Z5197,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z5951,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),(R (R Z6790 u4 4) u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,Z7420,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z267,Z3874,Z7618,Z267⟩,⟨(R (R Z1302 u81 81) u121 121),Z5374,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2007,Z6168,Z2007,Z2007⟩,⟨Z2769,Z6933,Z2769,Z2769⟩⟩,⟨⟨(R u67 Z558 67),Z4930,Z7835,(R u67 Z558 67)⟩,⟨(R u96 Z1444 96),Z5603,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z6410,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3006,Z7088,Z3006,Z3006⟩⟩,⟨⟨Z771,Z5113,Z771,Z771⟩,⟨(R u32 Z1579 32),Z5784,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z6712,Z2332,Z2332⟩,⟨Z3168,Z7326,Z3168,Z3168⟩⟩,⟨⟨(R u21 Z1050 21),Z5250,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u35 Z1821 35),(R (R Z5986 u4 4) u68 68),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u48 Z2471 48),(R (R Z6811 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,Z7474,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z4743,Z7706,(R (R Z323 u3 3) u135 135)⟩,⟨(R u74 Z1341 74),Z5407,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2048 48),Z6282,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2821 119),Z6963,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z633,Z5019,Z633,Z633⟩,⟨(R u21 Z1480 21),Z5680,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2231,Z6494,Z2231,Z2231⟩,⟨(R Z3046 u121 121),Z7126,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z895,Z5146,Z895,Z895⟩,⟨(R u32 Z1631 32),Z5833,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2349 48),(R (R Z6733 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z7360,Z3234,Z3234⟩⟩,⟨⟨Z1139,Z5270,Z1139,Z1139⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R Z6024 u4 4) u68 68),(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2511 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,Z7499,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z383,Z4791,Z7747,Z383⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6322,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2853,Z7000,Z2853,Z2853⟩⟩,⟨⟨Z679,Z5058,Z679,Z679⟩,⟨(R Z1514 u85 85),Z5713,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2269 112),Z6550,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,Z7155,Z3087,Z3087⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5172,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1650 96),Z5861,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),(R (R Z6769 u4 4) u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7397,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u119 Z1184 119),Z5296,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1943,Z6074,Z1943,Z1943⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z6869 u4 4) u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3684,Z7539,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3829,Z7581,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1241 96),Z5353,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨Z2734,Z6918,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4900,Z7815,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1409,Z5566,Z1409,Z1409⟩,⟨Z2167,Z6379,Z2167,Z2167⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7065,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z741,Z5083,Z741,Z741⟩,⟨(R u96 Z1557 96),Z5759,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z6650,Z2313,Z2313⟩,⟨Z3147,Z7309,Z3147,Z3147⟩⟩,⟨⟨Z1022,Z5206,Z1022,Z1022⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z5958 u4 4) u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),(R (R Z6795 u4 4) u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,Z7438,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z289,Z3878,Z7624,Z289⟩,⟨Z1307,Z5381,Z1307,Z1307⟩,⟨(R u119 Z2019 119),Z6241,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2776,Z6944,Z2776,Z2776⟩⟩,⟨⟨(R Z588 u10 10),Z4936,Z7842,(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5637,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z6419,Z2192,Z2192⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7094,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z775,Z5132,Z775,Z775⟩,⟨(R u96 Z1599 96),Z5788,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,(R (R Z6717 u4 4) u68 68),Z2336,Z2336⟩,⟨Z3181,Z7343,Z3181,Z3181⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5257,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,(R (R Z6000 u4 4) u68 68),Z1856,Z1856⟩,⟨(R u112 Z2475 112),(R (R Z6816 u4 4) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3512,Z7480,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4752,Z7712,(R u67 Z333 67)⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨(R u112 Z2064 112),Z6288,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2828 119),Z6969,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5030,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u21 Z1484 21),Z5687,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2240 u99 99),Z6512,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3050,Z7132,Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5151,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1635 32),Z5839,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2359 48),(R (R Z6738 u4 4) u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3249,Z7372,Z3249,Z3249⟩⟩,⟨⟨(R Z1143 u85 85),Z5274,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1905,Z6030,Z1905,Z1905⟩,⟨(R u113 Z2605 113),(R (R Z6847 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7515,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4802,Z7753,(R Z404 u68 68)⟩,⟨Z1380,Z5507,Z1380,Z1380⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6330,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u119 Z2867 119),Z7015,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨(R Z1518 u85 85),Z5721,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2279 112),Z6564,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z7161,Z3103,Z3103⟩⟩,⟨⟨(R u67 Z970 67),Z5178,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R (R Z6774 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3330,Z7403,Z3330,Z3330⟩⟩,⟨⟨(R Z1195 u85 85),Z5301,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1953,Z6084,Z1953,Z1953⟩,⟨Z2664,(R (R Z6875 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3713,Z7544,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
