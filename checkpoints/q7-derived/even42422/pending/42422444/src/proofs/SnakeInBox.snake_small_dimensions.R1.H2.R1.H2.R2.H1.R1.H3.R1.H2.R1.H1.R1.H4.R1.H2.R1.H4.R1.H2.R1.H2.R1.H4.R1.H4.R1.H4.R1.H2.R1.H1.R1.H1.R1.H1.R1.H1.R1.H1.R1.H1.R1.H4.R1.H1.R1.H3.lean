import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s17183 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 738668406630416398) (lf 286731) (lf 286731)) (node (lf 178126521466952) (lf 111057922834506) (lf 178126521466952) (lf 178126521466952)) (lf 111225898279994892218925104) (lf 7822230222052832739358)) (node (node (lf 1252047979033067543) (lf 180244) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 61029271330891) (lf 9445881521099733975230) (lf 8855419052257054507084)) (node (node (lf 12215238823) (lf 90165456699414) (lf 12215238823) (lf 12215238823)) (lf 14564384981) (lf 3211559) (lf 1157560355171254308)) (node (node (lf 1098981675520925860) (lf 7305658340891777351716) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1917156) (lf 3178869) (lf 738665108095549448))) (node (node (node (lf 5033271307) (lf 1107963581577740302) (lf 5033271307) (lf 5033271307)) (lf 5436416071) (lf 1117027413064843444) (lf 9371765739143089799212)) (node (node (lf 1286173) (lf 891802890870751252) (lf 1286173) (lf 1286173)) (lf 8781650092566125297806) (lf 3260675) (lf 9372081028500401651824)) (node (node (lf 8560118009301034123428) (lf 108857154650134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1126021967399051466) (lf 3342661) (lf 15973228654)) (node (node (lf 12416524441) (lf 11140743206) (lf 12416524441) (lf 12416524441)) (lf 128108474212521) (lf 711652306357305368) (lf 108860778528776))) (node (node (node (lf 112161729937549) (lf 91268994875406) (lf 112161729937549) (lf 112161729937549)) (lf 58829979623499) (lf 66528440393833) (lf 9298239972726016966702)) (node (node (lf 999903581619609742) (lf 1044943972181000212) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823505580115) (lf 3244301) (lf 88520216166414)) (node (node (lf 131403519221927) (lf 1108013059601661974) (lf 131403519221927) (lf 131403519221927)) (lf 14832803997) (lf 3195219) (lf 141302814277714)) (node (node (lf 12685058205) (lf 130855440597066) (lf 12685058205) (lf 12685058205)) (lf 16846250187) (lf 1080976068271767587) (lf 1044909887320637448))) (node (node (node (lf 79724190736521) (lf 909805197302775822) (lf 79724190736521) (lf 79724190736521)) (lf 1679437) (lf 1144052860663447738) (lf 8043699252721969889338)) (node (node (lf 99517413531813) (lf 134148204101652) (lf 99517413531813) (lf 99517413531813)) (lf 65426781003847) (lf 3326231) (lf 141300532297750)) (node (node (lf 11879686289) (lf 15972810778) (lf 11879686289) (lf 11879686289)) (lf 1827033) (lf 3342691) (lf 639585915353808904)) (node (node (lf 1564861) (lf 16778215532) (lf 1564861) (lf 1564861)) (lf 62129856700463) (lf 1135043453861691427) (lf 90169349013516)))) (node (node (node (node (lf 1188972293469110281) (lf 78070828662798) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 21743960140) (lf 1071967769371443274) (lf 21743960140) (lf 21743960140)) (lf 1153054011328954544) (lf 9372026940224896368670)) (node (node (lf 84628054252200188107210772) (lf 7247937556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 114912858300615) (lf 1056893) (lf 9372062994310682837068)) (node (node (lf 26940786663433) (lf 1107975676205760534) (lf 26940786663433) (lf 26940786663433)) (lf 14564368585) (lf 3391797) (lf 141298384912422)) (node (node (lf 16577405111) (lf 11006738468) (lf 16577405111) (lf 16577405111)) (lf 134155989721252) (lf 3252619) (lf 1098953083653898248))) (node (node (node (lf 1155085) (lf 78070828711950) (lf 1155085) (lf 1155085)) (lf 57729259986953) (lf 69827109511255) (lf 8855355984270085161004)) (node (node (lf 120958896832669) (lf 1098968476816801812) (lf 120958896832669) (lf 120958896832669)) (lf 5436448841) (lf 3326211) (lf 1157533965012746248)) (node (node (lf 59926403915789) (lf 111056177938454) (lf 59926403915789) (lf 59926403915789)) (lf 137453719216330) (lf 3260743) (lf 17249026170)) (node (node (lf 16845873339) (lf 1071947978161930278) (lf 16845873339) (lf 16845873339)) (lf 1080992018976014504) (lf 1080947480969109528) (lf 9127690248))) (node (node (node (lf 17043571204107) (lf 111060204470286) (lf 17043571204107) (lf 17043571204107)) (lf 58829979607051) (lf 136905775456473) (lf 9371864822732938641460)) (node (node (lf 270353) (lf 111056177938452) (lf 270353) (lf 270353)) (lf 6241820755) (lf 3244303) (lf 2105364)) (node (node (lf 855780697969049742) (lf 747687700647411738) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967070935) (lf 3342675) (lf 141304022384722)) (node (node (lf 8523341883) (lf 15570108498) (lf 8523341883) (lf 8523341883)) (lf 68727060930637) (lf 1080980466318344227) (lf 639588114377064460))) (node (node (node (lf 7674638256168252833928) (lf 78072574001166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59928551710733) (lf 2072701) (lf 8855355999663247949896)) (node (node (lf 1026919682631073957) (lf 213014) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 65426780905495) (lf 3195163) (lf 90168610816026)) (node (node (lf 12550856885) (lf 909835981346619418) (lf 12550856885) (lf 12550856885)) (lf 1810649) (lf 3342697) (lf 639585921125171208)) (node (node (lf 2105535) (lf 8560199086184591867974) (lf 2105535) (lf 2105535)) (lf 140203907735787) (lf 9372080975723843518480) (lf 127552744914956)))) (node (node (node (node (lf 110512261177481) (lf 1098956382188765198) (lf 110512261177481) (lf 110512261177481)) (node (lf 179225630408775) (lf 130849266565202) (lf 179225630408775) (lf 179225630408775)) (lf 66528305913909) (lf 7896107275837910876200)) (node (node (lf 118757994471560) (lf 213012) (lf 118757994471560) (lf 118757994471560)) (lf 131405532717255) (lf 2105593) (lf 9298122900026426048596)) (node (node (lf 101716168335525) (lf 13556596758) (lf 101716168335525) (lf 101716168335525)) (lf 16711884953) (lf 3408193) (lf 13288874054)) (node (node (lf 1107989974287311014) (lf 891802891676336164) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 62129453998121) (lf 3424633) (lf 74772293828616))) (node (node (node (lf 42333143965709) (lf 6125057700878335901710) (lf 42333143965709) (lf 42333143965709)) (lf 1044953874766045382) (lf 140204444672183) (lf 9298113870836938735660)) (node (node (lf 52228882915343) (lf 671764) (lf 52228882915343) (lf 52228882915343)) (lf 14027448525) (lf 3482023) (lf 10805673996)) (node (node (lf 103915460010125) (lf 1098989367538040854) (lf 103915460010125) (lf 103915460010125)) (lf 8389369933) (lf 3195211) (lf 141300532609094)) (node (node (lf 8389107771) (lf 13288439878) (lf 8389107771) (lf 8389107771)) (lf 7449976939) (lf 954849988058570782) (lf 7453376393276635529224))) (node (node (node (lf 95668115996815) (lf 130851414065166) (lf 95668115996815) (lf 95668115996815)) (lf 12175328519691929477130) (lf 2056315) (lf 9371864823832450269238)) (node (node (lf 1319057) (lf 127550328815636) (lf 1319057) (lf 1319057)) (lf 7852433429) (lf 3490065) (lf 141302814277652)) (node (node (lf 7583703085) (lf 1071946878649925658) (lf 7583703085) (lf 7583703085)) (lf 14967038159) (lf 3473761) (lf 1157562558757945448)) (node (node (lf 17114325179) (lf 16509747282) (lf 17114325179) (lf 17114325179)) (lf 13429788193594314408012) (lf 1080981565829988387) (lf 9395404812))) (node (node (node (lf 46732801187861) (lf 1044913186124136462) (lf 46732801187861) (lf 46732801187861)) (lf 121509793849485) (lf 1153060609204125884) (lf 8855392028460266979400)) (node (node (lf 1368103) (lf 127550328356886) (lf 1368103) (lf 1368103)) (lf 122060287959238) (lf 3359007) (lf 141300800765978)) (node (node (lf 1482805) (lf 1098987168514752538) (lf 1482805) (lf 1482805)) (lf 1777873) (lf 3309933) (lf 738665108095533064)) (node (node (lf 2105533) (lf 108858899578950) (lf 2105533) (lf 2105533)) (lf 1144046262788374702) (lf 9371864807339775852568) (lf 8560199054298754662412)))) (node (node (node (node (lf 109962438246537) (lf 78070828679182) (lf 109962438246537) (lf 109962438246537)) (node (lf 13826064583) (lf 1126034055449444434) (lf 13826064583) (lf 13826064583)) (lf 136905641205973) (lf 9150548923247225389096)) (node (node (lf 50029725442059) (lf 127550328356884) (lf 50029725442059) (lf 50029725442059)) (lf 122609439662223) (lf 3195139) (lf 9150666042126304673878)) (node (node (lf 128104984289445) (lf 15972810774) (lf 128104984289445) (lf 128104984289445)) (lf 67626072694811) (lf 3195205) (lf 2105426)) (node (node (lf 8120639513) (lf 9076689887159191650340) (lf 8120639513) (lf 8120639513)) (lf 1621357445551554600) (lf 3416479) (lf 90169080578056))) (node (node (node (lf 112711552868493) (lf 738668409717555214) (lf 112711552868493) (lf 112711552868493)) (lf 1044953874766045320) (lf 136356019486902) (lf 9372026947921477763116)) (node (node (lf 104464343359630) (lf 16375513108) (lf 104464343359630) (lf 104464343359630)) (lf 14027432081) (lf 3211529) (lf 1157516373229092878)) (node (node (lf 846773498580074636) (lf 7248429078) (lf 846773498580074636) (lf 846773498580074636)) (lf 16980353243) (lf 3342667) (lf 111061479604298)) (node (node (lf 12685107381) (lf 137452242026566) (lf 12685107381) (lf 12685107381)) (lf 7449960523) (lf 963864884028997667) (lf 909801897023062024))) (node (node (node (lf 1187857) (lf 891790797048430606) (lf 1187857) (lf 1187857)) (lf 119860593524939) (lf 68727732002875) (lf 9150666024534118629430)) (node (node (lf 10773132750418941878306) (lf 127550597431316) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 16376365269) (lf 3326229) (lf 141303619682324)) (node (node (lf 11879702697) (lf 13556596762) (lf 11879702697) (lf 11879702697)) (lf 14966972575) (lf 3195235) (lf 1157560360539963508)) (node (node (lf 12819226783) (lf 134155988795496) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 1135026961187029027) (lf 1044912086343401484))) (node (node (node (lf 30238650343447) (lf 9003083042754686468110) (lf 30238650343447) (lf 30238650343447)) (lf 1695823) (lf 140204578889951) (lf 9150548940839411433544)) (node (node (lf 1324087980348203042) (lf 137447140966422) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 8120901719) (lf 3260709) (lf 141298250694692)) (node (node (lf 93091568025198314593222676) (lf 7248429082) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9445732885817342951584) (lf 3309935) (lf 74772293779464)) (node (node (lf 2105521) (lf 9003083073541012045894) (lf 2105521) (lf 2105521)) (lf 62129856946281) (lf 9371864809538799108124) (lf 76973062373388))))) (node (node (node (node (node (lf 17314365450) (lf 9529622542) (lf 17314365450) (lf 17314365450)) (node (lf 178126521466952) (lf 1098989367538106442) (lf 178126521466952) (lf 178126521466952)) (lf 1153054011731804368) (lf 9371765731446508404766)) (node (node (lf 1252047979033116695) (lf 111055640641556) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 61028197556239) (lf 9445881521099197104318) (lf 9298140910026889052236)) (node (node (lf 1384489) (lf 1044925280483049494) (lf 1384489) (lf 1384489)) (lf 14564384969) (lf 3309863) (lf 11141390374)) (node (node (lf 1499191) (lf 108862657576996) (lf 1499191) (lf 1499191)) (lf 16443580645) (lf 3277173) (lf 909801896485765128))) (node (node (node (lf 1812062219) (lf 9529671694) (lf 1812062219) (lf 1812062219)) (lf 5973286983) (lf 1135041811574325428) (lf 7527109346167288709164)) (node (node (lf 15944730714125) (lf 909817289648668692) (lf 15944730714125) (lf 15944730714125)) (lf 8781650092566125265038) (lf 3285391) (lf 9372081032898448162936)) (node (node (lf 8560118009301034123400) (lf 1044943972181000214) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 122060556427466) (lf 3162439) (lf 17248927854)) (node (node (lf 16711622825) (lf 127554489745446) (lf 16711622825) (lf 16711622825)) (lf 136904835670185) (lf 810731499300347928) (lf 111059801817096))) (node (node (node (lf 112161730035853) (lf 7453232281387094294542) (lf 112161730035853) (lf 112161730035853)) (lf 50032947060747) (lf 113643749955257345633878072) (lf 7822239241346715402292)) (node (node (lf 270367) (lf 108858899480596) (lf 270367) (lf 270367)) (lf 185823505596499) (lf 3293453) (lf 141296774299662)) (node (node (lf 131403519221903) (lf 1126027458379579414) (lf 131403519221903) (lf 131403519221903)) (lf 14832738461) (lf 3227987) (lf 134151224066130)) (node (node (lf 12684992669) (lf 134153975529546) (lf 12684992669) (lf 12684992669)) (lf 68726792478797) (lf 1144026463994478627) (lf 74774039117832))) (node (node (node (lf 97316511015053) (lf 8781559984283183562766) (lf 97316511015053) (lf 97316511015053)) (lf 5436448843) (lf 1144052860663316666) (lf 9298077849736501100602)) (node (node (lf 125905692598437) (lf 1099009158747635732) (lf 125905692598437) (lf 125905692598437)) (lf 47834326425623) (lf 3408153) (lf 17247649814)) (node (node (lf 16174686381) (lf 16375513114) (lf 16174686381) (lf 16174686381)) (lf 1827025) (lf 3178857) (lf 78074452492296)) (node (node (lf 1564857) (lf 134156391448686) (lf 1564857) (lf 1564857)) (lf 69826438094895) (lf 7527046280379342618640) (lf 91268860657676)))) (node (node (node (node (lf 1188989885655154697) (lf 1044913185855012878) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1630279) (lf 1098989367538319434) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 9371765736944066543656)) (node (node (lf 84628054252200188107210760) (lf 130849265860628) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 114912858300559) (lf 1056881) (lf 9372081008709192351820)) (node (node (lf 57727112241161) (lf 1125990074983677974) (lf 57727112241161) (lf 57727112241161)) (lf 16711885013) (lf 3424565) (lf 1157552658723962918)) (node (node (lf 12819292327) (lf 130852890460196) (lf 12819292327) (lf 12819292327)) (lf 1908841) (lf 3277175) (lf 9127018504))) (node (node (node (lf 15944059559947) (lf 1044913185855062030) (lf 15944059559947) (lf 15944059559947)) (lf 7047028745) (lf 69826975031351) (lf 9150503889449974857772)) (node (node (lf 990895282853224588) (lf 11140382740) (lf 990895282853224588) (lf 990895282853224588)) (lf 7583965261) (lf 3350935) (lf 1157552656710696968)) (node (node (lf 11068532865974057410572) (lf 1044946171204288534) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 137453853434058) (lf 3293511) (lf 1157536168196784198)) (node (node (lf 16845889723) (lf 111063962566726) (lf 16845889723) (lf 16845889723)) (lf 1117020815994978472) (lf 1116976278524944408) (lf 130851011411976))) (node (node (node (lf 9961593105863934074890) (lf 9530130446) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 12175328519692063703115) (lf 9445854497302812360888) (lf 9150666023434607001652)) (node (node (lf 1319071) (lf 1044946171204288532) (lf 1319071) (lf 1319071)) (lf 7852433491) (lf 3408145) (lf 17247649812)) (node (node (lf 1071961176731410598) (lf 11006148634) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967070927) (lf 3318163) (lf 141302814310504)) (node (node (lf 4228309023) (lf 884818) (lf 4228309023) (lf 4228309023)) (lf 68727060930605) (lf 1117009263874179107) (lf 78074720927756))) (node (node (node (lf 29139004497941) (lf 1071934784022396942) (lf 29139004497941) (lf 29139004497941)) (lf 7315496973) (lf 68727732084845) (lf 9150503904843137646664)) (node (node (lf 125355869667493) (lf 108856348983318) (lf 125355869667493) (lf 125355869667493)) (lf 135804250415303) (lf 3244315) (lf 141298384551962)) (node (node (lf 1499317) (lf 108857154650138) (lf 1499317) (lf 1499317)) (lf 1810641) (lf 3178861) (lf 9076437670186895654920)) (node (node (lf 1548473) (lf 909835983628353606) (lf 1548473) (lf 1548473)) (lf 132507191861423) (lf 7527046284777389129752) (lf 134149814779916)))) (node (node (node (node (lf 110512261243017) (lf 738668406630432782) (lf 110512261243017) (lf 110512261243017)) (node (lf 179226167279687) (lf 134148204101714) (lf 179226167279687) (lf 179226167279687)) (lf 68727329169461) (lf 9298059825442386935848)) (node (node (lf 118759605141657) (lf 108856348983316) (lf 118759605141657) (lf 118759605141657)) (lf 113813078204559) (lf 2105585) (lf 9371909876321398472788)) (node (node (lf 92919941079177) (lf 671766) (lf 92919941079177) (lf 92919941079177)) (lf 1794139) (lf 3473729) (lf 17248600134)) (node (node (lf 3825655833) (lf 8560181053094384680996) (lf 3825655833) (lf 3825655833)) (lf 66527500509225) (lf 3449251) (lf 1044909887320178696))) (node (node (node (lf 9887797121270329483274) (lf 90169483231246) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 972891882211819656) (lf 140204310192311) (lf 8855419034664868462636)) (node (node (lf 34636696838159) (lf 15570108436) (lf 34636696838159) (lf 34636696838159)) (lf 16174948559) (lf 3514795) (lf 17248124940)) (node (node (lf 846773498580074636) (lf 1107996566926999574) (lf 846773498580074636) (lf 846773498580074636)) (lf 8389369885) (lf 3244363) (lf 1157555959406379078)) (node (node (lf 8389107765) (lf 130855172161606) (lf 8389107765) (lf 8389107765)) (lf 8255283307) (lf 981871586225446942) (lf 891787498513547272))) (node (node (node (lf 113260302041231) (lf 134149948997646) (lf 113260302041231) (lf 113260302041231)) (lf 12175328519692063694858) (lf 69827377979499) (lf 9371873831031705026614)) (node (node (lf 303139) (lf 7248429076) (lf 303139) (lf 303139)) (lf 134155184308437) (lf 3178773) (lf 8657928212)) (node (node (lf 7583703081) (lf 1098968476816801818) (lf 7583703081) (lf 7583703081)) (lf 17114587351) (lf 3514795) (lf 141303619682412)) (node (node (lf 12819292335) (lf 16778215506) (lf 12819292335) (lf 12819292335)) (lf 13429788193594314407980) (lf 1135024762163740707) (lf 1044912086343385100))) (node (node (node (lf 1243039678521868309) (lf 1071934784022609934) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 120960239378634) (lf 2089087) (lf 9150539933640156676168)) (node (node (lf 30239724216359) (lf 7247970326) (lf 30239724216359) (lf 30239724216359)) (lf 135254830153943) (lf 3178789) (lf 17247649818)) (node (node (lf 64325255864341) (lf 111056177938458) (lf 64325255864341) (lf 64325255864341)) (lf 2105561) (lf 3211631) (lf 9126969352)) (node (node (lf 1515681) (lf 1098987168514850886) (lf 1515681) (lf 1515681)) (lf 1080995317913600174) (lf 9372026936926361485336) (lf 909804097791148044)))) (node (node (node (node (lf 109962438312073) (lf 1044913185855029262) (lf 109962438312073) (lf 109962438312073)) (node (lf 14362935495) (lf 1071984262045859944) (lf 14362935495) (lf 14362935495)) (lf 1135043461982748884) (lf 9298239969427482083368)) (node (node (lf 10404224882845128286218) (lf 7247970324) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 131405532684431) (lf 3219847) (lf 9298239996915272777818)) (node (node (lf 101716168319113) (lf 16375513110) (lf 101716168319113) (lf 101716168319113)) (lf 67626072629275) (lf 3227973) (lf 15570575464)) (node (node (lf 12416639157) (lf 1098968476817391652) (lf 12416639157) (lf 12416639157)) (lf 1621361843598065704) (lf 3506557) (lf 7305649318299359805448))) (node (node (node (lf 112711552966797) (lf 738668411462385678) (lf 112711552966797) (lf 112711552966797)) (lf 1663051) (lf 1144050661371592886) (lf 9372080991117006307372)) (node (node (lf 122056529404046) (lf 16778215444) (lf 122056529404046) (lf 122056529404046)) (lf 16174948553) (lf 3293449) (lf 10805690382)) (node (node (lf 1433647) (lf 134148203888662) (lf 1433647) (lf 1433647)) (lf 14832853149) (lf 3391821) (lf 141300800831562)) (node (node (lf 12685107373) (lf 13556662346) (lf 12685107373) (lf 12685107373)) (lf 8255266891) (lf 1144014369366392867) (lf 8560199052099731406856))) (node (node (node (lf 82209907429036952849072140) (lf 891790798793261070) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 128656686547147) (lf 140204578791611) (lf 9372026953419035902006)) (node (node (lf 1315075283132653602) (lf 1071984262045827092) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 134155184308437) (lf 3211543) (lf 141298384551958)) (node (node (lf 11879702673) (lf 671770) (lf 11879702673) (lf 11879702673)) (lf 17114587295) (lf 3228003) (lf 1157562559563251828)) (node (node (lf 17114325167) (lf 137454523727976) (lf 17114325167) (lf 17114325167)) (lf 69826572574827) (lf 1117024657037197347) (lf 76973061881868))) (node (node (node (lf 47832447049751) (lf 1745010708) (lf 47832447049751) (lf 47832447049751)) (lf 52232104534087) (lf 140204578824383) (lf 9298239987019668127816)) (node (node (lf 100617059377319) (lf 11006148630) (lf 100617059377319) (lf 100617059377319)) (lf 8120901717) (lf 3309861) (lf 1157552658589745188)) (node (node (lf 12416622757) (lf 134148203888666) (lf 12416622757) (lf 12416622757)) (lf 876579) (lf 3408241) (lf 1044909887320129544)) (node (node (lf 2105505) (lf 9076870049835984470086) (lf 2105505) (lf 2105505)) (lf 111225898279995991999184944) (lf 7896161312436369653788) (lf 1098955282677645324))))) (node (node (node (node (node (lf 1122313) (lf 891790796242714638) (lf 1122313) (lf 1122313)) (node (lf 21743894600) (lf 1044946171472969802) (lf 21743894600) (lf 21743894600)) (lf 1153054011731607728) (lf 9371864810638310735902)) (node (node (lf 1253401) (lf 5503107092) (lf 1253401) (lf 1253401)) (lf 52232104501263) (lf 9445881518900173848766) (lf 9372026965513663807564)) (node (node (lf 22542605918217) (lf 90167201529878) (lf 22542605918217) (lf 22542605918217)) (lf 16711885015) (lf 3326247) (lf 17248337958)) (node (node (lf 65424633159703) (lf 111061680865316) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 3309941) (lf 74772293795848))) (node (node (node (lf 5033287691) (lf 891790796242763790) (lf 5033287691) (lf 5033287691)) (lf 7047028807) (lf 9298276040562678857908) (lf 7527172396562072010796)) (node (node (lf 85837127663781805736280076) (lf 1044925280483049492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7583965263) (lf 3293443) (lf 10805641224)) (node (node (lf 8560118009301034107016) (lf 108858899480598) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 137453853442267) (lf 3211591) (lf 17248977012)) (node (node (lf 16711622809) (lf 130853024677926) (lf 16711622809) (lf 16711622809)) (lf 1117024664621449416) (lf 954846689523687448) (lf 9127477256))) (node (node (node (lf 918828892453732493) (lf 747675610717143054) (lf 918828892453732493) (lf 918828892453732493)) (lf 58829040082955) (lf 136905775554793) (lf 9371765743541136310324)) (node (node (lf 270365) (lf 1071965570347876372) (lf 270365) (lf 270365)) (lf 1744981) (lf 3326221) (lf 1157555955648282638)) (node (node (lf 105015105872015) (lf 134148204101654) (lf 105015105872015) (lf 105015105872015)) (lf 16980353181) (lf 3277139) (lf 141303619682386)) (node (node (lf 16980091053) (lf 135253487173706) (lf 16980091053) (lf 16980091053)) (lf 68726792478765) (lf 963886874261880867) (lf 1107960283043348488))) (node (node (node (lf 97316510998665) (lf 9002920913168100835342) (lf 97316510998665) (lf 97316510998665)) (lf 7315497035) (lf 1135045110511911098) (lf 7896161328929044070458)) (node (node (lf 125906229502117) (lf 90162369609750) (lf 125906229502117) (lf 125906229502117)) (lf 65426781003799) (lf 3424537) (lf 141303753916438)) (node (node (lf 11879653521) (lf 16509747226) (lf 11879653521) (lf 11879653521)) (lf 2105567) (lf 3211625) (lf 639585919380340744)) (node (node (lf 1564849) (lf 137454926381166) (lf 1564849) (lf 1564849)) (lf 13503521126143666798638) (lf 9371765723749927010320) (lf 111060070252556)))) (node (node (node (node (lf 1188989886728896521) (lf 78072573493262) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1468220762757857351) (lf 127550597431378) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727597867093) (lf 7527172394363048755240)) (node (node (lf 84628054252200188107194376) (lf 134148203397140) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 114912858267791) (lf 2105599) (lf 9298239990318203011150)) (node (node (lf 57727112224777) (lf 11140382742) (lf 57727112224777) (lf 57727112224777)) (lf 16711885001) (lf 3350935) (lf 1157559255793827878)) (node (node (lf 16577454263) (lf 137449960325156) (lf 16577454263) (lf 16577454263)) (lf 66528037642313) (lf 3309943) (lf 891787497707880456))) (node (node (node (lf 42333143932939) (lf 78072573542414) (lf 42333143932939) (lf 42333143932939)) (lf 119310502125705) (lf 1684412239320891446) (lf 9298077842039919706156)) (node (node (lf 1302559) (lf 13288128532) (lf 1302559) (lf 1302559)) (lf 7583965257) (lf 3416479) (lf 141296371859464)) (node (node (lf 90673421238059478307602444) (lf 111057922768918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1810525) (lf 3342663) (lf 141300532396102)) (node (node (lf 137451705696443) (lf 13288226886) (lf 137451705696443) (lf 137451705696443)) (lf 1117024664621220008) (lf 1080949679992365084) (lf 134149546344456))) (node (node (node (lf 9961593105864873598986) (lf 127552879132686) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12175256455500821782538) (lf 9445854497302812229816) (lf 9372026952319524274228)) (node (node (lf 1319069) (lf 111057922768916) (lf 1319069) (lf 1319069)) (lf 5704933397) (lf 3440913) (lf 127550328414228)) (node (node (lf 8781505959783715618958) (lf 891802890870751258) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 17114587355) (lf 3408225) (lf 1157559260223012968)) (node (node (lf 12819325103) (lf 15972810834) (lf 12819325103) (lf 12819325103)) (lf 62129722466349) (lf 1135023662652096547) (lf 8559928838321111941132))) (node (node (node (lf 46731190542357) (lf 1098956382189273102) (lf 46731190542357) (lf 46731190542357)) (lf 100344827939109294114947084) (lf 114852675792889672121417788) (lf 9298077857433082495048)) (node (node (lf 125356406538405) (lf 111055640674326) (lf 125356406538405) (lf 125356406538405)) (lf 135804653068487) (lf 3391773) (lf 1318938)) (node (node (lf 1532087) (lf 1044943972181000218) (lf 1532087) (lf 1532087)) (lf 2105565) (lf 3195245) (lf 74768267247624)) (node (node (lf 1548465) (lf 9002920943954426413126) (lf 1548465) (lf 1548465)) (lf 140203773255855) (lf 9371765728147973521432) (lf 7453376395475658784780)))) (node (node (node (node (lf 92369178460297) (lf 9529638926) (lf 92369178460297) (lf 92369178460297)) (node (lf 179226167328839) (lf 1099009158747635794) (lf 179226167328839) (lf 179226167328839)) (lf 1675405039931916340) (lf 9371864816135868874792)) (node (node (lf 972878685320454280) (lf 111055640674324) (lf 972878685320454280) (lf 972878685320454280)) (lf 122609439694991) (lf 3162371) (lf 9298239993616737894484)) (node (node (lf 128104447402149) (lf 15570108438) (lf 128104447402149) (lf 128104447402149)) (lf 67626072694859) (lf 3522881) (lf 17248632906)) (node (node (lf 8120639541) (lf 891802893421166628) (lf 8120639541) (lf 8120639541)) (lf 1621361844068098120) (lf 3187075) (lf 74774038659080))) (node (node (node (lf 9887797121271134789642) (lf 7305649321597894688782) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1044949476249747592) (lf 139654621749462) (lf 9298140892434703007788)) (node (node (lf 52231030431767) (lf 884756) (lf 52231030431767) (lf 52231030431767)) (lf 14027448465) (lf 3547567) (lf 141296640294924)) (node (node (lf 103365905588388) (lf 1126010965704917014) (lf 103365905588388) (lf 103365905588388)) (lf 14832853205) (lf 3260747) (lf 1157560357452955718)) (node (node (lf 8389107757) (lf 134153707094086) (lf 8389107757) (lf 8389107757)) (lf 7315742795) (lf 1080950779503992862) (lf 891787500258377736))) (node (node (node (lf 113261375783055) (lf 137448483930126) (lf 113261375783055) (lf 113261375783055)) (lf 120410416455883) (lf 69827377979483) (lf 9371900852629469298742)) (node (node (lf 319523) (lf 134148203888660) (lf 319523) (lf 319523)) (lf 14765719765) (lf 3277077) (lf 134148203487252)) (node (node (lf 7583703057) (lf 11140382746) (lf 7583703057) (lf 7583703057)) (lf 14967038111) (lf 3539297) (lf 141303753916524)) (node (node (lf 12819292319) (lf 15570141288) (lf 12819292319) (lf 12819292319)) (lf 13429734148749316948012) (lf 1144031961552699427) (lf 1098955282677137420))) (node (node (node (lf 1243039680132481045) (lf 1098956382189486094) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 990906280989769868) (lf 69827243729007) (lf 9298113886230101524552)) (node (node (lf 1324083581899038754) (lf 130849265893398) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 135254427492550) (lf 3195173) (lf 11007172644)) (node (node (lf 64325524299797) (lf 111057922768922) (lf 64325524299797) (lf 64325524299797)) (lf 2105553) (lf 3244399) (lf 891787497707831304)) (node (node (lf 2105529) (lf 1044943972449714246) (lf 2105529) (lf 2105529)) (lf 1144046262788145326) (lf 9372080980121890029592) (lf 9002920912068589207564)))) (node (node (node (node (lf 1006739467) (lf 78072573509646) (lf 1006739467) (lf 1006739467)) (node (lf 14362984647) (lf 1099009158747635820) (lf 14362984647) (lf 14362984647)) (lf 1135043461982748852) (lf 9372080988917983051816)) (node (node (lf 10404368998033204142090) (lf 134148203429908) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8781650092566125297862) (lf 3227907) (lf 9298276037806919712880)) (node (node (lf 128104447385737) (lf 16778215446) (lf 128104447385737) (lf 128104447385737)) (lf 138003542139083) (lf 3260741) (lf 17248878696)) (node (node (lf 12416622761) (lf 108862791794726) (lf 12416622761) (lf 12416622761)) (lf 136905372803301) (lf 3383707) (lf 7453223270889304653832))) (node (node (node (lf 94568470151309) (lf 8781388847497343172622) (lf 94568470151309) (lf 94568470151309)) (lf 58829174317131) (lf 139654554370230) (lf 9298086850338686091310)) (node (node (lf 122058542678175) (lf 909835981346619412) (lf 122058542678175) (lf 122058542678175)) (lf 1522266157846528083) (lf 3326217) (lf 17248141326)) (node (node (lf 61026049777679) (lf 127550597431318) (lf 61026049777679) (lf 61026049777679)) (lf 14832804045) (lf 3490125) (lf 1157555959674814538)) (node (node (lf 16980091067) (lf 127556905664586) (lf 16980091067) (lf 16980091067)) (lf 16846282987) (lf 954873077803057187) (lf 909801898767892488))) (node (node (node (lf 82209907429036952849072136) (lf 909805195557945358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128657491853515) (lf 140204578660539) (lf 9372062982216054931510)) (node (node (lf 1315079681179164706) (lf 1099005860212703252) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 1761367) (lf 3277079) (lf 1318934)) (node (node (lf 16174686383) (lf 15570108442) (lf 16174686383) (lf 16174686383)) (lf 106390194915959185433296928) (lf 3260771) (lf 76974940848136)) (node (node (lf 17114325151) (lf 15972810860) (lf 17114325151) (lf 17114325151)) (lf 69826572574799) (lf 1135039055815114787) (lf 1098955282677153804))) (node (node (node (lf 1252030385236410391) (lf 90162369576980) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 61028197556295) (lf 9445881521099734106334) (lf 9298276015816687157320)) (node (node (lf 11678318759) (lf 891802890870751254) (lf 11678318759) (lf 11678318759)) (lf 8120901705) (lf 3326245) (lf 141298250907684)) (node (node (lf 12685058213) (lf 1126030756914511898) (lf 12685058213) (lf 12685058213)) (lf 23757406242) (lf 3441009) (lf 1098953083653881864)) (node (node (lf 9445588753034933305504) (lf 9224480031222948347974) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 111225898279995991998988336) (lf 9372026939125384740892) (lf 78066802130958))))) (node (node (node (node (node (lf 22541666230281) (lf 909805195020632078) (lf 22541666230281) (lf 22541666230281)) (node (lf 21743960136) (lf 9003056054142271029322) (lf 21743960136) (lf 21743960136)) (lf 9445818464106941382832) (lf 8855392005370522796062)) (node (node (lf 13745439023113) (lf 127550328324116) (lf 13745439023113) (lf 13745439023113)) (lf 61028197523471) (lf 2105473) (lf 9298276018015710412876)) (node (node (lf 57727112241189) (lf 1098968476816801814) (lf 57727112241189) (lf 57727112241189)) (lf 14564384921) (lf 3391789) (lf 91270270304294)) (node (node (lf 12416639143) (lf 11006525476) (lf 12416639143) (lf 12416639143)) (lf 16443547813) (lf 3211639) (lf 74774038626312))) (node (node (node (lf 5033385995) (lf 909805195020681230) (lf 5033385995) (lf 5033385995)) (lf 4899528713) (lf 2023543) (lf 8043699245025388494892)) (node (node (lf 85837127663781805736230924) (lf 90167201529876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436465169) (lf 3318163) (lf 17248092168)) (node (node (lf 1417261) (lf 1126008766681628694) (lf 1417261) (lf 1417261)) (lf 1126021967399051466) (lf 3227975) (lf 17248993398)) (node (node (lf 1531963) (lf 909818389697478694) (lf 1531963) (lf 1531963)) (lf 1117024664621449384) (lf 981868287690563608) (lf 127552476479496))) (node (node (node (lf 1171471) (lf 108861181181966) (lf 1171471) (lf 1171471)) (lf 50033081278475) (lf 136905775554777) (lf 7527172400960118521908)) (node (node (lf 270361) (lf 1098987168514752532) (lf 270361) (lf 270361)) (lf 5973385299) (lf 3211535) (lf 1318932)) (node (node (lf 131403384938639) (lf 1099009158747635734) (lf 131403384938639) (lf 131403384938639)) (lf 6376087631) (lf 3293523) (lf 141303753916498)) (node (node (lf 16980091037) (lf 137452510462026) (lf 16980091037) (lf 16980091037)) (lf 59930564993069) (lf 981901273039798307) (lf 1125974681821265928))) (node (node (node (lf 7674638256168252850312) (lf 1044913185855520782) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 5167996941) (lf 1144052309766652090) (lf 8855419042361449857082)) (node (node (lf 98967590600869) (lf 91262015455254) (lf 98967590600869) (lf 98967590600869)) (lf 65427317907479) (lf 3522841) (lf 90162369667098)) (node (node (lf 16174686377) (lf 16778215450) (lf 16174686377) (lf 16174686377)) (lf 1826977) (lf 3309929) (lf 8559928836122088685576)) (node (node (lf 1564833) (lf 909835981883523142) (lf 1564833) (lf 1564833)) (lf 13503584176538449985582) (lf 9371864802941729341456) (lf 9395912716)))) (node (node (node (node (lf 1188989886728962057) (lf 1071934784021889038) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1468220762757857351) (lf 1071984262045827154) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727597867061) (lf 7822320299542938452008)) (node (node (lf 101165808427144) (lf 90162369609748) (lf 101165808427144) (lf 101165808427144)) (lf 122609439695047) (lf 2105597) (lf 9372081009808703979598)) (node (node (lf 97318121824421) (lf 13288128534) (lf 97318121824421) (lf 97318121824421)) (lf 14564270233) (lf 3375425) (lf 1157560355305472038)) (node (node (lf 16577388711) (lf 7453376408669798318116) (lf 16577388711) (lf 16577388711)) (lf 66528037642281) (lf 3408249) (lf 909801896485797896))) (node (node (node (lf 24740957921293) (lf 1071934784021938190) (lf 24740957921293) (lf 24740957921293)) (lf 128106595147913) (lf 1684415537855774774) (lf 9371864818334892130348)) (node (node (lf 17044242358287) (lf 13556596756) (lf 17044242358287) (lf 17044242358287)) (lf 7583965201) (lf 3449251) (lf 1157559253780561928)) (node (node (lf 97318390243469) (lf 1071967769371164694) (lf 97318390243469) (lf 97318390243469)) (lf 8389369947) (lf 3162443) (lf 1157552660871446598)) (node (node (lf 4094124061) (lf 127556637229126) (lf 4094124061) (lf 4094124061)) (lf 1925227) (lf 1116978477548199964) (lf 135249057988616))) (node (node (node (lf 113811198713999) (lf 9530343438) (lf 113811198713999) (lf 113811198713999)) (lf 12175328513094859710474) (lf 9445854496202495295672) (lf 9371846809433940754486)) (node (node (lf 1319065) (lf 1098989367538040852) (lf 1319065) (lf 1319065)) (lf 64327135158293) (lf 3457297) (lf 127552006717460)) (node (node (lf 7583703087) (lf 90167201529882) (lf 7583703087) (lf 7583703087)) (lf 14967070879) (lf 3440993) (lf 1157560359734657128)) (node (node (lf 12819325087) (lf 16375513170) (lf 12819325087) (lf 12819325087)) (lf 68726792233005) (lf 981902372551442467) (lf 76967290503180))) (node (node (node (lf 46732801155093) (lf 1107963581578231822) (lf 46732801155093) (lf 46732801155093)) (lf 114912724082829) (lf 1153060609606779068) (lf 9371864833728054919240)) (node (node (lf 125356406571173) (lf 5503139862) (lf 125356406571173) (lf 125356406571173)) (lf 1108007568621101254) (lf 3440925) (lf 2105370)) (node (node (lf 12483739828) (lf 108858899480602) (lf 12483739828) (lf 12483739828)) (lf 1810593) (lf 3244397) (lf 74768535683080)) (node (node (lf 1548449) (lf 1044943972181098566) (lf 1548449) (lf 1548449)) (lf 1144046262788374734) (lf 7822320290746845429784) (lf 891789697536802828)))) (node (node (node (node (lf 109961364504713) (lf 909805195020648462) (lf 109961364504713) (lf 109961364504713)) (node (lf 118211393167559) (lf 1108019656671526994) (lf 118211393167559) (lf 118211393167559)) (lf 1675407238955171892) (lf 8855401018067335692328)) (node (node (lf 50029859676187) (lf 5503139860) (lf 50029859676187) (lf 50029859676187)) (lf 131405532717199) (lf 3187075) (lf 9372081013107238862932)) (node (node (lf 128104447402121) (lf 884758) (lf 128104447402121) (lf 128104447402121)) (lf 50033349713947) (lf 3178821) (lf 1318994)) (node (node (lf 8120639529) (lf 8781541981979301953572) (lf 8120639529) (lf 8120639529)) (lf 1621361844068098088) (lf 3219847) (lf 1098953083653931016))) (node (node (node (lf 112710479126669) (lf 7453223274187839537166) (lf 112710479126669) (lf 112710479126669)) (lf 1044953874296258696) (lf 139654621749430) (lf 9371927868729675431980)) (node (node (lf 86441664369572614550798350) (lf 15972810772) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 14027432137) (lf 3178761) (lf 88520215658510)) (node (node (lf 103365905588364) (lf 127550328815638) (lf 103365905588364) (lf 103365905588364)) (lf 14832853197) (lf 3293515) (lf 1157562556476244038)) (node (node (lf 8389107741) (lf 135253218738246) (lf 8389107741) (lf 8389107741)) (lf 8255299691) (lf 954855485616750627) (lf 9002902895471056437256))) (node (node (node (lf 113261375897743) (lf 7453376396575170412558) (lf 113261375897743) (lf 113261375897743)) (lf 129207314784459) (lf 69827377979451) (lf 9371909859828724056118)) (node (node (lf 1351717) (lf 137447141425172) (lf 1351717) (lf 1351717)) (lf 16376332501) (lf 3293461) (lf 134149076582420)) (node (node (lf 11879702701) (lf 13288128538) (lf 11879702701) (lf 11879702701)) (lf 17114587343) (lf 3162467) (lf 1157562559160598638)) (node (node (lf 17114325175) (lf 130857453863016) (lf 17114325175) (lf 17114325175)) (lf 13429788191944845393964) (lf 1080983764853276707) (lf 738667307118805004))) (node (node (node (lf 1243039680132513813) (lf 1107963581578444814) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 120960239378572) (lf 140204578889967) (lf 8855401035659521736776)) (node (node (lf 1324087979945549858) (lf 134148203429910) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 135254830145734) (lf 3227941) (lf 17248321572)) (node (node (lf 64324987297813) (lf 127550328815642) (lf 64324987297813) (lf 64324987297813)) (lf 1712289) (lf 3285391) (lf 909801896485748744)) (node (node (lf 1450145) (lf 1098987168515063878) (lf 1450145) (lf 1450145)) (lf 1144045712696787118) (lf 9371765730346996776988) (lf 1044912086343893004)))) (node (node (node (node (lf 1812045835) (lf 1098956382188781582) (lf 1812045835) (lf 1812045835)) (lf 1646665) (lf 1135043461982617780) (lf 7527055302971760164908)) (node (node (lf 10404369013426501148682) (lf 11006148628) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 8191291231262545068174) (lf 3252619) (lf 9372063014101892137072)) (node (node (lf 6789194545579406164104) (lf 909835981346619414) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 138003676356811) (lf 3293509) (lf 2105452)) (node (node (lf 16711622837) (lf 111061815083046) (lf 16711622837) (lf 16711622837)) (lf 136904835899561) (lf 702645107102547992) (lf 738665112927502344))) (node (node (node (lf 112160656195725) (lf 9002749776382260445198) (lf 112160656195725) (lf 112160656195725)) (lf 43435877294091) (lf 2039929) (lf 9298113871936450363438)) (node (node (lf 999903581619609742) (lf 108857154650132) (lf 999903581619609742) (lf 999903581619609742)) (lf 185823237144659) (lf 3178765) (lf 1157533965415399438)) (node (node (lf 97318524477583) (lf 1099005860212703254) (lf 97318524477583) (lf 97318524477583)) (lf 16980353237) (lf 3162451) (lf 127554154201170)) (node (node (lf 12685058221) (lf 13556875338) (lf 12685058221) (lf 12685058221)) (lf 16040943819) (lf 954875276826345507) (lf 9002920909869565952008))) (node (node (node (lf 82209907429036952849055752) (lf 8560199055398266290190) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128657491869899) (lf 1144052860663447770) (lf 9372080996614564446262)) (node (node (lf 1315079681447600162) (lf 130849266565140) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 52232641470487) (lf 3293463) (lf 2105366)) (node (node (lf 11879686313) (lf 884762) (lf 11879686313) (lf 11879686313)) (lf 1827037) (lf 3309923) (lf 630578720125583368)) (node (node (lf 96718788214909369626001440) (lf 16375513196) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574767) (lf 1144046255204073507) (lf 9395453964))) (node (node (node (lf 1252047977422454807) (lf 91262015422484) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 43435743043599) (lf 9445881521099734106302) (lf 9372081006510169096264)) (node (node (lf 12215189671) (lf 909817289648668694) (lf 12215189671) (lf 12215189671)) (lf 8120901657) (lf 3162407) (lf 1157559255659610148)) (node (node (lf 16443154597) (lf 91270471270436) (lf 16443154597) (lf 16443154597)) (lf 1925349) (lf 3506545) (lf 74768535699464)) (node (node (lf 5704884297) (lf 1044946171204354122) (lf 5704884297) (lf 5704884297)) (lf 111225898279995991730552880) (lf 9372080982320913285148) (lf 78067070566414))))))
set_option maxRecDepth 524288 in
private def p17183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1244018c3830749001e24684910cba124c32d848f0cbe0dd41b98031000a001c32883c9016a1954206875304720e0c20d400780620014249849106ea0dcc1b680b1000e08e41d3838305b5001e24684930cb602c43058031000a123c32f837303f607d405f83cb000e188205fc48f091a197c248865d0caa1034249865b0162182c1c7874b0ea60e0c05f40b1806200141ba837301620e2c11c40b181622a1c3a9874b074202d405fc491091e106a05ac37306da0b52058c031000a1234249865b091e197c1ba837306da0f2c15286210956179413b8239005200ec1c585f7014a195405882ab011502c60188005091a124432e837303f607d417f8a8a8117123c246865f036e0ccc249865b055e055406484910cba121c0fd808a814b123c246865f036e0ccc249865b055e055406484910cba121c0fd840d05f6022e221858f0b2212b425784ed099a153c052805b06ba02c402380bf0c0500c61ba837302720e2c11c848d0926196c248865d02720e3c305838b091e197c2438153151e004c00885ed0bca031c17f82af016a194419883c9006200a402f84cb099a133c26884ad095e12c4259853b09ca15442bf826d01160d741fe82810ca6287c32b843b05ce1d52018c48d0926196c247865f07921ad4018812a816b1234249865b0922197409c838f0c1600442f280130bda2a3c0a9837506da02d413b412b948e17da05ac48d0926196c15784910cba0bfc063848f0cbe00a402f84cb099a133c25684af0962141c27285130aa2022c05a85f7007618841e581b5025502d6247848d0cbe121c1b281fb03d20ccc0db835d03be02d405e860282730dcc1b682a505aa04e2152c48d092219741b981fb03ea06645478a8a82731234248865d0caa0bec247865f081a124c32d82a5079219441e58621090e07e40f884430b2212bc26683fb0d5612ac35785e50706055421282f9027203841d343fb891a124432e865505f6123c32f840d090e110c2c884af099a124c32d82a5079219441e5862106ea0db40a9827705f300a401c85e501922a32152c48d09221974249865b091e197c24386ad0e9608bc0a982a50afa12bc2c88a8f05f2195420682fb08850be624684910cba1ab4547874b045e1cc410f82c507f60be41098a93840e2a4651f8522951f065c0cc860b002617b21fdc6ad0e9608bc24684930cb6054c152857d095e1644248865d090e0dcc1b684430557102c16d42a5891a124c32d848706ea0db41b2840107f60aac15282af07b2194432985e504ee0184151415382a6055430580110bc92a36157805e8e770c6c39d4a87891e1234248865d150e197a003c4ab0bca001c545c0950bd912ae1ba81fb03f200e40344201840214842ae80de81b31bec25580d88a3f13ec27ec54b0a3d139e2738644895713f4255820895130e943a644e781c2060225ac4b509cd2a1e205840d14a2195228bc37d0a2e2a162ca8556948f0db40fd81f1015515161c38a468943000c2a28577094112de2ca84b681f3140407c454d82ee037a053c54d014d02fe0f48365017d2a0e0e08a81819a02a253fc157026d102624982bb081129f6249840894f7095414f43e587f20f922ccc4b50aa915361ae84ed0b32153229ec5530a79142e12a832289d313a426dc59709b513ae2c484ea89df029c0bc84ef0b26142a047c0cf011d29e6381870503f91b261da88b48d8f1b1c36481fc8173032c0e780b894ef14cc2a14a758b121322539c477087929c61de83808af716642bd4a6f870e0e022b5c5950ad51a3e2ac837c89bb15dc26e468d8926123c246868f07be1a32519c13d0d79128e0788493091e12340fc81e909460ef422f831307de0fc413c8149052e1bbc5198715076a1c7a295c54b0a5528ce06a8715004e28ca34cc49309221a62255c4ab0a41141625585048a4b141410a84ab0a59126e24d85250429131e2cb84c694db03542498491074a0e9c10f8103042203d4295854b0a0529ae25080028cb3124c24883910726196234cc39107261a62534c2e114cf0854532c2c3147b14942cb85408a67162429944a3891e123451e84a308bd297e00f8a278412125e28b8497092b12540014a2587620df2251ca5f09461c8a2aec4ab09f9128e38c8a270626289406a837d0aba128c2a282c114c70b2c3924a27862603541c18387144a1bdc5138491091e0df42ab855d092e128c279854501ba0b04530c171058a107a52fca3d0701297651f853e89a716542694a5581aa29522a3c54b0a8d296652c837c8827104c52dc37d058229662ae8a578aee1512280c37d0a02165c2ac4a55827a03e2529c2cb0eb129461b9836d05b5293e0518076949b15741be4a4b8b2a13ca25fc595097d28b65168532893b162424e4a4980c20152523c491091e05fc20e4a339466094a29bc54b0a6d29161328250893f0944299849f148712740014a33946614ca298ca350a6129062978a3f8b2a145a51ec3c10e2a28f437744a786fa157c252c4a7094a000a51ec027075e03541be855f094e129406a80029477009c0948269014600d251cc2150a4a126c24cc499000528de2ac8a358b2e1492519c49f0ab7156c1be4a3185e210d2517c3cd079e1a6a516c5890ab528ae2cb8500945303543824a278e3a041c37b4a2587621c7a511c0d501f128860c78436943f0dd41b982170461) (ReplayFast.packedGroup 6 0x143c0ef448b85360872236c0610081110e1dd83b3137d016e1d889e0808b016c022443b892212341b983651461109601184a081f303541db842501f20852212c3b701aa022207cc1b701f11036235874c85f712442468437086a060c16e82fa87c3034c1f0440185d208520d9c02303650fee2bb858a81bf034c06f42ab85560fec39943ff8e0a04f439143e38e320b843894235892208d41f143fd88d6004a155c283050e1caa11ac49105561a6411a43fb84fe1cf21f1c2ab0cf20e3c30843e181be0df454284f28167034c0594337866e1cec379433786320c5437843318926123c003869b08ae199a17ec2f90a4d0bee2928a2285f316242ba42e78ab2289216dc21f02060eb2156c2ad05ce1cd2156c2db05590b9e39682e50dc10b6e17082e90dc50aae24982aa8403124c248848f04010ab63a382e30dc90aae30b86990ced0a9652c82c28503140407b42378b2e15ca11ac38d0c3108362b0837c84031a7430d83930cf507ee247802f0cc6115433041b787c60f8400341b58d061a041e58626836702bc0268003093a13220cbc34d0909065611a8371046d05e61588a7a81530adc19b837880db122c1ff405f836e11b2014c3070125004e247848d00d217fc009848f091a0dcc1b682db0d2e017c036802880bf123c246801306e60db436c82db0d2e0b2c36540318afe154c2684013891e0dcc009849106da05e2014c1fb06e607d404985f480270e0c247848d09221a8c003837506e60db416a8697032a0e341c7867f0c3a08e40098011000a17d42f48155000e0abc247848d09221a8c0cc82fb03f60db40f880310052017c03680a90bfd065636882cd0e8105e616a841a80d7034c10040318a8a00c4035413384ce1ad2035c1f103f204cc03540ab86e60d94179808b89221234510406b805e02ac38f4007891a124c04585f30dbe123c35084910d3e0db40fd81f1000e193420781790db201ac05485fc82f3022c36f848d092617cc0038491091e0dcc1b6807985aa107a003c493091a0d940fd81e902d6001c05e80790c11017e063808d00be13942c984cc82a31c4c112871c825b167427840e58b2e161a060c11301b102fe1c3841c807300e411580be8157124c247848d0156030435040d9870e03b2060c3cd0c7502ae249848d015502fe113872e81570f241e78638808b124c248837506e608cc1d2402f805e12342498685091e1a2c02283cb017e18ba022c02f0dfa011424685c30922123c06c87530706107420d8171058a02ac08180b38412147c06e40ab808a00bc06c875307060a0202dc4930922045c1d34045805e02fc017848d09221a24247868b09261a140fc81f50c5e0f2c3a5838d071e19bc30a81250022179c02285f90082291a017c48d09221a24247868b09261a140178615071e016c31780eb07960e143a54095841a022651b837c80b71244246868909261a140178615071e1c74248805b01ca124c01783a680b71244246868909261a140178615071e123c345864901da103c1c383850e9900be017802901ae12342488689091e1a2c2498685090e016c33782ad071a022431780e101c619242078a890922123c20e408982a20f2c0da812d080215ec283405b805e00a406b848d091e1a2c24986850112001400885e701920554157805f099612b4283805b0c92038431783cb036a04b202dc48d0112004c2f880110bce1244344848f0d16103c02d4089805e12342488689091e1a2c1b681fb03e20224207864901c202a40214089805e00a406b8491091a1a24247868b06e607ec0fa80690bf2010c19981b701c219240ca808900d60252044c0c509dd01a60fd836d03e202a202dc48d06da07ec0f8805b00d602a42fc405b8922123434482ff032a123c34581b309261a141578155019200bc01480d7090e0d940fd81e902f2142425684cb09c6144402d808903be011c05980c10c0900be0fc81f1026e1234248868909261a140cb838d0cde0e3c30a80690bce123c345836d03f607c431783cb0d6a00bc055406986ea07ec0fc801100d102ae05585f88503124424983a6832f0a0424683850922124c1b681fb03e202ac2fc83a7091a065c3248281091e1a2c249868506ea07ec0fc80e1023a18bc03480450bcd065e248848d0d12123c345840f032e15143a94197891a123c34584930d0a07e40f88196850307c40fc848d09261a14247868b0e96065e1e581370c5d054e28b82088273155c1be412b86fa28b412740d989221234344848f0d1607d40f8840b081e06043244095812a17c205fc1f903e204d2022c0a1024e0f2c01780450d6902d62498491074e004c1d240a58922123421b40398d520894355403186ea0db413b4007800e29440524007892612440038031007102c6070813481170dcc0fd81f5012500e620580a5058a1234249865b09221974003864f071a0bf42dd848f0cbe0dd41b6874b07960f24310865104ee00a401c803b0bca17dc0458197032a182c32280e101b10296247848d0cbe124432e8655081a124c32d80070c9e0e341ba836d03ea07c40ff865104ee00a405a80b10ea60f2c3108039007617942fb80a5032e0654273860a816b0db41ba848d091e197c249865b000e193c0ff865104ee00a4248865d071a0dcc0fd81f50e960f2c3108039007617942fb80a50332024c2f640b18926)) (q (ReplayFast.packedGroup 6 0xe561d881390c3615ac3a783d7070611ac3ac4169891a123c1bf816908be1ca20b4c50d06261c7c1bf848f091a0db41b2832508c21c641d8872702d20e0c1c3871d0dee0fe406980070d1e293425c8a5705860b7421483e282d30ec430683b10926124424787250e3a0fe422080070bb61a743478a4d082612e452b864b0c2e0e54161816908561962306c3850e4a1bdc16580d314b517061fc85c889570fe408186168853086c21484aa8a1b0db41b2832509d312442468437030610d416e831306fe123c1b9836503d2118425181a705e202f404586850dd61b6c20786b90526015a207c0af0046027c274808287fb292c06f43a1947e08221c6c71f0e46195419b800707060fe438e43378e5219541fe872481c300541d08016816304d401e40ab81561c7c1ba836d04e60dcc1c5823101c21c5439282650926124424781f903e219a4336866b066e103c1c786250162191a070c71f0e2a02ac1c584930922123c1ba837306da07e40f8838d04e608c413286690cd618941c781350c1a038420e438d87160dd41b982310e2a02ac1ba836d04e6099419bc493091e19a41e5866c816302c4306409588520252055c5c1066e1ca453887230e3e02ac10f849109260fe42ed850d071a156c34782f909720f941cb813b020603f4317810306e607d4310809300350e361da83b10e7902ae055838d066e1ca438a84a30dd60c5c38440ab843e1704055821a8bc31c7c37b81290d6517061c58150871b1c7c2e0838d04ca1c522e0c3b50e290e3638a838d043e0e2c2e0835d0a6e092c13c821902a11706249837506da09cc2e04337866e1784003845508a20db41b281f103d20c9c0d68330866f17842288493091e0db41b28321066e1a6a343c2dd058517862f0871f071a0f2c23583c90e4a12441ba836d03f207c42a2813504e618aa2f0c715071a1244247837506da178438f83cd04e61a1a2f0c71f0922123c2f083bb04ca164c1eb4673822603aa338c177018d183e24984910ce6183c1c786708d1703ec21b45f7820617da344c1f103d206b232ac6550e45199e06986668d0b124c24681f903d2052c0a4829707dd00e608980388d03124c246829107dd19fe04587088cf30b2c273467780461292337c54709fa0b2c3378599040d19be16582bc8ccf145c1034663874a1c72330c50514450f761ee86408cbf03542ad465d85961c6232dc74708ea1d2232bc1f903ea07c40f48a3314f1195639484750e4d0f6e1ed835c81ef28ac07b4283850609f435f43ff83f207d40f881e90e261af453c83ff14d9194e10884bd0a59194608980fc8c9f1cdc11287508c9b0b8c2834649844a18ea322ca91042118ee10886398b22148a317c1f903ea07c40f48a788c43042c35343ed87da121230ec15d0809186e1fc86198b260f5230bc441072d18562a382c281cf05ac073454b8276152a308c27d049d182e042801a8c13087c10d45bb806a13045214589870a047411785bb01d608640b185888c0b061407b4563824e158a301c15f026d17fe0df815703f917f613285068bf30b2c20b45f782e203b22fac2e1042517ce15982188be3045407e45ed845612222f4c53304a1179e24b854e8bcb0c4c16045c38536086420483f28b770e1408e822f0751167615f8599843e0b7410d45979486162c29981a0837b119c22f81bd08e11656112820489db00fc0ab81c30269068610f84ec8243068409045938ad604e22c8ca3f0409163e15f85430a7e14cc51f824f0a1e080a2c5c4970409162615984048b0f094c2c1ca7705811606081857f87f20e622bec2cf057d145618b8514898b13142904501843a086c13c821f0a0115ee08280da8aef09e405680568aeb14c412940898112084a095c265025515ce18982c28adf018400c45658452084a2b1c10301d515860c1810301fd139e273835c8abf28f415f455988d20f5a2abc2cb041115560a0810f01f9154e17082e511f913b627682188aa30b34454454f84ca0b34104454d821a036a2a5c183020114ee08180da8a4f0b7413c821c8a4b0c5c10c821b04f20b7428ac25314ee0372289c14701f9144609d81008a1f087c286c279043114264528507859a1382280c24f14820812279c171024e03ba278c1bb026d13be132820889db09e412744e78a8e0afa272c499146a084a271ca7704a1138615f84df94ba082226cc24f1482080a244c2650409037618b82c2818b09fc10a40a7818a029a02fc48900bd036e06980da818f034c06e408d818e0232001c50d0005135e28684e089ab143426c44c58a1a131225ec50d097913462a584de899f152c26b44c38a96130a25dc54b097513362bb8582899715dc26a44c98b1215ba260c589098112e62cb85648967165c25c44a98b2a16021bec5950ac50d762af837c818715541ae40038952000a05bc0c3016d0176064805c81ef035407b40f581aa03d202dc3b700b505e61a58178832f12340cb4029819e00a2258c1bb14fd12be069854c836f06dc346406781a2019a05ec0cb0179101e2498406880b124c20244038926100a048c0cf0121024e067809288e3123c238444f8922113a242c48d09091136248844c8897124422540bb819602ea241c48d09051206246848088ff123423f447d891a11f2237c48f08dd12b619d8a828957087c1ca41df83be0d742cc8514893b) (ReplayFast.packedGroup 6 0x7c40f480130caa10d421b82dd030605240db808b14f2195c14980f90e2505261ec80130caa00e42498491091e07e40f4815502960524320827907f2053c331415587b2004c0458654829f1234248843507b207e40fa81f103d2052c53c814905f6085c3894149836e0f5a017c039000a0e041ec848d03f207c40a783370caa15140038013005e04d41e58148829f1ca41d98491091a10d404582dd14520a9438c414984ae18da099c005077e1c8a072c2070a3e031a05ac279042102ae1cc856307a9029608980fe800b001436f409585961382034c0ab0411017634784b90afd001603480b500ba0014247848d06ea0dcc1b68365012a0c8c231816d014a0bcc38c80e5043a04cc080804f04e600fa072c00506ca0dcc179821d04f21c5438f83b509461bac384870f004e039205ac1f903e204dc1ba836d04ea1c7c38a8365064602d438c83170ddd04ce02e84a3000a0dd41b282a1043a0b7438a8491091e12341b9836d06460bcc2318437034e060c04586eb0d720c5c207401780c2005a08fc243094d017602e872881cb0b9428a40e3897203941cd85610859032606984a6805f0e5401740b58926123c05a86270c6a0f2431940b5824e124c2478a2f036902ae069851680db0354140405d8e3e0db4228836506421c541dd83750e320c54344833100ba0f240fd405d800a1c5424785d904ca01162ad8533149a295c12582790d0e0872018c5270579001601c80ab0e3a00c41198004806301140788039092612341ba836503f207a414f814907ea038c11a83fe800b07c40fc8135008a03c401c80ab0e2a124c248837506da07d402380b501c60e9c129811f000a09cc23681330bc2187c2f1802f0c52053c1ef82af00da00c402e40b5808a00e4055813b05560a0c3448283007202ac1b6836506421c740f881f9026a011407887150072124c248848f090e0dd41b681f5074e094c08f80b504e611b409985e10bc617ac313802f0c4618ac316862901920a9c0aa82ff03320d1c19781c90362077a155c0390e3a29b4389428389460112129c039092612440fc81f5074e0e94008811e846b1c5414182ab0d8908ce01c849309220dd41b983a7074a0474119404581c607e40fa81f103d229e401c804481c700e4055871c812b29c401cc0390e2a025401c837506da0d940f881e901c61bbc3948327035a0c6c0fdc273091e00bc341845703f5038e246848f06fe038c22f41b58926123c0da413384ca04ca100c317058105a62998151804e094a071c03906da0d94191409584ca1c7a03cc5c909cd00e6100871900f20dfc1b9836d03f207c409a8387070a038c1698039012a05a4391837506e60d94340823105de1c74156823480730db41b28451064a00e204ac37506e61d5c3ad87510d020b2c118864f0c1d00e610081f903e20dfc12f8279091a123c22f836d026a0dcc1c382d3070a1c6403c849306ea1c8c38f872514c61c74394868107e211ac1d987130462054434280390b9a0252100c37f0926123c246837306ca080434083ef0e2609e438f843b05de0ab410a8a3505b60c4c22f872907661a3c2e985b90796174216dc37f04021a04389848d09260fbc13c843b055a299c38c420180f21c8a0b4c37f091e1234274845e829b0e4406d409580261244247848d0cfa19d404a838f14a61a2c30940398716124c247837506e608c433d8039040101e638c871f07620dfc249848f00f20fe416d85dd0ab613241e8826102d20974189814c82d305a422883d907190b6e0b4871f00f211441ec838d07f2001c22a83b1029b1244246843505ba022c51482a480f305a403c871f0922123438e8383029a0f2c23583cf000e11d43ac843505ba0f6a0a6c169002611d41b6871d07060dcc169838500f21c7c1d88493091e05343ac87010596034c34a8139079a0e820a6c43b0e3e0ec42468491086e060c38e83850706053437f80d30116083420982db0cc105361bf808b05b6053434283d78026124c24783dd0c79053616d836d07060dcc16983d9091e07e40f48293029a197431f42db836e0a4c32b407982d21c7c16d839507c605a438f82db000e0fe4009846b07ae0e54246849100f210d416e838307b7141c36c43d78e820e0c3a242db8e3e05a416d807907ae11441d8837f06da0d941f0874107f20f5413083da87c31c7c16d83b107060e143a286f901a604e452584af0d950f5e2b68a2b09b612442468437030610d416e867f0876295437186c301060a4c51180ad0276015a16dc07902d21c7c1d883e105b611541eb84c90ab6022c51442db8922123421a82dd0762022c514840d05b61862206c491091a10d416e83b1081a0f541eb83f908d6104e38583830e190b6e06a82da881b18542b843e186fe09841b6816908a20d941edc32504b90b6e30a83da80f305a438f845105b60e5432d84750762123c1b9836d03f207c403c875908d60f841c282d3059604d431843e18762124c247874f07f20f4c2ee859280f31244247837306da0e1c38083e102e201e21cac0070792004a16dc3b1092612441ca8475002611ac1f18383070a1bfc0698139149628fc06d82db04090f8e00383f90762124424783e3070e1bec0698139149628fc06f8a6104110e563a3840d0eb20e1c38080d3072910361d8846b07ae15c427e855687c7001c00983f90819))) (q (q (ReplayFast.packedGroup 6 0x63c0b78643017201ec30045b990b60b8c40e4517876a145c2a7458386ba13f41bf858307fd047e274811e8b4f009c253459390ae124442d435786ae0a8a204c227040d047e20488410b4e16e408f886b10da21741dc8592823f17642e9811f1091176e17084e68bb30354431815310e5174e1dc88488b9b047c27382e310ad16e606a883d107220dc1dc824386ba083427e8a5b0412090c00145a7908220cc2d3884a8b27164c24788688b4f035420484290b4321441d8884e8b2705dc4044583862611522bec335067a09722b9c56d0a9203722b6c0270005158e18b83668ac3210c24888448abf034c28584e68ab7137c15e455785220abe12f82af04b5117e22f88068aa30c4c5334545949a0d7452b852b042a149e13c857304bd1496285885e8a3f089428ac645040d142e069850b057d022e10485190a3a28d452b821501160af2286c55d099a0f2a203c225080d047e0698069023e296a285c53f147e09141044409881220cc24684e990060b4442944e590ca124443a44e1845e086a254c317004e127a16cc1050ed10b5e16c836905ad128e0bb8a4b0952128625783cf0bf1126e01384948927009c2724491876a0994034445f876a203220bc48f082e0f1610485210a3a157426683c501bd105e1e383c301be117c20b448f81a629341068069099a157420b83cf01bd1236069884902a6213a243c831106e20ec06a8152848b090412283dc89030f1c1e180df0bf2117e26684f882a70ed4132815288bb02cc082876288af0c4c27e845583ea0972215c37f08560972228c227020a039221dc2cb07e909c6138801287eb0b8c1fa44098812212a054c0a904bd10ae13881bc881310ac204843387ea0b8c40a442986fe10a21fac37f07e910ae204842b108d10be1b08324885b096c12f8261062607c2215c291066110a652d806908470c4c20dc26104b9104e1688177149a083403484cb0aba0984207c077095e02840938042881b098410f858a88130b2c166881087eb0afc2a0853f146a28fc104806b04290be61d882f8872b009c292405d87620172095c3b502550cce1c3839483cf0e140f3405f8666017a1aac1d107e90b4e0ea8354834b07e41694149834a05220a7c1a5029d0ace0e882b2880f0b2c2fa82e10abd0cfe11582068657071419f846e86530cac1af832887ff0b3c52d43f785d2084a1fac45d069a120a1f9ca4f07db134c24a43eb8952105a071c44101c50f8e23a842e87c30e0c22283a683ef0ed425341ef85c215f2068c0710411033610185190a3a28d452b821101160b02058c1f703de033406880b08663086410e821f05ba0cc20f1c38303c60f7e165855083c70e0c0e7827907c216c40f1829312960f7c4c241e391f6252c0578832839f0d6405e81e103c607540e7818102dd0f8618482d687bf009c1ef88a913360b3415685e687bf0c5c01382cb055a0f7625082c081130894044435586aa02f21edc02300050f5e06a800287a3009c28a43cb81a612bc0bb835d078b0f1420b43c99526083a1d0c25d0562097a1cfc2cd040e147452b8366872b05fc21141bd878206f21b3c2cd05810c8e1d8813885f3156c17c83e481970dbc1b380cb06450dce1bb836f04e60dca1c8c49b0a810e3610a8a3d0579032e1c680cb04f21c5c1898a6705c61b721c6c391071a0de43884391819609541b9c0cd01a200fa065c0cb06e50e3e0bf80d886e70dcc35d438d8d62007435d40cb81a2032c029437981a2032c1bac29300a50dce01186ec86db28fc525820700de031a0cec7c1044a1eca0cdc19d03350d9618c82c2868f0a1c112821085ef0ee430842f585ee0d8417a433786320b02184c3090602086a097c12f0262001a198c2bf065f2974103432789fa159a190c29304b5055610e83f307ea0ef40aa42a5881217cc53e41df82ba077c152821886230f041c0426984d2094217fc2e3057d0bee168820705df01d416dc4d50a41066e0cd80fe85a7044c1c285f101da19cc15dc0ff03a6066c00242b3869a1174240423583b608d2157c219043a02a61a480a8855b0dec18b858302a10aae08d80ec854f086410e830304710a9615d84068543044c141429f828e0402141c0eb037e03b2140c11501fd09d61ab848284af12f42904253844e0812092c1a3073e049211ac35707d908ce043800e842f089410340a9860602a20fec35906b60fda0fdc15f0376001a0f9c2d1040d079e08a83aa819f0354381836703e6034406580cd03de0dbc0fb81e7019e034c36386f50dda1b740fc86a5010e167c2d080a3015e025c35886bb0b4e00fc285805283f303440678113002907c60f8820883eb098410441f194ba0b020f4c2e314cd077e15983eb02ba101a0ebc22507320844295856683930aec20141b786aa02ea0dac477086906c60bf816e83330184236803f02c3070c540415586a6075c2198480829f0c4404941498622113a099c043007e058403340f9898e136c02685270105001600285fe815300140544013800a0de2003c1fd000b001400383c10025022e189827904bd01ae130803984f2096a003c0070e3d00be20b82c10a8e1612003c0070266004e01c8380800f1ca4017801308d61154003839507f20f2c01c84930922123c392871d083610741d282c502e2087c03585450ded004e39483d9000a124424681f903ea) (ReplayFast.packedGroup 6 0x6fc0b745eb82ee0b442f1c9a108a21e9210ac389052e0a5413c837f0bc609744e98275042a09bc458421593a609d410a88b08bc70a5c14a8279086a01842f1827501a6273c20988b08bc7286446b87c705a217361138514886b0954192833b007d09d61d983b7142109be069868f082628d4200893a842b09e4069868f082628d43a18a17042a09bc16e8449087210d40c68274869f01840ec834f00a500be01785cd0bc517a60ad80068bc713a445645dd86320edc52d45cd852e00bc03c85cd0ba316744d845cd81a610a416688ac8b3b0ec44d943d5859a0434173c08704560cfc12b800e805f00bc1738078829b05341ea4593831e10e22b0c13b1491157e114810d04650e36171821486030b8c1c642e787060b9c1bf825b04c2097c18984e911020b8c161853f147e165445942e787060a5c13c80d306fe157c2b082e7110e222411282f900ba04ec081810701fa21fa173c0d306fe0b8c10a8301146a0b9c46c456191b6222c17183008abf0a5c06982cd07ea10a448c83b1122d154e093805900811546167825d06260b0429f84d31496103e0bb840e805f00bc03c85530aa212422a9c2cb059a231a2a8c0d3052e154446388c3118a0b2c1d884288aa30a5c06982cd085215444fb83b113f115460bb8417136100be01780788a1b0b8c2a84099813201da1c8c2e307220bfa017c02f0922133616582cd117111560c784a2871b08541c68523062628fc22a402f852e00bc28684cd11c210ec44444cd81a60ec421482cb111a0b8c266450d911610ec471402f852e034c166842907ea245c16683b1128e05dc017449785fe0d5e1ab853e80f301e44c343c784f2145203cc3c70a1a01e222bc255063a06621e7c497067d01e61c1899311420b344ca837f09220a2c14b899708060ec41fc80790aa626641e7841986ba115c52d43cf81aa17244c08419031e0f3a03cc37f09ce01e42e8857d022d07660308a4903b2014a286c3c7070614320ecc1d9017914361bf850d059a21f4452852585c6089421985dd0a4609842c8450d87ea1244292890289d30b3424843c7878e260a248c37f08590f1e1ef83f511f5075e41980d3078e075c42c882910ba15b4290849109d2164c10444918706219c2c9859483af20cc1e381d68903099422fc5e90a350cbe18b856d0a920af20ebc4810706034c19781d710b6201428b8856865f124416687fc83af034c0eb82e3065e0224166845e83af217c405851710e107061fc822506fe15fc0eb856704f213f40e0825a89c30b34256c225090f081c22eca9108650f361128a4b147e0df406d859507330f341cc443385c6084a1e3c84b108e10cc16688028603299c10a83130a46097451f81c184c2165201dca8100760702117c2cd07e900de540803703830cec12e4181811e024c1878018822f0c0416a40df86be0da4178407b807a01041a18a80805301ec24080df0712066c0c0802909c20702014c19b030200a40e08117045d0b6627e854704e3167410340df8902037c03d424184de004c144825a81bf13a406f817104e2121c0698561082e21a443082d90ed2041412042d98712138416e817104e2105c430855f10d1037e27484ad0a1a20cc0b8845d0c12034c10380e50a4213f42ae835d01be0f1c16c8840895b20cc16e84ac8a1b20cc1c484e105ba13a4256c4ad0a7e14322dcc2650b2d164e434826510b9117622e88408a1b0afc42544e5851e09ba117c22f003506fe0df81348903120403d419f833e113a247c2650b15047e112811e84e3139441f41c1838206fc13881ed038206fc033803c890313a42478481091e164c436886510ea2044286881e8b27123c2c9884b02e2034c20b849110c216e428585cc8b2720e441b883b1002204c286c2650c99123e4298171091e20d442c83c510b5123e4198171082e21a41fa881c8903164c41a42418166031c27d8a4b0a8e04e412082c0878b123c24083c4805f00bc10485210a3a13f428644ad82e20dfc5258a3f01be0824093826104ba12b4021407b89d201ea2f0c02704ca089c2c545dd84ba096c1898279058628f41074545876a099425444cd86fe0ec42a242b983b610da138c043057200f2137c26f04e1128e08b80fe82c30584020422d845a086a246c8490772214220ac1cd02010f2e1a780ba875b209c417827d1049047e113876680f7047c246884b10a620cc16b838900f61054248407b81a60dfc1d685210a3a13f42ae8a57099a0d74251817707960afc40e807b05ca21da251c6b7101a155c25143ad81a60dfc10483ad04c205dc12d880d052210a4251c3b1101d105620a81770946148428e84d514ae01d415f808705ba0b9403d84e10ed5128e0bb8209040e087c10d82dd057e14fc26984a300ea045c3054415900e2034277851d14ae0b0418b87fe875b0dfc104820704c2087c12e825b06260a44144866f09f616140638415020610fc07e861d0759128e269817700ea128c0438768891b1234425452584f2147a246c8330bba1232197c0d305c60bfc2e6832f0a49124640b849110390cbe112832e8bbb10cc42345d988460b022e9c31704a10f3e21c843706020f3a1d0c3a104110ff621c8437060e0f3e1a982f08743147452b82fe805f0dfc130825d06260b04017853f079e0ff21abca3f0946082205cc37f04be0e841ab842a80f7)) (q (ReplayFast.packedGroup 6 0xa1426e80c300fe020c25a80628087131c26d804280c7064c046404d859a008c5134043809a152c041404185c62994219403f84c218ea01ec279092100ee1658490801b04142bd8553001900de12d8017056a019c09981ed006d005e020803f038600ea009c1d70026013c00b803d0706010c4c889e712d61ecc4f789f101a602da021c06301a601e405980431126230446180b7804e08ac2474043808623ac1ea896c80870c5c01380b71246010c49240b781a60f542f389f481671dd43c687b501270c5c01383b504ca117c2a74079917a1ec448f83d513d1018e4c788a1129a1e6c4c98995062e009c021c2cd01ca0cfa01ec0170026018c4c180d3007a024c02188c700f2224a021c0b312e223ac043804304ca25ba059c02701a603842f389f681271edc3ba878d059a0c5c1b3853f09a6292c51f81f5081d018e4c889e7117e24844b587b313e6034c043802702ee0b441f68074807b22f43d8891f13da021c0bb82cf008601d426584cf09f2161425089ea802f004c0cc803d0706005a027c1d70026018c0cc804f01260e0c4c380d3016602dc107810d0242225c4698027079a1252090c229021a034c0a181210966157c00788ef06da126a090c519093208fc12940b781a61e440ce812d0f8502ce46487b9125227fc500810d0452157c25984bb09ea14642b3854d07320812049c98701a6024c059893b11de22143c28027092a28fc03d40b3930e024c3d280d3042a225c01382270b16099446940939406232409a87b880f7089c0f9404f83ae004c0318199009e0e0c04980d3016601ec05b8227024221ec444812d804e123a090c0d3044e0b3410385210006009c47440b781a61db43bf8787004e179a03dc3830166034c090807b044e05d444c80b71135048617180d307060484096876f0ef60894249412d85c6034c166832f0f2a179c13282470ab502ce48880b300f6232c466810d04520f34291843281671ddc27087ba8127024c05988e50f02240c4828317004e17b4072c3b5090102ce0598771114a229c11480b788ba17b2059c2e300f617f43cf4093914623fc03d879c809f013c06980b7025a02cc05b817301a6070447b8177059e089c22880e50126239c081827d0a2623d20e0c027092a28fc11381bf859a081a0b9c0d30f1203843bf412d81a605cc0df8175025a22720dfc2e301a615cc3b7417380f605ca0bac2e30ae505ce17180d3059a0cbc3cb850b082502de48880b70eee233c096c22702130b2c24340b78f4601ee1138053859a121a027c799130a23ec171804f111e0c5c161853f147e0f7c204404f85c6021c027827b04fa01ec4a986e90dce254416782bf0a8214fc25984db09a601fc0408075015a072c0c1817302ea014c05b829f00b204b44a480090212127203dc08705c60b5c1ef832f0b4a17141838090809f013c03d8952833307641af836304e60662031c01304f2018c0e78383002e261c06981c1037e083c11482110a46050c51f85ed11a5050e069814311de24e4013812a841f25dc2f08a0c837f23240df892883831ee43e081c10f85073e0318279002600f44c380d30f4a073c11b88ef041e221211bc0d3042a225c2b6852d044e084210ac087042a25e44bd826500850856069820f8ada1484113820709120b4450941cf9406232409ac92902ee021c09a41bf93fe050e11486530abd04d611382fa807b073c009803c8167223443d807985960492031c07901a609e400980630706005c09a80b3028606fc0278899113607061328648837f2334465810d071a0f34291414385c6089c16683c8826b04843c3876d0f061dfc2a78265062e009c28d85330499048609082e3026a013c3c982cd044a0f2209ac7bb044a024a031c07904f2004c0e7803d00c5049618b802707b904863b78777009f0b8c027407b859e0e42031c0d300c601ec05940e1862e009c16783dc8167089c04988831112151443d4093859a145203dc0d305c6089c1e4820f05960b3429688cf0ada2272031c06301a61e1c3c4876d0f060ed4209406385c6018c3ca876f0bfa1e3a031c2e301a6018c3be877705960cba031c2e301a60b3419787bf092e1ef2027c31714cd005e030801700a20d6405e81e103ca04d403d401780c2018c158827306d2013c11881470286005c090801880f309e400988fb12960b8c1c6852914ae03744c2403d871201840288063056209cc1b4804f0686050c01e813503d6024c070406380c213b4236404f86be0dac14e404382ee0b4403a802f85b60822009c02f135a00bc03c837f0026097c12d8261069e010c1c188b1122627243d2859504ae157a021c37f04be0d3c12d82611162273c48987a505a205dc04382ef04a5004e03c802f00260e0c0218297139a09e41bf89cb13920704324810d04c21e9422b825c8087004c13c838306fe010c12e82610c922722021c013052e0e0c4e6829506fe095419284350afa0cec19c8061009e018c02181bf083e049407e89cb13421e944e481050381004e4588279052e27344e78215039e0dfc009825d0856098423985cd05a205dc10480b30a32040c11b83e70276014407e80610bc5004e14b89cd0b9a08540588295051609e412a831d08ae004c13784488b9b0ec44e544498712273c13c82d10bd611242e687c4889311240c78101086e013c09f83550082) (ReplayFast.packedGroup 6 0x290c2c5853909820894127803304fe28ec009802c806f09941da80d305c612a403c8225029a0b342a785e70ab61464123803680770b8c00b820b00760b3428382ff04d615241ed80130fea0e0c3f8424d85c6037211fc3b1138108de11b8385070e24fa11bc9030706241a117c8ff070a24aa111c2cd09cd088645183851195085e1128432842b26241c284ad13a9083e107893c80ef01dc50641f594ba07d2107c383128908065028383141507de013831709c607d61658200839f009c0fb41cb84d600be0178a4e816b02d452441c39406233c49884e1140d06d600b895882930b2c0a441538596054a0a6c899070622720a4c2d11161014e02988ae816727fc1c18a028077233c1c188ca80330e141c389d8802f053401d801700320e143f389c9139608940a485190a4222c4489895b146a135405182d1003e0fdc03980b313a2021c4d080630f49006600c803b130d06761688a2681670f5c059414d807600640a1c987070e273a086c98701b70e144e440b3844a0dfc0594035898a00d2061c93b070624da05bc359017901de1c18a12806723541c188d0805b1fec1c187f6803300640a6803b005a13ec019402d81a6133c27e84a5003e225c0bb802c806701dc00f803305a20702019c0d3092a28fc52184c111a609ac094858b028600cc06d821f018501de4bc81c3112d00b61688077005a082200cc0d300760dfc0a68019016e000c00f895a80330534069803b003225ec46a801f0146290c50984c104d604a401a401981a600ec00b8383003225dc506801f014609ac09485ba80330e0c069889911b2043400f826b025213ec521858b01b6130410f82270031053601d80170fcd0486094814c80d70b34165888c807f0b2c17f403b80760e2c1c28383007e01ac0ce82cd0242007c0da88fb0383007c069817707e506d6483894501a609ac5134121859a23dc472812111e506760fa888d059622240eb887a80d708bc01f83f5059607040df80d304d604a403c889d043e089c00f877d092a12fc52581ce807f005c0da803f0f9e1f743eb81210fb500fe00b81ca807701ac01f803b059a067448a41d784d6297a01dc37f110e08940eb8387007622320ebc1d703eb034c43e41d790f602dc00f8002807f08bc01f8899003e07d41c388a503ae23620fac03d07e9075e13580d3025201e424a821f044e12fc525877b039f00cc06180da80d7005c03587cf059a1f640cec2250339072e0da83f480d70dfc0e582cd060201ac1d041cb802e1f420e1c129095d070616683df07062292084c225021106fe16682cb11c100f6166803c807700ec16583c6836b0b3416587d4833b0f1c274419984c215242f2825c8327064c49e4195859e0bfa0c9c225037d05261358594821b012c3e940b98596085a025c01f09490066081877b003200ca01cc18f01fd005e025838501720b5c01c801704160dfc4e489cf109622c411282d11226081c28c8515146a12cc13c83f701a227440ca87a5010e003c2f7810b011e05244d0818707f9012e0258039821a0e1400b80b9139e0b5c023837f139222c411282d11226256c01c8515015e09e42d883cb04bd043600b80b9139e261c45880d305a2256c0c98023021903461a7825e81370dfc04f809b0626106c06841938cee256a0bcc13d036505ce1d884a68287082412982d10ef104d6130840e825b0b44090c177082d04365138a6b09f60984265840e8173005c10583870706013c4c380d301722722072c023094d0336112858a8187040c00cc059003102e6112895b00730dfc01183db0b1614b41308039042102de11280b38a5a1484108806b0b29023613c85608117041c063404b8416004a021c0af0085005e02582cd09d209e428f8016809b27541d889d6802f013400b8065870a2452031c18f01490136117804b86fe013413c804b002e0e1c1c28887111a0894165837f042214a40668a570bb1013612d8261009a089400b806305960332031c3871171013600b83851165012e025803f844a10cc2948a5705c60dfc293837f00820c4c01f825c8097005c1c383850876237201ec2cb11b9005e00b804d11f500de51a838c802f012c01e8037002e0dfc2a8891a80970dfc01e825b006e0b3413c8300806f005c069837f007a0974189820b00260134446887b0596008c1ee401781a60dfc01e825d04b60d2c13c83130416004c0238383009a018c166839f006e005c1128059056a01941518a7d11e2008c5348a430006250453a854900960cdc09d894308ee0fc2031c38301a60dfc01e825b04f2082c00980630046126451a8211044a22ca031c87b009b0dfc01e825b04f2143412e403d8416004c0238261007a0e2403183df0116082428e8a570a0e13a417f836705ba0b840bc88e506322424485804d0171022e1ef83a110f9018e0698063059a289c01183a111d1018e069806310f6223401182cb144d018e069837f05c601e40458223044e088416582c90dae1b54031889c809b0dfc0da8477073a10ac12a83ee807b0984105801307060134046890310fa0894166803d0a29023613083830416004c02682e30a12089403cc639086501361bf80d3009a08142c58519004628d421988e8809b034c1128079110e01344784079844a0884113822301a60b8c04582cd05921b3c366889900c7008c0578a3914d6)))) (q (q (q (ReplayFast.packedGroup 6 0xc06982ad129d02760238095004a013c16682c70592226c45386d3062e02bc06980031486152427580dd013e027416e82df035e086c10f81c304ce098c053406b87720d72023c095009e005c035838713ee0b2c02388c305ae25bc0708317015e171c1e585b080d7013c00b899501a60254027801700d604944b74095812a066403c804f01b60e1c02781bf092201e401b895f116a0804107409580f202540a68199809e26fa0a6c04f01b70854427409580f205344c280d3012a036c4ac414d829a013c4c4414d8252034c027819912bd04a602782cd1169025602782cd119901e60278017136101ae16688c2809f02541da837b00d6013c1668129066208fc03c829b109104a604a83b5029902560278095025209942a7851b0a6600cc51f82cd002e255c41183310326000414d832312c104a6035804f029a04a44cf824181aa02c2094c24b029a091c054804f02520e1c16b838500d60b34198828d080609042e483f913810906120814c849704a41c2806b1379091e04a806b10910536035814c825301ac4c2804f059a01ac04a8129032b034c05840318062092a094c01712d2004c4c787ed0252091a04ac09500d6013c166833100f2034c12a838705ae08044ac819512c509564c2822d129501e6027806b059a036c03c8958812b01ac00b8095070e26ac128c957007626d204ac017012a034c4c1409580d6013c00b89ab00f300942f3406b809e0b3403583b109220254128829100f1094600b8847052e1672123c01f0069025602782cd00d612441bd820f012a0a44066c3b112c1025600b895680d7013c166801706fe0334069849104a2095401b82910512025403c8385048e01aa12ac0d31306211c1c28387052e0a2c4d7840305ae17044d9425181a6094401b8291051208044a58961070a091c4ae425181a6005c4c18957070e0b5c10040cd809e0b342c18251009e0e1c05880cc806b09ac051803504110946120804f059a005c214898283c7034c0f18388848f100c2e042418162013a118c26b003a289a058c0b106b9080602380af040216c2107c2cd0331036e1ed80b8809f013c448820f0442036c457822d84ca0c5c019852f0a6a28fc52b82038406166415e40db81b60e1c2664221876a22ba107c04f042a083c401421586fe0312107c0db009e22441c382d7008e02bc266820f01b60e1c44884cd0331083e2d88201066106561658265032908061ac80ba8333008c1bf83db0332289a06dc0db04ca0ed4027816d112104d609a831f063a090206dc04f112222bc0e7837f00a6036c1bf80c503ef039440141f581a6165a0f7c0030171073e069889e8387008c2c541b5824e15620cec13b01f1065601281938b1e0b7410d821d043e09e426c4045862e01120b6c033072a14bc10f859082a700942cb414d802e26aa09ac25f09ca0972084c2eb0459036e1d888b6819b005c4da40c586f200b2061c2910aae0ddc0fc82a681731524290827081630b3416c40a98916051c14f829b05a6015a04ac37f0dea00b4419407986fe1c84016885080d71c6c016884c80a70a442ab825b06de0ddc0588276809f005c456403786fe15f418482d4805b0c8414982190152087200bc037122600dc0168387070a005c027805300d6251447981f5032501ae0298017005a0e1c01b804f076a09942a7851b0a6600cc4744053802e00b41c38037009e01ac16b8385125a24ac49888ed044a02e428e8a3f14ae0cdc15f81ef058224d416e89330626014c49783f9064617240e485bc80a70dfc061404f91062224446887b00770ed401d4037806e272c01b802d070e0e1400b820b009e099402982d700f2009c0628225012a273c16885bd0b7e0adc13983690461031601b80db005901e601b895a80a700dc458404f806e005c4dd4037805a0e1c06b8037037e085201bc02d070e0e1406b8017006e1384027807904ca26f2027c2e30bfa070a01bc037007e150c2998109113208840138317076a291201bc8dd113a233c1128027062e0ed413280528067009c2e9402d806e00cc0168904806f00cc4c38033005a229c1668214806700b40198939005a00cc44480d3002e24b4479803703260e2c070820e806f147452b85628067013c01980d3005a03340628225005a082c4bc80270ada162c2968267042200dc3fc40c580ee0b440698979004e07045358495144e03143fc40cd809e00b446940c58996292c09a404f8066034c0ba802d12bd00ce0168033002e2802019c02d002e00cc27088cc8067005c016803301a6082c10088cd059e06540e08549009e1fca019c01712e900b600b802d0066240443e88ff01262392019c02d0066261a061c47714e605b423340338186031401383b5005a082c17183170066004c16185430a6609a43f040c5805a252a061c02d002e261204ac2650199014e1288531086500ee13281f6805b00b4069803b00a60ed41328095004e07dc0ce8884812b23bc069815280a700ec00b892900a6220a027c3db009d014e1658177078900ee01d88e901a6009c1328545019a030a01dc017122100de13f804e805b034c01d8265005a01e40e7895a805b09941da80d3041600dc016895a8077005c01d89bb059600fc1ab88ae8077005c4dd801700760894029403b81a600ec0da407985c60252019c27f0aea0312016c0270ada) (ReplayFast.packedGroup 6 0x279403b88508067002c019889101360ed4120409b802602a4120889480cb08ac085833f04ae08ca019c0d500160194019809a81c705fc19981b501dd026e04d83b3138d026e12088ae80ef109419b406580160194009812114e22702032c3b1008a197c299802f115d01161d8824080670ed41328044805f0994019400b9162244c03b8013130e002c032809b01c602cc01783bf1351038e03b800b130e019406a89cd01970a441df80cb0432103412d409b941e1cfc04a406581f20194090895a80cb026c06a806512e5002e4c380770026049403b89870026002c07140f98026038e05689c88167045407140ad93421c5c079400b8016256a02cc44501de00a6210832b0839002e03b898701f202cc1ec8589076200a43d28219043a021c10f82dd02e6008c425835d09761344005807f00b202b41ba40b381f20ec405940f992b6004c07c812581aa033c4e480f3134103e61d88013024a03e44ff873901e6269a092c9bb02430ed406a80f8821b0a8432881130ce603fc076815703a6066c00340e184ca009c07040f38be2045407682bb01d501de03b88b081cb0174115877281c703b40b580fe81bb0a6c0a38155053d01de03b895a813b03b4075828301fe03f40cd8157026e074c1b9812e80ef01dc04e80c30e2e0252061c3b11399027603b809d012a033c1bc80e50d81027603b838b0186261c4e683f91226027442580af01b6086410e81c9036e16d206dc28f051202ec20185b4813b273414980c5043208741e081c9060602744e982f313a211d41a985de818f039442540c380ee0e2c4c380b3827228fc072884b0526086410e821f06060814103826104d60b14168832104b20f041a4832506720dac1998239069e1fea055c3c1026901de009807701530ebc1c0407780ca02ac06a8001137601dc16e8913130e268405480c31096146405784db016601fc08980870f4902ae4e6801307f2019406a8001137609944c389a10186146428d84b90a6613240d080aa818717b427787a505a2044c1c789ce813b03544d0891300c6063c17587a50202024404381df0b51026e1da89ba80cb04e451f8065137502561df855680ef0994013850080cb099401382050a1e04aa014c279052605e44254017887e0b142104013802e004c014890e809f0c5c01383b504ca013a014c02900262202014c0290139011e193857e805300a403b4037859a0f3a014c0650026026c0238037012a008c0148215122100a616680d710360e0c40f8177039600a43e4409580ca026c166809480cb004c440806500ed029e1d880b080cb019404ec01311d101960098037046e102c168810d008e08bc198801b042a0194009881303c60f6a01bc01301360b34198809d052200dc48c409d808e004c488403787160b3419882910512100c01b83b107f21724058409b8026244a042c3b504ca05b203ec2cd066209e405340778026245a023c3b5059a08b2017c7070aae26a200dc2cd0171004e04e80471162011c4e5804712b6006c06a81990026011c0a1804705a201dc00d80d5008e0dfc1ed8521040e087c10c8279036604f40f7401b813a004c023801b000200bc01288b11342261c0a182d11396212c277807d09fa01ac4e6401b808e268400d840b005e02740098047130e04344e58265076a0b5c45882d109de146428d8533049e09e410e821905ba0c0c10f80e313a2018c3d28091010e16941e7407d870a0dfc2aa81470b8500be023801b1342102c16b802f070a0274009804706fe04344dd871701ba272c458895b042a030c15782d1015e2734147828907f202ec2018606805f004c02389868037011c0a18013808e272c023801b00fa004c0d7820e8027035c00b801312d622fc3f7808502ee0b44017408584ce05344f883b51476130426184f70a3615c4090820480fb011c04e801b00ef07d44dd401b813a006c06d80471395006e069820f0046125426984a509f60f6c290804700ee04940bb82d1038219c4513820700ea040c130821f010a021c207801b0ebd01de0238125013626ec107809d01a60dfc03e810700ee03cc0d982790432096c10f82610385026e09280471376034c1078023093202bc04e804700fa040c05989a080fb034c10780230932136c52184eb094a13ec24a83db0a4202bc04e80c702e2026c0d3816f030601f4041859906d9083e023895a805f099c017407980f225d204ec047013907d610a884a83df1c5c4dd85571399067601389c2813f027c4df4169804e26fa094c3b5047d03e601385b88197155c14880cb04bd02ce07f80fd0306067203bc0d3008e005c03b814d0166005c023814d01a608540b48023015e29ac24c80f909ba04f404182dd043a0a4409441bf85da0a6410e41af804e0ed413281f4816702cc0ccc265076a009c2cb416990ce0e0c436414d93e60e0c4f74129941e0e0c50a4125808e22c2070c1a10409037642580c51375036e06983b504ca054a04ec0171359025606981ee80f3009c4af404f88be0822023c095009e011c0948079013a0cc204fc3b913b9027604e809e814f0c5c0a88a7706cd027613c895f109e0c5c14d8367013a277204fc279101a226c14d831711be0b0404ec3b902d2150a023c095009e011c04e8387004a06fc19880b904f2000c156895e813b011c04a8025009e027419880b904f2)) (q (ReplayFast.packedGroup 6 0x1e2c22a8964809300c4166800b00be0b8c17f83910a0e295c13c8261009209641d7807300ee293202fc00911d100c6004800b12ad0026004805f00fa0ca4166800b00620b8c03f8319062e271a03ec2cd00fa0b8c273832f0886271a03ec9110102169a02fc009059a002c02f803105c60e44283827904c2096403980778b8a0d2406f832480e70cd403e403181a60b340098083123a0cdc29f8a3f040e0894018405f859a017c03982e30722139c13c83af009101ce166891d0bba246202fc2cd077e012413c82970722247403b88148013002c004802b859a26ac02789b080130b3400580130012017c06a80d3019e260c487899d00c603cc3d0802b135d017e005801b00be0b3452d83191371017e4dc83b71365002600d800b05ea00244dc890f136e26cc18c82e508ea173c2ea834d08f90026166800b00120ebc52d84e70632249c17289fc8013002c17a801b04760b34024800900e6243c1728507057e098429f8a5704ba28fc1a58325040e0cb42be833906760aa402f407f8b8e173c06f811680fb10bc16a405f8b8a1a442fd8a4d01460f0c136853d0b36017c22984590d260acc332407393f60edc4fe406b82fe0e3c077811b025e06ac0c681b0808b0c5c0a8402180421f7a005c07f0002004c005807d010a0b34022809301aa034c04b8311052601ac427807313c1025e009899f02562612049c085002602a4058407d8002257a005c01300160214054807c810b000445a400b80fe004c44886ed059a01140058961077202144ae824112aa03cc0ca894a810b0b3400980b101aa034c4aa894b01ba00ac3c5400b802629c414d896710460eec012800a8107035448640818776247203fc001122d01d61dc89cc80230edc0084049859a096c12f826106260122035c1b701760a3c10e4053878229ba024c4df06cd010e043808080631b74018403d84ea274a005c00b066100c648a80f311f5003627e833e80170c5413c858680130b3420c4001806200f4004801b0016000406989cd076208341ae80c7097a157427e82930432087410f820504c209ac12c834913421f9c0ec800d0f4900c6009803d062200c400480430037004c092400b807a006c02480c3001200f400d804900260c4400080d3041a0d7427e83db10960a4c10c821d043e0c0c102826104b20d24179818f00150126009803d0622002401880438002034c166804501620a4c1d8809a8037000406b801a807b004c054800101a600240cc8031016226ea01ac353090500ce1da85210a720382004c95b001200c402282910002034c019400992b600c4022800905360004069803100670334058400992b2002441140319162004c1c08891010a00041d780d3115e0f04065400984ca0ed400080d302a500060198009000225fa016c4dd0105004652683fb07c5002e08080ff052606fc0a28219017a120c1ba843700220e8c01e40018062002c01682cd001200040228279052620cc0118121131a0cdc2a0853f147e081c10f821b05ba010c47d40318012252a016c009113d006e1df805280130004019800b005a00c416680350012011400d828905260a444d288410092162448683db015e268c1fc80da809324341ed82010fc60c2416a833d068204ca016c00b0066000401888ab0013004c06e831101660494016803d05120a3c05d8049059a006c0358915001221344ed8073815e080418c830905aa0cd42d9406b859a004c0928289080601ac03983f901b6172418482d506820cd42d680970bad01ce48c802b0f5501ae00d8009014e2462024c013016622cc00980dd016600f413c802d024a012445b888110060fe405780da8093004c06e88b705f204ec07e810301c900f610c82a706d60d8c1bb82b7055e09641e08324805b0de4016403192aa004c0598891059a004c06e88e90f162574015c03105b60cfa004c03d0f4e135c26a84bd059a004c043800300ea01cc0b880a101da040c1198009043e00ac10d82dd0a0e01fc130804902661f3201ec4d5059a029c3d5803180260532016c293005a086415383c106d60d8c15b832504b10006019800b002601ac000803d076a099404980dd01c602cc44088f10efe0b342a7822b0a32146c28e84b90a66295c018831511f229c404e858111e9024e005803300d600f4000887f0126239a071c00b006601ac042803d8002244201ac013003e00d2000c0130002043445580dd013a04544488265076a004c18b803b005e14bc29a8a3f0ad6295c10182c501c61df42f6803c821b000445740dd83f20432000c013000204d41da826502aa02740818115021e044c1528265076a0b342a7851b0a66147452b8031062a004c0b680dd03260094538885482db0b343d582e713ad055616689a5008a064c14d80251081053604382e70bee01d2000c2cd0762000409ac2cd0026267c095c0b3013a040c08989bd05ce1e8a035c89f00d6002c1668985076a09940228193004a262c14d883280d7227c1d8800b059a2614000c2650a9e13f40c9800100d503e61d989e4808b0b341984035839613cc01a4033801600cc07c8013008a22dc092c3bf070103e607c8045112103e602283b102420354065c35d0a8e22ec1b282dd043a0a4c0fb404581aa032c07c8045024225f41d980b08243004c18840f981aa032c16680130622011419882930137) (ReplayFast.packedGroup 6 0x396085805c80f3087c093853b0add019e099807900cd035e00f80230f95024e0118092815f060c0574095935a02544e640c7866a118a037c06f12b503060c1806c81630b34058406f80de2562058c0d70182024c12481f080df257c0638890808308a40884035888a063c2c9806f006a039405880408087010c1f1412f84d6041203dc0fd00f500be09e802e8237057c27840438b1a134402140fb87d60292066c84b019a256a073c9cb0766274a072c30305e101560f2805481c30a1c20040bd8012261a02ac16500a9010602083a48167075405e40b186fe038203fc027016101c60c7807080d70e1c035406f88720d4c21b4045844e09f406f403b81ca0fda01ac36306e20bc2018c22503e500be143802e800b001401881db00fa050400381bb0236004c0774005800a076c03e803b090600d423f8361031e164c140844f070e05fc077403b80620d540ed812f08b600ec037823504bd00ee01d803103b604bc002815900fe01bc242823506a6087409c403b8062076c097800508b6056403f8073027e04ec239820b00760114416882b105e0eb40594045813e258414383e70af214ac1a3895c8077027c02280e7139a00ec50e8a1b14120b2c13f851e8077270401d89e281cf0a1c1f385790a560d1c4ea89c913b200ec4de4045891a2124022887310d600ec43c404584fa0f9c2bc8537008a212a018c1db00fa04dc00280e702fa001c0b5803081cf05bc07d80e6826f076c03e8141000e05f40b780fb026d04e64d889ab04a226b209bc013050504d60098a70800b076c03e8157000e071408784b1000a05bc0c780fb032e11fc141837f08c904be0d4800700fa052a095c30d089904a6135825281630eec18d80b0823b077408e4123804e007c3f2411d86b602f208dc1b9039a001a08bc4150219044607285f4801f089c0074091829213344e7406b812201aa055c091015502560488094821f0244097410d812207ea002c0910009001e0488006820b082407eca3f0149027e094809e81ef0ecc05140f384f21002017c3b1005d03a604b850281cb28d405040af81ee02ba071c38701dd038621b83e9074900e608a803881370ba404d40df8422000c29640db85a2024a00ac0150bb5036600a867881af00541214011802a0042025c0150095035600a85a681a700540eb40cf802a08c2066c01507b5032e00a856c818f005428b4089802a0222061c01507fd030600a82448177005425340b7802a296a059c01505f1017600a805c8163005424f40af802a1262056c01514d502a600a820c814f005452640a5802a04e2051c01506b9028600a868e80070054001409d802a06ca04dc0151471025e00a84a481270054513409180121c5a005c3850015023e0af8122810f10dc22d81d10359021610d821906a20bca041c3850165020613588b4802b002400a407d830e044407f406f831e00c607f81590201005606980d51342261c018817b02fa01bc0898015014a033c0c580070302056c07e4015822605f40bd80cf002a029404080fc80df034c4c38031116205f40bf817b01aa268406787a51226023c043806f021e04540038083031601c40ed810080e310dc03e8305033d01be3d280d3130e00c44588913010e05ec047817f01aa2684037818f01060e14056406f81aa03fc4d0403181a6261c06a89a100de04440898913116200c43d2808f010e168a037c0d3130e004c076403180de034c4c380d5134222c401881130f4a01c448940839392273c4e8844b088216aa018c03100de0b5c2db80830062273c03780d3130e03544d081a500c627244e8844101fe172c0c3844a8107244c45880d3130e03544d087a5010e16940a780910b960c3c0f385bd07262722038c0d3130e03544d08103022a01c2018c0d3130e03544d0817101821e9448988b1019e01bc06c8031020601c617389c880df22c40378071058a034c4c3808305a2273c1998345038e2a02041c2c501a605c42cf814f0b5e10440a18421139d02060e985e880ff05fc1c380e880fb063c21e405580a202dc02a407983da2a02007c4b7020a0db40074077870a04540bf80ec80e70e141c0403781aa00da02fc16900f1013e16687728093057c0e2813680630e14079400b823a03b2004c009001623a2017c3e505fa0842004c02f0016002401882cd009e2442004c121001100c60058880805f002c48b402b916e0ec445a400b802602a40178049059a121c11382ff0a8228d410b82e30056002c02f82f509ce034c2e282d7081600c44a5405f89ce109c06a805e809300ac448402f8016255c015c02b05c6002402483bd075e01cc12683d10a8609f4299802f13b901ce03b802b00920b8c00483c1115e01cc16680d5012d01de01582e30092034c0ba807380120f041d78223115d00ae00480490782002c01588ac8093004c1c040418756059c202403192ba1e2c4b1811d071d00260048891001201cc0188049115e22ec18b83bb0082169c112822701aa073c45980770ee501260048891009201cc171800911760c641b2804103d2152452b8547044a089c13c88b30ee601f41ae8a6b07b60ebc00f880304be0d3c3e8407d81aa073c03bc1a5115501ce004888080930024018c00b11590026024803100120b3400588e905c60e44283832912b2259c18a823d00fe296a02fc95512ba))) (q (q (ReplayFast.packedGroup 6 0xcc0c5802510321d8401a800d082a06c2019c02500fa00cc01b88190ec200340bf81b101fe0434071400d8052009401c881b0ffa214c167800c806f00cc01ac0290002211c01288190ec2208407f81150082206a019c001108e063c40c8761104200a40194001800200244344033844e0442018c029014900be01480a2805b0694012402b817600a6037800901cd009e06e802480171114005814b02ba01541f04021801200760378074803702a42ae80690cce098403c4017844a041c045839b040e05c400b4019814201b451a8a2b0206288c2b7813b043e02d200ac3bf052e0342005c1d30571000e00a800300a60024014800b002a000c1e0803b13a2272c0508a3501220414130800104b6244c07989ac80170054001800b003202441e08109018a02ac00e80210172006a010c9cb12b6034c3f340198122000c00a83c100e600a400c80210ba202da010c0b7015a1494026401b93be258c06987ea803302440058003002a0f040398089005227244e589cd135a0894094802f0a2a1f9c425827903b1002e0018015078201cc0148091001600ac3b9800d1165002e00a800300520f0403980910016006c18880c5003202ac1b48371004209840334021816e00b404985a08033007400c8035006e013200cc123006e006200dc003002a0f0401480730122002c03280b7006a013407c80e4801727244e587a5139a042c1158047067d000e010801b002a04d40bf800b001226ec4e589cd12b61e940138045000600cc4d6401b8012006a011c385023203ac0b181208043002400a8021070e05fc05989cb139200a44e683f900620e3c07789130206049c01189d10c0a038427f4031804226ec4e4895b004e05fc1c387a5007a042c4e880e9122500a609a8014804705fc021838700d604b41c780ef0092043419980bf0362111c21880c705a90086009801501e2008c0108029025a00c407780ed013e040c027810f0356012a014c021004600a404f80a10972016c4e289c1137e270c4de87a30216016202dc09f014212e405483d700be009c076896312ba2584255896480b30fe430b4031825a03bc0768031009f180c08d81e1032205ba018c10f026206ac018404b818205ba010c0150046010c01e812d01de03b40878103021a0084057816e808706ac0c6816e807b03c404780ed03d606240d1816f010e0e02018c3bd019d00a65388014804700a445780290046028c04b8890805300540148a71013d00a601481710062256405480bb09aa067406182cf013100c60588029937602cc06a401b937622c44e789cb12b6099401380da802b006c00a838f02060e1c0bf80ef001600a421f8009139627244ad8001135a08941cd85670ad214ac0258505019a08443f3808d01e9005600d817f070e03c401e8015071e03bc09880290266068c0478059010a037c00488b113a627343d289d1008626b200ac00901b2006c01e805b0062020403d80150fa2013c45a4015859a005406b807e810304ac051807f09fa0b3410280810fa101ee0bf8058806300f402d87a50062272a01ec12f00360e1c092403181fa1f9a00dc009003600f44e789d3139603dc27e809101f605c40188001135900c64e788b1006201ec00589c88037006c09740b7820a108c05b408580b20e8c042413386d20c2c2378332825f04bc00489ba825f002403ac9d3139601d44ad412d82f60aaa06ac0d512b503ee23583b301f501963d0890f00ca26ba094c95b01a6272a072c9b513be278c07289d881fb03f4094412b844a04aa027c0fd009d048e09187a880f722c43d2807b139d013e094812f009e1e92095c2270f4d048e3ae813f0f59033e23d80ce815b245407c891a80330e1442689d50fd202b400c40e186fa15ac07040f98596089428a8279085903861e9839708d210fc05f40cf826e119a044c35f063e11e40de4021824600844ac401d803a0222011c6c902550076011801c8023004401240ad8596033a04ec0a305d204e2012c0bd0012212c04e80091376009405680c8813b006c004884b013a037e0048912813b002406f80e113a2063c4e6895b050e144404e40e1939a033429680e081bf002406cc13d1359035e11387ae8197036442940b3815a26ea04dc02312b5022606b882280cf019c0b0813280b7016c07c40118012272c0008011026a00244e6895b135a272c04489bb019609f401385390a42037c17b81ff09dd02260098311002100ee2e689cc806b1ea41d887aa805b25841d8895e8023002409e80090022051c14f8057030626b44dd818f12b6244c4e88027005900460048013017a00f44d689cd1162244c008818f070203fc08189cb135a029409683cd139e00d44e4401193a62744174803b0112004411389c90306128c3d24057828e0a7c14b83bf00ae07f4059402d85d2026c2bb802c81f303e44ee412182420ea209fc2cb025d010e1748042812f009c04b40b9859602e2056c3b5139500b601680ac80870614021401d803a1f7a095c2211199048609583a681bb004c06e408f81da023c077407f81fa081a03ac26500fd003600680a280ab056402a4021804e008202cc38500b101be090806f002600244dd8027012e29c403a80a28173000c05c407980f211b209ec001139503a60748604827314ac2b2413788c20ce423840e58452039202ec10300b9) (ReplayFast.packedGroup 3 0x14408e8436802b273404a8015001e1e92011c0070012033200dc029003500660148018801b00a403f4007805202a2002c029019100060128083004e00940028023000e00340008033108d008e03e818f01fe05bc009811701dd001e0008847001a0b8c0138025000e01dc01480a30a56047c109400785c600a40654005804e00340008847004a01f40bf817d10a600140c5818f000e008c0164005804a05fc4298027001a00044238281000a00b601680338eca219c019886e800b0a040bf8071000a0402019c029013900b601480a714ae00fa006c001108e0094006802d0226018c1c788531032206c2038820801b)) (q (ReplayFast.packedGroup 2 0x20c4e4802b0136000402b813d139627344d68225000a01741c74005800626840088083139204f44d6822501220032001c003017a002409e89ad001222c401089bb0062008c4ad80df000a007c3f3801507b20df401784fd000e15740788013001e1e94030801b003202440c18185002e27444e4800b088a) (ReplayFast.packedGroup 0 0x9003a26ec00189a10022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17183 : (runProg 6 (evenMask 217) (s17183,get4 s17183 0) p17183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h98 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s17183 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7039 u74 74),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z7798 u105 105) u118 118),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,Z2866,Z5240⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1991,Z3260,Z5807⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7313 u75 75) u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2269 112),Z3500,Z6396⟩,⟨⟨(R Z1359 u74 74),Z7492,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3842,(R Z6765 u75 75)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7066 u75 75),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u34 Z1819 34),(R Z2996 u121 121),Z5453⟩,⟨⟨Z671,(R Z7206 u74 74),Z671,Z671⟩,Z2027,Z3323,Z5871⟩,⟨⟨Z1037,(R (R Z7363 u75 75) u105 105),Z1037,Z1037⟩,(R Z2342 u105 105),Z3641,(R (R Z6478 u21 21) u85 85)⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2670,Z4053,(R (R Z6820 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7095 u21 21) u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1879,Z3054,Z5582⟩,⟨⟨(R Z775 u75 75),(R Z7259 u74 74),(R Z775 u75 75),(R Z775 u75 75)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3375,(R Z6142 u105 105)⟩,⟨⟨Z1181,(R Z7386 u75 75),Z1181,Z1181⟩,(R u112 Z2387 112),Z3699,(R Z6632 u105 105)⟩,⟨⟨(R u96 Z1557 96),(R (R Z7663 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2724 113),Z4605,(R Z6863 u105 105)⟩⟩,⟨⟨⟨Z380,(R Z7147 u118 118),Z380,Z380⟩,Z1924,(R Z3153 u121 121),Z5720⟩,⟨⟨Z920,(R (R Z7284 u74 74) u118 118),Z920,Z920⟩,Z2203,Z3430,(R Z6260 u75 75)⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2473 112),Z3774,(R Z6732 u75 75)⟩,⟨⟨(R u96 Z1643 96),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2797,Z4721,(R (R Z6947 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7046 u74 74) u105 105),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z7808 u118 118),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,(R Z2892 u118 118),Z5309⟩,⟨⟨Z588,(R (R (R Z7183 u74 74) u75 75) u118 118),Z588,Z588⟩,Z2004,(R u48 (R u32 Z3280 32) 48),Z5815⟩,⟨⟨Z995,(R Z7318 u75 75),Z995,Z995⟩,(R u112 Z2279 112),Z3564,(R Z6424 u105 105)⟩,⟨⟨(R u89 Z1390 89),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R (R Z2574 u98 98) u118 118),Z3854,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z7075 u77 77) u105 105),Z247,Z247⟩,Z1828,Z3005,Z5477⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z7212 u74 74),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,(R u48 Z2041 48),Z3327,Z5996⟩,⟨⟨Z1114,(R (R Z7370 u75 75) u105 105),Z1114,Z1114⟩,(R (R Z2346 u77 77) u105 105),Z3647,(R (R Z6492 u21 21) u85 85)⟩,⟨⟨(R u89 Z1499 89),(R Z7614 u105 105),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R Z2677 u115 115),Z4105,(R (R (R Z6824 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨Z302,(R (R Z7110 u21 21) u85 85),Z302,Z302⟩,Z1891,Z3086,Z5624⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7265 u74 74) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u34 Z2141 34),Z3385,(R (R (R Z6188 u21 21) u74 74) u85 85)⟩,⟨⟨(R Z1195 u85 85),(R Z7398 u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2428 112),Z3706,(R Z6652 u105 105)⟩,⟨⟨(R u32 Z1576 32),(R (R (R Z7667 u21 21) u85 85) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2748,Z4657,(R Z6885 u75 75)⟩⟩,⟨⟨⟨Z405,(R (R Z7153 u105 105) u118 118),Z405,Z405⟩,Z1934,Z3158,Z5757⟩,⟨⟨(R Z931 u81 81),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2209,Z3443,(R Z6295 u77 77)⟩,⟨⟨(R u89 Z1281 89),(R Z7453 u77 77),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2477 112),Z3800,(R Z6743 u118 118)⟩,⟨⟨(R u96 Z1647 96),Z7770,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2815,Z4903,(R (R Z6976 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z7050 u74 74),Z186,Z186⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7823 u105 105) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2962,Z5376⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,Z2015,(R u112 (R u96 Z3309 96) 112),Z5841⟩,⟨⟨Z1017,(R (R (R Z7335 u21 21) u75 75) u85 85),Z1017,Z1017⟩,(R u112 Z2287 112),Z3615,(R (R Z6458 u21 21) u85 85)⟩,⟨⟨(R Z1411 u75 75),(R Z7532 u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2647,Z3860,(R (R Z6786 u77 77) u105 105)⟩⟩,⟨⟨⟨Z262,Z7082,Z262,Z262⟩,(R Z1865 u98 98),Z3032,Z5492⟩,⟨⟨Z739,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z739,Z739⟩,(R u112 Z2058 112),Z3335,(R (R Z6054 u21 21) u85 85)⟩,⟨⟨Z1138,(R Z7374 u75 75),Z1138,Z1138⟩,(R u48 Z2362 48),Z3663,(R Z6584 u118 118)⟩,⟨⟨(R u32 Z1523 32),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u49 Z2682 49),Z4225,Z6848⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7114 u21 21) u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z1896 u33 33),Z3105,Z5679⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7272 u74 74) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u34 Z2156 34),Z3397,(R Z6212 u74 74)⟩,⟨⟨(R u32 Z1216 32),(R Z7407 u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2432 112),Z3761,Z6672⟩,⟨⟨(R u96 Z1602 96),(R (R (R Z7671 u21 21) u85 85) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2755 u50 50),Z4677,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z478,(R Z7158 u118 118),Z478,Z478⟩,Z1959,(R Z3210 u118 118),Z5770⟩,⟨⟨Z936,(R (R Z7301 u75 75) u77 77),Z936,Z936⟩,(R (R Z2237 u75 75) u105 105),Z3460,(R Z6320 u77 77)⟩,⟨⟨Z1307,(R Z7458 u77 77),Z1307,Z1307⟩,(R u112 Z2481 112),Z3816,(R Z6750 u74 74)⟩,⟨⟨(R u96 Z1651 96),(R (R Z7777 u105 105) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2835 u115 115),Z5028,Z7010⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7061 u75 75) u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7831 u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2986,Z5405⟩,⟨⟨Z627,(R (R Z7196 u74 74) u77 77),Z627,Z627⟩,Z2021,Z3319,Z5857⟩,⟨⟨Z1028,(R (R (R Z7339 u21 21) u75 75) u85 85),Z1028,Z1028⟩,Z2314,Z3633,(R (R (R Z6468 u21 21) u85 85) u105 105)⟩,⟨⟨(R u32 Z1432 32),Z7537,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R Z2651 u50 50) u51 51),Z3875,(R (R Z6794 u21 21) u85 85)⟩⟩,⟨⟨⟨Z289,(R Z7088 u105 105),Z289,Z289⟩,(R Z1870 u98 98),(R (R Z3049 u115 115) u121 121),Z5505⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,(R u112 Z2071 112),Z3352,Z6120⟩,⟨⟨(R Z1147 u118 118),(R (R (R Z7378 u75 75) u105 105) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2377 112),Z3670,(R Z6602 u105 105)⟩,⟨⟨(R u96 Z1546 96),(R (R Z7659 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2693 49),Z4345,(R Z6856 u105 105)⟩⟩,⟨⟨⟨Z353,(R Z7138 u105 105),Z353,Z353⟩,(R (R Z1919 u69 69) u97 97),Z3114,Z5702⟩,⟨⟨(R Z904 u2 2),(R (R Z7278 u74 74) u118 118),(R Z904 u2 2),(R Z904 u2 2)⟩,(R (R (R Z2187 u74 74) u98 98) u105 105),Z3420,(R Z6224 u74 74)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2436 112),Z3767,Z6704⟩,⟨⟨(R u96 Z1606 96),(R (R Z7675 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2787,Z4701,(R Z6926 u75 75)⟩⟩,⟨⟨⟨Z518,Z7167,Z518,Z518⟩,Z1977,Z3249,Z5776⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7306 u75 75) u77 77),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2248 48),Z3493,(R Z6376 u105 105)⟩,⟨⟨Z1333,(R (R (R Z7469 u77 77) u105 105) u118 118),Z1333,Z1333⟩,(R u112 Z2487 112),Z3824,(R (R Z6757 u74 74) u105 105)⟩,⟨⟨(R u96 Z1656 96),Z7791,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2841,Z5164,(R (R Z7017 u105 105) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R Z7800 u105 105),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,(R Z2887 u118 118),Z5257⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7180 u74 74) u75 75),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1993,Z3261,Z5809⟩,⟨⟨Z989,(R Z7314 u75 75),Z989,Z989⟩,(R u112 Z2273 112),Z3505,(R (R Z6402 u21 21) u85 85)⟩,⟨⟨Z1360,(R (R Z7503 u21 21) u85 85),Z1360,Z1360⟩,(R u113 Z2550 113),Z3847,(R Z6771 u75 75)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u34 Z1820 34),(R Z2997 u121 121),Z5455⟩,⟨⟨Z676,(R Z7207 u74 74),Z676,Z676⟩,Z2028,Z3324,Z5872⟩,⟨⟨Z1040,(R Z7364 u75 75),Z1040,Z1040⟩,(R (R Z2343 u77 77) u105 105),Z3642,(R (R Z6480 u21 21) u85 85)⟩,⟨⟨(R u96 Z1457 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2674,Z4069,(R (R Z6821 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7099,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1880,Z3078,Z5591⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7260 u74 74) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3378,(R Z6144 u105 105)⟩,⟨⟨Z1184,(R Z7387 u75 75),Z1184,Z1184⟩,(R u112 Z2389 112),Z3701,(R Z6642 u105 105)⟩,⟨⟨(R u96 Z1559 96),(R (R Z7664 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2742,Z4617,(R (R Z6864 u105 105) u118 118)⟩⟩,⟨⟨⟨Z382,Z7148,Z382,Z382⟩,(R u34 Z1925 34),(R Z3154 u121 121),Z5723⟩,⟨⟨Z922,(R Z7287 u74 74),Z922,Z922⟩,Z2204,Z3433,(R (R Z6268 u75 75) u105 105)⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2474 112),Z3793,(R (R Z6736 u21 21) u85 85)⟩,⟨⟨(R u96 Z1644 96),(R (R Z7682 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2807,Z4804,(R (R Z6959 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7047 u74 74),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1765,(R Z7809 u118 118),Z1765,Z1765⟩,Z2946,Z5362⟩,⟨⟨Z590,(R (R Z7184 u74 74) u75 75),Z590,Z590⟩,Z2007,(R u48 (R u32 Z3284 32) 48),Z5816⟩,⟨⟨Z999,(R Z7319 u75 75),Z999,Z999⟩,(R u112 Z2280 112),Z3566,Z6428⟩,⟨⟨(R u89 Z1397 89),(R (R Z7508 u21 21) u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2628,Z3855,(R (R (R Z6781 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨Z249,(R Z7076 u77 77),Z249,Z249⟩,(R u34 Z1834 34),Z3018,Z5478⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2044 48),Z3328,Z6008⟩,⟨⟨(R Z1119 u21 21),(R Z7371 u75 75),(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R (R Z2347 u77 77) u105 105),Z3649,Z6572⟩,⟨⟨(R u89 Z1505 89),(R (R Z7652 u21 21) u85 85),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R Z2678 u115 115),Z4109,(R (R Z6825 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R (R Z7111 u21 21) u85 85) u105 105),(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1892 u33 33),Z3100,Z5647⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7266 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u34 Z2144 34),Z3393,(R (R Z6208 u74 74) u105 105)⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7399 u21 21) u77 77) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2429 112),Z3756,(R Z6656 u118 118)⟩,⟨⟨(R u32 Z1578 32),(R (R (R (R Z7668 u21 21) u85 85) u105 105) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2749,Z4661,(R (R Z6889 u21 21) u85 85)⟩⟩,⟨⟨⟨Z471,(R Z7154 u105 105),Z471,Z471⟩,(R u34 Z1943 34),Z3163,Z5758⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z7298 u75 75) u77 77),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2223,Z3445,(R Z6300 u77 77)⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z7454 u77 77) u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u112 Z2478 112),Z3810,Z6746⟩,⟨⟨(R u96 Z1648 96),(R Z7771 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2823,Z4957,(R (R Z6979 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z7054 u75 75),Z187,Z187⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7824 u105 105) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2965,Z5380⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z7193 u74 74) u77 77),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z2016,(R u112 (R u96 Z3310 96) 112),Z5842⟩,⟨⟨Z1018,(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),Z1018,Z1018⟩,Z2295,Z3617,(R (R Z6460 u21 21) u85 85)⟩,⟨⟨(R u32 Z1419 32),Z7533,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2648,Z3861,(R Z6787 u77 77)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z7083 u21 21) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1866 u98 98),Z3044,Z5499⟩,⟨⟨Z741,(R (R (R Z7232 u21 21) u74 74) u85 85),Z741,Z741⟩,(R u112 Z2064 112),Z3337,(R (R Z6056 u21 21) u85 85)⟩,⟨⟨(R Z1142 u85 85),(R Z7375 u75 75),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2364 48),Z3665,Z6588⟩,⟨⟨(R u32 Z1532 32),(R (R Z7656 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2686 49),Z4233,(R Z6849 u105 105)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7115 u21 21) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1897 u33 33),Z3107,Z5686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7273 u74 74) u105 105) u118 118),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z2183 u98 98) u105 105),Z3412,(R (R Z6215 u74 74) u118 118)⟩,⟨⟨(R u32 Z1219 32),(R Z7408 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2433 112),Z3763,(R Z6680 u118 118)⟩,⟨⟨(R u96 Z1603 96),(R (R (R Z7672 u21 21) u85 85) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2756 u50 50),Z4685,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z7163 u118 118),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R (R Z1971 u98 98) u118 118),Z3211,Z5771⟩,⟨⟨Z941,(R (R (R Z7302 u75 75) u77 77) u118 118),Z941,Z941⟩,(R (R Z2238 u75 75) u105 105),Z3488,(R (R Z6324 u77 77) u105 105)⟩,⟨⟨Z1323,(R (R Z7461 u77 77) u105 105),Z1323,Z1323⟩,(R u112 Z2482 112),Z3820,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩,⟨⟨(R u96 Z1653 96),(R Z7779 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2836 u115 115),Z5053,(R Z7011 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7062 u75 75),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7833 u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2993 u121 121),Z5413⟩,⟨⟨(R Z639 u9 9),(R (R (R Z7197 u74 74) u77 77) u118 118),(R Z639 u9 9),(R Z639 u9 9)⟩,Z2022,Z3320,Z5864⟩,⟨⟨Z1029,(R (R (R Z7340 u21 21) u75 75) u85 85),Z1029,Z1029⟩,Z2315,Z3635,(R (R Z6470 u21 21) u85 85)⟩,⟨⟨(R u96 Z1440 96),(R Z7558 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2652 u50 50) u51 51),Z3878,Z6797⟩⟩,⟨⟨⟨Z293,(R Z7090 u118 118),Z293,Z293⟩,Z1871,(R Z3050 u115 115),Z5508⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R u112 Z2073 112),Z3357,(R (R Z6122 u21 21) u85 85)⟩,⟨⟨Z1148,(R (R Z7380 u75 75) u105 105),Z1148,Z1148⟩,(R u112 Z2378 112),Z3672,(R Z6604 u105 105)⟩,⟨⟨(R u96 Z1547 96),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2698 49),Z4509,Z6857⟩⟩,⟨⟨⟨Z377,(R Z7140 u118 118),Z377,Z377⟩,(R (R Z1920 u69 69) u97 97),Z3146,Z5704⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z7279 u74 74),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R (R Z2188 u74 74) u98 98),Z3424,(R Z6244 u75 75)⟩,⟨⟨(R u96 Z1235 96),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2437 112),Z3769,Z6708⟩,⟨⟨(R u96 Z1607 96),(R (R Z7677 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2789,Z4709,(R (R Z6927 u75 75) u118 118)⟩⟩,⟨⟨⟨Z531,(R (R (R Z7173 u74 74) u75 75) u77 77),Z531,Z531⟩,Z1988,Z3252,Z5784⟩,⟨⟨Z967,(R (R (R Z7308 u21 21) u75 75) u85 85),Z967,Z967⟩,(R u48 Z2254 48),Z3495,Z6380⟩,⟨⟨(R u89 Z1335 89),(R (R Z7471 u77 77) u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u49 Z2501 49),Z3827,(R Z6758 u74 74)⟩,⟨⟨(R u96 Z1657 96),Z7792,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2862,Z5172,(R Z7019 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z7044 u74 74),Z141,Z141⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z7803 u118 118),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R Z2890 u118 118),Z5284⟩,⟨⟨Z565,(R (R (R Z7181 u74 74) u75 75) u105 105),Z565,Z565⟩,Z1995,Z3262,Z5813⟩,⟨⟨Z992,(R (R Z7315 u75 75) u118 118),Z992,Z992⟩,(R u112 Z2274 112),Z3506,(R (R Z6404 u21 21) u85 85)⟩,⟨⟨Z1380,(R (R Z7504 u21 21) u85 85),Z1380,Z1380⟩,(R u113 Z2552 113),Z3848,(R (R Z6772 u75 75) u105 105)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7073 u77 77),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u34 Z1821 34),Z2998,Z5464⟩,⟨⟨Z695,(R Z7209 u74 74),Z695,Z695⟩,(R u48 Z2038 48),Z3325,(R (R Z5982 u21 21) u85 85)⟩,⟨⟨Z1041,(R (R Z7365 u75 75) u118 118),Z1041,Z1041⟩,(R (R Z2344 u77 77) u105 105),Z3644,(R (R Z6484 u21 21) u85 85)⟩,⟨⟨(R u96 Z1458 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2675 u115 115),Z4093,(R (R (R Z6822 u21 21) u85 85) u105 105)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7102 u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1881,Z3080,Z5597⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7261 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2136,Z3380,Z6156⟩,⟨⟨Z1191,(R (R Z7389 u75 75) u118 118),Z1191,Z1191⟩,(R u112 Z2390 112),Z3703,(R Z6644 u105 105)⟩,⟨⟨(R u96 Z1560 96),(R (R Z7665 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2743,Z4649,(R Z6867 u105 105)⟩⟩,⟨⟨⟨Z391,Z7149,Z391,Z391⟩,(R u34 Z1930 34),(R Z3156 u121 121),Z5732⟩,⟨⟨Z927,(R (R Z7293 u75 75) u77 77),Z927,Z927⟩,Z2205,Z3434,(R Z6288 u75 75)⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2475 112),Z3794,(R Z6741 u105 105)⟩,⟨⟨(R u96 Z1645 96),(R (R Z7684 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2810 u51 51),Z4848,(R (R Z6974 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7048 u74 74) u118 118),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7818 u105 105) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2958,Z5373⟩,⟨⟨Z591,(R (R Z7185 u74 74) u75 75),Z591,Z591⟩,Z2010,(R u112 (R u96 Z3300 96) 112),Z5833⟩,⟨⟨Z1005,(R (R (R Z7320 u21 21) u75 75) u85 85),Z1005,Z1005⟩,(R u112 Z2285 112),Z3613,Z6440⟩,⟨⟨(R u89 Z1399 89),(R (R Z7511 u21 21) u85 85),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2645,Z3856,(R Z6784 u77 77)⟩⟩,⟨⟨⟨Z256,(R (R Z7077 u77 77) u118 118),Z256,Z256⟩,Z1853,(R (R Z3023 u51 51) u57 57),Z5479⟩,⟨⟨Z724,(R (R (R Z7229 u21 21) u74 74) u85 85),Z724,Z724⟩,(R u48 Z2047 48),Z3331,(R Z6012 u118 118)⟩,⟨⟨Z1121,(R (R Z7372 u75 75) u118 118),Z1121,Z1121⟩,Z2348,Z3651,(R Z6576 u105 105)⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R (R Z7653 u21 21) u85 85) u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R Z2679 u115 115),Z4173,(R (R Z6826 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7112 u21 21) u85 85),(R Z326 u3 3),(R Z326 u3 3)⟩,(R Z1893 u33 33),Z3101,Z5649⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7267 u74 74) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u34 Z2145 34),Z3394,(R Z6209 u74 74)⟩,⟨⟨Z1199,(R Z7402 u77 77),Z1199,Z1199⟩,(R u112 Z2430 112),Z3759,Z6664⟩,⟨⟨(R u96 Z1600 96),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2750,Z4665,Z6895⟩⟩,⟨⟨⟨Z472,(R Z7155 u105 105),Z472,Z472⟩,Z1948,Z3182,Z5759⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z7299 u75 75) u77 77),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2232,Z3452,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z7455 u77 77),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u112 Z2479 112),Z3811,(R (R Z6748 u74 74) u75 75)⟩,⟨⟨(R u96 Z1649 96),Z7773,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2833,Z5001,Z7001⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7056 u21 21) u75 75) u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7827 u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2970 u50 50) u57 57),Z5389⟩,⟨⟨(R Z617 u74 74),(R (R Z7194 u74 74) u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,Z2018,Z3317,Z5848⟩,⟨⟨Z1019,(R (R (R Z7337 u21 21) u75 75) u85 85),Z1019,Z1019⟩,Z2312,Z3619,(R (R Z6464 u21 21) u85 85)⟩,⟨⟨(R u32 Z1426 32),(R Z7534 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2649 u50 50) u51 51),Z3866,(R (R Z6788 u77 77) u118 118)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z7086,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1867 u98 98),(R (R Z3046 u115 115) u121 121),Z5501⟩,⟨⟨Z743,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z743,Z743⟩,(R u112 Z2065 112),Z3339,(R Z6084 u118 118)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7376 u75 75),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u112 Z2375 112),Z3666,Z6596⟩,⟨⟨(R u32 Z1534 32),(R (R Z7657 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u49 Z2687 49),Z4237,(R Z6851 u118 118)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7117 u21 21) u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1899,Z3108,Z5692⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7275 u74 74) u105 105),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R (R Z2184 u74 74) u98 98) u105 105),Z3417,(R Z6221 u74 74)⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2434 112),Z3764,(R Z6684 u118 118)⟩,⟨⟨(R u96 Z1604 96),(R (R (R Z7673 u21 21) u85 85) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2757 u50 50),Z4689,(R Z6914 u74 74)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z7164 u118 118),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R Z1974 u118 118),Z3222,Z5772⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z7303 u75 75) u77 77),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R (R Z2239 u75 75) u105 105),Z3489,(R (R Z6354 u21 21) u85 85)⟩,⟨⟨Z1326,(R (R Z7463 u77 77) u118 118),Z1326,Z1326⟩,(R u112 Z2484 112),Z3821,(R Z6755 u74 74)⟩,⟨⟨(R u96 Z1654 96),(R Z7782 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2838 u115 115),Z5056,Z7013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R Z7063 u75 75) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7843 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2994 u121 121),Z5417⟩,⟨⟨(R Z640 u9 9),(R (R Z7199 u74 74) u77 77),(R Z640 u9 9),(R Z640 u9 9)⟩,Z2024,Z3321,Z5869⟩,⟨⟨Z1031,(R (R (R Z7342 u21 21) u75 75) u85 85),Z1031,Z1031⟩,Z2329,Z3637,(R (R Z6472 u21 21) u85 85)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2665,Z3881,Z6798⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7091,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1874,(R (R Z3051 u115 115) u121 121),Z5564⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z7257 u74 74),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R Z2105 u9 9) u33 33),Z3359,(R (R Z6124 u21 21) u85 85)⟩,⟨⟨Z1167,(R (R Z7383 u75 75) u118 118),Z1167,Z1167⟩,(R u112 Z2385 112),Z3677,Z6616⟩,⟨⟨(R u96 Z1549 96),(R (R Z7661 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2718 113),Z4561,(R Z6858 u118 118)⟩⟩,⟨⟨⟨Z378,(R Z7145 u105 105),Z378,Z378⟩,(R (R Z1922 u69 69) u97 97),Z3147,Z5706⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z7280 u74 74),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2189,Z3427,(R (R (R Z6246 u21 21) u75 75) u85 85)⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2471 48),Z3771,(R (R Z6719 u21 21) u85 85)⟩,⟨⟨(R u96 Z1608 96),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2795,Z4713,(R Z6929 u75 75)⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7174 u74 74) u75 75),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1989,Z3258,Z5786⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7311 u75 75),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u48 Z2259 48),Z3496,(R Z6384 u118 118)⟩,⟨⟨(R u89 Z1338 89),(R Z7485 u77 77),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3828,(R Z6761 u74 74)⟩,⟨⟨(R u96 Z1658 96),Z7796,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2864,Z5189,(R (R Z7037 u74 74) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z7045 u74 74),Z158,Z158⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z7805,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,Z2891,Z5294⟩,⟨⟨Z567,(R (R Z7182 u74 74) u75 75),Z567,Z567⟩,Z1996,Z3264,Z5814⟩,⟨⟨Z993,(R Z7317 u75 75),Z993,Z993⟩,(R u112 Z2275 112),Z3528,(R Z6422 u105 105)⟩,⟨⟨(R u89 Z1388 89),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u113 Z2557 113),Z3852,(R (R Z6774 u75 75) u118 118)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7074 u77 77),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u34 Z1822 34),Z2999,Z5476⟩,⟨⟨Z697,(R (R Z7210 u74 74) u118 118),Z697,Z697⟩,(R u48 Z2039 48),Z3326,(R (R Z5984 u21 21) u85 85)⟩,⟨⟨Z1095,(R Z7369 u75 75),Z1095,Z1095⟩,(R Z2345 u77 77),Z3645,(R (R Z6488 u21 21) u85 85)⟩,⟨⟨Z1466,(R Z7605 u105 105),Z1466,Z1466⟩,(R Z2676 u115 115),Z4101,(R (R Z6823 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z7109 u21 21) u85 85),Z300,Z300⟩,Z1886,Z3081,Z5608⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u34 Z2138 34),Z3384,(R (R (R Z6186 u21 21) u74 74) u85 85)⟩,⟨⟨Z1193,(R Z7392 u75 75),Z1193,Z1193⟩,(R u48 Z2403 48),Z3704,(R Z6648 u105 105)⟩,⟨⟨(R u96 Z1561 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2744,Z4653,(R Z6868 u105 105)⟩⟩,⟨⟨⟨Z404,(R Z7152 u105 105),Z404,Z404⟩,(R u34 Z1931 34),(R Z3157 u121 121),Z5743⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7294 u75 75) u77 77),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z2208,Z3439,(R Z6293 u77 77)⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2476 112),Z3799,Z6742⟩,⟨⟨(R u96 Z1646 96),(R Z7769 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2813 u51 51),Z4875,(R (R (R Z6975 u21 21) u85 85) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7049 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7819 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2959,Z5375⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z7188 u74 74) u77 77),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,Z2014,(R u112 (R u96 Z3306 96) 112),Z5837⟩,⟨⟨Z1016,(R (R (R Z7334 u21 21) u75 75) u85 85),Z1016,Z1016⟩,(R u112 Z2286 112),Z3614,Z6444⟩,⟨⟨(R u89 Z1401 89),Z7531,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2646,Z3859,(R Z6785 u77 77)⟩⟩,⟨⟨⟨Z261,(R Z7078 u77 77),Z261,Z261⟩,Z1854,(R (R Z3025 u51 51) u57 57),Z5480⟩,⟨⟨Z735,(R (R (R Z7230 u21 21) u74 74) u85 85),Z735,Z735⟩,(R u48 Z2050 48),Z3333,Z6020⟩,⟨⟨Z1133,(R Z7373 u75 75),Z1133,Z1133⟩,(R u48 Z2351 48),Z3661,Z6580⟩,⟨⟨(R u32 Z1522 32),(R (R Z7654 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2681,Z4177,(R (R Z6827 u21 21) u85 85)⟩⟩,⟨⟨⟨Z336,(R (R (R Z7113 u21 21) u85 85) u118 118),Z336,Z336⟩,(R Z1894 u33 33),Z3104,Z5671⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7269 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2146,Z3395,(R Z6211 u74 74)⟩,⟨⟨(R u32 Z1210 32),(R (R Z7406 u77 77) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2431 112),Z3760,Z6668⟩,⟨⟨(R u96 Z1601 96),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2754,Z4673,(R (R Z6901 u74 74) u75 75)⟩⟩,⟨⟨⟨Z475,(R Z7156 u105 105),Z475,Z475⟩,Z1954,(R Z3208 u118 118),Z5760⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R Z2236 u105 105),Z3454,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R Z7456 u77 77) u118 118),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u112 Z2480 112),Z3813,(R (R Z6749 u74 74) u77 77)⟩,⟨⟨(R u96 Z1650 96),(R Z7776 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2834 u115 115),Z5014,(R Z7002 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7060 u75 75),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1796,(R Z7830 u105 105),Z1796,Z1796⟩,(R (R Z2971 u50 50) u57 57),Z5404⟩,⟨⟨Z622,(R (R (R Z7195 u74 74) u77 77) u105 105),Z622,Z622⟩,Z2019,Z3318,Z5852⟩,⟨⟨Z1025,(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),Z1025,Z1025⟩,Z2313,Z3632,(R (R (R Z6466 u21 21) u85 85) u105 105)⟩,⟨⟨(R u32 Z1431 32),Z7535,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R Z2650 u50 50) u51 51),Z3868,(R Z6790 u77 77)⟩⟩,⟨⟨⟨Z288,Z7087,Z288,Z288⟩,(R Z1868 u98 98),(R (R Z3047 u115 115) u121 121),Z5502⟩,⟨⟨Z748,(R (R (R Z7234 u21 21) u74 74) u85 85),Z748,Z748⟩,(R u112 Z2067 112),Z3351,(R Z6102 u74 74)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z7377 u75 75) u105 105),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u112 Z2376 112),Z3668,Z6600⟩,⟨⟨(R u32 Z1535 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2692 49),Z4285,Z6853⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7137,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1905,Z3109,Z5697⟩,⟨⟨Z883,(R (R Z7277 u74 74) u105 105),Z883,Z883⟩,(R (R (R Z2186 u74 74) u98 98) u105 105),Z3418,(R Z6223 u74 74)⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2435 112),Z3765,Z6700⟩,⟨⟨(R u96 Z1605 96),(R (R Z7674 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2759 u50 50),Z4693,(R Z6918 u75 75)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z7165 u118 118),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R Z1976 u98 98) u118 118),Z3248,Z5775⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7304 u75 75) u77 77),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R (R Z2241 u75 75) u105 105),Z3491,(R (R Z6356 u21 21) u85 85)⟩,⟨⟨Z1327,(R (R Z7468 u77 77) u105 105),Z1327,Z1327⟩,(R u112 Z2485 112),Z3823,(R Z6756 u74 74)⟩,⟨⟨(R u96 Z1655 96),(R Z7788 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2839 u115 115),Z5137,(R Z7016 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R Z7065 u75 75),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1818,(R Z2995 u121 121),Z5422⟩,⟨⟨(R Z644 u9 9),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2025,Z3322,Z5870⟩,⟨⟨Z1036,(R Z7362 u75 75),Z1036,Z1036⟩,Z2335,Z3639,(R (R (R Z6476 u21 21) u85 85) u118 118)⟩,⟨⟨(R u96 Z1452 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2669,Z4049,(R Z6801 u118 118)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7092,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1875,Z3052,Z5570⟩,⟨⟨(R Z774 u77 77),(R (R Z7258 u74 74) u105 105),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3372,Z6136⟩,⟨⟨Z1180,(R Z7385 u75 75),Z1180,Z1180⟩,(R u112 Z2386 112),Z3697,(R Z6630 u105 105)⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2719 113),Z4593,Z6860⟩⟩,⟨⟨⟨Z379,Z7146,Z379,Z379⟩,(R (R Z1923 u69 69) u97 97),(R Z3152 u121 121),Z5707⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R (R Z7283 u74 74) u118 118),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z2202,Z3428,(R (R (R Z6248 u21 21) u75 75) u85 85)⟩,⟨⟨(R u96 Z1238 96),(R (R (R (R Z7429 u21 21) u77 77) u85 85) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2472 112),Z3773,(R Z6724 u105 105)⟩,⟨⟨(R u32 Z1642 32),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2796,Z4717,(R (R (R Z6934 u21 21) u77 77) u85 85)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7175 u74 74) u75 75),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1990,Z3259,Z5788⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7312 u75 75),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u48 Z2261 48),Z3498,Z6392⟩,⟨⟨(R u89 Z1342 89),(R (R Z7489 u21 21) u85 85),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u113 Z2507 113),Z3831,(R (R Z6764 u75 75) u77 77)⟩,⟨⟨(R u34 Z1723 34),(R Z7797 u105 105),(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2865,Z5192,(R (R Z7038 u74 74) u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17183 ok17183)
