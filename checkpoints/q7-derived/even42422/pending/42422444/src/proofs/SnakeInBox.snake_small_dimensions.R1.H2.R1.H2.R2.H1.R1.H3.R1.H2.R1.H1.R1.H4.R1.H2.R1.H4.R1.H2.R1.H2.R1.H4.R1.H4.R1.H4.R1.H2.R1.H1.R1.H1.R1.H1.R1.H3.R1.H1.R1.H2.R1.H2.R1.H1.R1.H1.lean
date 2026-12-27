import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28699 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 927820696531877904) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 8855419035764380090414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 1157562556342026308) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 129755660517446) (lf 16577880275) (lf 16577880275))) (node (node (lf 1216014783430656015) (lf 7822239225953552613400) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825655861) (lf 963880279876485192) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 909809593067159560) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658288700)) (node (node (lf 13745439023113) (lf 6420223629252828135454) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 141296773742600) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 9529622542) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 122608365592731) (lf 8855419032465845207080) (lf 122608365592731) (lf 122608365592731)) (node (lf 1486246157188956235) (lf 141303082745876) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621361843598065704) (lf 1126015363751493652) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457393))) (node (node (node (lf 565285) (lf 6862900447727854010392) (lf 565285) (lf 565285)) (node (lf 104465350049934) (lf 8855337975369133785142) (lf 104465350049934) (lf 104465350049934)) (node (lf 1522266157846528083) (lf 1157559258746617938) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136355885498548) (lf 137454792163436) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 113811198828687) (lf 9150485864056349065240) (lf 113811198828687) (lf 113811198828687)) (node (lf 1414197357364871227) (lf 981896877275037772) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384969) (lf 882796790993436680) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 1270064576834273307) (lf 837756400565698590) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 117111747322053) (lf 1157503178955145228) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 9076689875064563744782) (lf 14967070935) (lf 14967070935)) (lf 3178821)) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 17248239642) (lf 59928820162635) (lf 59928820162635)) (node (lf 876619) (lf 127553416003606) (lf 876619) (lf 876619)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 7379454317788934766616) (lf 9597722763) (lf 9597722763)) (node (lf 102266796671122) (lf 1080963974583681078) (lf 102266796671122) (lf 102266796671122)) (node (lf 64327135158341) (lf 747674506507681800) (lf 64327135158341) (lf 64327135158341)) (lf 1117028513516142774)) (node (node (lf 114908697059469) (lf 981868289972715544) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107757) (lf 981897976920883278) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 909835981346619400) (lf 67626072694811) (lf 67626072694811)) (lf 3457297)) (node (node (lf 6862900449933387776138) (lf 6715398561528040243240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118210990497927) (lf 1157554856002420748) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 747687700647411732) (lf 1827025) (lf 1827025)) (lf 3227987)) (node (node (lf 96218610196615) (lf 9150404811357684154414) (lf 96218610196615) (lf 96218610196615)) (node (lf 121509793849485) (lf 1157554857613033508) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788191944845393964) (lf 7748515301152875118618) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 878297595049787416))) (node (node (node (lf 112710479093899) (lf 7600842268271616311320) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 8855419042361449857082) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1107963581577674760) (lf 1761367) (lf 1761367)) (lf 69827377979451)) (node (node (lf 47832447000599) (lf 783712105525526556) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 9150666044325327929434) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 90169349013516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077)) (node (node (lf 990895282853224602) (lf 7379535391378320605224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 99135754527527676485861384) (lf 88521021014036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056612319426) (lf 13288128532) (lf 133056612319426) (lf 133056612319426)) (lf 3162467)) (node (node (lf 57727112241161) (lf 918829989951537198) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 17248600134) (lf 5302181903) (lf 5302181903)) (node (lf 1648386740367212622) (lf 135251071254566) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 6420223621556246741008)))) (node (node (node (node (lf 1597579) (lf 1116971880881782800) (lf 1597579) (lf 1597579)) (node (lf 103365704188044) (lf 9150666020136072118318) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448525) (lf 1157554859894734918) (lf 14027448525) (lf 14027448525)) (node (lf 1990867) (lf 115462277578826) (lf 1990867) (lf 1990867))) (node (node (lf 87420906365063) (lf 819738703387082776) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639513) (lf 1080973870054113352) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 10334978056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827243728959)) (node (node (lf 84628054252200188107194376) (lf 7379454321087469649950) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105529) (lf 141298384551944) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 1044913185855012878) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 8191075032088930599054) (lf 1116985074887098408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 113813212455051) (lf 1157509776696098838) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789159081) (lf 7305604289999667413014) (lf 132506789159081) (lf 132506789159081)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 7822131139562495524888) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 7896134305132256542774) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 1157559260223012968) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 9224281872839343685702) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581174410) (lf 918817895323631640) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16845889723) (lf 1080976069211586636) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 1125991174495322120) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 102815008792731) (lf 8855355976573503766558) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561655931074) (lf 1157507577001721868) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038111) (lf 9224480000436622770190) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 98967590600869) (lf 8855419034664868462636) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551710733) (lf 1157540563290570778) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 7748542320551616135190) (lf 16846250187) (lf 16846250187)) (lf 3277179))) (node (node (node (lf 13624270987) (lf 7895963151853741735960) (lf 13624270987) (lf 13624270987)) (node (lf 133053390700690) (lf 8855337977568157040698) (lf 133053390700690) (lf 133053390700690)) (node (lf 102762089264516544363790356) (lf 1098955282677071880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 10403111059) (lf 1116976278794076184) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 1117005965742243918) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 693631310173995020) (lf 138003542139091) (lf 138003542139091)) (lf 3227927)) (node (node (lf 8043618171440365453450) (lf 8043564134837543878696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489772093634) (lf 141296773791758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105565) (lf 909817289648668692) (lf 2105565) (lf 2105565)) (lf 3391829)) (node (node (lf 127004935774343) (lf 8855274920576303972398) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306960629957) (lf 1157562554194542628) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051020) (lf 9224263834251578359834) (lf 131957302051020) (lf 131957302051020)) (lf 107214598553654))) (node (node (node (lf 112711552868493) (lf 9150368770466037219352) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 1080966173606936634) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 91262015406088) (lf 65426781003847) (lf 65426781003847)) (lf 13946297033705294348346)) (node (node (lf 1252047979033067543) (lf 8855355975473992138780) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 119855224160346) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 7305658327697637818380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522847)) (node (node (lf 17044242358287) (lf 7822320299542938452008) (lf 17044242358287) (lf 17044242358287)) (node (lf 128107132035269) (lf 141298250317844) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 15838576660) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 101716168335525) (lf 8855364992568851546158) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 17248878696) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194641) (lf 9076861025044543668262) (lf 7584194641) (lf 7584194641)) (lf 774698309201002512)))) (node (node (node (node (lf 172041) (lf 6420169582758764707864) (lf 172041) (lf 172041)) (node (lf 1433647) (lf 1116988373556199470) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1157540566511796298) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 135253487173706) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 7896044216647034552344) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 109959619510344) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1107970178647539720) (lf 1777753) (lf 1777753)) (lf 2105473)) (node (node (lf 972878685320454294) (lf 7379481342685233922078) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1630403) (lf 141300532297736) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 107761669537806) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 270367) (lf 8855220876281263800364) (lf 270367) (lf 270367)) (node (lf 129207314800843) (lf 1157540563022135318) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110232232) (lf 90170020102166) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3277175))) (node (node (node (lf 1677860873) (lf 9150296712871999160344) (lf 1677860873) (lf 1677860873)) (node (lf 7583703057) (lf 954863185017077814) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 1157560360003092588) (lf 133605361377491) (lf 133605361377491)) (lf 69826975031351)) (node (node (lf 9346855575561) (lf 8855364980474223640600) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124085) (lf 8043744299713359953998) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 14093533192) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 102814874558603) (lf 927828393113272350) (lf 102814874558603) (lf 102814874558603)) (node (lf 1468220762757857351) (lf 1157516373094875148) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056863) (lf 1044917583901540372) (lf 1056863) (lf 1056863)) (lf 3195211)) (node (node (lf 12081004709) (lf 1080958477025542188) (lf 12081004709) (lf 12081004709)) (node (lf 100344827939109294114897932) (lf 1157560354500165658) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 7231862351899992031258) (lf 68727060930637) (lf 68727060930637)) (lf 3441021))) (node (node (node (lf 1946296333) (lf 756688308603781144) (lf 1946296333) (lf 1946296333)) (node (lf 11363716799950966136868) (lf 918836586887086138) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 121510330785989) (lf 738668406630367240) (lf 121510330785989) (lf 121510330785989)) (lf 113643749955257345633878072)) (node (node (lf 14161240211) (lf 7379454319987958022172) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 116556689277012) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 882782497342128140) (lf 122610245066955) (lf 122610245066955)) (lf 3424537)) (node (node (lf 51129237020685) (lf 783718702595293224) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489704943750) (lf 17248141326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 11140382740) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3318163)) (node (node (lf 127005875298439) (lf 7822320302841473335342) (lf 127005875298439) (lf 127005875298439)) (node (lf 8117504253868195217548) (lf 1157536166049300518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957301805228) (lf 7305793448880598712356) (lf 131957301805228) (lf 131957301805228)) (lf 136352529088632))) (node (node (node (lf 918828891648401546) (lf 7379508360984463310872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292311) (lf 8855365006862502707272) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 111055640625160) (lf 65426780905495) (lf 65426780905495)) (lf 138004951548090)) (node (node (lf 118208171532435) (lf 8855401011470265925660) (lf 118208171532435) (lf 118208171532435)) (node (lf 860289795624386718) (lf 136347898577016) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8389369947) (lf 127552744914956) (lf 8389369947) (lf 8389369947)) (lf 3227943)) (node (node (lf 34636696838159) (lf 900812292907139112) (lf 34636696838159) (lf 34636696838159)) (node (lf 1044953874766045382) (lf 2105364) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 909834881834975252) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 101166412513444) (lf 8043735274921919152174) (lf 101166412513444) (lf 101166412513444)) (node (lf 999913480378728646) (lf 17249026170) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663525072) (lf 127556503011396) (lf 140753663525072) (lf 140753663525072)) (lf 7896026197850478526480)))) (node (node (node (node (lf 303117) (lf 6346391613663047041048) (lf 303117) (lf 303117)) (node (lf 104465350049934) (lf 8855364995867386429492) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027399313) (lf 1157560357721391178) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 135254024044626) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113811198697611) (lf 7822320290746845429784) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416524441) (lf 954875279644983372) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 909817289648668680) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 50029859676187) (lf 783713205037154334) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 141303082745864) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 134149948997646) (lf 8523604055) (lf 8523604055)) (lf 3473729)) (node (node (lf 1319071) (lf 7527109346167288709164) (lf 1319071) (lf 1319071)) (node (lf 8634004080183119200394) (lf 1157559254720086038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893035) (lf 107762206408726) (lf 893035) (lf 893035)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 6420223625954293252120) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550840467) (lf 8855419040162426601526) (lf 12550840467) (lf 12550840467)) (node (lf 8929188018558074372242) (lf 1157562559697469558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1684415537855774774)) (node (node (lf 82208726765350394861289480) (lf 7896161310237346398232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094074925) (lf 963883578411368526) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905947) (lf 16509747208) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 120407194820755) (lf 1080950780309930014) (lf 120407194820755) (lf 120407194820755)) (node (lf 118211393167559) (lf 1157536164304470028) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 882790193923571732) (lf 1056857) (lf 1056857)) (lf 3391821)) (node (node (lf 161631296618535) (lf 8043591159733843034158) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849541) (lf 882795697723179044) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 108861986488346) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3383707))) (node (node (node (lf 42334217707533) (lf 6715398552731947221016) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058213) (lf 927843786141843514) (lf 12685058213) (lf 12685058213)) (node (lf 9003002018649834406084) (lf 891790796242665480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302006923448)) (node (node (lf 46732801155093) (lf 774704906136551452) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 1080981566769725526) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 1107962482066096140) (lf 138003407855819) (lf 138003407855819)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 7896026211044618059816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874311) (lf 1157559254183215118) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1098969576328445972) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 1035927981128999046) (lf 7600977388355065577518) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214727) (lf 1157559255793827878) (lf 5302214727) (lf 5302214727)) (node (lf 8523751471) (lf 108862791794726) (lf 8523751471) (lf 8523751471)) (lf 7600743184681767469072))) (node (node (node (lf 25840603766799) (lf 6863008534118911098904) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388695) (lf 8043744296414825070664) (lf 16577388695) (lf 16577388695)) (node (lf 119311441649815) (lf 134148203380744) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084845)) (node (node (lf 7896026205551489900690) (lf 1080949680798302236) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 96718788214909369626001440) (lf 141303082745889) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 137448349712396) (lf 6241820701) (lf 6241820701)) (lf 3408169)) (node (node (lf 86441664369572614550798358) (lf 9150512894450206359592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 58829979639883) (lf 111061479538708) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 909835981346619412) (lf 66527500509225) (lf 66527500509225)) (lf 3309935)) (node (node (lf 1417261) (lf 954858786970566702) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 1157552660737228868) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 137452107808836) (lf 16846332147) (lf 16846332147)) (lf 9150485859658302554128))))) (node (node (node (node (node (lf 1204359) (lf 9150666003643397701648) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9150566940944269787182) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 1157536168196784198) (lf 7583965257) (lf 7583965257)) (node (lf 2023667) (lf 134153707094086) (lf 2023667) (lf 2023667))) (node (node (lf 1216014783430770703) (lf 7896026202248525037592) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639543) (lf 9150566955237920948296) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1044917583901540360) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792886373586534460)) (node (node (lf 48929945346057) (lf 6641584558137745408030) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548473) (lf 17247141896) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 882783596853755918) (lf 14832853197) (lf 14832853197)) (lf 3440941)) (node (node (lf 105014031999119) (lf 9150666016837537234984) (lf 105014031999119) (lf 105014031999119)) (node (lf 1486246157188972619) (lf 141303619682324) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789404841) (lf 1126035154961088532) (lf 132506789404841) (lf 132506789404841)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 7379409281792660979736) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 9150485880549023481910) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 1157560358258262098) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 8560199086184591867974) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 6420178585566483398790) (lf 900803496679899160) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11585104751533025091610) (lf 981896877409255500) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 909818389160312840) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 1270064576834289691) (lf 7600959365160463040542) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 954875284611965122) (lf 88520081440780) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 8560199055398266290190) (lf 14967070927) (lf 14967070927)) (lf 3211591)) (node (node (lf 29140078370853) (lf 918828890439909420) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710789) (lf 1157532866709061658) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255266891) (lf 129752439291926) (lf 8255266891) (lf 8255266891)) (lf 3195259))) (node (node (node (lf 10403029131) (lf 7527028270378879615000) (lf 10403029131) (lf 10403029131)) (node (lf 133053390700724) (lf 1116992771602710582) (lf 133053390700724) (lf 133053390700724)) (node (lf 46734814781461) (lf 9395339272) (lf 46734814781461) (lf 46734814781461)) (lf 1117028513516011702)) (node (node (lf 936836693155233932) (lf 9150666008041444212760) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107741) (lf 9150666037728258162766) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 1107996566926999560) (lf 67626072629275) (lf 67626072629275)) (lf 3490065)) (node (node (lf 8043492070650799079562) (lf 7379481348182792060968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007083520135) (lf 1157559254048997388) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 11006148628) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 127005338443943) (lf 819750798149206062) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886871693) (lf 1157559255659610148) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314162220) (lf 9002893898167406329882) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 878301993096364056))) (node (node (node (lf 112711552835723) (lf 7822203197156533583896) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 981886981804605498) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 82464848642056) (lf 48934106587159) (lf 48934106587159)) (lf 68727731871803)) (node (node (lf 47832447049751) (lf 819740902544556060) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 1080983765658763354) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7305649320498383061004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 8855274917277769089064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912455614661) (lf 84671052595220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 13556596756) (lf 16577798375) (lf 16577798375)) (lf 3195235)) (node (node (lf 57727112224777) (lf 7822347324439237607470) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 13557309514) (lf 6375989263) (lf 6375989263)) (node (lf 1648379043382935598) (lf 7305793449980110340134) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1597587) (lf 79173293932560) (lf 1597587) (lf 1597587)) (node (lf 129754989961380) (lf 1080959576402952238) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027448521) (lf 1157559257941311558) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 127556905664586) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 819738703521300504) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639157) (lf 1080973870188331080) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 882790193923571720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523833439)) (node (node (lf 101165808427158) (lf 7895963155152276619294) (lf 101165808427158) (lf 101165808427158)) (node (lf 2105505) (lf 1318920) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 1098956382188765198) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 1116985075021316136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314784459) (lf 1157516373765963798) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835670185) (lf 7453178242589612261398) (lf 136904835670185) (lf 136904835670185)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 7895918115857467949080) (lf 13355901063) (lf 13355901063)) (node (lf 7583703085) (lf 8855364996966898057270) (lf 7583703085) (lf 7583703085)) (node (lf 118211795902611) (lf 1157560359734657128) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511255) (lf 9224317901636362715206) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842271574581174406) (lf 7822347312344609701912) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16845856923) (lf 1117004866096398412) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 13153894408) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 120407194837147) (lf 918821193724297246) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561924366530) (lf 1157509776025010188) (lf 116561924366530) (lf 116561924366530)) (node (lf 14966972575) (lf 738672804676943892) (lf 14966972575) (lf 14966972575)) (lf 3424585)) (node (node (lf 98967590600869) (lf 981879285088993324) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535388872717) (lf 1157552657918656538) (lf 44535388872717) (lf 44535388872717)) (node (lf 137454793089226) (lf 8560199059796312801302) (lf 137454793089226) (lf 137454793089226)) (lf 3375485))) (node (node (node (lf 13624369291) (lf 8043537104443686584344) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 900822188377571386) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 1107962482066030600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66528440393833)) (node (node (lf 1237139) (lf 1116976278928293912) (lf 1237139) (lf 1237139)) (node (lf 12685058221) (lf 113258154393678) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 738667307118788620) (lf 121510733439131) (lf 121510733439131)) (lf 3277079)) (node (node (lf 8043618172539877081226) (lf 8855220874082240544808) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7896134315035445444742) (lf 1157507577135939598) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 1098968476816801812) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 100617059360903) (lf 837765196524503086) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793800333) (lf 11141390374) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957302050988) (lf 107763145932836) (lf 131957302050988) (lf 131957302050988)) (lf 112163273293900))) (node (node (node (lf 112711552966797) (lf 783709906368053272) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437260579666835849238) (lf 8855355999663247949896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 47834326425623) (lf 163848) (lf 47834326425623) (lf 47834326425623)) (lf 13946306040904549089338)) (node (node (lf 1252047979033116695) (lf 918820094212669468) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292335) (lf 1117024657305698416) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 52228882915351) (lf 7896107275837910876200) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107668906181) (lf 91270269943828) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 16375513108) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 128104447402149) (lf 9150512897748741242926) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813078204559) (lf 17248911468) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 108864805060676) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7895990169053459496976)))) (node (node (node (node (lf 303113) (lf 7379400274593406222360) (lf 303113) (lf 303113)) (node (lf 3288719399) (lf 95665968349230) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 1157552661139882058) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 137452510462026) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198713999) (lf 837753102030815256) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 8855365009061525962828) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 747687700647411720) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 118759605141657) (lf 7600842271570151194654) (lf 118759605141657) (lf 118759605141657)) (node (lf 1663171) (lf 141300800765960) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 115458251046926) (lf 8523604059) (lf 8523604059)) (lf 3375425)) (node (node (lf 270365) (lf 783720901484331052) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 1044923634303172630) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129196200) (lf 9224110709665224228886) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309943))) (node (node (node (lf 2751602697) (lf 711652312329994264) (lf 2751602697) (lf 2751602697)) (node (lf 12550856885) (lf 8855401025763917086774) (lf 12550856885) (lf 12550856885)) (node (lf 133605092909203) (lf 1157562559026380908) (lf 133605092909203) (lf 133605092909203)) (lf 1684415537923154006)) (node (node (lf 26939175854089) (lf 9150512885654113337368) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124077) (lf 8855401038958056620110) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 15570108424) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 120407060603019) (lf 8855419026968287068190) (lf 120407060603019) (lf 120407060603019)) (node (lf 179225630408775) (lf 17248124940) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 1125982378402168852) (lf 761945) (lf 761945)) (lf 3244363)) (node (node (lf 1368103) (lf 1116987273910353964) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1157562553523453978) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 7748371185964799000602) (lf 68727060930605) (lf 68727060930605)) (lf 3473789))) (node (node (node (lf 5167521805) (lf 756688308737998872) (lf 5167521805) (lf 5167521805)) (node (lf 11363716799950764670996) (lf 918836587021303866) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704470319301) (lf 747675606019325960) (lf 134704470319301) (lf 134704470319301)) (lf 136905775554793)) (node (node (lf 1728659) (lf 756690507761254428) (lf 1728659) (lf 1728659)) (node (lf 4228341815) (lf 8855419057754612645974) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 1044912086343385100) (lf 138003676356819) (lf 138003676356819)) (lf 3490073)) (node (node (lf 85835946946058649289785356) (lf 7379508369780556333096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646665) (lf 1157533965415399438) (lf 1646665) (lf 1646665)) (node (lf 2900074) (lf 882796790993436692) (lf 2900074) (lf 2900074)) (lf 3375457)) (node (node (lf 819750800968704134) (lf 8855337970971087274030) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8707854109071898132620) (lf 1157540564095877158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751531) (lf 7748515306650433257508) (lf 8523751531) (lf 8523751531)) (lf 13087260796))) (node (node (node (lf 918828892453707914) (lf 7600869289869380583448) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577454263) (lf 9150512912042392404040) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151174) (lf 115454224007176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 138004951417018)) (node (node (lf 118209782210711) (lf 8855419025868775440412) (lf 118209782210711) (lf 118209782210711)) (node (lf 516145) (lf 2105377) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 129751768203276) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 52228882882575) (lf 918826691416653864) (lf 52228882882575) (lf 52228882882575)) (node (lf 1044953874766045380) (lf 107762944606228) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642313) (lf 945863679390810132) (lf 66528037642313) (lf 66528037642313)) (lf 3178861)) (node (node (lf 1044936279962468516) (lf 8855392014166615818286) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8191291231262545068174) (lf 1157533969039278148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663492304) (lf 129755526299716) (lf 140753663492304) (lf 140753663492304)) (lf 9150404794865009737744)))) (node (node (node (node (lf 565261) (lf 6420178589958019465240) (lf 565261) (lf 565261)) (node (lf 12752117926) (lf 8855419039062914973748) (lf 12752117926) (lf 12752117926)) (node (lf 16174948497) (lf 1157562556744679498) (lf 16174948497) (lf 16174948497)) (node (lf 136905641320629) (lf 137453047332946) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 96217938911367) (lf 7896107267041817853976) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622825) (lf 8855401037858544992332) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 945846087204503560) (lf 8120901705) (lf 8120901705)) (lf 2105593)) (node (node (lf 50031738724379) (lf 7896026205547059920926) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704851525) (lf 141303619682312) (lf 5704851525) (lf 5704851525)) (node (lf 8523604047) (lf 135249460641806) (lf 8523604047) (lf 8523604047)) (lf 3506497)) (node (node (lf 1319069) (lf 837764097147093036) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 1157560354231730198) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255283307) (lf 108861718052886) (lf 8255283307) (lf 8255283307)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 6641584554839210524696) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308986037) (lf 981884782781349942) (lf 16308986037) (lf 16308986037)) (node (lf 8929206032956583854226) (lf 639588113840177160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 135805995245751)) (node (node (lf 82209907429036952849072140) (lf 8043744270026546003992) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 8855419053356566134862) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 16778215432) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 102815008776331) (lf 1080950780444147742) (lf 102815008776331) (lf 102815008776331)) (node (lf 127007486189767) (lf 945844441829752844) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 1044919782924828692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357)) (node (node (lf 161631833489447) (lf 810743598894448686) (lf 161631833489447) (lf 161631833489447)) (node (lf 130305886871749) (lf 1157532867380150308) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788193594314407980) (lf 127553684439066) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 6862972505321892069400) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443220149) (lf 927843786276061242) (lf 16443220149) (lf 16443220149)) (node (lf 990910679573217476) (lf 909805195020582920) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445854496202495295672)) (node (node (lf 1237015) (lf 774704906270769180) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 1117010363654537302) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 1125976880844013580) (lf 120410684874907) (lf 120410684874907)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 8855256902879259574312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259986953) (lf 1157560353694859278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1107976775717404692) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 1035927981531652230) (lf 8043699246124900122670) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435743043599) (lf 1157560355305472038) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583948847) (lf 111061815083046) (lf 7583948847) (lf 7583948847)) (lf 684626316653428752))) (node (node (node (lf 43432789811215) (lf 7379517368183718068248) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 8855401035659521736776) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 135247849226248) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293)) (node (node (lf 7896026202252887867526) (lf 1080949680932519964) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 141303753916449) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9076680866765797359628) (lf 8389369933) (lf 8389369933)) (lf 3424553)) (node (node (lf 86441664369572614550798350) (lf 8855401018067335692328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12175328519692063703115) (lf 141300800765972) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361844068098120) (lf 1062960569982205972) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342703)) (node (node (lf 59926403915789) (lf 8855401021365870575662) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 1157554859760517188) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 111063962566726) (lf 16443662547) (lf 16443662547)) (lf 900799098767605776))))) (node (node (node (node (node (lf 1597575) (lf 1080943083862753296) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 981880384600621102) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 1157540566243360838) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 135253218738246) (lf 16846315731) (lf 16846315731))) (node (node (lf 96216999387275) (lf 8043600154838469885976) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639541) (lf 981894678251782216) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 1062931982679457800) (lf 135804116164759) (lf 135804116164759)) (lf 8523833463)) (node (node (lf 84628054252200188107210772) (lf 6715371534432717832222) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 141297310679048) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 891790796242714638) (lf 14832853149) (lf 14832853149)) (lf 3457325)) (node (node (lf 122606218043535) (lf 1080956277868068904) (lf 122606218043535) (lf 122606218043535)) (node (lf 120410416455883) (lf 141303753916436) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608430249) (lf 84672461881366) (lf 128108608430249) (lf 128108608430249)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 7526983234382605828120) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 900819989488533558) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 1157562557281550418) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706416484532) (lf 9002920943954426413126) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7600770206283894702214) (lf 900803496814116888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16845873339) (lf 9150666036628746534988) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 1062940778772611080) (lf 14564384921) (lf 14564384921)) (lf 3285391)) (node (node (lf 87421711769747) (lf 9150485867354883948574) (lf 87421711769747) (lf 87421711769747)) (node (lf 954875284611965122) (lf 76974471151628) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 8707908115977032499214) (lf 14967070879) (lf 14967070879)) (lf 3227975)) (node (node (lf 1315079681447624741) (lf 8855364991469339918380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 1157533966220705818) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 134150485868566) (lf 16846266603) (lf 16846266603)) (lf 3219847))) (node (node (node (lf 13624254603) (lf 7600815246673852039192) (lf 13624254603) (lf 13624254603)) (node (lf 133053122248850) (lf 100064014860342) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327135158293) (lf 882782497342062600) (lf 64327135158293) (lf 64327135158293)) (lf 1117028512710705334)) (node (node (lf 114359947894926) (lf 1080947481775046680) (lf 114359947894926) (lf 114359947894926)) (node (lf 12685107381) (lf 1080977168588996686) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 639588114242846732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522833)) (node (node (lf 8043618172539944263826) (lf 7600842277067709333544) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 118211393151111) (lf 1157560353560641548) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 882795691481792532) (lf 1810649) (lf 1810649)) (lf 3293523)) (node (node (lf 100616656707719) (lf 7600896323561772761134) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323589) (lf 1157560355171254308) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 9076680874462378754074) (lf 132507057873101) (lf 132507057873101)) (lf 900827138058944536))) (node (node (node (lf 95118293082253) (lf 7895990173451506008088) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 84664140333064) (lf 48934106488855) (lf 48934106488855)) (lf 69827243499579)) (node (node (lf 1252030385236410391) (lf 837755300919853084) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325111) (lf 1080983765792981082) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 7748371178268217606156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007)) (node (node (lf 990895282853224588) (lf 9150422822457658785832) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119310502125765) (lf 141297579147284) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 14093533204) (lf 15638257863) (lf 15638257863)) (lf 3228003)) (node (node (lf 89464347826477860678582280) (lf 7896134300734210031662) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858300559) (lf 17248632906) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386739964330030) (lf 8560199068592405823526) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 7895963147455695224848)))) (node (node (node (node (lf 106662426919046) (lf 5829873772398985314328) (lf 106662426919046) (lf 106662426919046)) (node (lf 129754989961356) (lf 1080959576537169966) (lf 129754989961356) (lf 129754989961356)) (node (lf 16174948559) (lf 1157560357452955718) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 129755928952906) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431687) (lf 7379535382582227583000) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639145) (lf 1117002667073142856) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1044919782924828680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523833407)) (node (node (lf 118757994471574) (lf 7527046288075924013086) (lf 118757994471574) (lf 118757994471574)) (node (lf 1153025970829459616) (lf 2105352) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1826911) (lf 1107963581577723918) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 92367433465896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410282221707) (lf 17248206870) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621465800) (lf 8559982887014198624278) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211639))) (node (node (node (lf 13356032135) (lf 8043492068447412797464) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 9150512902146787754038) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 1157562558757945448) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 9224434997425697816650) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7600842271574514024582) (lf 7896134288639582126104) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126004373065261210) (lf 1117004866230616140) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 13288128520) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 102814874558611) (lf 918821193858514974) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 738678858970333196) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 747680004065902612) (lf 778333) (lf 778333)) (lf 3457353)) (node (node (lf 11544101029) (lf 981879285223211052) (lf 11544101029) (lf 11544101029)) (node (lf 59928551661581) (lf 1157554856941944858) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9002920917566147346454) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 909811796654784651) (lf 8855193843688383250456) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64324987297813) (lf 900822188511789114) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 1125976880843948040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 113643749955258445950812216)) (node (node (lf 14161207443) (lf 83571340443672) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 981901275455766612) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 747674506507747340) (lf 138003542139083) (lf 138003542139083)) (lf 3293463)) (node (node (lf 1286173) (lf 9150368779262130241576) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1157509776159227918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 1107975676205760532) (lf 2105561) (lf 2105561)) (lf 3359063)) (node (node (lf 127005875364007) (lf 837765196658720814) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 17248337958) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 108862657576996) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 131954482577520))) (node (node (node (lf 774704907479523466) (lf 783709906502271000) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639143) (lf 918844283468480584) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003799) (lf 107756703088648) (lf 65426781003799) (lf 65426781003799)) (lf 138004481663163)) (node (node (lf 87421443301511) (lf 918820094346887196) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292319) (lf 1117024657439916144) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 108861046964236) (lf 6241869909) (lf 6241869909)) (lf 3162407)) (node (node (lf 34636696870927) (lf 9150485872852442087464) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443769540) (lf 141298384551956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 16509747220) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 128105521160359) (lf 927837189072076846) (lf 128105521160359) (lf 128105521160359)) (node (lf 122609439694991) (lf 17248977012) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057856721) (lf 111063828348996) (lf 132507057856721) (lf 132507057856721)) (lf 8855220860888101011472)))) (node (node (node (node (lf 565257) (lf 7600761203478323494936) (lf 565257) (lf 565257)) (node (lf 3154436111) (lf 819754096684089396) (lf 3154436111) (lf 3154436111)) (node (lf 14027432081) (lf 1157554860163170378) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 129756465823826) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 96217938911371) (lf 7527172385566955733016) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 927853681746493516) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 11006148616) (lf 8120901719) (lf 8120901719)) (lf 1056893)) (node (node (lf 1269787) (lf 7895990176750040891422) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 141301337702408) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 127552879132686) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 270361) (lf 783720901618548780) (lf 270361) (lf 270361)) (node (lf 8634058124478226456770) (lf 1157552657650221078) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621220008) (lf 7453232285785140805654) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375481))) (node (node (node (lf 4899086345) (lf 711652312464211992) (lf 4899086345) (lf 4899086345)) (node (lf 12282405011) (lf 9150548930943806783542) (lf 12282405011) (lf 12282405011)) (node (lf 8929206034056162730178) (lf 1157560360539963508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1684415537923153974)) (node (node (lf 44531361898505) (lf 927825094444171288) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124061) (lf 9150548944137946316878) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978123) (lf 15838576648) (lf 67626206978123) (lf 67626206978123)) (lf 3383707)) (node (node (lf 120409073885339) (lf 981871588641816606) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167279687) (lf 882794047046451212) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 738675003700232212) (lf 1056861) (lf 1056861)) (lf 3260747)) (node (node (lf 30239724216359) (lf 94566456721452) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323595) (lf 1157516374705487908) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 9076536759274302636058) (lf 62129722466349) (lf 62129722466349)) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 7379472332187444281368) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 8043708259921224646714) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 9529573384) (lf 134704738771141) (lf 134704738771141)) (lf 136905775456473)) (node (node (lf 29139004497941) (lf 6862963500321660567580) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 9150666042126304673878) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 1062926485121302540) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 85837127537679366701088780) (lf 7379517376979811090472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 1157536164438687758) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 891803990382395412) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 1035927981531660455) (lf 9150485876150976970798) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8707854109071898083468) (lf 1157552658723962918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584178255) (lf 9002893903664964468772) (lf 7584178255) (lf 7584178255)) (lf 5829855753602429288464))) (node (node (node (lf 918828892453732493) (lf 7896017195049270280216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12282290327) (lf 927851482857455688) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748167) (lf 127550328307720) (lf 119311441748167) (lf 119311441748167)) (lf 138004414546106)) (node (node (lf 6715326495144419672198) (lf 981870489130188828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499761) (lf 141300398063649) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 134149814779916) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 52231030431767) (lf 7896134297435675148328) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663051) (lf 141300398063636) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1107993268392067092) (lf 66528037642281) (lf 66528037642281)) (lf 3244399)) (node (node (lf 127555698237606) (lf 9150539919346505515054) (lf 127555698237606) (lf 127555698237606)) (node (lf 999913480378728590) (lf 1157536168062566468) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011597586640) (lf 134153572876356) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 819734305474789392)))) (node (node (node (node (lf 303125) (lf 6641539518842936737816) (lf 303125) (lf 303125)) (node (lf 11745411214) (lf 1080962875072053300) (lf 11745411214) (lf 11745411214)) (node (lf 1728595) (lf 1157552661676752978) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 129757942218856) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124955783) (lf 8043681219631762702360) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622809) (lf 963882478765523020) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 1107975676205760520) (lf 8120901657) (lf 8120901657)) (lf 2105585)) (node (node (lf 50031738740763) (lf 9150404802561591132190) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704884293) (lf 141303753916424) (lf 5704884293) (lf 5704884293)) (node (lf 6375989279) (lf 137448483930126) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 1319065) (lf 7527172396562072010796) (lf 1319065) (lf 1319065)) (node (lf 8634058124478159274122) (lf 1157515274522755098) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 111060741341206) (lf 7315742795) (lf 7315742795)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 6715371531134182948888) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550856851) (lf 9150666024534118629430) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056095482002) (lf 76967156219912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 135805189939383)) (node (node (lf 82209907429036952849072136) (lf 9150548914451132366872) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 9150566958536455831630) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 909834881834975240) (lf 67626072694859) (lf 67626072694859)) (lf 3408145)) (node (node (lf 120409073901723) (lf 86869875327006) (lf 120409073901723) (lf 120409073901723)) (node (lf 113812943986823) (lf 1157540562351046668) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 1098962979258581012) (lf 1827037) (lf 1827037)) (lf 3490125)) (node (node (lf 161631833538599) (lf 7600878309163263246382) (lf 161631833538599) (lf 161631833538599)) (node (lf 112713566560397) (lf 1157536165915082788) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749316948012) (lf 134150754304026) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 878288798956634136))) (node (node (node (lf 95117487743115) (lf 7379481339386699038744) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443154597) (lf 8855392020763685584954) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 1044913185854963720) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2056315)) (node (node (lf 30238650343447) (lf 7600842270470639566876) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341879) (lf 1117010363788755030) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 6051225687487578062860) (lf 138003407855771) (lf 138003407855771)) (lf 3440925)) (node (node (lf 103914386186381) (lf 9150404808059149271080) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259970569) (lf 1157562552718147598) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 1125991174495322132) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 1384489) (lf 8855355985369596788782) (lf 1384489) (lf 1384489)) (node (lf 5302214671) (lf 1157562554328760358) (lf 5302214671) (lf 5302214671)) (node (lf 7181295663) (lf 127554489745446) (lf 7181295663) (lf 7181295663)) (lf 702640715162943504))) (node (node (node (lf 43433863553039) (lf 7527091320773662916632) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 9150548940839411433544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 693636807732150280) (lf 135804653068499) (lf 135804653068499)) (lf 68727732019261)) (node (node (lf 7896026205551489900678) (lf 1116978477951549468) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564857) (lf 141304022384673) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 738668406630416398) (lf 6241755165) (lf 6241755165)) (lf 3522857)) (node (node (lf 86441664369572614550765582) (lf 9150548923247225389096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360290627659) (lf 141301337702420) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098088) (lf 1107996566926999572) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408241)) (node (node (lf 11068316686594672459788) (lf 9150548926545760272430) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448841) (lf 1157559257807093828) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 115462009143366) (lf 2007283) (lf 2007283)) (lf 918813497277120528))))) (node (node (node (node (node (lf 1204363) (lf 1116971880747565072) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 981880384734838830) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965201) (lf 1157552660871446598) (lf 7583965201) (lf 7583965201)) (node (lf 2056435) (lf 137452242026566) (lf 2056435) (lf 2056435))) (node (node (lf 113809185431691) (lf 9150404799263056248856) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639529) (lf 981894678385999944) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1107967979624251400) (lf 122609976533143) (lf 122609976533143)) (lf 69827243728991)) (node (node (lf 84628054252200188107210760) (lf 6862945487022662680606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 141298250317832) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 909805195020632078) (lf 14832804045) (lf 14832804045)) (lf 3506477)) (node (node (lf 7010483411371519295630) (lf 1080956278002286632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 129206509478091) (lf 141304022384660) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803273) (lf 7231817313704694988822) (lf 136905372803273) (lf 136905372803273)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 7600770210677578252312) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 918834387998048310) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 1157554862176436328) (lf 185823505596499) (lf 185823505596499)) (node (lf 136355885252788) (lf 9076707920249398837318) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 7600842263877932630150) (lf 7600977376260437671960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819325083) (lf 1080976069077368908) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 1098969576328445960) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 87421711769739) (lf 8043699237328807100446) (lf 87421711769739) (lf 87421711769739)) (node (lf 112163609419970) (lf 141296639574028) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967038159) (lf 9224416950041839468558) (lf 14967038159) (lf 14967038159)) (lf 3293511)) (node (node (lf 99517413531813) (lf 927836089694666796) (lf 99517413531813) (lf 99517413531813)) (node (lf 59929625469003) (lf 1157536165243994138) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 135249997512726) (lf 15906726091) (lf 15906726091)) (lf 3244411))) (node (node (node (lf 10403045515) (lf 7822176175558769311768) (lf 10403045515) (lf 10403045515)) (node (lf 133053390684306) (lf 8043681238323460374586) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327135043605) (lf 1044912086343319560) (lf 64327135043605) (lf 64327135043605)) (lf 1112522164304265398)) (node (node (lf 114359947894924) (lf 1080947481909264408) (lf 114359947894924) (lf 114359947894924)) (node (lf 12685107373) (lf 1080977168723214414) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 675616911396077580) (lf 121510733439179) (lf 121510733439179)) (lf 3211543)) (node (node (lf 8043618172539944263818) (lf 7895990182247599030312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127008023044231) (lf 1157562552583929868) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810641) (lf 891802890870751252) (lf 1810641) (lf 1810641)) (lf 3342675)) (node (node (lf 127005875314855) (lf 8043618181331607306286) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 1125990077601628196) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 7748524308352129875994) (lf 132507057873069) (lf 132507057873069)) (lf 963877532842246168))) (node (node (node (lf 112710479126669) (lf 8043564126041450856472) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161687) (lf 1080966173472718906) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641470487) (lf 90162369560584) (lf 52232641470487) (lf 52232641470487)) (lf 13946306041455445885018)) (node (node (lf 1252047977422454807) (lf 837755301054070812) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325103) (lf 1117012562677792858) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 7231871351402665394188) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490079)) (node (node (lf 1302559) (lf 7600959370658021179432) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 90170758299668) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 15570108436) (lf 15638257831) (lf 15638257831)) (lf 3260771)) (node (node (lf 89464347826477860678565896) (lf 8043708253324154880046) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858267791) (lf 17248698450) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194665) (lf 9002920926362240368678) (lf 7584194665) (lf 7584194665)) (lf 8855193839290336739344)))) (node (node (node (node (lf 106505) (lf 6198808653873847435288) (lf 106505) (lf 106505)) (node (lf 1062952877763625100) (lf 1116988373421981742) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448465) (lf 1157562556476244038) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 134153975529546) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 7600896311467144855576) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 1117002667207360584) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 1098962979258581000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 115457138711704186634616894)) (node (node (lf 972878685320454294) (lf 774706005782396958) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1614019) (lf 141300398063624) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 84671925010446) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 8191210140627843072142) (lf 7600842279266732589100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 129206375243915) (lf 1157533965952270358) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465768) (lf 9002704744784033169430) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3252619))) (node (node (node (lf 891803995751956615) (lf 8855148807692109463576) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7583703081) (lf 927841587252805686) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 1157559260491448428) (lf 120410819158163) (lf 120410819158163)) (lf 66528440148023)) (node (node (lf 1187857) (lf 8043708241229526974488) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 112158642765900) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 13556596744) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 120407060603027) (lf 8855364983772758523934) (lf 120407060603027) (lf 120407060603027)) (node (lf 47834058006599) (lf 1157515273583230988) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 10066509844) (lf 778321) (lf 778321)) (lf 3539273)) (node (node (lf 12080971941) (lf 9150666019036560490540) (lf 12080971941) (lf 12080971941)) (node (lf 100344237589254090412032012) (lf 1157559254988521498) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 9076707893861119770646) (lf 68727060930667) (lf 68727060930667)) (lf 3416479))) (node (node (node (lf 1155085) (lf 9150341748868272947224) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608667668) (lf 8855355991966666555450) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119311307530437) (lf 78066667864072) (lf 119311307530437) (lf 119311307530437)) (lf 113643749955258445145505848)) (node (node (lf 1269907) (lf 711654511487467548) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1080980467258097748) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 9395404812) (lf 121510733373595) (lf 121510733373595)) (lf 3408153)) (node (node (lf 15944730714125) (lf 783718702461075496) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466154191170060422) (lf 1157516373229092878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105553) (lf 1125990074983677972) (lf 2105553) (lf 2105553)) (lf 3359067)) (node (node (lf 127005338427527) (lf 7600959373956556062766) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854109071898132676) (lf 1157533967026012198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833036972) (lf 111061680865316) (lf 130307833036972) (lf 130307833036972)) (lf 131954482593904))) (node (node (node (lf 918820095555379338) (lf 6715425574329711493144) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819292327) (lf 918844283602698312) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907479) (lf 108856348934152) (lf 65427317907479) (lf 65427317907479)) (lf 138004951548122)) (node (node (lf 118209782161559) (lf 927827293601644572) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 131949852065904) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 115458116829196) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 52228882915343) (lf 900812292772921384) (lf 52228882915343) (lf 52228882915343)) (node (lf 972891882211819716) (lf 1318932) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108013067185733798) (lf 16778215444) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211625)) (node (node (lf 128105521160357) (lf 927837189206294574) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609439662223) (lf 17248993398) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663525096) (lf 115461874925636) (lf 140753663525096) (lf 140753663525096)) (lf 783705508455759888)))) (node (node (node (node (lf 172045) (lf 6198817661073102192664) (lf 172045) (lf 172045)) (node (lf 4228243471) (lf 918833288486420532) (lf 4228243471) (lf 4228243471)) (node (lf 16174948553) (lf 1157559258209747018) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 134154512400466) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113810124955787) (lf 7600959361861928157208) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622837) (lf 927853681880711244) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 882795691481792520) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 32437673631771) (lf 8855220868584682405918) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 141302814277640) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 129751902421006) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 270353) (lf 819749698637578284) (lf 270353) (lf 270353)) (node (lf 8043708269824413548682) (lf 1157554856673509398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 8707610882799672016918) (lf 1925227) (lf 1925227)) (lf 3408249))) (node (node (node (lf 2751668233) (lf 6346436649659320827928) (lf 2751668233) (lf 2751668233)) (node (lf 16308953269) (lf 963870384271835190) (lf 16308953269) (lf 16308953269)) (node (lf 8043744303020015894674) (lf 1157562559563251828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1684412239320891446)) (node (node (lf 44531361882121) (lf 927825094578389016) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107771) (lf 963883578277150798) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905995) (lf 16375513096) (lf 52232909905995) (lf 52232909905995)) (lf 3211535)) (node (node (lf 102815008776339) (lf 9150666011339979096094) (lf 102815008776339) (lf 102815008776339)) (node (lf 179226167328839) (lf 1157532865769537548) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 10334978068) (lf 729169) (lf 729169)) (lf 3293515)) (node (node (lf 1324087980348211239) (lf 7600869301964008489006) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912724082829) (lf 17248321572) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 107762474844186) (lf 68726792233005) (lf 68726792233005)) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 6641611576436974796824) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622757) (lf 8855364999165921312826) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206597) (lf 882783596853706760) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812229816)) (node (node (lf 46731190542357) (lf 7527046286976412385308) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 1080981566635507798) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1098955282677137420) (lf 138003676356811) (lf 138003676356811)) (lf 3277083)) (node (node (lf 85837127663781805736280084) (lf 7600878305864728363048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 1157552657113350158) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 909818389160312852) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 1035923583082487942) (lf 900815591442022446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 1157554857747251238) (lf 1695823) (lf 1695823)) (node (lf 8523751503) (lf 107763280150566) (lf 8523751503) (lf 8523751503)) (lf 6420151563962208682000))) (node (node (node (lf 1171471) (lf 810731504266543128) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 9150539933640156676168) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 129749619998728) (lf 135804250415303) (lf 135804250415303)) (lf 1130536563082215610)) (node (node (lf 7895918115861830975622) (lf 9150666010240467468316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1056829) (lf 141300800765985) (lf 1056829) (lf 1056829)) (node (lf 8389369941) (lf 135249326424076) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 86441664234464075638292494) (lf 8855364989270316662824) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 50033081294923) (lf 141300532297748) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 1126007667169984532) (lf 62129453998121) (lf 62129453998121)) (lf 3285391)) (node (node (lf 127555698237604) (lf 954858786836348974) (lf 127555698237604) (lf 127555698237604)) (node (lf 999913480378695822) (lf 1157540566109143108) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577896691) (lf 135253084520516) (lf 16577896691) (lf 16577896691)) (lf 7600959357463881646096)))) (node (node (node (node (lf 565269) (lf 6715326495137909162008) (lf 565269) (lf 565269)) (node (lf 12752117902) (lf 98964503232564) (lf 12752117902) (lf 12752117902)) (node (lf 50033618231379) (lf 1157554860700041298) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498580) (lf 135255768875116) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 113811198697607) (lf 8855337958876459368472) (lf 113811198697607) (lf 113811198697607)) (node (lf 1531963) (lf 8855419052257054507084) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 11140382728) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 1270046982769180699) (lf 819742002056183838) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1459212463857270853) (lf 141304022384648) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 8560181040999756775438) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 1319057) (lf 7600977387255553949740) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1157516374034399258) (lf 1679437) (lf 1679437)) (node (lf 1007723) (lf 115458787917846) (lf 1007723) (lf 1007723)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 6862945483724127797272) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308986003) (lf 1080963974449463350) (lf 16308986003) (lf 16308986003)) (node (lf 1744981) (lf 675616911396012040) (lf 1744981) (lf 1744981)) (lf 1117028513516142806)) (node (node (lf 82209907429036952849055752) (lf 963853891597418520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 981897976786665550) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 945863679390810120) (lf 50033349713947) (lf 50033349713947)) (lf 3440913)) (node (node (lf 120409073868939) (lf 8855211866882985787432) (lf 120409073868939) (lf 120409073868939)) (node (lf 127008023060679) (lf 1157552656979132428) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 1107970178647539732) (lf 1827033) (lf 1827033)) (lf 3195219)) (node (node (lf 100617059377319) (lf 7896026214343152943150) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629963) (lf 1157552658589745188) (lf 130306960629963) (lf 130306960629963)) (node (lf 110016824881924623630434348) (lf 135250265948186) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 878294296514854936))) (node (node (node (lf 112709673787531) (lf 7527055291976643887128) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 8855401027962940342330) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 1098956382188716040) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827377979483)) (node (node (lf 47830836387863) (lf 8855220867485170778140) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 117656200904790) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 7748326142271943819276) (lf 138003407790235) (lf 138003407790235)) (lf 3473693)) (node (node (lf 121506572230797) (lf 819747499614322728) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874249) (lf 141297310679060) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 13153894420) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 57727112241189) (lf 918829989817319470) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 17248583748) (lf 6375989319) (lf 6375989319)) (node (lf 8523472943) (lf 129753513033766) (lf 8523472943) (lf 8523472943)) (lf 6198817656675055681552))) (node (node (node (lf 43433863667727) (lf 7600878297068635340824) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 963880279742267464) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 10066509832) (lf 122609976631447) (lf 122609976631447)) (lf 114852675792889672658419772)) (node (node (lf 7896026205551422750854) (lf 85770363699228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564833) (lf 141296639508488) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 747675606019375118) (lf 8389369885) (lf 8389369885)) (lf 3375405)) (node (node (lf 87421577519247) (lf 963862687690440744) (lf 87421577519247) (lf 87421577519247)) (node (lf 1486246156383649867) (lf 141302814277652) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621357445551554600) (lf 1126010965704917012) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3441009)) (node (node (lf 11068532865974057410596) (lf 963865986225324078) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7583965261) (lf 1157560357318737988) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 127556637229126) (lf 16846348531) (lf 16846348531)) (lf 8855364976076177129488))))))
set_option maxRecDepth 524288 in
private def p28699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a40db8ee504ca098c0a680b5015e0054775853502b61ad436d86df0e9a1aac35787150e763b6434c847303721bb4378869f0d461dcc35c808307c60de42e1853288e700cc0b486670d3214e42988033006205a40db8269016a02bc0088015001e004c1f18e610d3e1dcc2df853308e63b24073447387b612fc2394e618dda06e21f1c377075d0a860cb80b3006600c40b481b7015e0a841f1866781061ae435186f103710a86132814d00220054007801303721bbc35086d502460ad429a86b50e1e0a842cd85a30a6714cc0368ee300dd14ce0228d6287c700cc0b483e3056a39821a4c31106910f8e01981691cc2003c0088197016600cc01881b70a6a1ad43a6870f04c60994775826905420f8c1f081b90dde1bcc35086a50e7e1e8c365866701ce1a4c17c87150d561b6c0ad853309f23b2a730ce61024514d636c87130a693bae34a84ff05f2056c38a8ee98f5e1b6a773c2f90f021e0c38c4ee5857e07f438087050d561abc38a86df0a6b14d476c4ee39dc6081c1e18dce9dc738341de8df29dc3048c36b86a50e6a0e0a76fc0e50d961a9437981ba9dbb1ebc3be47a78f1e1e9a76dcedb00dd145e18783670691119628b83db08ca14ec3aa86ab0e720ebc2e04e619cc21b5276dc39f0b813b66131826505f13b5e30185609dab092430186071b053b4e3d087729da309741214ecf9d0a06e2766c7630aa53b2e21284729d931b2c35286f303713b1e384870b0d561ab438a86dd05f214d629a815a836f06dc0728ec58de61ddc3654ec38d3a2b2c2ec8ac49d8308545a84ebf8a92150c185830102721394066818a9d7b1a745098a0d0b6227824b2c5490a86034c06784e492c70c0410d49618d3a1a6c4b289610ae6258a75dc0d300193abe75783328e8f1d4439346a98dee109c35487468dd71bac3764a778d3615342a4860b08be111c53b4eb98d3a0e0c1be859d073e17245f54ea98d3a1a6c7544eb78d521bda75ac6f7066e1ca635487289d67120c01580fe9d631a7434d858d0b1e0d4c0ee833303723abe39387510de93ab61a98355064e2ffa755c69d0d3615dc2bc8a3c9d3f3a7c19b4ea98aee15e456a4ea7819a0032752c4691d470cdc750c4271d3f1c8c74ec7a50e7d1d0e3c787328d4f1a9c3a186070cdd3a6e0108bfe9d3316642a94e9788ba28c2726c021176d1d0e3a185490a86393427183130d4e38de30385608e8739343a18be68ecf0c4c1de832a8e871a9c2ab85490a8639342718e3717da12cc74b8e350aa61d9c3528743084a11145b84e978d3a3a562e483c307762f7c00d8b328243053c09045d58baa154a749c461084d1d163a887449d1f3a3c2a94e918aa61094747c7671d1b1ddc3a14e8b88ba0ca2744cbf7002a2c52743c3670b193a162a986ef0f4a1d8a741c2150379393635384d91c993a061ec8c0c885f10bc0064e7f8752398a73ec69d0d36153c2a6856506de165273dc7670aa51bae3d086ea9cf316747314e779c861cca732c39f1cc53936259869d1cca17247268e758b422f92726c39f09663932739c575182539be3188a109c9b39347374e718c5e2b22737c73307022f92732c0d3062a38d473287650d461ccc5f28beb07020e0c1d483dd07b22ccc5a88be11cdb010472f4e6b8d3609743104e579cae0e0a734c55307b21da439b838293231a744c989908e6f1d4439b4e6787460e02732ce350aa5398e72b83809cc31a8437781b89cbf009c00649838d3a1a6c4c589830bb2253272bce4d0e651a9e2ad85a50b521a9c3398beb17ca15242a184e30b2e15742aa8e570eca1a8c39984b307020e0c1cf83a307ae0f741ec8bdf16a22f84013832b08520d4272ece530e61393e34d84810c7d38e6069824893271a742da85b7141526464c985b113211a9e2d485a50cda2f943538ba11c72393a72cc69d1402281c2eb83829caf165c2a94e4f8ab6155434d864103660c0410d859717da2fbc5f585530ec61d9435086a30dde1ccc72c8e5716660ea41c0837f1c9e0f640698be11c922e3472dc2690375395e2ad85550d3619045f7855d1cad396634e869b03ba163c5f485e70c9628f40da8a089caf06e40dd821504d22d445c68e51808239060658e3f8046003271cc55b1c6f1a6c310825d14072edc00e8b709373010400646a78b2e15742ad85550466280c5d0869b03660c2418080db04fa18fc230862104c2086c71b86a709022fb45f28be7097e26e271bc69b0c7e11845f2821516a21a9c240802717ce12fc71c46a78d3a1a6c72086a70dea06ec0ee858f035e38da501c55b046608f42cb855d14062e34728843d1c9211845f08e3f0aa60cdc72ac7631ca71e943914e5197422f94727c4bf17cd38fe71f8be09c9b1a8c725c7650aa5391e34d89b713d6183c4f64a038ab61a6c31081b30602086c2a7854314060fc472389b913ce302c1ec8c169c8f150c2a783f10d3a2f845f283d91582176455d4a038b2e15742aa81b306120c04501827d0056391c724c55d0ab6120c21e4e479c722f92722c5b50b6e2b8a71cc5530eca1d9c35186a50e661d0c1c18e3907ae11841a849b98d3626e2721c78f0ec9280e13c8b8c9373280c502860f137139065f08727066e38fe1ec8be49c7b1e943774e3b87b20cda71cc42717cd38de5f481df176d38d62cc8bea9c671a6c3218e3184661882717c56b0c81) (q (ReplayFast.packedGroup 6 0x7c40fb858b04de20c440f828308cd07f6057819702d2036c5b58edb102e208c0a681a700ea20646bb82bf105213e40ad86df0d5e1c140fe44e9801e00440cb80b3006200cc40b803510460b4440e84e903ee162c418828508cf119c41944e98062207400880151abe00c40198817057600d441187bd0cba04540cb8011002a003c6c0832b0ece3b2c1e5841d098213a44164d81815e05340188035104600cc40b865d022a02d40cb8011002a003c6bb806f104a011427e815b0dbe1abc39d83b1075e130c416850109d220cc22986791ad53356008801319aa36046a14bb997762ee41864d8184b21ada66ac011002633546a14b6796ce2da41864cd58362080c35b41cf836e05a408a80db006a00c401980770022003c00981cf19aa0bf45f18d7f102e332c0f48ccc9aff0c1c06d8d7e99ab073c0db816901b600d401880330166065c0088015001e004c5b58ee306023bbc0058d81102e208c7788819057e336c6688ccb199a07ac66a8829065613e40ad86df0d5e1c1410085ad082217d441785b310653bc676f8cdb199a0aa4303826f0485335640c8d77104a20cc2db8cd50b4a173a777c03101b62dac009800f0022065c0198035039e06dc7718cdb199a3bb6154826f0c0e0922085c0db02153b8e0b480db1b02205c7718d8110462cb440e82bb164e20cc34a84ff02b61b8435887b50d02182c309860f105220c42538eeb8b16196a772cb2306193b8e5978b2719962c8c12c830c965f06c46654b2d8596069c5978b2d06193b7e16581a704113b6e06d8d809d3b0aec74e4ed984160f346a24ecb857635dc41484f902b61b74356874b0896184c4194d778822129c1908d771aa52f1e5e38bc906193b260ce87410a9a0c32763c15b04aa1b743cd870a9d4317fc2b04d7f853225ba5b5c11500ee06640c3811516d6046c6bf4903856a09fc14a8299051e240c4828e9d85a63986763824e9bb7159c2b04d8385960c326c0c19d021535fe17f807703120bbc29f85250a561d04433807d115d35de0f5837297c706640c34bcb86420dca5b8c5a50ac12dae17f807703120ba4177853f0a561d0442dc88f00fa216a4b7c909095f12bc0864901920e0a6441046cb8dc20be4358871a8d3f2dac5b6830c8b7f21443b9896e86fb2f2c5e6830c854300b4006426392221dcc40d41cf829a02bc0e78263000e01b403781d1073e00441038e611cf235a2131c1cf02d200c400882630c06181c3048d831b0211b407384271d3a1b1a131c1d10b7e073c0db814d02d200c405780770022098c03e82a104c2039436386a10e620df41c1839f00ea081c5bc42a180220054124829f1dc22de46af8207079a01d2131c0db00620044131826101ca1b1c35086d502460a7c123828b04b21b2c6a84263822a00cc0578011002a0924122829f0cce095c09186d70d4a1cd41508075073e0e042ce82631abd0a8616281a712020b9c35b41cf829a02bc0088015039e001c069806f1d420a820e7c0110d3e12fc6ed81cf03a300440098d42839f05a40a681b7039e01f434f8031015e004400a81d104c2039436386a10e62357c0088b7100ea0e7c1e6837f16f316746b44b718022080c6a8826d0d9709bc35bcb6f16e20c3234fc14d015e004400a85bf0c0e1a7c0228d7e8d3f01bc3038d7f077a35da2dfc1b70022004c34f80450d6e373c2df81b1051609645bc45bf849216fc12246b78022004c36586b68e9b15b42b0469f829a02bc00a801300de1a7c6e583bd1b9d1a7e0a680af00da01bc0db8169022a036c01a8031006601dc008801504061a7c6af83bd0e9a0a2c5bccd5716f62de4137830c8e9b2f8c123469f8492091434f8667034e095c1de8909102e2dcc3a641cf829a02bc00881cf000e034c0378e611d4312fc6b24e61802239841de8d629cc3004400a8d5e97c70ef46ab8d7f16f62de40d782a903d20c320e7c011039e12fc5f18ddb8c0e18246c04be3839e05a40188be304c2039436486a30d720f740414be38022004c6a181d18022091412b8249058a2dbc5b881d11add1dce0ce874d895e04423a0c19d0221073e0e780450ddb00446b146cb9bb62f8c6e78be504da09bc101830c8b7f0b142df46b78d3e35220e7c1b7029a05a406d8033015e073c037469f8492091416385bf84ae35fc5bd8b7903a30aa418641cf873e045403b8011002a357c18783bd001a16fc2ab8d5103a2073c0e482491202199e0cc82e9030d16fe00885bf0b2e358c1ee808306fe1adc3d287308b7f0c3c2df84bf0b86181c3048e1a8b870c3c2b045bf9c6e384a29cc5590ad615a429ac02f001914ce74e86ee8a631d0c3a0447388d63a8419a446785863baa0dbc1b708cb00440078cce87c7020c378878f0d7106de10a81b686f3119c231853a8543358c1de8d5e84cb09a476f41b7829a05a401980af0022005400982a1036e06e437886a30d72020c1bc85990a6506de01981690cce05340578011002a004c0db83dd0a65098e1e68d68836f00cc0db87730d3e39820dbc26305860bdc1508013001e00440cb80b3006600c40b481b71dca09941bb85c084cb13cc009800f0022065c0598033006206dc7728269029a06e41eb8031016a065c0578015001e1bcc35286cb01ce11842328edb000200240228e111bf615a41a84263854213cc009800f0022065c05980330062) (ReplayFast.packedGroup 6 0x540078f2302923c6420583f308960c4c1c28f1a84cb102c06d80af0022005400780130aa209943228cfa9d3b17dc3204645881600040258f1107e616142c583390c89099620580db015e004400a800f0026099467dc0cf1d39099620580310066005400780010086012c78883f30b0a0d9c0ed8cfb04ca339a78ac19716d63b2c66a885b0dbe1a4c15a81530db61aac38a82f905063c4c2c581f7095a09747754f13916601f443446cb82ba0bbc17682e90602107c0cc80db006a00c40598197015e01dc0088015001e004c36587070a56102c78a818909420ce4245855101a23c4a383c70711493c5606d81990312059c0088015001e102c78b84ad0c863c8c78f80031e2a0fda225c44b00dd3c561b2833b03b63c52791c40b0086012c6688f2186ca0fca78fc4a7081602bc0088015001e052478e8f1907e53c76189838500de3c6e1958cd09e330c4419e800c9e2f102c06d80af0022005400780130aa23c4c0018f110b0a162c0ed86431e2a0d9c1fb4f15806200cc00880151aa609946ba4f1188163c441b84f1388163a740008043009633441f983671e230cec0ed81f49d3b0524281806f120d1b2e0cb8b6b10b61b7c40a82811d39057620f819901b600d40188033016601dc0088015001e004c5f1818f0a7e15042a1852b0d960494093812902ba0b341864f0f801a3c3618883709dab16ac2b046438c86155c32248c19daa199433088c082bb065c0ae87bf1076214c422883f001a1a4c03e82d3107220f40e5827d0c06091a0aec15d0d2635fc78688a482bb065c0ae8f0f0da9057603b815c9e1f091c2af8603001a071413e415d861a0574483ccd1120e332a786c58b1dd619642fb824686f3203c429884b10921a4c279837902a91b2e009800f0022036c365807717c606640c78543015e360c036830d1e1709646654f09819e0522036c04300d93c1e2c58eeb06e2196430d8f058ad2191a781c5ff0c7d1b2e06d807717c6033c3654d7f8d261a5c465474f8d661d7a365c013001e0044057807701b62f8c0cc818f0a861b2c29281490e37010c66744c5843207ac0e1835106e10de636c86db0d6a1aac3a7875506f2131432f88508e0f1a4c36ac87b10e20b4c44646cb833204ec36382c706191b1e0368b2e883f066406d8077083e0bf40c7853f021917d60aa84eb8a761b6c3d78754883f066408541b789da107a08fc6cb02a5039606d8035006200cc05980b5032e01dc0088015002604540b481b701ca0bf4181830717c635fc406881705260a3414d881d103e20c434b82d3023e1b5435086c701ce0584233c4eb0a0a14244168829083f143c20f42f7864201c2169c2d308cd099e0e08218830f1a5c12a87090d561c543cb82f904ce1932072c1b702d2045401a8031006602cc05a8011002a003c0098edb030e20343de88171046066c07282fb06020bdc0b085090a1620a441288330c26069c40c82c10be9184e1958d448beb13d477d882f082e16242fa85ad0e0d112e20883f68893066c285806b02c50bde07282fb02d200c400780150022065c05a80b3022a06dc76d8187101a066c40e816109d61414284850b105a20a4412883305ee1a54309871b0cc61a043d887b30d5a1abc3a5873b089612fc1d7441f8926107c29d84491e031d543d787488e370b44410811f05ca1b5440f88350d420a0434986c705f2039c38d84930a321d6e358875b0a753b861738f0110410bde27a80e505a2061c0078015032e02d4018803502d206dc76d80db05ee0ac4410811f05ca0b9c36a881f106a098c350807d0d8e039c24985190c6214ec3a987550d6a1aac3db87390d1e0ebc2cf84c31dc13c0616882eb103e20d477fc69308cd03960b480310026003c00a80b5016600cc08a81b71db6061c406819b102e1ef407282cd02c214242858bb9104a20cc40c82c10e793bee27a85b50e0d3be619e802e8e071a6c34e8833106220bc27b82c10c1a12642d9844d04021d2c3cd870297730b3459681a700d60cac5dc40e58026003c00a8011032e02d40598033006200d40b481b71db6061c4118817101a20740728efb055e0b3c40c88330e7a209477e88290c2606c40fb8ef91a953bf619081b11a893bee0cd830c9df3162c3134ef78922128425684a7105620c441482850c2213dc0e7473d89f616dc383c20107621c1c3ae873c8e271c4c77ac7b90f6d039600880130d221a6c41a883310620af4307828504aa1c24355871505f20b5c16e811f01ca3bce36a8ef18f4a1b1a777c6910d3620d4419883105c23b8e15e828509d3183c2744187806204540db8edb01b601dc0cc818703120bbc17d853d0a56058436f4ecb90ba01f444b4d818c5a18c445e4d77861e241c030832a88cf0ac414082f908ce093a66ac86d00fa22da5b5c85900fa21fa483c30f001a14d4481c1f5005a0dc229ac1eb061e0d9c29a481590ae01f443946df902201f440a44e984aa0be4233c7090f5e1c520e7c697089a1d2435587550f2e14ec237864c836f05a408a80db006200cc059819700ee00440078013039e19740db827f05fa0c0c5f18467102e0a4c146881d103e3a74156890088cf0c0c17e829912060ab448341b78022003c0db8cce83fb09640d841b78062036c5b58169006a004c00780150022065c01981cf1db6208c40b81b70166335416884e903fa))) (q (q (ReplayFast.packedGroup 6 0x47e285832a8217066c085406d82ba138a004c12701ca00d401880330166065c008800f001209fc0368155108224244688295053a05c44a9811f12d9055613f829305320a6c438882310260554450406d80120bf40938031006601dc03682cb102e01e410f8838860f102c18486970d32213c17fc84d0b0e17ca165c3070577036c257406d80120bf413f812701ca00c4059807700220054007801305260a3414c829b1a6e0aec0368ccb03d20862036c0af00ee010c036806f06060bf410c81e91db10aee0cb8167057601e416c880d103a047c41842bb9036204442b886902ab05c408fc2bb0d2e047a0a2c07d00f6206a004c12701ca036c01a8031006602d40cb8011001e00240a28841121223443a08173092212ac258896912da13e434b85f4828b002409380e501b600c40198197015e01dc0088015001e004c3b98817101e01e40b8817300f620e4422815505fe2c9c6688ccb164606bc0d6870705960514387c2e706190bfe009800f002a004406d8773102e203c42281550816010c037821f05fe0c0417382eb028a20f4291850301c6154425088488dab17e42b0415581b62d8469a8b651a722d8c0d781ad0e0e0b2c425830d09e60b9c175815510a620fc41e86d90cca038c35a88490f6e12842938339091e18a4347444b86420dba004c12701ca00d4018819700ee00440078edb0012208c03c817110ba112c10f4379843206fc36a4009801e004409383790012333c02182a7019e0502385c5230aa100260048379015e004400780130dbe01b45938b23061a0024009800f002202bc1bc86df00da3c2a0a9c4a708b9051e0a984c4828b051c00381448e0f0c3c20585230c8a07b42a88385094e0caa36fc1a705962d9a365c5210aa1107e187841f001a07040f846c7966a2cdc18644cf8642141c1e8427b8a46102c12740098012033c1bc424f870a0fd20a9c07d00f6098a004cedb06f2049c07280310166004400a800f02a60024173871b0281002618082ff00ee093c004804300962c94668827b054e1b2c0a2424f86020bfc05780770286093c2058f190a460fcc2678f1d094e1542127c27b0d2633520a9cedb06f2049c07280db006202bc03b8011002a003c00981530e36050436382c716ce107c5ba8b730619054e03b824f0012010c0258b2719a22cbc591830d058e05140a986cb8a4607b4322c5010a060caa0a9cb2716460c3415781970dbe054c40a424f815e050c0a086c7058e093c5938ee4849f01dc057806f049e094e2088f190a460e141f9424f832e1b7c40a82bb02a7054c36e86ad0e16093c12982850c163c4c34d84ad1dd5157e17382eb0e0d1316413807910c109ee16881970dbe205413d82bb02a612b436d8f130d560a1438a82f888970b9c225441f861e14d400681c103e90de607280111a6d0b762f385e285af038c43f427b86020b440cb86df102a0aec0a986db0d561c5417c8281050a2dac789858b0cb209ec0fa41ed88163c842a84167903e01e442c415d886e10e430284e6827704ec03e807b122104ee4918079139d04ae1878328824f039406d8035006200cc05980b5032e01dc0088015001e004c0cc841f025609fc17e8be3031e143429285290a5604ec0948125024e057442088531096212441f869305ae19940b382910516213c41d862b05620606347871305f1059e4298693109206dc423866505ae20f431882d30d1e20ec3db82970d6a213c3218d750ea61254190853b09de210a0aec2fd032e01dc149828d05361c1c6bf815d0302150429f830f06220dba0aec197102a2dac169885a8277036c03b819905fa063c29485250a1a065c1bc80db00ee066417e818f0a5614a42a0853f17c609fc0cb8293051a05740b387c50e0e04dc09d818184ce00320b3c28d0536190c6bf829305fa059c001800b026e06040f68d81110618ac44341ed898a35320c0c87711260b4c445416785fa059c000800900861314665416785fa099c10c81ed1e1d05760cb8cd50dbe20545b582bb05ba3982095c41f0332036c01a8031006601dc0ae82ef02ce04ac420883900fa2114295840b0312049409382648257059c0ae82ef05da0ba4180841f0332036c01a8031016a065c03b8011002a003c0c0852b03120494093812b0abe1f14452888d10ba21ec44e869302be19142a886cb114218b446046cb8952128c44c81b71135191620685d9113d0c960d381f682bf1424285815f064a33422afc40b04cb3c641fb418182ce057417d819904ca14f40c08160854737146bb8db484cb00c420f815d05de004c008819701660ba442d82ed16d6335434982d3102a00d476581670602066406d8077002a003c0c48125024e04ac13284a1095a36043218d6c84cb33545b580af00ee09941518f130a72104431682b48a73190c29c86410abe1804006834109150ad66a68cd9034e01c2151c55102be241a132c58b1dd607d432c861d0c3615ac0ed8647000a0d0421d848a82cf057417482d1083e03940188033032e00440078167101e214c41f82b502a61b6435a870f05461984428416782ba0bbc17682e906020b4420f819902ce039406d8035006202cc0cb80770022003c365844b0c8a14ac13281888c8b0bbc17682e906020b4478a444b9026229444682b502a61b6435a870f05461984451426584ca033c25380af0022) (ReplayFast.packedGroup 6 0x35120a3c88d03361f140a3889904c6057c2a88265881a102444f889504ca21540d3861284cb0acc77d4263865234e20a3c2cd0336142430e81610cae033c073c6030491020e0cd88710abe020c18686910d36228c77188a08107157c16488a30d2a0de2036c013001e005400880b5016600c401a81270012042c0cd80e501b6065c057807701060b34073817102e601ec13184910a7e15142a684a1095a129c0a382d7061a0b9c175864305e209943e38883117e22446c084ed117614d413d806c84cb0bac3218d7f059a036c07182d10f86222c443853504f618ac036c06d02660ad20a3c07901b6065c03b81470f822194434886301c61a5c0b381b710ce14d4285426380f605cc0b88197015e01dc13182650d221a6c15882f702ba22cc45a88ab0547126415142f789f21a6c32182f7110622fc6c08b8485ef1a6c071888b0d46221a178c88101c622e2158c301164e2d945ba86df00860bda132c2cd0336036c18682e705d609946bf82b102ba22dc447887f116618b414186c91156126427688af0a0a14842a88411082e229c45884f50a761d543ab86ab0d5a1ce43cc846707610ac6166819b061a0b9c17582651afe0b5c205828105620b4444188bd117e224445c88bb0932360427642d181c622040db888485630b340cd850902c2059402180cf029509962c58eeb0c3a099432c860b02ba18a445a88b7111e22ac34a844884c705cc03c80db032e01dc0a387c102ba219407181670a1a218c24982630d221a6c43588690547183427b853b1e021132131c40b0502219c0db869510d5039e1668197015e01dc3de826309f2207c073853f0a8a128425684a7105620c441486970c5e06dc321882d0a6a186c036c19b02c601b46e28045083d039e27c881f0546209c0ae882b01ce20c431782f1103e20ac418862f0d2e102c140882d0c8606dc2c38828854712bc27c881f059a066c18682d105ce20d4410851b05461ae4418862d0d9220a424c82b109da20b428286ca89db1a4c27686650beb14ec2fa868e8d930b340cd85090b0e05840b28043019e14e4290814a8d731a4c2c58eeb0c3a196430588290c5220cc224c2b70cc213dc22442a3906a1a4c27c881f105618c413286430b0e20a40db882d0a0a14d415882a30c3704cc20f8d7485470b340cd82a302c50ac620b82b08beb3bd43a94587859a066c284816102ca35d40218321056909962c58eeb0c3619640fa81c30c8d098e0cb80af00ee051c131853f0a8a128425684a7105620c44148697036e0994416450b8a1604cc1c9806c84cb14d43de82648a6b0b34258c19b025e0582132c40b096204cc13244b188160b340cd816300da0114132426388161ef40ae882b04c612c441886970a1a20a40db882d05020c043818bb910311436166819b0a1205840b28043046a142e78c800d038a00ba258c40b0d363bac30e8281105220b44198695036d098e0ae882b103e039c418862f04c60bc63218b8484c7207c0ae882b01ce20c4317869708160b340cd8281105a06dc414850904c605840b286df008601c432183211ae90a060cd858684c7142416582f081cf102c34d8f068107004c00a8011016a02cc0188035024e002408580e5032e01dc041817102e601ec07382630922153425084ad094e143416b84f9033612c444188bd11720a0434b861105a6061c44882af0e1d12c6071888711021a5c1428611036e073c44284f504f621f216bc8ad09f20b5a131c53504c6102c258815d09f2066c2858883117a1a5c169889105920b9c1868643117e18b45c2450b81c6221c28585f51116190c351c62b170917d60cd830d05ce222c43c862b030222142c3c5050e15142e1428697055e0be444487150c1e1aac38482548963102c2c58f0d0a15098e27c887f0502161c13188b30d2e12c445a458785ce22dc77f888e8a6b21cc0ae850d90ea038c43784f985d613e2285c40b0d36162c775826302aa19641b885f705d63c12073c0790336036c0cb8077028e215c20580e7092214fc2a2854d094212b4253886510d2218c34b82850c2206dc0e7886709ea217c1c281ed07a201840358253036213a60978db081cf01e40b8819701ce21a434b828510d612c615e84e888cf179c3274181850a1a5c0c0415d8816149c19c83f681cf102c03c817302e2066c03b869b0b163bac32c83730c1618a4383886710da1a4c233886a8107004c00a8011016a02cc0188035024e0024085819700ee20740ae82111dc213e440f808304c620c2041c009024e00c405981970022004c14284b101061ae435186c91066039c15e860f092a061a27cc1bf044112c634b819b05a62084164830d095f1a7441a82b18bae20ba131c19b0d36162c18681f7059e06c20aec81d01b6065c03b814704c6057477b883282bb2074777840b0f7a066c0aa882b056212bc418869702b912be205858b1dd60dcc32c860b0c521c1c41a882d0d26144c170883308cf0af4278865f08931a3c34087b70f721eaa158c7bd02aa20ac40e881f056220c434b862f05a6208423382cb8592102c0cd8161025a04c478c864306e20dbc29a8d4c8563102c2c58371067a3c4214ec449104905760ae84670aa1057614286970a1a148c41688350c560b840ae882103030ac4332818082bb066c16482e506190556205819b0a4e0ce42a8836f0a12)) (q (ReplayFast.packedGroup 6 0x87a165c69d06120c942e5429d8d3a290434d8a430ae62894132829d0b96172416583cd0642291434d8a431462183412942cb8d3a290434d8a430aea257c184830505960b360d3825e85971a6c5218a45142a183c610854d0a9211645fe8a310567110c5c1429d8d3a290434d8a430ae628942ba895f0ae209943e4854f0a9a172c14e836d0bfa0abe34d83090ac218842b681a703e50a7634e82650b92290434d8a430ae62894190827b8bfa187a132c69b14861a74520830904ca09ec2b8857503ee257a13dc27b04ca1a6c2ad85a5055e187c30585550b4e16b434e854d0a920acc2c682cb08b60f342e8829d144d0b2e027860b060a0c04069845304920ab408a869b14862914348854f0a9a0c2c184811306de222c0ca8289093a19443cb87990d561ab436d87ad0efe0b2c09a88e309fe0b0c0ac42cb8d3a290452287c90d2228ec21e84f106721a0c51782f507f217aa159c3090d36156c157861f0a9e153418582cb08a6044c0fb8373162e0acc44542cb982630b42a4854309c2307425e8a3a84f71a6c2ad85a504ca0abc30f85a714861a74520854f0a92150c182820904f617441e884cf08a62894270857314760ac66168c13097a3072132c5550d36156c32085a50b4e165c5218a450f9215342a4830506020b2c166860b0c1a0ac4518845d01a6092415682d305a230ac2a982650ec6011c350800d0f1a008c0138639172a11c460342d1948a1a6c52182cd0c1a28c430582b10596169c34e8a410a9e15d42b9895f05a2289216bcb850c962dfa169c5a70aaa1a7434d854f0b1e1634168c1a7099e1742166c2cd03020ac2166c18104a50b2e2ad869b1486291450a86210c1e0ac412942bb82360ae63318bb2856b28bc28e891e8567289401f895e856316942ad804f0b5a1a6c521869d14822914348854d0a920abc0d08207132e174411582c104020f34382845f0d5e28c43d9860d09ee1a0a157c309060a0c0412f824504860a8e06782ac853b1a7452083ff148a13ec027869b14861a442a4830b060a187c14e88e300ca05843fa80cf032e08c412481350252093c51d891f1116145424e853b0eb21abc36080bb00ee099214ec4fb0d2215342a483050602064c16186830f661ed435786b10e761b841d88159062e045422d8281855a38e213fc5530e421e843b0427b8d36290c522869d0a9e152418282090b9617442aa855b0b4e16341e883210c3e28c43068bec84cb1a74520854f0a860c0410f83f51386176c51742539706005c5a1424f8a9a0c2c1848112839f1524185830502c906de068800c82bb18140ae41a98c0e0aac0678248830f16842a941818bfa39aa0b3c0470295057e74281bc82bb19bc26e86a6828f1bdc3948334824f0c0401680270431047e241806c821700ac03640e581a202d6023800c8167069c0f8408381060adc15988d88107235416088e480db0c441a840358822112a019c54307ed00be18085430319002601a8031006602cc05a819700ee004400a801301ca049c004819b005e09fc184806d0106205c420807902e205cc03d8839108a0c1c205810b108e047c248853f0a8a12842568849109e038c0db883d10960a2c41d8611039e13d4421838503da0f440358061035213a4129410b88161efc184819b01b6142425385510502149c42588531092038c41e82910516213c41d862b030220fc1278155028d020e03b810b0105051e284814682ab04c4096800c828f0c0c131410b85fa087a041c28d00da01dc0a28167098a020c03c80e310ba0574432408380da0514262828d02ce0a6c1498309060609fc06d819710462074418869705a624040418829093218440c382b91032042c250882b036e073c41684f5026a0a72085c40b0f7a0554140882b036e20b2041c145098a1ef4146816705360c2403b8509094e055441588350c620b2a036c19b01b60a64147808300da2554071896b094a0432041c2990336036c4b7406d83360aea017c009024e036c01a8031006602cc05a819700ee004400a800f002600bc0858817108201e40b8817300f620e4422806d01061a4434d85bf109e051c1518846828f1a744268b2716d22dd419081ad1086081c2d88b8081070b340cd808302be047c2508146849f072c77c415f859a102c0cd8509094e154429381479092038c41e82eb061901b606d883b00da1a4434d85bf1dc6213a036c83b1082102c041806d108e047c248853f094212b4424884f036e0a14308884b039e13d41278842823f211c20587bf0502047c42581b7109101b642084a700d9020e34b8083109d047e205819b0a4e0ce42a8811f06dd020e205869905fd01b6420840b0336036c28485510a4e2124071883d05d60c3442082af059e20dc2df873d1dfa210a017c0090336049c07280db006a00c405980b5032e02bc03b8011002a003c009810b00da1f14411807902e205cc03d885d112e020c166815f061a051c17382eb09221514452888d10f6038c44d849f09462264450862d09da227429a8265026600341a281c1005d09962a282cd04c7066c0b0415f8d3a227c4518301164e2d945ba86df0086215403885b3079a2e020a3c2cd0f8a066c18682e705d62294446887b01c6226c2938147114218b40af8899093213b444e82650501057e166819b0a1215440b081650812010c03881a7064e) (ReplayFast.packedGroup 6 0x65435f88e300ca1fd411880be82df013c34e8a410d36290c0478a250ae6126c5228691083e05bc2d887f500d2289a168c0cb00190b2e34e8a41148a069434d8a43011e28942b98c270b62289c2d989970c16126c2a6830b06120b2c027806900d61fd447182f102dd0b2e34e8a410d36290c0478a250ae629140d28c270b66265c15ac30504190a7604787c90652291434d8a431462183434e8a41011e28942b981a50a9e15241848305053a289c1ea804f05960ad461785b3132e01a403587f511c6112c143828505ee257a165c5490a9e0694522869d1482023c512829d144e0f54027869b148615cc1848c270b66265c034806b0fea238c2258287050a257c1928a14856b1a7434d861f0aae163214ec5b106322fea047c1a50d36290c34e8a41148a1f241658a270b62023c518860d185e0cac5fd861f0bf6307c0e7c4431701023e2a7854d011e0dc42b8829d062e1a7452082cb144e0ffc52285b109f61a6c521869106120c140e7804f07621ce439d86ab0d5e1df43d985eb05ea08ac1178683132e257c305860f05ed023e14e8317034a1a745208a450596289c2d88af907fe13ec34d8a430d220c24180836705fe309c2ba895f03ea15b40ed81cf009e0ec418387390d561af43aa853b011e1fd411882d10175023e2a7830b018a024c04782b4839f0b2c513854f0616031c0e787f4853b0a742a6854f06de0bfc34e8a41148a0b2c51385b1034a152418583091702044c22d888b02022e5c066848301f50bfe34e8a41148a0b2c51385b1034a150c1858309060a0c04013802b0682063c7648b97146e247c06f888a85971a7434d854f0a9a0b2c17f832106e639f42c742ff8d3a2904165895f053a29142a6830b061212bc2d982ff132d12be522869b148628c4306869d14820b2c4af8575034a309c2768c2e85970a740d287c90a9e15342a4830b06120c1416584af0ae20dcc1b881f5064200b45188b810226222c06b810111c62e5c030c16500c20584064800c895f0b2c0d284af185e309c27484ed853a069434d854d0a86187c2fb85fb1862307c00a8bfb06ce30242448469146d13a60d282cb053a0c8400a8bfa895f1a6c5218a450a9a1524305860d1462124e190845e8597069434e8a41148a153c2a685490b6613d44cb82130fea0b2c1ea8373009e01ac2b888e3089628c418384af02df291416184ff0d3a29042038231032e1a6c5218691061605ba225ca45058613fc34e8a41080e08c40cb869b14861a44185860d093205be32887970f321aac35686db0d7e1d5c0ac80bb0a7604540b78077005e247a165c69d148229142d9899709ea1a6c52186910a9a15241858309060a0c5c1908a310c1a126427b82cb0ae219443cb86ab0e921134089888b01ae112a165ca45064228c434d8a430c1a1a7452085b3132e0c240fb81a70c4e179c614429d834a1a6c521869d148229142a7854d06120a742b8857512be2c641b981f70b6616c44cb8a27034e0c8450a86270c1e2c6a0e7c69d148229142d881a51682015c0e788e282eb036c52286910a860c2c18084ff058614ec0ac82f902ea04540c5891e853b069434d8a430d3a2904522854f0a9213a42d985b1132e289c27a84ed09260f54027806900d61fd44718197046213fc16182650d7a1aac36d815902b60b2c14e44f58d36290c2a6830b06120bc2276c69b148628c424c8a450c1a1a7452084e90b62289c2d98997034a1a4418286510f321ab435f8b1704262c6c3fa82310c4e187c1328557041e069c2c74265809e01a43fa819704c913a60d28b18895f182c22f4493834a1a745208a450642289c2d88b18853b04540d2869b14861a745208a450d22153c2a6854906160c1422f81610c16238c328841f029e1e642d985b10d5a265c51386bf07aa01a43fa823104cb101c05f41a584ca1a6c521869d0a9a15242e481a5053a126424d8a31144a0c8422d449189863042233c231080e17aa224c2bd0d050a760d2869d04ca17242e5854906160c14224829d0897238c0358164853b0a742d6869b14862914348854d06160c2420f82f185120bc2224c69b148629142a685490c16183474b441f858613fc32886830f2e0de63d787ac860f1a6c52182cb893a093c44541a5860e06944af869b14860a1c14e86910a9a0c2c18482cb0ca212741784307834a099434e85c9053a1a6c5218a450a9a1524305860d1462117c190859517d10bfe10987f500720bc6089888a8427153c185821285971a74520822f04ca17242e5829d0b5a1a442a7830b0f321ab43bf85eb080e1fd4109c069018d069634e82650b9607e414e87c90d360c24182830103ba084c2fd86210ac2092c0d380d304920a7c16585670ac60bc400e869f034a1bac0dd42f186120c141808bb5178a05741788bc685972efc00e8b7e84270b2c34e82650b960c24182821305ef0b3450a42f18376167c37786f30d421a943d187910cd618e425984610879084e34d8a43144a126c34e8a4108060a742d68a450d220c043078285185219442c685670f322f64356877f0bd6084c10d89c2859709943e482cb0b0a18242b042cb8f92099434e85cb0b920bc414e869b14862914614860f05962852178c69b0a9e15342fd861f0ac20c842c282af06d90a7614e869d14821a6c521857512be15c4132860901a60b2c12242d180ee)))) (q (q (ReplayFast.packedGroup 6 0x16cc5f542178d661b12100c039162d04960c0812483cf39542a941258d362ab434e8aa9024a25cc2ba8be90d362ab45578bed0c1a2a6434e8aa9024a0b4c2c785550aca2fac2d786790aa61d8c35087230602143410d89e10d3a1a6c092859506a62aa40f3854d0a9211742ed87cb0a9e150c54b83f1008a0e6c26c8333181d04960f3804f03421a6c5568aaf0d3a2aa4348812514de126c20185730402268c0d38a170c1e0af41428651042e1e5a100c22b0b660b0410085eb1dba1c02092c1e705a61f2c34d8aad155e1a74554854f0a9a15241858309060a0494305860f0c1a285c54c81a7134616cc58c81710226058422e8b811152010c069810100e200345cb8177804603120b8c54f061601d40398041018904960f3804f03421a6c5568aaf0a9e15341858309024a1ff4062804102e223b403984ff0586069c50b828502ee0354257417783263b1a0b8c54f0616031403b81e7009e06841698aaf0d3a2aa4348854d0a920c241828065134608ac2d982c115f22c6410086ff0e0a1ad435786e50f66044c5c081610d0622a408081150a5a2e5c0bb817f125904960f3854906160c140578125034e01d4038804302c104962a6830b0612285c257869b155a0a1455782bd03ce06842a4830b060a12740b880d511da05840218125042f1aac3848250824b1a6c5568285155e0af434e8aa90462065c3e586910e2a1e5c17c86510ae20bc40aa800d14a6049416a892c82e31a6c556849d050a2abc15e869d1552101c118819703ce013c0d086910a860c2c18082550e121aac35e86cf0e2a02ec08282f900ee036c0b8818f1259079e169869b155a1a74554854d0a920c2c184830503ce15d44b98217034e285c0b288ed022622a406a85e717010bc62a7854d0612240a117c02d03e9085e34e8aa90a161ff41698aaf0a920c2c18289a30b662d0402a821683cf1524185830503ce0bc410bc16511d9079e10b84f90a1a0b4c34d8aad155e1a742a7854d0a920c2c18489730b1e15540f3860d1532117406381130ffa22a401c8b091632057433c8b1e83cf13e434d8aad12e60a1c28681a103cd085e27c850d03421a6c556854906160c14305816511da0bc44b9828703cf2abc18285490616059447682c309fe064c2a683090a161ff427b869d1552101c1178aaf0d220c040f386f90df61aac35687ad0d7e1c5c34180bd05f201dc10b82211d79142e2a7830b018d0bc62858a1705a62abc34e8aa90a9e0c2c0d389a3018e0bc43fe450d8d3a1a6c2b381eb0b1d142e169869b155a2abc307850b030230ba285caaf05a61a7455483050b6608344d144f9967e005c5bf44f58ec2154a225c5531cee0dfa169c69d060a174422582d309db060410442d388961a742e8830509ea082434d8aad155e183454c844b09da1a742e885c905a61a6c5568aa9034e25cc2ba854f0a9a0c2c18480c7162e1ff427bc039095d13d6276844b0d3a174434d8aad155213d40d389730b9215d42aa858f185113b634d8aad155e285c276860f17d913d65a18019178513b634e869b0c42156c2e444e98db61ebc367444b8d362ab455784e90c1e112c50b44e98d3a1744103830909da07dc274897289db1a742e8804f0b5a2aa4348854f0a860c042b885c90b4a169c27688ed00ca1ff40cb8231080e17ac3c286b10d8602ec03b821f07ea278403e8a9689db2abc34885490a860c14180819309fe0b0c34187b50d621b840ac8115055a139c529811b154513a634e85d10b5a1a6c5568aaf15521a44143822f0aea13a403288ed09fe0b0c20f86830a6e1ecc2f586af0f0113a634d8aad0d3a2aa42ba822f050e16b4348854d06160c243fe84070bd61dfc35687990ca21274257c11311510c1e184830688970c2434e85d1040e0c1e18282ff8c16097a17bc30504150bc60a681f90b66015403a8b4085972c445878355162d0a7632883610f3a1e0c3964213840e172a0d2ce5f091d05d6012800c82df0c240fa408f8d3a1a6c348854d0a9229145208a43011e2894201849b0ae60a74165816f132e08ac2d985eb0efe1ab4395817504260d820bac175009e093c445808f144a153c185803b018e1fd20bac69d1482023c51284030d36290c2b98a4502de265c2d98691045617ac3be86ab0e020b2c0d28c2f0c1e28541608309060a08040d0825e82df0b2c34e8a410d36290c0478a250ae606945228309060a05bc3078a1502ea289c2d88c2704be099634e869b034e1652109c31708bd05d634d8a43049e222c1448195011e289424d869d1482100c10982f1009e01ac03488e30fea08c413286bd0d7e1b0435586ad0d5e1b6c36887190eb205d408342f184261a6c5218a4502de183c50a824f11160a2434e8a41011e28942b9849b080606942a78549060a0f5410783170342069c1b0895f0e5e08bc0f386b30df905be34d8a43049e222c14482cb0d3a29040478a250ae6126c20181a5148a1a442a78549185e19442d8879d144e1abc396821306c205bc18b83d48427093c445808f144a00ec10987f485971a74520869b1486023c51285730936100c52286910a9a0c2c184860b0596265c11585b30bd61dfc356879905e21942165c2cb0d361a74047858d0aae18842ca81a5060a0bd60d3820a82df013c34e8a410d36290c0478a250ae6126c2018691051219443cc86ad02de) (q (ReplayFast.packedGroup 6 0x201402f805d024a174427c8bea81131a7412788c7171a022404f80330f9e0034577869b15da1524185830502fa287430781c11706035406781e582c223ea0e0c24f171a1a744638089013e00cc3e7800d02fa1a6c310869d0a9a150c18483010bee17ec13e848d0e1905f634e854306160c0411a80cf011e062c06e893a81730374047409f8d3a2bbc2a48543060a0c040208043008a2d3c35382ad09ce2d74534866315c902265c680330d3a093c46387cf0a860c2c1808077031e24ec06e8169011e022400680431741022634e854906160c1411a80cf143a05845b280d511f500ce019809b00462e3434e8033049e231c04d808912760234563851d0116283416f8027004a1c4c2b8802300ee1a6c5768289093a06540278aef0d22152418583050e1e0374314808f0c9e1e543cb86b50d561b9436d817b022a058447d84ff022e056c53480d50466287204dc54f06160312019c1e50d3a201412788c7045a00cc545803b01362c04588869d0a9e150c1fb83e1158d026e34e869b004600940b78b050e1e158c2c6403383ca070434e88050d362bb412788c7051212740ca8aef0d2215241858309060a0bc42b8803300ee008c012809f158e0fec0be8a0d013624ec28e80b905e608a44d880b3143a183c06a865111f61e540b086b5022a1bca05cc69b0d3a2bb412788c7051212740ca804f0d220c2418080bb0d7e0f7c35682db017105f634d869d15da093c4638289093a0654027869106120c0411280bb0d7e0f7c35682d901731e64047864f0c5209f204fc033004a01dc0f282f10ae21a7412788c7100a08b40e0869b15da0a2424e8195009e2bbc348854d013a027c49d8a0d05be08941ef80bb017214bc2008101024a05f401a86e5159e1ad430687950ca10f7e34d869d15da0a2424e819515de1a4418486bf0d821ab435787990e32194417c860f0582287405989b080671a7412788c7100a0794116854d0a9e0dbc381803303ca1a74402869b15da093c463849d032a013c5778691158e0adc506807d044a2d4c05d83df07b21b045aa86af077a1d6409284fb0a750ade1808266845b000c000869d0d36150c1858309060200ac013802d031e07d449d85650e12163456c8f1901be2b1c03d8b4a83cb1a7440280030002093c4638195009e261c01c822d0a5a079435686bf017e02e41fd8077158e3c6438141e5845a00e434d869d15da0a2424e81950d22153c2a686d10df61e6408380db04aa0dc42b881e50c9e06cc314870e84ab000c000869d0a860c2c1808f19004e2b1c580818f00f624ea0e0c69d100a09540e0840107f610140928ac7151600040018f190a9e15342a1836f077a0fc212ac69d049e231c11489b104aa2c0a0e0c69d100a000434d8aed049e231c144849d009e2bbc2a6854906121c5401d80391516261c0e081f104aa01c415b860b0c1a124c56742b783022e0a12ac3090d3a00e44c381c103e2068401d8a8b05e215c434d8aed051212745778691056e02cc50e860f09ee09520e0c69d0a860c2c1808025005207045a4818f141a01e449d42b78d3a2bbc2a4830b06120c1416182bd056e23ec50e8a6902c202cc0948025038224ec5a4807914191c560ca8109017e1b443cd86be8e27153c2a6830903ea0dc4296470f8d3a15342a183090602123c13e870d95b20384047470b89862b92384c69d0a9e0c2c1a28341158e03145458805007601ec58047038d3a153c18580c5100a15342a183fb080a10045638a8b024a0fcc1de836e84d71a7457782c309fe064c34885490a860b6c13581590db21b8435a86b10dca1ed40bc86810a2a19742738ae484d70b6c34d869d15da0a0c57782c309fe1a442a4854302322b94273865d0d4e1a0413587ab0f721c320b6c69d15de0b0c27f830b005e24ec06d869b15da1a442a48543175e2d6408c816d15ca139c32e86a70d022f643d582750d6a023c386828304d51c0634e830b005e24ec57787cf0d362bb42a685490a86182c306860f159e287422e86090e0203fc21e82750466139c53486a7022e2e7a380c69d061600bc49d854f0a8610a42418ae507e604645638b4d174e0f6c5d246ff86160c242a6810e89d713ac0ac46fd88d62b62352c79f0eba1b4a113c2270bd505d60248174807b15dc01e455f93ae27bc19789fe82b70b0c0ad44498c1e1122165c55f05962fcc1ad8bf88d431a7435085730d491a8634e86a115150c961848324840315d410046f98d5e1b02076c54d061203b43a046f38dca05ea375c7b90dc91b7e08484e902b51b2e3d2878c8d930fd40364613808600ba17bc2f709f1157e165835d0abd13e634e84f90c262bba35ec0c710091ae634e8aef05ee13e2352c579130d1a8e5ff83a318311a862ba8970807b00f458b46998d362bc434e8aef0a9e15341b98a910ae600ec58b46958c5e2b6230dc69b15e218bc56f46138b6a26d22dfca130bb62b2a2d7c69d060a08242e844f98d3a13e22c3c309060a0c040148ec88abf0d5c60345378512107a296c69d0d36165457688c7130e2a2c2bc803f162d13e62d885b713610b4e34e869b0a9e153418481f106de159c2c6425181ba18bc5cd4125824a0b4c34e8aa9155e09442d982f7134513de32887090f5e1e5a257cc17097a30da128c2d3024a2f0400e8b8084570494169869d15522abc182820f1346) (ReplayFast.packedGroup 6 0x43c593816b118d04be05c80db00661a742a1830b0602062c49d812f15ca046428a8b2b057a231c06e808f02d6035450e81e5176616a4119867483cb1a745778663046629a20b5c69b0d3a2bb4144849d15de0b0c27f819300661a442a7830b02ae1b6c35586cf0eaa042429d80b70d7904be05c80db0d3a1534185830904d605ac34e83010a8602e406d830b031624ec2a6854901be037456c808f025e0894567842909ca12342d4863b0ce104be34e816b03ca04bc567822581ae2d920b5c69d0602150c05c80db0616062c49d830502d6045c53482b9159e0af446380d7044a197415642bd8172036c37f42b98d3a0c042a180b901b60c2c0c5893b022e29a40f2854d061204bc135c10f118d04be34e83010a8602e406d830b031624ec3e7854d01be037456c808f0852123431e812e844b1a7457782c309fe064c019869b15da1a442a7830b0c1a126434087ad0f621ed435586ad0d621d543a586e10a7611340ad83ab04560e1456383fb0d79079618283010b520ab2097c63b0ac102e634e8aef058613fc34d8aed0d220c2418280b90d561eb409781e50b5a112434182ff143907960198b3303ca1a740198305025e083c4d881fb176d079634e812f01721aac3d68aef058613fc34d8aed0d2211243418307143905f62d6854f0a920c14025820d07a613e4092416d890a09e4321412f81721aac34e8aef0d362bb40f2860b0c1e28740b6817d00661a742a7830b018e201457784ff032602e435586db03ca182c34d8aed0c1e28740b6815b00ae08ac0aa8acf0a9a04bc5e5416d8d3a0554567854f061600cc06388050e722bbc27f854d0a920c240b6811308be231c18b8321024a015c20082250761079634e80b90d560554567854f061600cc06388050f5a1b6c57782c309fe1a442a683090d0616b40f28113118e035450e816d025e0dcc190812500ae089627c8aff034e00e44c3416d8d3a0c2c184854d0226231c06a8a1d0a9e00cc0638805151614b40b681a700aa26c20f2c69d0a9e0c2c01980c7100a2bbc27f81930a92056c02b822b07aa0c840beca8b0d3a153c1858033018e20142a6830902262c0c01d88c682ab1a742a7830b0066031c40287ad0e921b6c57782c309fe064c34d8aed0d22152430684990d0616b40aa815b089a015c18b83d50455055634e854d06160c2406b815482db1a742a7830b0066031c402854d06122bfc01d81558226231a097c50d0d3a153c1858033018e201405c86ab0e721b6c57782c309fe064c2a48543025e0c5c190812500ae10040ac8b31075e04543538375168e139c385412f8a9a15240c0845e81731a7457782c3032600cc34d8aed0d22153c2a6854906161b3c3cb80b9143a093c463849d0512041c08280d7018e2b3c40280390076261c54581550342069c4d8805502da0dcc097845e82db08a418b8321024a100439e41558d220c24182825f03ee04be30585710ca102e634d869d15da1b3c044824f118d02261428193093a035408240338d3a2bbc34d8aed009e093c4638195093a0a2405c8a1d01120894044869d05b624ec019824f118e06543e7854906160c140b08115008605540b6800d14d21eac09782d50d6a2b94372851502f105b634e8aef0d362bb405c8a1d0c1e0af401987cf0d22010c0aa800d14d204bc57284f10cc61a02044c69d049e231c16d893b01be2b6406d80b9143a022401987cf0a9a15242a1830b060a1b0424680d3001a010402181e501aa2d940b48b4881731a7416d893b011200cc34d8aed049e231c144849d009e2bbc3e7854d0a92150c1858305083e1b0405c81810bfa05b40068041008613ec0b088fb09fe0b0c34a80d7159e05f406d80df01ba2b64047848d085208cc572867314d2094608c82b882fb1a741828549061600cc3e7824f118e022436080b902da0034021816111f6011430582db1276013c135808f04ea08cc5c4811714d105b606580d3046a05f4297808e81731a7416d893b0066093c46387cf04a205b400680cb046a02e45cc416d8d3a0b6c49d854906160c140208043008a2d640b08baf02d223ec0b68b9884a30224360841f0d3a0b6c49d8033049e231c57787cf0d362bb42a6854906160c143068acf08ba034c00689b9008601140b088fb0e021b4408b811914d22b941198429011e094456c46d19756192c5d842d785ae2e0a360c69b0d7315ac13b86138c06190227dc69d0a9e0c2c18481f7018a261c01c8804883f022418483050a1a097c04485670a1a15c434d869d15da093c4638289093a1a4430585fd0ca2187c2c687970d561ce420f836709ee0c8427d80cb046a05f404786130a5d13ee34e8aef024a13ec18b8033009e1f3c2a7854906160c1400689b900860314381816100ea0ec42d6820a883f0224286857100661a6c34e8aed049e231c144849d15de1f3c348854f0a9a1524185830508b6034c0068043008a058447d841f0b5a1ae41e781248d2b065436f46138d363a72297c69b0d3a2bb42a685431736123434a44f78d36114c274c5fb0c3d124e06483df8086003216fc54f0616024c06242db813e00cc34e87cf05b30034168c54306160c0406580cf0315089647d84ff01aa056c274810483832c6c0808b82813f0c2c0208612811300cc34e87cf01120b4434e830b06020104021809f043200bc506893b00f2))) (q (q (ReplayFast.packedGroup 6 0x202c5ca8325018e03140b889b9077a032460984e3175612fc574422d89ee0c5c0ff8a1f11fe064c305869b15e21f4c01986910616153c2a685490a860c240898371119a0144144849d009e08ac557817107fe13f4192898d0aea08045bf8b17183a194440581010f2e1e6402e8b950f5e1e6c00687390eae03241d7853b17560dd425c84e315d108ae27b869b0a92150c19083bd15a2187c06b85f916fa2e1c5bd84e1097a2ba2107c4030ae6126c14e41ff8d36092c2fe862083cb2dfc5fc8443183906de321810e816f153c2a183f4807b00f454840878d3a02dc0924051810e014418881a5819e0032087c61b021e2b7a082c1950512127408286a50ca105f6188854f0a9a0d441a5816b8aca0dca0a7c69d0d3615942c7410f81c22e6a043c3050602021c15683110066153c2a486a70bf2043c0a7816b0ac216a42d283d282d71a742aa856d0aca172c0b5414f8bf21a9c18882b50b4a15842b6856517aa15c401986a70bf20ad42d2869b02fa1524182830b02c60c4418483010ada0abc598869f029e06920b5cbd50bce2f5a087c10f030205aa087c1250a920c1418581630d3a174427c81b71682043c28587dc82fb2cac0c081e4823b05f447a88e7023a233a0f2c019173905f60be89210232298a0e0cb3f1756053c5bf4087810e152402883110d36150c2fe811b0ce216a430f842f09c5046e4b2800c810f1524182830b02c6014418880871742046c53188e702320b64490411b860a1524185816300a20c4408d88f505b205f208dc11b11fe198c5f840878bf219ca028c30509da0142042c5490a86139c27185a50c0a19c2041c6b30dd1014608480490a920c14185805102c6182c188869d0d36153c2a18301010a15542ad861f038216b42e885a5099e139c156834d010e025c04181e5166600cc34d86910a9a0c2c184811300aa202440587fb0fb615cc24d853683cb26d448789ad04a2266a0e0c0490a9e152418583d3018e04ba042c0490a920c1418581630a9e07041e98125025e13e40db8087010a238401985db11dd070634e85ca82131524182830b00a2058c34e854f0602030c084804d025e0e241c7821f00fa172c5f5407d8a920c141858163006601f447f85b311b501f6185854f018600cc0e085b31016284c565805500fa2c820e0c033134e176c4ca412f8d3a04942e884f9025d06de5d68b41029e2e02041c0330d361a4418488fd11fe1f7446d88e7119e020c0cb8407046216cc16a81b711a607043d687b30d561abc3be87050bd607fc2b881a103ed070647f86910a92150c341867f09e2197427388f4836f15d41438ee70bd5069647e857511a505f608d8117126905ae18285af041d055e4708a13140e0aec4e6415582362eca028c54f0a920c2c182817d008e030c0b28051024a04bc0c085ae825f0c145a0820d021e1f7402d87e8821f015c02c88da80a30c142a4804b0a9e011c34e83d300a2133c08784ed0b95043e188854f0a8615541fa834c82130c1427640518d3609ea019c69d0a920c2c182803300a2059447d40b98b4a19d2028c0330d3a153c1858309060a0c0405c80db018e3b2440288c700a2049402b8aff02022c9a05bc5d109f22d02028c69b0d3a2bb41808305061202e406d8ec9118e153c1858033018e20140288aef016e0424306860f159e28742678a8b0a5a00ec57f8055059a26c2084c0b70d3a0c0418283090172036c76481c1118d02de2a7803300a215241e883d30b5a1a6c34e8aed06020c1418480b901b63b244638289093a0c2c063880515de0b0c27f81930d2215342a1860b09ee1a0c3d686ab0eaa1e5c3268629091a2b64236846f167a2c5405b853a81db2e9c1d48b2a80a304bc34e810f15ca137c4b2869d025e02e40878ae509b6012c3e7805102d60032028c69d0a9e0c2c01980c7100a03b40288afe81db1a74097811502122b3c076869b15da0c0418283090172036c76488c7051212742a7830b0066031c402810f15ca136c0258aef058613fc0c987cf0d2215342a181010072055c4c386db0d561e5c0aa85710ca2193c3078629143a123411b870c82ab0bc400641098d361a745768301060a0c2405c80db1d92231c144849d0a9e0c2c01980c7100a2bbc16184ff03261a442a6860d01ae05540ab86ab0dba1b3c3cb86ad021219443a5803b0ae21134545831706e503b634e8301060a0c2405c80db1d92231c2a7830b0066031c402812f021e2b9426d804b0f9e15342a1800d02d6069401c898705e208b42c2848b01da2b6406f893a834b1a742a7830b0066031c40280b901b6153457f825500ae00d4115416b8d3a0c04182830901b63b24463854f061600cc06388050a9a150c545852d007608b458a848b0dfa2c420a6c54d0a86123424585690699043e097804b0172036c34e87cf0a9a150c1858301021e144428a850f158e24ec56c818f013a0fac0db848a821f12cc097804b029a3c24259812f0096045405c80db029a1a743e7854d0a860c2c1848301019e050c0c7810f02d6231c06a8a1d046608ec04780e115b206940f242258412172a0d2c69b0a9a150c2aa8641034903b62a180db06020c2c0c7869d0d3615340768027004a231c245863f0e1d07962a180b901b60c04185812f009605340a1818f0d3a1f3c1ce809d001905ae05c80db00661a742a6830b0612) (ReplayFast.packedGroup 6 0xc2c2a685490a860c2408988cd007a013c0588a9100ea2c0c5c18039131a02fc286836716da117c5ba8ad108822df40698609001a10ec02180450d4e139a05fc0610d362bc418482d70d8207d2057c6011c9d01d602780b115220c2c184854d02262334057808b0112018434d8af10066152412688ff01ae2b4422f836700ea08aa058c30b0612153408988cd00c21a6c5788033007602fc58d8107160500f618583090a9a044c46681a1011601840198549060a059413388ff01ae03545688a1f08be02c402a8057136a2abc0d38321131a053c01e40b1862e1a6c578803306120c0457f80bf00722a444c68321165a021a045c30b0a9e153418480c51016043c08988cd04ce072c058808b06e102c6087854f06160314405869b15e200cc548857301162d5c58b80b1167d022e286808a84cf2c9c58180b11691043e13588ff009e153c18580c510161a6c57880330a9a0c2408988cd04f60c5c05f8a91021e00e44c6807504cd043e580810f162102fe24e84070462065c2b9803b017e0d84362871f0e5d09ee18583090a9a044c46680610a9e15241b7845f15222b4401d80d7160509ae044824c84cf2d240878b76849b1f4c1858549060a0584116c0430349089e06883de80eb0184184830511fe035c06a8ad1143e0c8412f81a700e9072e030830b0a920c24182816504be23fc06a8a1e82fb2abc03080330d3a07e42da85d1185e2fec0838b8082ef15342a4845e82e72dfc12f824d143d043e2a7854307c2043a083c0610a9a152418b8447020d022e2a785430602022a0b8c0610d362bc42a6854906120c1412f845f02a3287c3088ad0821f0fdc565410788be2b42045c3f70442041a044c08915220c2c2a7854d0a860c2418080c51016022c016802b0222063c466893d00762c0403c82211425022e019869b15e2022454885730a9e150c0878b57180e022c60983f307b62b2a087c54f01121a7434d8543060216541fb8267020f2b2c08780328117153c18580c5101600cc34d8af101122a442b987d316ae2c5c16580b1064e0ef459f4089820e2b2c001800100661a6c2a685430602176c50982210b0e072c014802d119a291429c817680c31a6c57880330d22182c0b8857100c2093c46681950512127432887990f361afc044804f0116026c4058231080e02fc01d8039152226340838acb056e043a083c54f0a860cf41fb408b8112013c34d8af10c16018412788cd051205c42b88691093a19443cc879b0d7e065401980770166202c045808d0b7d02ce11884070175022634d8af10c16018412788cd051205c42b88691093a19443cc879b0d7e0654019830b0a9a1524184830502ca23fc285880b0462101c0448077004e009405d80bd00aa015c01d8039136a2abc548898d016600d4313408980660184285880b049e23342a7854306020224083802b00520fdc11085be821f176c5094107820e02c45a481011695041e593810116510226285880b0066101c18285490616059447f869b15e2182c12788cd051205c42b88691093a19443cf875d0da61e643cd8757032a150c1808b0115fe2c0c083815101b614ec0c78173127901860b885710c161a6c57886910616153c2a6830902262334116810f01b60414030836f00a223343e9830b0a9a1524182849302c223fc06b8ad108b60334241800d013e03da030c69b15e20c2c184854d0226233424e82890c1605c42b886910ca21e7c3ae86d3032a043c06d8107045a1e643cd87570f2e1ebc39c854f0a920c1418b84f700c20c84557817d02ca031c47f880b011200e402b8a1f131a3b7c043417d80660ffc3e98691061615242a18305009e124c0b088ff09fa14ec1d7837509c62ba425b84bb175101863e986910c1605c42b8830b0612153408988cd0d362bc408780db020a15241828ad10656035c03088fe821f08b434d8af10c160c2c184854d0226233414481710ae21a4424e86510f321e6c3ab81950fa600cc2a48305021e01441b3817d06722b2c1fc85fd0c3e116c214842b15d2003428880430a76058427988fe82fb05c4087822d06ce01442a687d30d36153c2a4854302fa17f430f845b01a60034022804107e9043e116869b15e2182c18583090a9a044c466828902e215c4348849d0ca21e643cd877f00661a742a7854306020dbc27b848b030217f430f8321155e0ffc12a810f148a09f42b3858f037e284c11385ad05ed095634d85630c7d09462fb863e845b1a6c18481710d3a16542c68567030207c20bbc48f021d05c61858177060a15240b8816502c2010c3e981a482ef093c466869b15e200cc185854f0a9a05dc54882f106e226340138201041f031440541718d362bc4019830b0a9e05c412788cd02ee083c54880c705e2202c115c2011319083e0b8824f119a000447f830b0a9e15340ff817715220dc41158027018a01ba0bbc24f119a07fc18b869b15e20a2430580330d220c2c2a78573041e2dfc01d8101101605dc5ca41ff8616153c2a683730d322a4440582cb004e03120b8c69b15e21f4c019830b0a9e1534184817102260dcc4668a910d3215cc165880b16fe07fc58b8051018a04040208ea7172907fe2a6854908b60794568417183fe287c27b822d152200cc34d8af10ae630745bf87d30616153c2a685490a860c240898b17119a00fc01d8101131a)) (q (ReplayFast.packedGroup 6 0x15b45f4837d161a07d42f38ec103c2252a058c0490ab2153c2a1838907ee0cec193409f860a16b41068b330ab2153c2a4854317ca0f4c1d48327013e02bc19d83f0815f049434e80871525027e05883d917d2022c5f040878bae267c2d98a9480bf019c2a7854306120c14180804500822f945a883f5043e0f740578beb00ba179c5f485670ac6021a02ec09f0d3a27a44978ac500f21ffc02f805d152602e62db89a4815f155434e83cd0b91019e057804116a201145f2806717d22f7c34e854f0a9a150c18083f5043e0f7405c8be106da0d5405ec9cf14ea176453840b980820c0410f8309060a15b42b4808786fa021c5f740af80ce2fa45ef85550d3a153c2a48309060a0c0459980af17ca0f441d285c9024a2fac10680b90ada15a41be821b17de179c4ee86851d822fc402386a681732fa45ef869d0a9e15345f0836d06aa29b44ce85b314d502c634e85550b922fac09283010bce0f642ef8be113ba15b410d40af80ce2fa4000869b0616153c2a48309060a0c04024804b01862d440b180b1015e087c1f08be10ada15a41be8bef1d821a9c5f8868514220424059c64b17d902c62a483050616012c0b1854f0092030c2ab85550d3a0e241c985c90cde08345f8812f0a9e150c1fb86850ad22fba057cba116a20c2c0178be917be153c2a68301043e02245e6856d17c20db41aa813b0fed0226185802f060a0c0476086a71226237415681171389019e5ef854f0a860c2418283010aca159c2b1821b17c20df45f78087166602245f2804900962d441fb8ec10d4e0f8403340898d3a153c2a4854306ea0f641d283f107a22a4c09285d913b1021e2a78543008a01040218be507ea2d4476086a707ba019e4f7868517e101862d085e306fe1cdc3bc4059938239bc4fe40578822140c2a840558942149c2058550807b01141cb403980aa01842a680390a92117c568803d00821f4c185854f0612044c466805911fe015c06b800d16ea2c0c013836f16ee0d5c548405980c20c24182854d0072152422f8ad10d362bc402c8611143e0c2c08988cd021e00f4020804f0fa6153c0b080cf001a009c0ff836f1522099405889b51016019c0be405986160c242a68113119a018401c854908be2b4401e87d3060a2c6c5c180d7020223fc5cc81610046124a02bc03900c215342a4845f15a202e406b824f1199015601c869b15e200cc34e830b0a9e153418280c7101601545578059041a015c1b985c91522169c2b98c1317f20e9459f4059955e26d402c808680af15c402a8aaf0a9e0c2c063880b032e00e401e807700661a7434885ad08ce17243c285a70eba1b0c0598bdf074a2f9202ac54f0616031c01c803d0fa61a742a68549060a0c041e883d50092169c02a802707d6029c10d856d069a0dcc286822480ab16b4019854f0616031c40584070462065c01c803d00ee1a6c57886910a9a0dbc548857308ce1e143ae86c317be2f841ab80bc807300f403b80330d220c2c2a7854d0a920c2418280890ae2022c0578041008e01240b188ff0326031c4058231080e01542d684670f0a1d7436180bd0166015c55780390226233401d80d7152200d456840558a9e1524182820d07a604ba01cc03d015e010459380611706152402383050616058c47f808901161a6c578854f0a9a0c2406381131606202c46680390076015c02a898d15222abc4da80351dbe0542057c7d3015e00341858309007a008c2a68111119a0094044808b0d3a1a6c18080bf04c209f42b186030b1e163412a81dd06a6118406e810701aa2e2c0808b08820f2e3c0808b1081bb2db45bb80d5828e06ea05fc30b061200f4011854d02222334044808b0d3629140db869b0a9a150c245848f0c12158c32040af815e02e6030869b15e20c2c2a683091706044c46680bf15a2184450f823501960b445228b5f01ba24f2057c003061615342a48309060a044c46680bf15a2035c47f824d02c9022605780890fa6153c2a68371065102be057803d0fa602e405f8b7f001a008c1278b17172a040446640bf80c215342a480d308b902e6044869b15e200cc2a7854d017102be044869b15e200cc2a7854d015e02e62b98371152102be2a4803d00820c1418580b8811300f434d8af10fa600cc1858549060a009c0448a910ae602bc4dc800d0173011c0b181c111fd02be04480610fa615342a480d31d15025604280b881131a6c5788033012a15d44c68061061615342a483050112034c067824f08ba02fc0b088cd15a2035c47f408986121a6c5788033012a15d44c6803d004e1f4c185854f0a9a152418289b9001a031c023816311fe044c05f88cd01ae03545688089143d025601e8027061202bc4c681f50ada2c5c01e87d3061615341848b7f022623340808b95019609d400680f5012a076a057c107007a018434d8af10fa600cc185854f0a9207740d6824f119a080440580c700d226e419580d302a5022e34e869b0aca3a1a03ac569015d00f601e808b00ea05cc1b3810f80c20c2c2a6854906120c1412f811302e2117c50f88cd021e2e0a0b9c03d020f1a6c57880330612041c2ba81f71319043e06c8ad080eb00f434d8af100662a442b98075020f01846148bbf06120c140b940758d36022c34e807481130c84192812e807b0c2c2a7803d041d01d62b2858c807b022c04480610fa6) (ReplayFast.packedGroup 6 0x138216ac69d00662b8c3308a60857b166473d42bb8b3e19e474c86690f4e1d9205ec69d01790a7655b8ab90cbe2ac2133ca8114f2197c53f42659d5e06f20e6c78f0ee9070e342866a83831a7434d82bc8193008c064412f959227ac2ec8ac2817f1a740e089e4815b155c2aa869b0a9a152409786710cde2d4415c85670ada15ac5f48be117de02b405f8265047a08e416880cb0c42117414e40bf84ce0ae2056c2b90ad62fbc2b68be10ace2fa401285570aaa19bc338805f0a9a150c26f813d09ba02fc5f38489015a11a40e681c28573155c2aa867106120c14180816506f90a762b6854d0a8612242a484e30ace12cc2ac85550d3a153c14e81c307ae0e142e4832b06da0ae415d85e71d4a307a15cc69b00662b742b98a808387009402f869b015a070c15c82bb0bae0b0e514862d15690aee34e869b15aa18b4519429d88d211c45c842878d3a0b6a13dc45b0c3d099e06982658ab20094132416585561a9a097c301025e2d440b2856d04360a720b2cbf10b3e1a6c184830506022f840b285630ad62fa410d837d04ce190c1308279171a09ec5f3846b0d3a05540b782d9044a176416d427b8b3e0c1418080d3057605540b782ad044a09ec2eb85d905a909ee112869d0d360584330896114ca15e452441618d3a1a6c0b042678ad6158c2cf805f0ab2155434d854d0a860c1418084610c7a0a1c1568267091605540b784db044a072c1ce83d7066e1c943c7877504f60b0c16685e284f71a740da85d9130a197c4c0416597c22fc42ab85550d3a1a6c2a7854d060a2fbc342803302ca159c5f485e717d617242e583bb07862f7c1b6820906aa08940d38a8f0c4202ca0b2cbf117de1a145f08309060a0c0410d837d060e0bfc130827d019609ec0b28be708d20bda0b2c5590aae0c14180843d05760e14156816485ff023c1348b8d01960bfa183c05f0a9a150c2308489091e034c01182ff04c203cc31c80ad0f260f5c17842ff8aae0c14180824904ce0ab217bc03313fe18e42ed879305e31d1c19b42db92f63aa453d42258d3600cc35082250aee2a3a16cc2af0d3a0b5c16a83d7065e157c2eb89d285af2e2c2358bd285ab06f437a86f70ea21c44393877b0666178c2b9857713050abe34e869b055d0b362ba857713a90b0e4a8894f0cbe252215eca09129615e44e942bb8ab2155c26d843c84cf033c13340c9819205fc07f42b98d3600cc56e857512fd0ad60648e3e855f27f44a3857513f50a1e2b485570d3615342a18643050e092214ec05f0ab215541f58027073a02b475f800c850f032c069848a82cb017c2ac85570aaa0c24180839d12ca059213dc0330072155434e85c9024a16c45f5426b9d1e109a0e5c69d0d36072c7558a210aea288a0e5c69d0d36256c4ae857312a906de74281ba825f155c2aa869d0d36153c2a6812f16a22fc45f281b70ace15b42b580bf17d22f845f783d90d0a00cc56485e70ae6192c5f58a7517da17241b683210c3d06de5f2869d0d36153c2a18301043606dc2b1856917d22f841f883d902de05540e581fe836f017c2ac81b7004e06920dbcbef0602086c184830506fa2f942a7854d0a862f841f883d9036e2e34247827d04d211c4514426780460802132c05f0019095651989590aea28d2126c1b903c22c42118c9c90cc2282a0e5c1cb0bb225dc561857914e108ae4bb89790ae6259a112c69b0d42262a107c6850bc9080602f85590019016634d805883ff1a7434d89eb13d215cc4e741cb8d361a8456441c195721764559405980b20704316862b137d070634d8059011e18bc4ff41b7804605fc05641a1806628442ba816f12a1061e75a81bc82fb15cc4be4173986a308c27b8bfe82e31dac2a94165849238fc13e416195d626142bc8a8882ab153c2a68370827719943318038825f15242a1830506020ab4273812f17e22f945d084c302aa15b42b4821b02762fba0aacbe50a9e150c5f083f107b205460878ac10cc22afa0a3c3d9181104ee34280dc825f15545f88be51742130c0578eb902431ccc3c78765030e2f92088c559064d043e52a8a5b0cbe2962084c2d10159041e1d18ba281bb00e450386631399035e2eb87ed00f6245a061c5d7140102fe2a785430ada0fc2058c39f0895025604a80af8bbe176c01940958d3a055c2eb89c911be19940aa407d875202ba033c69d126224bc2ec891280bf155434e806700fa2fac2e483bb073e2f942d0805f16a20f74225405f8d3a155403e8beb0b92019c1dd8be50b42017c182839f1666155c2a7854306120c040238ba101622f342b6856b17c20fc45f783d906fe1cd43bb86d701720254337829f0966048435b40b997422f942a4854317e2139c2618685158102c62a483050616017c023816317421a742aa807d17d6172403383bb17ca16841cf869b0a9e150c18081b30d4e086c5f882ad09ce130c1c087310f4a1c8c058868517de158c2b48be917c20fc41ec8333157615cc55e40b1808e00cc0ab811d0bb6025c560409f95422a7c2d989a08113154c72a833280fb017c18285ad041a019c2ab8555061615241848301013e01240258b51043e2e840b180b101720e34337807d17e21a145f7856b0ad20df45f083e1011102e65a8830b0a9e030c18285ad041a1a7409780bf17c20f8405789910bb202e476140bf8d3a0c2418283010aca))))) (q (q (q (ReplayFast.packedGroup 6 0xc441a7434b86220d2a1a6c31106990e6e18a843a872f0c5421e439586260e520cec3130739044e0ce8112821b0674086439386260e5a1c7c31307350cde34d865a864b1a6c32c42f98d36195a16bc0cd1c9106260cc8188831b06640c642d38a0a14d2161c2f90a761d3c38e42b9804e01b2157c5a30b363832126c5991c4108662a98e430ee9083e286802f0d3a1a6c169858e840316841bf41c98b3e083a02cc155015e01620aac1550d360b0a0afc69b00662b242b98a7482a3167c0af8151066d057e2cf81e682a302bc0af410f821e04ec0a8418780661a7452b8661158905be342803282db00bc758415d805e1a6c320863f04c211840c340bf8ea21aea05cc471066d02b6260842680bf246c03d87f0805f00bc05f805f0ab2034c05681c9001902b60178309015a15940fa40ad875e02b42a1854f00ee0fdc05f802f00be15642aa830902ba0f540b680b90ae207d20b6c5570aaa0aac338415d815a0d5c2a1854f00ee0fdc180822113da27bc2aa869d060a0ae415689c502ba19842e5898f071e30ca0aec0bf01a6155c182830105720ab4123802f02ba15c405c81a7064905760b7802e80f324c403c880082ab1a6c0aa8e71011d05563158631145900be017856d0a86153c056807707ee159c0aa815d04020a1c1158be882bb00bc0aa8301015a01dc10f856d0a86153c1fb856b0ace05740e082d7185630b434289ee82bb00bc2b38be9005e05542b685430a9e02b403b83f7020b02bc115402f849a00bc2b28be8805f093405f80ad00ee017c2ac85570aaa153c2a183f7005e0f5405c80d989ba19ba05cc5430a9e02b403b83f7060208641ab828713de27b434e89e901b2158c05c8bee81b305b45ea40b98a86153c056807707ee1a6c4f580bf0aae1a4418483010c520ec4157839304fa05744f280db046603bc31083ab1c8e26dc4308429020a03644f1402f815a0d5c2a1854f00ee0fdc05f80d3060208642ab83050172080401782ad0ac6092413083af13de27b44e2815d0cc230e21d7c3af015905764f789ed138a0e4c3308bdd030e303a05cc0bf0aaa02e40ae8bcc817302b414383570a86153c03b83f706020864017856301722fba126c301015a01dc10c80bf00be156406983f306ae09321f9c0bf060202b403b821900be15642aa854f0a86100c1fb835707f60fca201c571060202b403b821906ae00ba126c24d0381100634d8a8d0cbe2a0a0aac56d0ace05521ffc91d00f61fca185c92500f61fe2115c69d04560c2c2bc857514e10c2e34e869b158615dc539416d815a0a1c05f855502ba1a6c2b78c07185a304c2e9865f07061cc43d287230dde0cdc741846104c2190a017c5430a9e02b403b83f7061600bc05f869b0ade05540e082d71756019c0b4816d17290fee14383d589b60e721d8c2af13790b3630689f8855f1a6c4f7862d13d509361a1800c840302fc2ab855509b219ba0bec7770f21046e3bb87a8817f046c05f856d0aca05ba08dc0ad017e15b41ab817d00ee0c0411085690aca017c2ac855504020abc1668c2b07e60f7460c839d049a046a166c0bf0aca15b42b480ad00ee0c04110817d06ae08041ea82af8d362f545ed83f307620aba08dc201015a02fc2b6835700ee0c0411085690aca017c2ac8555059a0f5461581c106860fcc1ee8c1902360e721f9c69d0d3625144f5857513d10f5610080ad017e15b41ab817d08c201dc180822100b2098474186f70e221dac1c983b10baa00ca1d8c69d0d3618ac2eb8a0887271a6c4f7862b13d50b3634d8bd517b62f7434282af806628442ba8950840302b405f856d06ae01dc18082210aca0cec100417d817e15b42b2830903ea05f2126c4df0d4d05f605680bf0ada0d5c03b8301044215940be833f040307045f4417d815a01dc2b68301044215a42b285570aaa27fc1578bd518561a141668c2c817f09342b58265015a09342a1854f00ee0fdc2a6856b09120c0410f80bf02fa072410082d1015e0e4a0bec5430a9e02b403b83f7017e159c16b854d06e205f21b0c7ef00f6246216bc3e1180d0b0e1618ab883831a6c0e0422b8d3a1a6c115426585ee2fba12ac69d0d360952126c0ad06c2158c1ab826508c205bc16b824d07c22f3a126c5550ab2150c2a780ad00ee0fdc02f8287073a12cc1d88c07180a1aa412643b187c202b216bc0ad06ae01dc18082210a86153c1fb869d0d3627a44f589450aea2fa2132c0ad06c20d5c03b83010442150c2a783f70ac6155c2aa869b0616190c1308279031e0e4c16b83b10ce20ebc34e869b13d227bc4f589ed138a19846078c2d0ae609921d8c0ad0a86153c03b83f70d36190c2ab8e3304662fb472383af87c22f821d5c5430a9e02b403b83f700be15642aa839d050e27bc4f689e71c8e197c61b42d785ae2f3a1c9c0770616153c4f2891500f603143f5436186c22fba166c1650ce107060e082cd129a15cc4a143618a9a150c24480ad00ee0c0410c835705ee0d821c7c69d13d216cc4f643618a86153c056807707ee1a744f289fb0bae27fa1abc21517990bde5f3846917c105f634d817d05ed0d461348b8c864b155434e8305041608241e185c8860f19e401c428787ba0f84601417d8d360a1c754817c85ff168473442f7850e29f42ba896a85b70b6c2488ba885b7130425e8ba685b315242a184e701a2) (q (ReplayFast.packedGroup 6 0x180c2fe8069180230e461b83bb0116306c61685a10c961c3c22540698c06182403480630d3a156c2e485490a86167c3428bff0776306427084bd086e1cdc25c411d8cc22812031c6090212018c01680270bfa0c5c34e855b0b9200bc34d854f0a9a15242a184590c0e069406189f313ea27dc08e89f907ea0e1419e89f10b1a274432f8573185906962fe815782ae0acc61041578882111c5be411d8d3a27e44f985d713c5028e286837280d3308c3428c2480c70424031806907d61a742ad85c907120e14303860307860c440d280a281870c2418283011d820df2051c5490a860c141808163055a06345d0811d012b2fc43428bee80d31524303869d0ab6172403183c3060a0c04034804b071a058c15687150d3a02bc04a80c302ad01a630485430a9a180c084802f00da123406586a880c70c5c34e855b0b9617240848311005e153c2a685490a860f440348063001a07c430182d10196028c24686c883ff168422541f186220034017854f0a860c041138433019a062c03680a307e90716766843d0b0105b6143816c82130424586800f166505b61ab816c82131a6c34e802f03fe163c2c681090d3a153c2a6830906de07c41e682070ba10426382869b0d3a00bc0ff858f0a9e150c38183f1041e0f342e4832b0ab6169408480c517c2153c2a183f1005e1a6c2a683d90e2e1c4c0e280290c82123c38cc15517dd1c4e187871307bd1c5e2a1830506021bec1568715821e2fc2389c549060a001c03780cf04c5042601280410212100a382c70317c914565de8013162507fe381854f0a860fc40ff8c031826153c2a68b1306e20d6c05e41ff8e06153c2a183f10a9a07fc1b880bc827f0c9c34e83050602176432f8187027e2aea16cc9ed13de0c1418086610cbe27144f3813f855a0b6409f800c83ff1c0c2a7854307e20d4c5f083d90a2a07fc5f4451597d2153c2a1870307e20c9c5f083d906a61684382810506b6057c2ec8515163e1c4632f8e568a2b1a6c34e8ac3061e00bc2a685430b4a17242e585150ac20f3430285ff1dbe122450c8ab30c1e18ac61a470f815e1a7434d8a090bae2842386cc1318060d545fa47058a9a153c1b685430e060fc4382470b8a920f442e44709981e30041aa8c2c8383169c02283c30731041608281c08e0b0b2c05ec69d017a02bc4e985d713ad1c0e34e85a71d291c060f08b0c8dff169c1cc46fd85220c9237dc50109cd1bde024800c8de724ac08b88ea8ddf00b40ed46e9894e127c1a445bd8bce196c2de46e78c9615f2372cca10022354a371c0cb048d1b8615586768dbf0f641bf46dd972a2e4c18646db894a044a36bc46d08451b562f3857b0c561782369cd310022320a368c0d307351b3e195843f0c311b3626e80d10cad089e18a822681cb0c5407246c5967a2cec18646158c9618522c2c60704b2161234bce4b086e1d0c3a386968a5b033c29646c3808e069235ac5670d691afe0fc81ac8d7b12fc73346bb88d20cd235ac1eb03ad1ace14981f48d6309741224539897e392c21b87430e8a14e2357c35308c20d3a27cce4b086e1d0c27c46ad98b2004468246ab98a6004467f40b987b202e2354c311001913e63a384f88d4b1a9400a80111a891a9664b801f18cd1a86302839b075e11d4332469f81a6091a34cc68f1ba51a5e1ed84f88d2b008400e8d728d270e7c19144f989f20cca347c01519351a0e229812a8d0307840dd467f88a20caa33acc93002235021e5c451079519ce009801d18d119ae14d82f88cd3007462746658992134c2a8466386ce066a32dced309e91966229832a8caf18141cb465187b60bc2327c3d90895193620983d48c8b10341ea463d870614c629884248c77370c2228d388c4f11142114537897e14da30dc363069918462b283670699183633a855b0ce5079e0f38e3a8be710240cd45ef8aca17ba2f8c3d9066106f613481bc8bdf0d9c1a745eb83ce0cd22f2c3a30895178e095819b093e141c2a845df89460be22edc353087e04aa2eacdb10ba7007c69a45bf86b60cd22d7c43f0655165632586168b0f004469e44fd89fa10da2c2c2a5048d0f2e1e5832a8abf311c0088cd28ab311042228d448aa737542218d4a8a77007c6a3453989760e0c23083d700d914de1c18531097514d6023817f0a5f031c052452d80860c3c0064515861e1b52288c64b1d9a1b2c31b450f858e0832285c25d09ff181c15580cf048d13f63a2842289f739741bf42b5808e0ad227cc37f09e70d4c1cf819a89db14c41c044938622124a267c3a906fd131630380cb049112ee25f8426892700ac24940958966025225cc5a11cb1035e2ef80d6828b051426244498d2e11220adc19302b505660c98158896f1a4c34744998d2e193205dc1970175124638f86e288df1d7437344678ea21b3222dc7770f1511363bb86d6887b1e943b7443b8f421e1a21cc7a10ed910de3b48552886b1d7c29d442f8eb214ea20fc7550a75101e3a9853a88070c3c4dc4179832205e20bdc19102f509362cf824c807b0c4c01e411f8056047a1fdc30f0c8900d62538034864f02bc76140c7833e031a062c19f0189066e187832682c7066c0b1439986260e620c7c199031d062e0cc818a87e71a742f943d58d3a17c21d8c69d0bdd0cae187832a875f0c5421c43ab862a10da1cec31508690c8e1878322869f) (ReplayFast.packedGroup 6 0xdb45f083f109ee0f64270848905ee0a7208ec70317ca168c342864b007639ec766817d087a18d42c0826103ba00bc180821f043600940ec410f80422ef2084c10f023a1a6c084813f17fd0426087811d06120c141808bef0c9604220abc69d0425053e381869d0a9e1c2a087c703023a043c017803b024e0d3c1a683d70cba1a6c2a4854317ca2fbc2d1864b1c962a3454787430802197c1bd84e108521a4a08ecbed021e15c401d802f0d360c241808127029e17ec310821b02ae0474119818103ee07620abc10f029e17ec017803b024e0d3c34d861f0852197404a8a86829f00bc087803b0622049c1a7865d0e0615342a48543060a0c04270848d030e053c0ab82ac830f1c0c01d830105b6055e15a821e823b04ec08e414f948e2a1c3308a84823b293432f8a4a821f043c34d811d17de04fe3258685151d0476381865d0a9a15242a18bed09ee1384244826504cd043e08782b317bd043e5f7864b06120c141808bdf021329dc35b40e580761b044b140d78e8e0cca031c6c117a500ee01d85a700c502be10a81b8810b034c1cb406380c604241888079805e158201dc03b0342018c0848311005e15842d28c01002a2c7a01dc65d02121a742a785490a860c0401d868500f2009c015802d07ea026c0c780c3010a175c06b8a0b16b6197c03a84e11401021632e85490a862fbc4f680750cbe13844f34079810a00ec32e81090622153c2a1807907ea0394057813e81cb042401d854f0a86021403c83f501ca026c342865d0d3a152408785d71416197c50084e1027a01d406b8b5a821f04242a78543010a01e41fa865d06220b62072c6850cba15242a180e5023a175c0878bef00ea138208ec69d0461039605785d9030d021601d865d0d3a0c1418082ad010a02f409d865f14ce17644e540bd85aa176408e89c680f3042418886c2807719740318109060a0c040ab82ad007601e401380e480f301d432e8301060a0ab4067859f005e153c2a183f5023e063c05e82330dde023c04d8079169e2d6c1348b4a817b150c180818f005e153c184824504c209f4016806d08c202f4062807980f20d844f74079815e01e205ec25316b500ee32e8301060a055c1568063021200bc34d854f0a9a150c184814f04660a1c013802b005a0fd40c78741018a09f4061863f13de246443687ef068201ec05e803b16010a1e2a4854309c2033c0848311016a033c01c81a1021216b4017854f0a9a15242a183f5025e01b4143848d04ee030c1a88a07137627bc1e880510c1e04941bb8c16850f04bc01c80330d2209d407780f3018621b448c8a07137627bc0ca849d0a3a13c422483f906f2107a0a7c5490cba150c2708301060a055c15680cf006606840318109062200bc34d854f0a9a1bbc3208245059a123401582b507ea030c1588a0713de0d441e88287024a053c4a883771ce50b36031865d06020c140ab82ad019e1a6c017864102121bbc18882cd004e02d21a8c31107bd0b362a4865d0a8613842a783f5018601645038c19097a308a143c69d0a9e15241e88edf0ba1055e2cf8063021200bc34d8be502ae01d431f8be708c20a1a0abc063021200bc184830506022fbc0ab86ef0492023c1be80cb06a1055e0d08bdf02ae0ace5f681f1830239320bbc58d17d1055e1308bef03422f7c5f2859f0cba018c3058157046a05dc1598be7097a07c2159c3af08c2094e06e863883e3182c5ef854d0a92150c2708be708b2110456641578cba15342a482470d3e033c4b2845905b6055c566411d8bb204720efcb1f00222e1a0d0c10901162fa401782530d36018c3208bef021200bc12986ef0622018c2b085a501160c240f882b303421a1461b8bdd03022f240f981df130618b44a042b384a607c434d802f00c6190408486ef062215842d28309060a0c040618095011e0df40138269171a2fb4065840300a107c634d802f00c6190408486ef062215842d285970c9607c4158802705663b3401786ef059a02540d042cd8d9610f40178095036a18cc357858085670c24182830106f904be387869d0d3604ba158c70f0d36153c2a183f5018627aa129c1090622018c01785610b4a165c34d825300ea18fc2308be517e239ec7468be7097a109a143c4bd04d5094e13081f117da060450141f18212022c5f481090622018c01785610b4a165c5f881f117dd08ee2eb8a0a83e3192c34281a58c6a03760be8e7a80d32c4c0088b7a80c7018c5ef869d0ab617241dd860700d216842cf8c1a80d31a742ad85c907762f9434e855b0b9201a405780b080d31a742ad85c9021200bc34d80dd005a1bbc0f883cd00d200e45088051034a1a742ad85c903e20f3412941f180c607c43018bff0d0a181c600420f9776004c58741f1805e042406e86ef00c61a6c01c8a11034a17f45fe41a58c1e08dc4dd40dd80c61a742ad85c902121a6c2a6854900d200e4508860701ba01d42fb81a5021215242a183bb0116138450382b10343022c34d81a081bb1a6c0348a110066018c084830901ba2ffc045820f18550376303806900c61a742ad85c9021207c41dd808b01b9083e2ba81f512a103762a485430bfa18242708a0701ba12bc61040dd8d36284401c860f0c9626ec616823b01b907c634d8a11007215342a485fd0c1206965fe8459059901a630380630d3a156c2e4839f0212))) (q (q (ReplayFast.packedGroup 6 0x3a3427b84231849041e3038079096619bc5f0857300661574083862b0c96153c2a183f10ae21a742a682cb17ca2fb41ec84f709122aca093c35303361c32083c54f0a860fc42b9803300f2144c24d805b0d3a1a4457d8c19181a3a041ac8ead158a0e7c27880610eb60b843dd84b6820b0d34093810481cb00ec1184079828e15cc1a985710b3203940b084f5086e3b4c39b85b9073e066c03c838307ae0b2c077c02f061203ba03cc353073e01e2072c59906a603941cf819b17ca0e8c5ef40e59cc60392077c22f0699039602d8c1b0ae60d4c01d854f0a92041c1e7812b087e03bc60b84f71cf6039460840ef887e00bc34d864b0c1e30642ff86410c7e11840778c111d1e1082077c69d085203bc306410786a601e60cd8bf506ba2c4a02dc35300761a7434d854f0a92150c32e813f0066051c2cd805b0cc2197c33d867d0cf2041c094813b079e2a7c27080791cc613a460b40798d3a153c2a4803b079e150c54f84e1006600bc34d842d00f218fc54d862b1cc6306209dc12b029a04ec73d8e8d087e0c5c27b815908c210847318c1082b300cc017869d0d362b4c3158251084a05ca0a6c65d0a92150c27084f70277398c60b4129806600ec34e869b0a9e15242a18ae114ca2a942738135027a0f4c1e7811511ee24dc027812b05c6147c0ac80790db2093c56a86eb1186037c0bc4107828e016c33c813f06a61a7434d839f0b6e041c4d7819b00760c1410581810431041e02d813f0066197c32e85490a860c141808107022a139c15682d4820f0d4c09f839f00b6051c0cd859b0066041c28d812900661c445fa4129828e15c41a9813f073e016c0cd8033020e1a1c35186790d3615342a483a30e1a305c03a85f704f5041e0a38353073e016c0cd8107029a126c1fe867b0d22107c0948ee90275053657a83a315ed041e0838ba6827719741a9813f028e00cc02d865f0cf619f409d8679029a0d741d18b12829b15242a184e1006600bc34e869b17ea2ff41d485fb0c3e056403c863f11e218ac351413b873e1a74479819b02b20eb41d48bf48253051c02d867b09361a441fe84070dd61d6c1cf8679027e00cc32f865d06a61a742a685490a8604ec0a684e105aa066c09486a312661a24315817915a6036c246414d80b6051c1cf813f0066197c1a9869d0a9a150c1848301062a03440a68131025204d449982e302f2066c06d86a30c5a18ac51c8ad304fa0a84247414d873e051c02d8679027e00cc32f86610cba0d4c34e869b05aa066c351862b14be10c403c861f14ba0c645fe413b8f3e197401d802f0a92150c314849905060a1409d84e1062a084a09dc69d05aa28e4077c2331435016e0a3859b027e00cc32e8353005e1a7434d86910a92150c57587cd0936057c2708ae30276144c16d84f514ce045476985b90b760e7c1fe84ef033603bc02d88f9025224e40a681938c0618fa02dc193057e016c275414d8d22153c2a6854303220b8c20386eb02f605e403b80db07ea122c0a68327024e264a077c69d0a9219742a184e115c613bc16d81150066144c34d8aeb0d22153435186890c5a18ac51f8ad7091a036c07780f3118a24e40ca81790107020c21a415f8d361a7409f8aeb0f9a0d4c0a3859b005e057c10785610bf613d476985b9073e066c351864b0433305c1d18bfc841f156c34e813f0f9a00bc2b0865d007616aa0afc69d0f9a08620a3c03b17d504fe09f83530ae6083c2f385a3086e1cdc01d85a30cba153c2a185ab04ce051c1f8871102bd099e01d85a3005e0c441298383097a15843048c1e84cb1a14319414f805e053c0974253805e0f5c0a7870e846330241ad8b18841f15cc09f869b0fa22bc401d85e7041e08643428c308433197401d802f0427180476a420f8cba00ec34d85490a86307c27084bd15cd082632d85c0837310ec27a413f8076179c60a403b8e0600ec5f2405197b21a9c61b403b807604fc09381b90a9e1c0c2a183f501320c44028800c83ff2c5c0088b7e837f2f7c1ae8b0c82130d4c34d81610aee15cc4c44051827e042401d802f00a20d4c093834f0d8206820dcc05106a600ec017814f824e0d3209fcbe107b204fc02883530596066c1cf81fe827f01441a9802f0d3a1a6c2c6405180761a741828301027e01440a785cb0b920f34104850d0435053e028870300760c0410d850d0a2a04fc028808b029e055e1ec8be0829f1a6c017855b0d3a04fc028858f0076022c180821b037e1904381854f0a860fc410f85a50e321a6c0178641004a153c2a68543060a0c042478489019a100c29a828080a301445f4413f80a22fa4084850d041e04242868e4c821f005458340e59d1a109205ac02501690146072805080f315242a1842909c1014638185490a8601e420e80510b4a043c2fc813e821f043c03c80510b421694017869d0b920e7c0a7830f1c6d053e5f68bdf0882047613f831e80a301445f8407980a22fc45f385a50c0a0c5403c410f8e0604740288c1b0e062fd42d2814f02ae043a09fc6710cde0aac271411d8e06014460d85a50d3a17241e68b39001e2c4a084c96300750146084865d0ae21c0c01d8211005e0c045f28bef0b4604745f6821f0436009404a813f06220144020800d034201b41eb8219039106862a6854301a6032c2464187860a0c04151413f8cba153c2a685490a86) (ReplayFast.packedGroup 6 0x160430a81dd049606bc01d869b060a082c5db81a3136502de05b8c1d00d212f42d18c1d00b20144034802f00be3a441cf843f0656079202fce4b0e8639ec746805f06f502de03480b7097a2f9a05bcbe7016e152432e854309c203542f3808f05a9035603485a300b20144034802f1cf6392c7488e8d0e86109c230806d07ae0dec1cf843f00760cac0cb40b780d2168c05b80d500d200ec2a7854907a6398c10885af1d2103562d1803b06120c141808c1f1cfe1b1205bc03b0a9e15241e980690d3a0c241828301097a307460f86c50752049432f85e7154d026e01d8c1f07462fda047c059062201441828301030d01ee02c807500a2006c1138b4480bf0f5c749806c80b301ec34e802f0d3616341a980691cea2f841ec808880a301a401d8309060a0c04000805900a2053c5f08beb06fa2fa4012850d016e026c5a8820b07b6086403e405180b200bc34e869b005a01440c98345068216340828bd480a301640168027169e153c0628543060200ac0c7802f0d3a1a6c184827d17b6017c1a283410b1a03bc5ea804f00a208940e5862d0615017e02c802d17b60c24180802b04fa009c5a78069016e0f740aa405980d200ec017869d0d36153c2a4805f0b1e1634047802b004e022c19e8341056e0f3c0c9805916b630c4351821507ba276202cc309060206cc0c9827d00b1023e34e802f0d36017c2c683530b1e07745f0808f00462e340708bef03260184230826101a90386238826901a9023e5f0805f036605b45a8405f80be01ee0a78be880bf06cc034854f0a9a150c18483010056009c3a0818f018a07d41148353067a0d040c9827d00be01ec5a58b0116b60784134890512b2037c41e407b86120c040d9819304fa023c12a807b03c22c741348b0480f7242c4ba807b0fc9023e1848301036609f42a687410076023c0708b97160a2e6c2ce81e10c5e0712070c26901c6038458e81e1102d023e34e869b07ba28ac4ab85751459017e18483010366064c13e8543031e1a6c1828b570dba30ac0aa8269011e017c31583fe84532fa40d9822903260d14082c30903ea0412114c309036607d42a78027018a00ac034830104fa08a41a2822b009e014411281cb045e0f745ad422f8a860c040c7869b04d218b41858b4a845700ec184830506022d5c61386dd185616741348ecd1c7a3a0a114c0270a8600bc2a783f50691088e0808b7e843305640384193805e1a6c0c94187855a061c1ef421789060e5a109c1191219027e34e809e84230c24182830104220ea436383a3042300ec5fd83a51681083e2eb844a83f712fc2124105805e04120f9c02d03b1037606e8264823b10fc08e41cf896200320dfc0390d3a08ec4f641b5806616c401c40eb82d2048c77980ea832f073c5fd417988da09aa0b2c0450019058e5f88095060e2fb20b0c045077a0e620afc5b50b6629420acc39f0b3a112a03ec03b0a9e1524182820d07a601f4599414f8a9e150c1f88be5028e013c2b8869d0a9a0dc40a78be082af1674327414f8bce0f64538413f97f6007c5c041278bce15fc084c43d1d990396593801115fd016e23484fc809f016c180804f0a9e150c1f8812f0436087c012803b1c6a0d4c2b8869d0d3615240728c150e1a300c2f3812b158610fc0938e7b065e0f4c746842315aa100c2158c1081cb055c01d869d0d362b0c2f38bea80f300b41a74061805e1a6c309405b97ca051c02d804f06a600bc2a78543029e0fd4013834f08c2179c12985991c963b3473d8743039a10f474682dd0afa08440ee81d70e022f4c25d8b9f06fe17941d48bdf0a5a2cc202dc1470b32051c027835300b600bc2a7854306120c1418085e704a6053c1fa8e4b1d9a009c0e6843d0d960d3c16e857d08c208440ee863703ae06d41be405b80ea2fba028c57101de08aa027c05b007601e4259804f00a230cc5eb81650c190146030804f01ca15cc01980790a26016c2b88691061216640288afd17ba07d458f810909e204fa028c4b30c1a0564028807505561a9c5cf84bf17a5014615586a717b60604325805082b305945e8413f82e23adc24d857906be1d6c76781bb0f760b8409f40618ae6013c2b8830903e615e434e83050076082c49f8109058200cc180821b12960b841118af300f2042427885730066144c2bc849b0d3a1a44586835f0586093c144884c809f03942b9803300f2144c24d857906a615c401d802f0d3a1a442a7854306120c14016834d00c207dc105810903ae24fc27882df02521f9c0278197080a08a421a8217017601dc1fa406197ca05640728353005e00b41a6821107ae15cc0df819b073e01820acc0e506a600bc016834d0a9e150c1fa80e5005a00bc0ed8353069e0c4403c84b300b62fc430686c1029b00ec18281a1046600340d88041041904fe31684b6827717fc246412997d62edc0fd8b32816702cc5f741078a920c14020804702c502662a7854301320fd2072c079096600bc34d8107025218342ff86411c62039409d8c0b06b62c6a09dc13b16ee0044588413b8a9e150c09480790966041c2ff866f07e2165c2bc857306b62c4c01d869d060a04ec09f8377158a25dc30785b714320bd44d2413f8d3a0f64549413b873e193a094c05b181e0d6c58f41078ae600cc02d83530ae200ec0838c330e1230e42cc812b0c9618ac21f8e7b186e)) (q (ReplayFast.packedGroup 6 0x47c16b80970cda02645d0407d80b201440318311001a0174023830500760104043405d80a2018c02c8311001a019c02781470a9e150c18083f5043e01f402e80d50bb2175c4ec85b1037d01f602c849300f9017602683010a86087c2a783f5028e043c02e8b5080cf018c0718b5100d203940a340638196013a030c4451d21013e5c6869b01b60184045808f009e2b6c031809b019e019a027c0db00c202840a3854d06121d040488b0d032a0164188869b00c2022c34e80a1028e16c456a8069074e0ea41d081b5009e014434881010206028c49b851f012610d431484910342056c0068105020e23da051c0db011e1a6c030869d0142051c2d88305007616dc4d7820d00d20e8c02880b716e9024e28f82e30be9023e050806101b6051c027854d06121d0458f808f01231a7434d88c30b622322045c08b08da2f9c0a380a100b20144017846100da018401d869b0a9e150c18283f5012216c42da89b3041a034c020809a8123051c05081b5011618c43148051005e0164230834f00c2036c01d869d0d36153c2a68309060a0c045758a3d0b6e09f44d780d30416083420180a281171184050806101b6051c02780590d3a1a6c2a683090122125c231809300ea1a8c0458c2b0e82179c4614093984a02cc6114091809e118406f805900a200bc0368147014206d428c8069074e0ea41d080610d361a442a785430eb610bc3dd86f9096e0bcc17182e107ea01dc05d80910b62283c049880681231a7434d89370122200a06fcafd15f602ce017869b1e0502860508069028e167406f80b302420dfa06fc54f0a9200ec05083cf00a20f4c07781050806036c05b80610d3a1a6c49b80eb00ce018406d869d0d3615341848ad501be1d044614067805e1a6c2a685490a86045c03384e3091a183411e864080cf001c03341178a9a150c302813a820b01842a7854306020fd410f812e81d700cc34d805101b603bc01d854f0a9202841e983cf016e1a74030893705c6147c0a3804f00d215342a18309022a089c3a088c301be2b542468629096e1eec237817b01cb0f740ac40b78a860c040c7818b016e100a059c0db0a9a0c242a7854900760f3c02c80610e82022c0a3869b0bce175c58b822311950286030869d0d362a940a380d500d21674107408f82022e1a030c0630136034c06780608107004462f406181b60414031808f01de0164028803b005e1a6c2a7854d0a92150c271860d047a08e411f80610c4212345f3808300da03ac0ed809300de0f3c04580b317d1020e02c8051005e036c2a1854d091a01b41eb8069028e16743538b9f17a6020c5ed408f80c6026c03380cf060a00ec043c20d0a9e15241e9814700d2150c271811d013d019e02c831100a23aea031c08f0142041403380ef00c6011c03ec54f0a860fd45a8814700d20f7403e4063860a00ec106854f0a920f4c0a380630c1a12cc04380e501331a7404c811702be293a08bc69d0de616cc494811711d102664cc88d7022e2432043c14700d203b473c4063809a1a9c182803b041a153c2a483d3000e051c02c8311005e181c2b0866d013e0494031809917420c1401d820d0a9e15241e9808701ca04b2043c305007608342a7854907a6051c034869d010e16dc2da83771589021e34e8087125204644744063860a00ec10681470a9e15241e9809f00b201a45d08129097e01d40314129860a00ec10681470a9e15241e9809f00b20c440288069005e0c241808b3306fa0ea40ed812d029a04a2072c14700d20ea4072412d8426235a092c305007608340a3854f0a920f4c04f80690cae04765f384bf174103ae07786a700b20144017854f0a860fd4036846101b601a434d854d0a921074271848d0c1a17fc320829f04c21b045cf8b4f097e03aa033c0410602087c2a7854307ea010c050810f00ce2d440b48ba0821f01a41ee8b50820b152418280ef020a043c0998262821f1524182860d0262098a082c0ef00b20c4402881050c1a00342a48305025a098a082c059062201442a48305039d03be0278bf081c7014401d854f0a920f4c20183ce817b11b427e40b7827204dc30640a181b6150c180818b031e011c168809b80b20c44028800c811f051c01985e700b2153c2a4803b028e03541e7808b17d1020e236853680f71374155860c809f00ec02c804f011604fc2a7854900760164027808b079e197403485430602035434280b700f61a8c108807509c2026c25e821b011e02f203dc0b70a9e152401d8059009e022c1e780d50d0a19742a1808301c6139c270807500f62ffa041c0b70a9e152401d8059009e022c1e780d50d1a1a2c34e802f0d3616340348691060212d4261865f154e2aac2ec85e90bae277c54a822101420ce403b892b153a06440bd84950105038e06a869d06022a7c2ec821b13b502de2a7854900760164027808b079e0354342850d016e043c5dd40d5836a049205bc04f0a1a153c2a4803b00b2022c1e7865d0a860c1405b820b013e138403a8e9a813f1a7404f89a1135616c44d440b780b2013c0458069097a02dc03a8e88816f0164027808b1d35027e0fc869d1c8a027a027c03b17d6016405b807503fe013c20e80690b461a6c06a80e302e630d41d185fb023a187a071c1ff0bce05ba06ac059016e01d40ff804f00d2168c33c8bef0c963b3473d843d08b6) (ReplayFast.packedGroup 6 0x6240a38926846b002c19c405f803e0b842cc801f065e000c6a483a300bd076600181eb03b208d40d743398b5238da08cc6b503d606bc08c81ac866f0534017432f803e034c194c01518e50a5e312861f052e024a193c0cb1a550c7e0678d8a8633034c6d4430d803e3582185c01b199d0c2600d8ce4860f00546374305888e3592180c3ef07ce00e217bc4df071d0bd62608e9085e7033c6dc42e38dea06ea170c0cf1a69017e25f805e85bf11dc1a742d98b3a0b6216ec44508490b661d182d885230a4419b42c381960b0a16dc35505250b6625f84ed088207ea16bc0cb1b3d0b5600e8cce85a7338400b8d4285a3110c2208d6a859f0afc6d842cd803e35aa165c1f503550b2626f819c8587033c6c342c18b3610da15fc01319150ade260859b1d2107de0eb81db051a07da159c01d002631c2158c35b01110a8e0098021003a31b211fc46b047d0a862358e9f0251062e177818a853b111427e429388d60cd2144c5230df50a1e683801118b50a16241834e85070a5c19b41e78b42079a101c6790b36080a11dc2eb045101ce1698072830f0edc11d40ed85ca0b9c0764099833a061c04c428185ce076a13fc53d0a7e117a13dcd210c96347a135c28f0e8109961d78265072d099e2cc843684cb140422f425b8a82139a129c0d304a5095625f838084a709dc122425181a60912127c5010a0e0e3a11fc4b31d45019e26c809700ce067211ec4bd0b463a4211dc3c1007108e602a819c846314fc27241b58b4206d206ec59f01b9049e2cc8126839f01140e740e386c6038a082c105073108be2048218827f0a3409f416d877605b20c9c5a703250216304808482ef0dac0bb4217819a085a0bdc04502f50476022811c82df18040b740918a42024204bc5a9012d08ae2fe8ed08427032c10941978952065a0aac04902a901e62b68078821f0c3c08740b781a602da114c6091c710896304869e844712cc230839684430964121421b86221d3210cc40b0335084e3018279048908462fe86228167160c059420f840e06b2105cd1f07b2348a104c5550766066c2058398840b0fdc1ca420389ea07fe21d861883e301141c741ed8c0212041cb41e58d0a18e20efc5a7008a0f0c1c7414f8b36053a0e7c3bd02c20e3c09680470335072e145827c837f11a431341b587b204ac1958353073e13ec2f841a38ab2154a04ac50501290686290848a833f0a540ccc4ab0225065e14b861d066d065622a84570071064e1dd838e83230d3c205806c830f0e3c204819c830309742fe862482f70ef41c9416b8a7e1504036816b0695037e2d4866e81370b940d880df035d019e204860500ce181432b809b073505de227812a82e7166427a416f855209cc71c416d8116148c1c741638ac6170a0afc56506ce16420aec59f1d9d056e12e81ae82b316642de4155833e066401383eb014905463298620829f19e4104414d85260a2c0ec40ab840e06c2054c0a9000202aa0a3ccfd02d234d209fc28b035d04ee2d086de81ab034c30480d50492199c174818d08fe04ea06ac60901a60bb406a818d027714941cb41398982109209bc3bd022104d6253849f069d04ce29e854707e904c61028032825f080c019412d80920fac1cc410786220ce4083819b0a0e0ca2094c46b08450496207852307ed04862b381d8823b0f0c103807082330764175828b005d045e0f58297035d043e25684a90651041e02885270652127c01c410586560e3c0cd84a70a461404205803880ab148402a4103897a18f207ec49f091d028601680a081f3105c1f940f383d606b2077c4a3066d03b62b686ee8147192c051858081d7136432b405589420152072c2c9026a098a071c3b906ca00e206fc28d0185035617680f30a52063a061c2c7006502ee0f585670b2502de30483ae816710341f940a38e8e1dc2050c56d0699027e2aa85cf0b96104c1f9409b893e02662938038812f13641c74095859e098a049c4a30649024624f84290919023e06684850c020eba045c3bb0dfd021e2fe825b048501f62e383d480eb03e400180fc80d30f340cd40678a06141c1cd4063818a01ba017c02f1b05017601785e280b300bc3504057805e199202ac02f00ad01460178054808f00bc383403b805e07b201cc02f0aa100ce186802f808e00cc2d48313005e38da019c0330bfa2fb40ef8051007200ec33c8bea80a300cc3018094806700ec5f581df00a2016433c865f006603542f3802f0d3a1a6c5f68be90c3e163419081f117bd01660ef8047005e1a6c1848305060200e404a863f0c8211841308059064e1b041be80c307d605445f0405980720254017869d0d360c04031821b00b2282c1eb85e700ba05da031c0390d82025202ec02f0d3618fc18483050602086c1be805902ba0ce45f04059864e06fa028c047062600bc2b0803b060a01640b18095030200cc01c80d5041616cc0284059805e077c2cd869b06120c14180863f0c821b04230826106fa077c0a88be100ea09ac5f34051871626b2027c3eb0339011e0778067009e018c0a3805906220144034803b0a92150c18483050602003402e8041008e083403e83a901da021c27186c5097e027a043c05900a200bc2a683090906047c04b811301ed01f602c8311005e0144031800d00ba011c3038561060a00ec020820d020e051c033804f00fa)))) (q (q (ReplayFast.packedGroup 6 0x1026291840900710f0e25682f885db149c02e42b986ce15942408601069e0d240018385076e0e5a146c2b91bb50a0e022806684d70b940d881af051a030a11bcd69002232d20e2c48707d20d2a0c7c283095609ac176414983be070429183c3070e08bc19584a707f600e2083c64b0389028611982370ce101e605080790812041a0a1c143031e0522060c0c100dd101e0dc861681cf13641cd4099810a02641b6408f8196039c06a808e85a316a41684405855219da10fc2fb043d100629183f48137026c1be43ef8b1203e21b7c36b025505ae1b783ef02d50ffe292818c87fb1b8c13e43f9822600e4147852701fd063e174818e866f141c208803885df37fc2f38e0085d7076c177814d01ea1b6c07f4281858a0b9c01941c7836206bc12081c703e70a0406141d7805a15b40eb81f3035e06b4175833687e7022c0c98047070d0fc6227803886171d9c185817a87c70ef4082435188a60d421efc40b007103ee07d818c85a313341c741ff83fe37bc2228d5e837b0b446fa4169837a05a41f143b78a46140422783010072011c2f9413d81ee03fc25583b681cf023c24280e7027a0212142c02b05090f4e20483d186d2066a144c3af05120e5a1c1c5fb08a60152193c19b078e0172157c2af064e1674709405580aa0eba04dc38301350d5e1c1835680ab0e0c02a433787060cda04cc38301310d461c1835086170e0c18540ef870603ba15cc383057104661c1811886030e0c18040678706019a0c3c383030d06561c18194839f0e0c0e7412f870604ba098c3830261041e1c1810681870e0c06140e38706038a082c383020900be1c1802e80bb0e0c02e40598706016202bc38300ad01461c18050808f0e0c023403b870600ea01cc383007100ce1c18032879f0d8c1d9819a84f3181c37040e784f2039a0b6c04902d90f0607b83b7851e044a1d6c56b1dad0e9e2b28516874b0cec0cd43a389021b32183c599060d0e861dd83938b4e1722100c3dd04010e3615682248713167426743878776066a1c2c367025507560f5856703a90e0e5b7801116150dfe301824486fb17f4358437b8a0e11721b0c1e904ae06ba192c5270919043e0878324838f155c0e3824484230974108435d8c12034c174835c85070a0c3a040ef818606c2049c60901a6024c129819704ba03bc05b4093864a024c25483ae85db0a541284283894a12ac1d741898c0638bc1b084a3050503ee17680fb03110de61bc8e2b0986371a1bcc4bf097a372204dc5fd04ba026a1bbc50908b903860f0835b01c10dc62d2867086db18243684099849e02620cfc25d0355023e047848504f2084c03ac19f00e90d8630182770ad6191a0e5c22903960892118c501046211721afc3fb09c90506067814106bb0bb412442518c120942131c50904c5074e014827503a50d5e00185fd04ba091404dc09b048d0d462fd800300aa0eba03ec07d01e50ce6037840f011a018a04cc49f01310c2e280849f0a4200e202ac12b065601541cd4305877a066a0ffc4410609006e00d8015003e30f20a5c67903fd027604e814a860f168470642f786260ce20ecc56703b10556024815480cf16a403342538c02094a0b6c5a702d904a602581288167012c05942e18626009c37b42db862239b2164c41707a90ae6002811882eb0c4c0ba42b787d60ae20a8c5f702a101ce003807280170d5c00f800b034505e62cc8d7a825316a417b40b38b520b22005c0b30616002a059c01f056e002c2d48597016605e46bc400b8016110c00a8c6a80170c1c094873f1ca60b6c00f82b705c2359c00585671c6d0b861838351003e0c1c094873f1c7a0a841708d6d1aa217740de4351803e04a439f8e5305b60adc0058d670ac63a82090c1eb02410a4e1a98292863711a4211430b8b2e0b8208cc56702310ade00f81a3003e0adc6b18d6f0b4605e215bc01f056e068a170c46b09fa3b34729831b05250ade15b830706ae007c1708d6e856f0d5c18382a107ae007c6b782b71ad207041854307803e02cc183431d9c0e168c6fd4179897e05e474842e189820c6c2394179863a398a059c35702f20b8400f85690aaa017c6b48d6d06a2358c00d8021199e350c0e083c301650d462d0835086ab3a0c6874179803e0b841aa835700be002c6b48d630672169c6b785610b3e130430181791ad90d56170800306a901ce0ef83c3040e01cc055435984ba02aa1abc01f028d070e2cf81c282fb167c0be43558b4214e21a8c4bf02f1040608080e88167081c10780b30b990cf62cf8cba824705a4091432f8b3e384a193c5a10b3e38b212ac4bf0a62095202fc02100bd02b6065832680bf007c6a1801f00be15a42b6832f067a051c2cc80ad017a35b2056c5991d9a38f42208d6d04d206ec0ee80ac867b356c1a88599017a10fc220833c86a3032c6964345819e34fa19ec1811ab105f673d817d03c908e62848062846b007c00a8c70828f032c697405f828e017c11a832e82ab05541f58239025908d600f81a3003e166411a84370e8a35bc09c843f03020b42193c0cf1b090c7e065831e828f051c170c01f0347033c69b4147865e166400f8e4b0e861af46b140ad82b635aa02fc01f064e007c170832f00be007c2cc8235086e1d1408a80db0016000c18b8d4f09820adc05681a308c20c742fe806d0ac20fa41f58391070e) (q (ReplayFast.packedGroup 6 0x2340374047877a05840f88047033504de1048137077a058402381f08413011409b876702c2082412740a7804e032c0538415018d0f7e26c808506da127c2d483bb08f20f7a06fc60509b2037a047c08f1c0904ee1cf813a83a7066c0fc839f02b100be01781d284cf033413344b987b2168427c41ff803a07fa25bc025080512be3288436879b004464843b98b0e323a14bc3b9052d0eb62578dbe800b0f3400283ac896b11a40f344b18c0e2dc2257cdbb0a2236f2256ce91087e399419544ab852e120430084a5875e128e227823a86e709840db4365890218040f68289075e0dcc37d42bf80420afa167c021059d0bb62e1818b06ce17142f6836508220c8a0afc15f1d0e0bb43354059838a016214bc29700d912861878b7088cf0b1415682fd04bd0d3e25984668603009c180834e88cf1184042407980f2066a0cfc3610262067a0f2c46703c90f3630182770299053e0a78679073e1b3a051c46906b6028c2df439d8bb61aea080c46d04d204047628e5a83ab075401780f287070c5475d434d862a0e0c1a88eba80db0d441ce8659090a0f3403642978902114c14b430186020d3224ec27f0df509ae128826b0449126e12e85fd02d60df224bc0570735057610a815c8923167473d4487802e34d2228cc8d002234ea1fcc44500b5082e10583e107ba388a180c475060103de1fc80f681f703ec07b4421801632aa148c15909e6049a11dc63f0522191a085c23b0841025601580cd0906047c1a5810b0aae0d8c2928095075d0a3e24180cd00560eaa086c113021a0a3c2484385882e0e1a028c04508a2121c0288497070a01ba028c45100a1121e26d8051810a01440bd43e587ca121a24cc48908050ec61c383b086e715041b94491819a3aca1c7c53d0a7e117219bc451066e00e41c78479000e0e5a22ac0cd005604f429585250215104622881b905ce115c144834886cb113c1b283228783124409643ab878203fa190c0d109321044190836508aa0eaa24cc5030a0e0eaa1f8c085016e13541f84497889e0cda223c4950a4a111a24ac04f0923155415b4447814a0b821cec4530bf60e721b7c36f088d065623d8475032a12441b1819a892311ec23a819503720caa006c045007a00341a08304891f00f40b242978bf60a5a246c3cb0071122e1e3819a88cf1e4c2338100838b0d8c09541558b520f3c0138049009e0fac09681550a42137c0b081c5018d111e2b2836708110f7e0ca8451088e0f7c0cd43b986ce1a0a063c0c7014d06561dc819488f314842938394876704b4281804e838b00ac1f581c507660d2c23c8038881733340088c40878b0f141e842678c0a00e402b847f072d042e10b84830aae042a06bc26707c2035a1f4cc430022333a1dfc40b1a050ed600b8019001e319a162c249058a0912184c02106110dce29f852106e60d2219bc4d1066d0e961df83b500710e46010868e832707a4019408b80920eec20c819306560fec045845c851704ac1bd819a80cf034c0334247895202da0e5c2470492072c14582fb04bd0c2e26884c707e202da0e7c0270d85048e14f8122834b0f1c191414d829a09120b2c31302c904d632581a4807b000c00383bd0ece0c140e7803d074a04d41b183eb07d208e401c41cf8006073c2aa8391061511ce2398d468913001c3b3830502c2093e12784a7090f0fb401c448586ca11d41a7447780223262239c01719c50b7e7428680843f0d9416f41f7843e07da16ec4bf05b9118e0658d988817004462b440987aa163219bc4c7007105ae310862509521bf20a6c14d0491039628280e4806b0cdc1908035004e05aa202c24704d60dfa0b5c54102d5063e304818e831309dc0c4433980020ce2081c5a302050fbe303840482830a9c0a0409386c2024a0e2c02b0389039e30280e6879b140c2044337894e0cda19ac3cd040e06b40cd83ef0ba1062e00180e98aca062a052c003000e02940748463018d00fe729803f066903a60018007081614ba01fce3d1de203a401f81ba8857004c659441b883610aa237cc9d00223532231c4150335117e1e2819a85cf015c32b402f85ce00ba1b8c5f906e105160a287d90faa01fc3eb44598ad212041a444578736115626a803882db094c13b856b02d91126290848f0a8a139a0c8c02b032105a610a8168888f16a426c839488330eec1c384a706550dbe254836e870b10640cd42eb84ea0bac01942ed8aca0d9c2c684a90709062e1b382ec814f02940c580a68707001c1c141ff803233220dec1ff037a385a221c0cf0135110606680290c1209d40b6824480a301440cd44358b520e52140c3e7004e0d8c1a54195876600e20b6c14d0451022e0b68049032a0f9404541db8b321b520a6c1db029a0a02033c04900cd10ce0698483005604f405b439b872e0e6c0dcc47b012b114401c407183721652037c06f012a01c2205c40b08320292178c26707c20bc21e9c01d18d50bb61a7834d07a60bb2192c34f064a0d3202ec41300b910c60118402885f32bc2ce8cb4885b1614019442b882a1732214c0d30135109e00a801f18d5006e00d842718da003c6684427802e00446224425997e00446b9442398760044662442184ae00ba058c3db01620caa185c06d0c360c2a027c049009d107e2b48481081b0e5c1d7806d0322148c280813500710996300848104c9) (ReplayFast.packedGroup 6 0x1ec1ba800100260d3400e80d30056182402a8059012a09ac12c803101ee03ec09982690322113c0268307006e021417384b3076e0d8c0cd8349073e15541c080a10e621cd41248e3d089a048c1aa40378266118407d8269012e0eb2018ceed0326075a00ec00104f1004e00d800183fe034c304837506220004009833500aa113c00e819d0b560d8c1e381110ac100760ff834d06ea0004036860900ba004c19a82af01a6015421f826b049600dc1e5802b00720c442d58561003a021412d8030806f00dc008809c806f318462f807118b900c61ba80d30c120a2410e80d504d6095c02a818f03ea03140a28043006200dc3ef87e300fe1f82021cc9f197231fc04b8c88803b06e419f83c70221004e01c83750c1207fc1a6800100da01740c6806f044e010c24981430332004c04283f101ca0d8c1e3833902220d22009c1d10926089c230834100d2004c36980b30039004e0e8817d002506960088d4282fb327c1348cb880270694009801102fa11ba0d2c22f054101be1ba81ff007218241a6800100da034c10b819900de0b9413e8303055906660698609039502ce1418c86803b34cc00e8d9280df119c122403986ea18240ff834d000201b402e856d005a089c01c8335033100e630480d3029a09b413781f704be0e32000c1ff01a600e4240820903da0e8c05b800100dd00e60ff80b301a618240d28085016e134c264844f054600e20d2c475034a0e6c151c36309150696048805706c60692147c085093a02da037c4d30992113c01c8363078e1164207806e81b30364666427985a60ed416a423b9916004469c41ff884e09e465540d1884e1b92036c601090215a415c806d01a20a3c00181ff047503462b4848100da0ae430080d109490a1615186a484cf109c650800f19cd06462118017001e313a0c6c18d0cd231420c6c013002233f2099c1330022005c61f413398c6003c663411f801e004466d4113995200446ae410d802232ea07dc0fb1896005c63d40fb801e004466c40f78816005c06cc00f18d102766858d0d00e2342204ac4810ad2181406980b70136025402c84a2812b034c04d809c809b169406c83110c0a2dc4069833500aa01342278383068e0d0c22f82e6807707d40d7402b80560334241803b0aae0e5c04a8054807700ac06684830322047c01d8485026614ac07b405d82be099c02e403b823e0a1401580cd0906121401d80fb021a0634089405d80ba07141d342a1997200446b6417d82fa353a117c17d1975083e10780ab04b2064a04ec0d30ad2182404e40d98c12036210bc483016e182410b822f0df50a3e2558364812b0edc227809507550a0e2d18c851c960f742f38685039a1782059c483019a1b3405942798022357a133c56505d909960f5849a849f113c19b41f1819607c20e3c361038d01760ca805c828714f40a1423f8a960dba117c48308a9087e301840480b3062c02c40058ad60012085c10b0449057e2b2815e8437109c1df41b9889e06e207cc0f9076100d62538034831f034c0c742098c02107a006c311001907fe2b4821e83e300a4175419d81a2067202ec2b90aca061c0af847b00b9061e1a8818680bb0d9c02e8662838b1594322815e8287034c265814306d906d663080111a19067622b84cb073506662d5821a807700ac241848506420a3c295803a828714240a1403b8cfe00ea0c3c5ef0c22114c23d81c507e905a623b8d4882c30f9c30d413d836a10fc15040e38c0a085c26484830502038a096c46d1cb614cc25d4129897e12b208ac0cb0631017e6f6805f1c19038e22782668167181401582170906134c1d780fb027a066417e83fe814f1d1c2df40598aca181415c836700b2114c227815f0822104c331409d890207b413283af0a961004374409787ba05a2027c59d0959011e00983d2804300746b040198042011c00c85a909b202cc0f8404780320b4a010c0210032029c027809d1b6500860538019004216a402386988043029c1688019812e027404b8067012e0e7405385a90042370400c822f19bd025e08a80e305060e740688045012e0ef415f4115814e0e74071811502520ef434a41158b5200840238dc081c704541ce81fe81670ef435240a7822a02cc07185a9014e04b40b0822f1b61058607180a70ba504b605985a9008e038c2ea80a7816616a4096822f0166029c096c0e3059d02ce20a80e30166045466e40b3822a10540718486813b033c26f80b300920c4c155809d0d85045626f85a904f1038e20e804e814f16a4023404f87660e742d480e3009e374c053839d05a2013e1d9804f01c6093c1ce81870a9616a408a84891b9504562d48dcb077a058421881f107ae08fc6c840e3862e0e62027c3b306120e74027811501c61a9208ac5a91ba2029e10482f6809f01242d48115033a04b41f5804f09ae029c170430986120e441ce800b05b614ea184c309073a002c170853a8767093c2d4804707330e7435242d1876a3392127c39d05a506761ce8472830f01142d4824f0732067426b8186849f01141f683e5030e0b420c6c2fd031908be02283bd02c208bc0f8824f09310e7620a80450b52045415183bd02c208bc0f8806f073a023424c439d882a16a402382a286371d1c3a28155873a0c6a071c5a9009e135c1d983eb025a009c0aa80e30695105600c82d4849f))) (q (q (ReplayFast.packedGroup 6 0xd9c11f828a80db0bf409f80a90455016e0708335055e03e402d809b019604f40ad825d0bfa188414d81dd0136032c22181b3007601b40a88147034604b46b6406d853607740d9803b02a2162c095819b087e0e7c12a8c891b0a04046df405b81f2038419a82af00da384c6b18e0f1c1a111414e80610406016c23584c10496384418f821e80db03e40708335055e01b4026c30f009901b607c80e1066a0abc187811f1ca204dc25e806d00c2346208fc0f901c20cd4157801100a332dc0288c7e81f300fc658803f00223592070c3e9002e01d206dc017001e31da05fc50f036102de67a8cf9040633ca035c001029900fe01f8075007e005c03540af802e0044624408f802e047c626407588ca31aa035c01118850106106817e807f07fc135825904ae092c069802b08520cd401f80db086201ac02080b70065010630480d300aa10fc00082af0082380c04780711bfd01ae135825704b21824069805500ea00ca020c2af00aa10fc057801101f100fe020800101a607fc135824b0c12015421f802b085200fc035810b017e00446b38d6d01c234ba085ccb7197232cc2178070807f0abc07c80bf055e03e40088d6d1a5e09a4238803e81f332dc65d8cb5029613d2020c001018e07fc07c83350366010207cc26b04ae0964060c16f0065010630480d300560abc02080af002232bc34b8c54808300ac07c8040815f358c0578d00816f034c304827105520922054c2ad06060ab412c812480b301640008449051d01661b6827f00b101ae135825704b218240698055089e00cc03d82a900af015c30640659a5201c4693404184d6095c12c8033066a09ac12c860901a601542278001062a1acc0d6804104c6030424685ab0ac215bc139847d016d01061ae80410c12034c02a844f02820a9c0b3806500d6042c24682190151059e1ae80d3054e13540b3407586ba113c138807508fe12341b4832682e309ec20340f98b5603e2026c3d9009a1a5c680812902e1053e0a78d9881e30b84040830f056a0614078835f092905fe35981ac82fb022c1dd8419065611741c7854707f60fdc21a417182e234ba0bcc5a7077604120b8c2b51a6d05a66b280111961049616382ca811b049403981650382023408e4163841a0c0c0a881f482c304bc0d6415782e6179c21c815682bb0d4c06b41258382047409281de82af15f43248620829f002c6cf4145808a05120a6cced001e32b20a2c5a907c5030602083c70181050e1d48156827b02546ce41378d2e3472099ccf9001e32ea091c373048103f629480fc822b0af40ae845b03ba04460d781ad049607e40a740858ac60212013c3cf004d040e0008324816f02dc12840818006020202cc00100b103f61f6844681f70eec331804280db168c03640f98c06058a053c43708e2029a072c4bd00c1038e0238034816f02dc0cb864281ab169c1dd832b07260e1412740cd8002031e65680bf80223582047c001011e366a059ccb9096a32ba036c3db00d902c65bc8178815f0f6c25782231cad02960f3822305fd02862aa8136812b11ac21b84fd0e8e025204ec3d9071102662cc8d68812f166465a4095887e0a4c095402180423732048c35b0bd500260048590810b152c32a836b0811009e01383eb0092123c063408187d6123c052407f82a60caa03dc3c707a100fe01f8ecc80df168434b406d820610fc05840698ace110202cc36d01fa021201cc4710071014e2b384b080a311ac14e404d88d604f2003c00701160fca021c0f9074100d60d28c9480570ef40288766803b0d6c06b40018002009c00e8483016e00ac1f583c1006a0d2a015c01d0002010c00e802b042d010e0bf84328057000400e80cd090618141d780e3004e013200ec001004e00740698208803b014c0698001004e100c07d805300861824069802b00b201b400e826b04960d3402a843f065e0004013840300d101b602980d30002009c201806d01f5007630480d300a6015400e8555089e000424b8281012219ba036c60901a6014c015805900aa09ac000824b087e009c1a684030b4201a60348017001e31e40388c7480d3310c0088cd300e2335a00ec001004e00740dc840c80b3034c000802700a6100c13c40538002009c069804d862226e400d403984d2079201bcca30022355a015c565052e00040138565003a0d9c2f7861103720c8c01583008063327c0088d5080570f240e2401d804e0582000c001008607fa000c001050e0074000841d00a600ac01881150c120d34135805900aa36b412582591b5e00e421f80371b563654640859503c21e2471e80ae8063014c000804d0062016600e809500d901360298629009a00e63048038809b013400e805301a618241358259006e00041a680d30c12015421f826b04960cbc034404d803a014c069860900aa09ac12c8037087e092c1a6800100b20134183806982e23adc03482691d0501a66f380711bc901763768cae80a700042138cbd002235c200ec285000200740218168803b0a1400e8043879e065418580848073061c02e4031998600446be401d80020aca009c4db00960262004c3c30b1d0006009800101a618241ba801d005609ac12c8191026600c403680fb006e03dc13483dd1d06085437a86f1017e1cdc0e68081040207240048053189900de2b6802d029a075c13781928063) (ReplayFast.packedGroup 6 0x6c02e8027804e038a028c0d30149006e02e801b0c12038c1b080510ace07ac146800900be02ec20b807c80bf177c12382f88037017407180930d72038c10d826b0496034c3048055087e01440268001003600640b8401b8032038c10d826b01a6182402a843f04960004028804d0036019410184f500c6017c1a98d2503360e1c1cf8d230416112a031c01901c6086c13580d30c12015421f824b00020144026801b00ca080c27a8ecd1ca6017c69280d504160cca02fc43b0b2a06d202ec0430d55014621480e2809b020c685403b80320a7c11282290496098430a86610269006e00d80010d59006e00d84b90435009e1b0816d04ee094c1ab822903aa062200dc0df050d00662d080e30036006402e401b80a2018c2cb8607004e0144031804b05ee00ec00d80510b2e0eec20c819b065605f419d804c80a70d84029805e804f0f7c06984d901ce03ac1f7809b004e09fc24f8131074a173a031c0191ac500860108dd8808303d407f86db052a010200cc0110031014600c801101310066028833d001a006402385a11b9d01762cf8d6e80a3025c071833d00a20c4c64f83610096014c17b805d00bf04c404f405d9dda034c003801a80a31684657404f821e1882026c45d06f60fec1ca404999d2005c6aa4045808a0cd4620801718d1011619a801101b100860068020802b00546eb402380460b1412480ff0192060c15640138b4e004a021c047001a00d201fc24b007d003e0078c7480830a640d5403f887e080a01dc60704ba18841b882a9035e0a6c077400d83fe003401cc33501c1009e12b813f048900360ff800d004e0514070402783fe06cc0068027008200fc01d825d0a160d5c30380e9036206bc04d805b03ba0114065812f055208ac13081bb0dea1d1c3a28043007238440aa8dfa8087382470c8dfd01720b5a020c1ff0086009c0208307009201347088d631c1e0fe46fd404d818e0c1c05980110099010e0138041060e00fc6b28e091c2a386472584370e861d1c00f8def009237f434b80b907b2344c6cf82d7071210c46774041807e009c006805b060e01040658043085901060ff808505160d9c0b4805b008211940a6805118d50126331864d02bd01060208273006604bc0fe40418c0e010415282208083158c30380330552191c0d0860c807709740a84027804e003412e86070366056c01d829b0c4100e601c80111a6e35b40968146807332e4644812d18fd009e020800d004e13fc01f830702d23b3421e804f007238447068e0f1c160124657404f98d635ac6b48d671ada01260f085e70dcd0116106850f05f60ff41214041804e084c07c83070082358c7068e0f1c16367414e846b1bf606c410f81af03f2017c0ee82908083003401384ff01f20c1c01f8045008234da022c00d004e13fc07c8039860e004401c4043855209c42624041886e1d1409481bd03f5009e0208d63008202c401380f91a6e04a40ff4027804e00340d48261008202c40db81e11acd0106008802781f210bc013804118e231dc63c8c6505b204a46364041804e10bc07c8caf007310dc3a28cb705ba3222013cc6b01f200340d4802704c210bc12b824b196e11140db810b03ba09cc0b0402783660964020400d801a0974027803f004e02ac00d80070135009e006825d06ae17f4027803f0366009c0b2815b01960774310805d053600ec0a880750b160c140a780430016359470d8cb11c3200e46fe40439bde357c65581011bed009e00681b304ba17f40d780bf036201b40b181ef0456083417d83fc801b07fc01f8027009e052402283bd020a01fc0bd83d70ece0c140a98547094e0ddc1a9843f049a03e400680630672100c0448e0705ea0bca013c03f009e009c00d80fb0085009e00d803f0092013c0398d6b1ade35846b48115004e3402039c0af011e03e4024824d03661114040806104060b0403984c104961d1406782f3015a028436b8dbe8103036c67940738406092c0454049809202bc047824d009210dc3a280f9012a111409c80ad00e5012612680f9009e0c4c6b58d6f1ad2045404a8d01009234ba039c0730496005c05b4073865a06bc05f821f03ba090413080a905c5012e039808d023a081c2d382db0101010e0bc804b008502a6054831b029902a600b8cf68103106c0624027862603c417081cf004e03f404040a1836206bc10f820d03160c0c0fa408b835e077405f812280ff0e2c1fd807f033501d62b281510b16040a02ec4a9030101260248e40801b01143b383cf001a02841de830502a60adc11c404b8096169c1dd83c501160cac1c782310409013e05482350152013c03a805c809f013c01f81bd00ba039411e8d6e81cb007c054c03f009e37bc6fc8ded015217f412e801b06b2026c0ad84431be6118c0ee8db7025a37dc0a881571be102a601f8def037a08f46f640758016026a02ec04f00ba00fc194804f003e017601f842480b7095c0f781ae809f00fc0d9805b00ba110c03a8dfd1bf60de40a68335009e380203ac11f0135017602e80e501f200fc03a8335055e02a40868d6b1ade31ac6b38d69097a19e424882df057604a422d8261053e068c12482410c06092c30a8d6c821b0494086407581f201d409981258b4612f40088061196d039607c805b063a358470380e51c05047e0c5806d84ba110c036803a8153)) (q (ReplayFast.packedGroup 6 0x1c00686ab01ee003419a830502ba377a003c0e3000a031c04580951d1a01e41b08007001200a413a808104b207c42ab804f001606b402082e90325002e1b081a7005d000e03b80e3061e00440098003001e322463584bf00c2002a009c0e3001a327a008c0e3002200341878d51004a1192002c047000a00d2007cc5500e232ba005c079196d0016005830f005a0384247822d001e0044002400f995e029c644400b801a00c2004cda71b4a06fc697400781c601b404240059ac6029c69b4001800200241148251000e182406680050086014401b40058086001401580d0800b00146ef80df0226099c1a6808d007e0242004c0e30012002c00680f6801700040068009001609ac6a882590466092c3048055087e016c1a6808d02ee001413080cd006601ec138827300ae044c1018d971bd2329423881e4801702b4004c02701c60004002807d0011001e071825703a900060028001000e002c1778dff00420d340008e03000a38040138e050c9605cc032843903ba15ec1a9800f1b9a078c1e9400f83a606b2005c007000237ac000830c800f011c01a800d000a002c00380271bbd001e02380350026002c0068427004e001c01f826b04ae0964060811280170014009805f0e6e011c01a800d001e0c5400a800b1a36378470f802500e233dc04e8e108017003c02380350026001400a800d0016377c68b807109723832005c00f008e00d40098015084e024c0e680630872017c3a3834d0bce005c005857b0032192c1ec8e0f00e20132005c5e706a60d6c0cd839f02b207e40d681dd0dce002a00cc1db0661005e2f38063087610e402f8737001a001c355864b00ca15ec0ee83530222066c09d8066802b00541f080a119710056002801507c2028465a401581260734031843907c2035c17885e7011e0d4c315819b0afa0e7c0ee86bf02b1004e0238035001e109c0028013002e3442009c05f062a00346eb802519d600146f98737013a01c46f6400f884e37c40078013085600d2009c0051c3a00346ee808700e233c40a18e0a801f109c6f88d15000a387406b806f06a6382c182800e800b109c00e8027002a004c0028609062a32ac6fb80191be201a42b38d990ac211c42d381e71bd9006600980451bf21a14002860900fe029405080191b3209841f084610046006a00ec01300390056021801f193e010c0098014803f004c1428027002601cc1668df48027011c01c8034800b010c3048001003e01ac0248005002600ec660820f03a10016071804900d6007c013807300960cd4002803d0aaa1102024c01f00d6009c304837501c601cc1078335040e00ec079803d013e110201ec04500b100ee153803c800b00047128609008a38a414680051c46389c04a864b08b6046c06e803b069e070a00fc0e3000235540248335003e020a022c0e300ba0114302805d09420c54029405d803a16940718605062a1584029c05d00a5007605680e2802f32ac00e8df2801f157c00b800e809300040244067806e019c0894025804a01d2041c0010086378a01ec26f009d002601e81eb0ace0024164808307a900f601e8117059202ea001c003016901060018040807f000c01f4073800601ca011c0030045021e00184b6800b000c00240818006071a03cc00301350156001805480eb000c4dc4071800605d202ec0031dd9013e0018248807b07a42b380a8801732dc1a68caa800f375c1a6808c8007033c00180b301c60464003845100ba02bc01e846d01c601c40d781dd000e002c067804f00ea01e421f812b06a602641dc4079815e0174044803c80eb18ec04b404f800e02bc00580cf009e08ea01ec0b301c601c40d781dd00ba001c0018081023202bc00580cb019e0b0c6c68c7d00ea00f46c740758132028c1a980791b1101c605980e3000e000c08c80cf08a2038c12e824b00ba001c05780cf1b7a34dc222807080bb001c00180b301c6020406783cd0689013e00180b301c6020401e4007800e02bc0058d5f00221082003c0070166038c0018081015e032c01e808b1a5e369c6d2846900b900f612e804e800f02c400180b301c604640038dff1c1600f407040078162021c00180b301c6020408c8361021e02bc0038e051ac211b402e80971c0610fc1084007800602cc071808103ae01e40ee8353000e0264150400780ea02cc03c835301a6038c0eb81dd0162383c0038127046d01d6059807501c5021e00180b301a6038c08c80cb1b42366c6ce81d700f2001c0ee8353024e368a03ac075010d02ce02180308163029c057408781c609740d885fd000602041b081190066030c0b580868103021413b8080815f034c0b440ad801a0342022c00d008902ae03780368153045c2c740918ce619d200cc0190121029e00c812880e3006403840a5803204d2050c0190561026600c810680c300640304097803213f204ac0191cf5024e00c8e4a811f00642f0408d9ab20044653408b8032025202ec05d0c4d022600c80bc807f1824135803f00a902161b0856b0c0609dc1bf8243000607cc0d8404f80fa17f41b0804e80db097403681888107152c17c80ba8103048412e818880ff0064053407d83b2026a03ac0ed04de08aa039c37d04ca09bc0cf406d86c2076413b860306fe07541244065803204243734063803213d202fc019086d017600c8e8e8037) (ReplayFast.packedGroup 0 0x102d207fc00280c701c6003400180070d5602ac00280c701c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28699 : (runProg 6 (evenMask 217) (s28699,get4 s28699 0) p28699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h88 h89 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28699 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4882 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z5577,Z1121,Z1121⟩,⟨(R u48 Z2045 48),Z6568,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R (R Z7655 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4995,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),(R Z5778 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,(R Z6771 u68 68),Z2229,Z2229⟩,Z3181⟩,⟨⟨Z567,Z5194,Z567,Z567⟩,⟨(R u96 Z1647 96),(R Z5960 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3528⟩,⟨⟨Z766,Z5408,Z766,Z766⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6216 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7277 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3829⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4926,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1199 u88 88) u119 119),Z5668,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6644,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2994 u114 114) u126 126),(R (R Z7681 u21 21) u85 85),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z346,Z5018,Z346,Z346⟩,⟨(R (R Z1488 u21 21) u25 25),(R Z5809 u126 126),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2273 112),(R Z6808 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5267 u127 127),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1749,Z6032,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z7143,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3632⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨Z1927,(R (R Z6304 u21 21) u85 85),Z1927,Z1927⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7337 u21 21) u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4942,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z5704 u127 127),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2144,(R Z6718 u68 68),Z2144,Z2144⟩,(R Z3047 u127 127)⟩,⟨⟨Z383,(R Z5049 u126 126),Z383,Z383⟩,⟨(R u32 Z1534 32),(R Z5831 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z6848 u68 68),Z2314,Z2314⟩,Z3395⟩,⟨⟨Z665,Z5328,Z665,Z665⟩,⟨Z1800,Z6084,Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R Z7202 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3701⟩,⟨⟨Z968,Z5529,Z968,Z968⟩,⟨Z1959,Z6384,Z1959,Z1959⟩,⟨(R Z2759 u50 50),Z7446,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4068⟩⟩,⟨⟨⟨Z282,Z4971,Z282,Z282⟩,⟨Z1360,Z5743,Z1360,Z1360⟩,⟨Z2189,(R Z6746 u68 68),Z2189,Z2189⟩,Z3109⟩,⟨⟨Z522,(R Z5114 u127 127),Z522,Z522⟩,⟨(R u32 Z1581 32),Z5863,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R (R Z6947 u21 21) u85 85),Z2342,Z2342⟩,Z3456⟩,⟨⟨(R Z720 u74 74),Z5363,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1844,(R Z6174 u74 74),Z1844,Z1844⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3765⟩,⟨⟨Z999,(R Z5558 u127 127),Z999,Z999⟩,⟨(R u55 Z1996 55),(R (R Z6460 u21 21) u85 85),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R Z7576 u21 21) u85 85),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4902 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5581,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u112 Z2058 112),Z6584,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7660 u21 21) u85 85),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z331,(R Z5000 u126 126),Z331,Z331⟩,⟨(R u32 Z1432 32),(R Z5784 u126 126),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R (R (R Z6781 u21 21) u68 68) u85 85),Z2236,Z2236⟩,Z3224⟩,⟨⟨Z591,Z5198,Z591,Z591⟩,⟨(R u96 Z1654 96),(R Z5980 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z7047 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩,⟨⟨Z772,(R Z5415 u126 126),Z772,Z772⟩,⟨Z1901,Z6236,Z1901,Z1901⟩,⟨Z2673,Z7298,Z2673,Z2673⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4930,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1215 32),Z5681,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z6664,Z2110,Z2110⟩,⟨Z2999,Z7775,Z2999,Z2999⟩⟩,⟨⟨Z350,(R Z5028 u127 127),Z350,Z350⟩,⟨(R u89 Z1505 89),(R Z5813 u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R Z6817 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨Z647,Z5281,Z647,Z647⟩,⟨(R (R Z1762 u66 66) u114 114),Z6040,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),Z7172,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3651⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5499,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1934,Z6324,Z1934,Z1934⟩,⟨(R u113 Z2724 113),Z7370,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4946,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5713,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2158,(R Z6728 u68 68),Z2158,Z2158⟩,Z3052⟩,⟨⟨(R u65 Z443 65),(R Z5054 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1548 96),(R Z5836 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,(R Z6902 u74 74),Z2327,Z2327⟩,Z3425⟩,⟨⟨Z669,Z5335,Z669,Z669⟩,⟨Z1812,(R Z6104 u74 74),Z1812,Z1812⟩,⟨(R u112 Z2479 112),(R Z7207 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3708⟩,⟨⟨Z972,Z5538,Z972,Z972⟩,⟨Z1967,Z6400,Z1967,Z1967⟩,⟨(R (R Z2781 u114 114) u126 126),Z7460,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,(R Z4512 u127 127)⟩⟩,⟨⟨⟨Z289,Z4976,Z289,Z289⟩,⟨Z1380,(R Z5749 u127 127),Z1380,Z1380⟩,⟨Z2203,(R (R Z6751 u68 68) u74 74),Z2203,Z2203⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5161,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z5868 u126 126) u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6962,Z2346,Z2346⟩,Z3467⟩,⟨⟨Z735,Z5375,Z735,Z735⟩,⟨Z1856,(R Z6180 u74 74),Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩,⟨⟨Z1017,Z5562,Z1017,Z1017⟩,⟨Z2014,(R (R Z6472 u21 21) u85 85),Z2014,Z2014⟩,⟨(R u55 Z2843 55),Z7625,(R u55 Z2843 55),(R u55 Z2843 55)⟩,(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4907,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1148,(R Z5585 u127 127),Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z6604,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R (R Z7665 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z335,Z5006,Z335,Z335⟩,⟨(R u96 Z1446 96),(R (R Z5788 u126 126) u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R Z6791 u68 68),Z2242,Z2242⟩,Z3264⟩,⟨⟨(R Z616 u68 68),Z5225,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5427,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1911,Z6268,Z1911,Z1911⟩,⟨(R Z2677 u114 114),(R (R Z7308 u21 21) u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3855⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4934,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1221 32),(R Z5692 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,Z6684,Z2121,Z2121⟩,Z3018⟩,⟨⟨Z354,Z5032,Z354,Z354⟩,⟨(R u32 Z1520 32),Z5823,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨Z652,(R Z5291 u127 127),Z652,Z652⟩,⟨(R (R Z1787 u3 3) u33 33),Z6052,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2459 48),(R Z7182 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3663⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z5505 u127 127),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1950,Z6344,Z1950,Z1950⟩,⟨Z2748,Z7401,Z2748,Z2748⟩,Z3876⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z4950 u126 126),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R Z1329 u25 25),(R Z5723 u126 126),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2167,(R Z6734 u68 68),Z2167,Z2167⟩,Z3078⟩,⟨⟨(R u65 Z450 65),Z5078,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1572,(R (R Z5852 u126 126) u127 127),Z1572,Z1572⟩,⟨Z2332,(R Z6907 u74 74),Z2332,Z2332⟩,Z3434⟩,⟨⟨Z689,(R Z5339 u127 127),Z689,Z689⟩,⟨Z1817,(R (R Z6124 u21 21) u85 85),Z1817,Z1817⟩,⟨(R u112 Z2487 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3756⟩,⟨⟨Z982,Z5544,Z982,Z982⟩,⟨Z1972,Z6420,Z1972,Z1972⟩,⟨(R (R Z2786 u114 114) u126 126),Z7522,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,(R Z4724 u126 126)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4981,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1398 89),Z5764,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,(R (R Z6756 u68 68) u74 74),Z2209,Z2209⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z551,Z5179,Z551,Z551⟩,⟨(R Z1624 u127 127),(R (R Z5872 u126 126) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2351 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3501⟩,⟨⟨Z741,(R Z5381 u127 127),Z741,Z741⟩,⟨(R Z1869 u68 68),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2628,(R Z7249 u74 74),Z2628,Z2628⟩,Z3799⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5567,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z2024 u119 119),(R (R Z6492 u21 21) u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2890 u88 88) u119 119),(R (R Z7646 u21 21) u85 85),(R (R Z2890 u88 88) u119 119),(R (R Z2890 u88 88) u119 119)⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4922,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5628,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u112 Z2074 112),Z6624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7671 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z342,Z5014,Z342,Z342⟩,⟨(R u96 Z1456 96),(R Z5801 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z6798 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z622,(R Z5234 u127 127),Z622,Z622⟩,⟨Z1723,(R Z6012 u68 68),Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5455,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1920,Z6284,Z1920,Z1920⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z7333 u21 21) u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3860⟩⟩,⟨⟨⟨Z158,Z4938,Z158,Z158⟩,⟨(R u89 Z1286 89),Z5698,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2133,Z6712,Z2133,Z2133⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z374,Z5036,Z374,Z374⟩,⟨(R u32 Z1530 32),(R Z5827 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2308,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2308,Z2308⟩,Z3385⟩,⟨⟨Z657,(R Z5308 u126 126),Z657,Z657⟩,⟨Z1796,Z6072,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z7192 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3672⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5516,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1955,Z6362,Z1955,Z1955⟩,⟨(R Z2755 u50 50),(R (R Z7425 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3881⟩⟩,⟨⟨⟨Z263,Z4967,Z263,Z263⟩,⟨(R u89 Z1338 89),(R Z5730 u126 126),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2183,(R Z6739 u68 68),Z2183,Z2183⟩,Z3103⟩,⟨⟨Z475,(R Z5100 u126 126),Z475,Z475⟩,⟨(R u32 Z1577 32),(R Z5859 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6915 u74 74),Z2338,Z2338⟩,Z3451⟩,⟨⟨Z695,Z5357,Z695,Z695⟩,⟨Z1824,Z6160,Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R Z7224 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨(R Z986 u81 81),Z5551,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u55 Z1989 55),Z6440,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2796 55),(R (R Z7569 u21 21) u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z4743⟩⟩,⟨⟨⟨Z308,Z4991,Z308,Z308⟩,⟨(R u89 Z1402 89),Z5774,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2224,(R (R Z6761 u68 68) u74 74),Z2224,Z2224⟩,Z3163⟩,⟨⟨Z561,(R Z5188 u126 126),Z561,Z561⟩,⟨(R u32 Z1642 32),Z5934,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3509⟩,⟨⟨Z747,Z5394,Z747,Z747⟩,⟨Z1885,(R Z6202 u74 74),Z1885,Z1885⟩,⟨Z2648,(R Z7257 u74 74),Z2648,Z2648⟩,Z3824⟩,⟨⟨Z1095,(R Z5571 u127 127),Z1095,Z1095⟩,⟨(R u48 Z2038 48),Z6548,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),(R (R Z7651 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z5578,Z1138,Z1138⟩,⟨(R u48 Z2047 48),Z6572,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7657 u21 21) u85 85),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4996,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5780,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,(R Z6773 u68 68),Z2230,Z2230⟩,Z3184⟩,⟨⟨Z574,Z5195,Z574,Z574⟩,⟨(R u96 Z1648 96),(R (R Z5964 u68 68) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z7043 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3530⟩,⟨⟨Z767,Z5412,Z767,Z767⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6224 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2661,(R Z7292 u74 74),Z2661,Z2661⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4927,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1203 32),Z5669,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6648,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7770,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z347,(R Z5019 u126 126),Z347,Z347⟩,⟨(R Z1489 u25 25),(R Z5810 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2274 112),(R Z6810 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5269,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1759 u114 114),(R Z6034 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2429 112),Z7146,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3644⟩,⟨⟨Z894,(R Z5480 u127 127),Z894,Z894⟩,⟨Z1930,Z6312,Z1930,Z1930⟩,⟨(R u49 Z2698 49),(R (R Z7338 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3867⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4943,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z5706 u127 127),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2145,(R (R (R Z6719 u21 21) u68 68) u85 85),Z2145,Z2145⟩,(R Z3048 u127 127)⟩,⟨⟨(R Z403 u88 88),Z5051,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1535 32),Z5832,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z6861 u68 68),Z2315,Z2315⟩,Z3397⟩,⟨⟨Z666,Z5330,Z666,Z666⟩,⟨Z1801,Z6092,Z1801,Z1801⟩,⟨(R u112 Z2475 112),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨Z969,(R Z5531 u127 127),Z969,Z969⟩,⟨Z1960,Z6392,Z1960,Z1960⟩,⟨(R Z2760 u50 50),Z7450,(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z4076⟩⟩,⟨⟨⟨Z283,Z4972,Z283,Z283⟩,⟨Z1368,(R Z5746 u127 127),Z1368,Z1368⟩,⟨Z2193,(R (R Z6748 u68 68) u74 74),Z2193,Z2193⟩,Z3115⟩,⟨⟨Z531,(R Z5137 u127 127),Z531,Z531⟩,⟨(R u32 Z1582 32),(R Z5864 u126 126),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6950,Z2343,Z2343⟩,Z3458⟩,⟨⟨Z721,Z5369,Z721,Z721⟩,⟨Z1845,(R Z6175 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩,⟨⟨Z1005,Z5559,Z1005,Z1005⟩,⟨(R u55 Z1997 55),(R (R Z6462 u21 21) u85 85),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7588,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4903 u126 126) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5582 u126 126),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u112 Z2061 112),Z6592,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R (R Z7661 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z332,(R Z5001 u127 127),Z332,Z332⟩,⟨(R u96 Z1440 96),(R Z5785 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z6783 u68 68),Z2237,Z2237⟩,(R u55 Z3225 55)⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5202,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1657 96),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),(R Z7050 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨Z773,(R Z5416 u127 127),Z773,Z773⟩,⟨Z1905,Z6244,Z1905,Z1905⟩,⟨Z2674,Z7299,Z2674,Z2674⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4931,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1216 32),Z5683,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2113,Z6668,Z2113,Z2113⟩,⟨Z3005,Z7781,Z3005,Z3005⟩⟩,⟨⟨Z351,Z5029,Z351,Z351⟩,⟨(R u89 Z1511 89),(R Z5814 u126 126),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6819 u21 21) u68 68) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨Z648,(R Z5283 u126 126),Z648,Z648⟩,⟨(R (R Z1763 u66 66) u114 114),Z6044,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),(R Z7174 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5501 u126 126),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1937,Z6328,Z1937,Z1937⟩,⟨(R (R Z2731 u85 85) u119 119),Z7371,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4947,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,(R Z5715 u126 126),Z1307,Z1307⟩,⟨Z2161,(R Z6729 u68 68),Z2161,Z2161⟩,Z3054⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z5055 u127 127),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1556 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,(R Z6903 u74 74),Z2328,Z2328⟩,Z3427⟩,⟨⟨Z670,Z5336,Z670,Z670⟩,⟨Z1813,Z6108,Z1813,Z1813⟩,⟨(R u112 Z2481 112),(R Z7212 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨Z979,(R Z5540 u126 126),Z979,Z979⟩,⟨Z1968,(R (R Z6402 u21 21) u85 85),Z1968,Z1968⟩,⟨(R (R Z2782 u114 114) u126 126),(R (R Z7502 u21 21) u85 85),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4977 u126 126),Z293,Z293⟩,⟨(R Z1381 u25 25),Z5757,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2204,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z2204,Z2204⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5163 u126 126),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R Z5869 u126 126),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,(R (R Z6972 u21 21) u85 85),Z2348,Z2348⟩,Z3488⟩,⟨⟨Z737,Z5376,Z737,Z737⟩,⟨Z1858,(R Z6182 u74 74),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩,⟨⟨Z1019,Z5563,Z1019,Z1019⟩,⟨Z2016,(R (R Z6476 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2866,(R (R Z7643 u21 21) u85 85),Z2866,Z2866⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4911,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u55 Z1155 55),(R (R Z5586 u126 126) u127 127),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u112 Z2070 112),Z6608,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R (R Z7666 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z336,(R Z5011 u127 127),Z336,Z336⟩,⟨(R u96 Z1450 96),Z5792,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z6793 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5227,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6000 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5429 u126 126),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1912,Z6270,Z1912,Z1912⟩,⟨(R Z2678 u114 114),Z7319,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3856⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z4935 u126 126),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u89 Z1281 89),Z5694,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2125,Z6688,Z2125,Z2125⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z359,Z5033,Z359,Z359⟩,⟨(R u32 Z1521 32),Z5824,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R (R (R Z6823 u21 21) u68 68) u85 85),Z2295,Z2295⟩,Z3339⟩,⟨⟨Z653,Z5303,Z653,Z653⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6056 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7187 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3665⟩,⟨⟨Z936,(R Z5506 u126 126),Z936,Z936⟩,⟨Z1951,Z6348,Z1951,Z1951⟩,⟨Z2749,Z7404,Z2749,Z2749⟩,Z3877⟩⟩,⟨⟨⟨(R u2 Z260 2),(R Z4951 u127 127),(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R Z1332 u25 25),(R Z5724 u127 127),(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2170,(R Z6735 u68 68),Z2170,Z2170⟩,Z3080⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z5087 u127 127),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1573 32),Z5853,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R Z6911 u74 74),Z2333,Z2333⟩,Z3437⟩,⟨⟨Z692,Z5342,Z692,Z692⟩,⟨Z1818,Z6136,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7217 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3758⟩,⟨⟨(R Z983 u81 81),Z5547,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1974,Z6424,Z1974,Z1974⟩,⟨(R u55 Z2789 55),Z7524,(R u55 Z2789 55),(R u55 Z2789 55)⟩,(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4983,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1399 89),Z5765,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2210,(R (R Z6757 u68 68) u74 74),Z2210,Z2210⟩,(R (R Z3154 u126 126) u127 127)⟩,⟨⟨Z557,Z5183,Z557,Z557⟩,⟨(R u32 Z1629 32),(R (R Z5906 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3503⟩,⟨⟨Z742,(R Z5389 u127 127),Z742,Z742⟩,⟨(R Z1870 u68 68),(R Z6194 u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2645,(R Z7250 u74 74),Z2645,Z2645⟩,Z3810⟩,⟨⟨(R Z1037 u88 88),Z5568,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2025,Z6536,Z2025,Z2025⟩,⟨(R (R Z2891 u88 88) u119 119),(R (R Z7647 u21 21) u85 85),(R (R Z2891 u88 88) u119 119),(R (R Z2891 u88 88) u119 119)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4923,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z5643,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R u112 Z2076 112),Z6628,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2976,(R (R Z7672 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z343,Z5015,Z343,Z343⟩,⟨(R u96 Z1457 96),Z5803,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z6799 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z628,Z5252,Z628,Z628⟩,⟨(R u2 Z1727 2),(R Z6020 u68 68),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2409 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5463 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1922,Z6288,Z1922,Z1922⟩,⟨(R u49 Z2686 49),(R (R Z7334 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3861⟩⟩,⟨⟨⟨Z159,Z4939,Z159,Z159⟩,⟨(R u89 Z1287 89),(R Z5701 u127 127),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2134,(R Z6713 u68 68),Z2134,Z2134⟩,Z3041⟩,⟨⟨Z377,Z5042,Z377,Z377⟩,⟨(R u32 Z1531 32),Z5828,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2310,Z2310⟩,Z3388⟩,⟨⟨Z658,(R Z5309 u127 127),Z658,Z658⟩,⟨Z1797,Z6074,Z1797,Z1797⟩,⟨(R u48 Z2471 48),(R Z7196 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5520 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1956,Z6364,Z1956,Z1956⟩,⟨(R Z2756 u50 50),(R (R Z7428 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3885⟩⟩,⟨⟨⟨Z267,Z4968,Z267,Z267⟩,⟨(R u89 Z1340 89),(R Z5731 u127 127),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2184 u74 74),(R Z6740 u68 68),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3104⟩,⟨⟨Z512,(R Z5101 u127 127),Z512,Z512⟩,⟨(R u32 Z1578 32),(R Z5860 u126 126),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z6916 u74 74),Z2339,Z2339⟩,Z3452⟩,⟨⟨Z697,Z5359,Z697,Z697⟩,⟨Z1828,Z6164,Z1828,Z1828⟩,⟨(R u113 Z2515 113),(R Z7225 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨(R Z988 u81 81),Z5554,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1990,Z6444,Z1990,Z1990⟩,⟨(R u55 Z2797 55),(R (R Z7570 u21 21) u85 85),(R u55 Z2797 55),(R u55 Z2797 55)⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z309,Z4992,Z309,Z309⟩,⟨Z1404,Z5775,Z1404,Z1404⟩,⟨Z2226,(R (R Z6762 u68 68) u74 74),Z2226,Z2226⟩,Z3166⟩,⟨⟨Z562,(R Z5189 u127 127),Z562,Z562⟩,⟨(R u96 Z1643 96),Z5946,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6999,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3510⟩,⟨⟨Z748,Z5404,Z748,Z748⟩,⟨(R Z1892 u33 33),(R Z6204 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7267 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3825⟩,⟨⟨Z1114,Z5573,Z1114,Z1114⟩,⟨(R u48 Z2039 48),Z6552,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),(R (R Z7652 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4867 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4900 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R Z5579 u126 126),Z1139,Z1139⟩,⟨(R u48 Z2048 48),Z6576,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R (R Z7658 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z329,Z4997,Z329,Z329⟩,⟨(R u32 Z1426 32),(R Z5781 u126 126),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R Z6774 u68 68),Z2231,Z2231⟩,(R u55 Z3222 55)⟩,⟨⟨Z588,Z5196,Z588,Z588⟩,⟨(R u96 Z1651 96),(R Z5968 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z7044 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3531⟩,⟨⟨Z768,(R Z5413 u126 126),Z768,Z768⟩,⟨Z1899,(R Z6228 u74 74),Z1899,Z1899⟩,⟨Z2664,(R (R Z7295 u21 21) u85 85),Z2664,Z2664⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4928,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1209 32),(R Z5671 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6652,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2997 u114 114) u126 126),Z7773,(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z348,(R Z5020 u127 127),Z348,Z348⟩,⟨(R u89 Z1499 89),Z5811,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),(R Z6813 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3324⟩,⟨⟨Z645,Z5274,Z645,Z645⟩,⟨(R Z1760 u66 66),(R Z6035 u74 74),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2431 112),Z7158,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3645⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5484,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,⟨(R u113 Z2712 113),(R (R Z7340 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4944,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R (R Z5707 u126 126) u127 127),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2146,(R Z6721 u68 68),Z2146,Z2146⟩,(R Z3050 u127 127)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z5052 u126 126),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u96 Z1546 96),(R Z5833 u126 126),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2318,(R Z6884 u74 74),Z2318,Z2318⟩,Z3399⟩,⟨⟨Z667,Z5332,Z667,Z667⟩,⟨Z1809,Z6096,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R Z7205 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3704⟩,⟨⟨Z970,Z5534,Z970,Z970⟩,⟨Z1962,Z6396,Z1962,Z1962⟩,⟨Z2763,Z7451,Z2763,Z2763⟩,Z4084⟩⟩,⟨⟨⟨Z287,Z4973,Z287,Z287⟩,⟨Z1377,Z5747,Z1377,Z1377⟩,⟨Z2198,(R (R Z6749 u68 68) u74 74),Z2198,Z2198⟩,Z3121⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z5146 u126 126),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R Z5865 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6952,Z2344,Z2344⟩,Z3460⟩,⟨⟨(R Z723 u74 74),Z5370,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1846,(R Z6176 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3769⟩,⟨⟨Z1014,Z5560,Z1014,Z1014⟩,⟨Z2007,(R (R Z6464 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7606,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4904,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5583 u127 127),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u112 Z2064 112),Z6596,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R (R Z7662 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z333,Z5002,Z333,Z333⟩,⟨(R u96 Z1444 96),(R Z5786 u126 126),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R Z6787 u68 68),Z2238,Z2238⟩,(R u55 Z3226 55)⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5213,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 (R Z1658 u88 88) 96),(R (R (R Z5984 u21 21) u68 68) u85 85),(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨Z2401,(R Z7051 u74 74),Z2401,Z2401⟩,Z3572⟩,⟨⟨Z774,(R (R Z5417 u126 126) u127 127),Z774,Z774⟩,⟨Z1906,(R (R Z6248 u21 21) u85 85),Z1906,Z1906⟩,⟨(R Z2675 u114 114),Z7301,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4932,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z5684,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,Z6672,Z2115,Z2115⟩,⟨Z3006,Z7811,Z3006,Z3006⟩⟩,⟨⟨Z352,Z5030,Z352,Z352⟩,⟨(R Z1516 u85 85),(R Z5815 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z650,(R Z5284 u127 127),Z650,Z650⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R Z7175 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3656⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5502 u127 127),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1943,Z6332,Z1943,Z1943⟩,⟨Z2734,Z7374,Z2734,Z2734⟩,Z3874⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4948,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1327,(R Z5716 u127 127),Z1327,Z1327⟩,⟨Z2162,(R Z6730 u68 68),Z2162,Z2162⟩,Z3075⟩,⟨⟨(R u65 Z447 65),(R (R Z5056 u126 126) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1557 96),(R Z5846 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R Z6904 u74 74),Z2329,Z2329⟩,Z3428⟩,⟨⟨Z671,Z5337,Z671,Z671⟩,⟨Z1814,Z6112,Z1814,Z1814⟩,⟨(R u112 Z2482 112),(R Z7213 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3716⟩,⟨⟨Z980,(R Z5541 u127 127),Z980,Z980⟩,⟨Z1969,(R (R Z6404 u21 21) u85 85),Z1969,Z1969⟩,⟨(R Z2783 u114 114),(R (R Z7503 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4978 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1388 89),(R Z5759 u126 126),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2205,(R (R Z6754 u68 68) u74 74),Z2205,Z2205⟩,Z3151⟩,⟨⟨Z543,(R Z5164 u127 127),Z543,Z543⟩,⟨(R u96 Z1604 96),(R Z5870 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3498⟩,⟨⟨Z738,Z5379,Z738,Z738⟩,⟨Z1865,(R Z6184 u74 74),Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨Z1024,(R Z5564 u126 126),Z1024,Z1024⟩,⟨Z2018,(R (R Z6484 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2878,(R (R Z7644 u21 21) u85 85),Z2878,Z2878⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4913,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u55 Z1167 55),(R Z5597 u127 127),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2071 112),Z6612,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7668 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z340,Z5012,Z340,Z340⟩,⟨(R u96 Z1451 96),(R Z5794 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6794 u21 21) u68 68) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z618,Z5229,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6004 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5430 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1918,Z6272,Z1918,Z1918⟩,⟨(R Z2680 u114 114),Z7324,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3858⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z4936 u127 127),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u89 Z1283 89),Z5695,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2130,Z6704,Z2130,Z2130⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z360,(R Z5034 u126 126),Z360,Z360⟩,⟨(R u32 Z1522 32),Z5825,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2303,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2303,Z2303⟩,Z3341⟩,⟨⟨Z654,(R Z5306 u127 127),Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6062,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z7188 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3666⟩,⟨⟨Z941,(R (R Z5508 u126 126) u127 127),Z941,Z941⟩,⟨Z1953,Z6352,Z1953,Z1953⟩,⟨Z2750,Z7409,Z2750,Z2750⟩,Z3878⟩⟩,⟨⟨⟨Z261,Z4956,Z261,Z261⟩,⟨Z1333,Z5727,Z1333,Z1333⟩,⟨Z2176,(R (R (R Z6736 u21 21) u68 68) u85 85),Z2176,Z2176⟩,Z3086⟩,⟨⟨Z471,Z5091,Z471,Z471⟩,⟨(R u32 Z1575 32),Z5857,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,(R Z6912 u74 74),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z693,Z5353,Z693,Z693⟩,⟨Z1821,Z6140,Z1821,Z1821⟩,⟨(R u113 Z2511 113),(R Z7218 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨(R Z984 u81 81),Z5548,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1976,Z6428,Z1976,Z1976⟩,⟨(R u55 Z2790 55),Z7528,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z4734⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4985,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1400 89),(R Z5767 u127 127),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2217,(R (R Z6758 u68 68) u74 74),Z2217,Z2217⟩,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z559,(R Z5186 u127 127),Z559,Z559⟩,⟨(R u32 Z1633 32),Z5914,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3505⟩,⟨⟨Z743,Z5391,Z743,Z743⟩,⟨Z1871,(R Z6196 u74 74),Z1871,Z1871⟩,⟨Z2646,(R Z7255 u74 74),Z2646,Z2646⟩,Z3821⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5569,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z2027 u119 119),Z6540,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2892 u88 88),(R (R Z7649 u21 21) u85 85),(R Z2892 u88 88),(R Z2892 u88 88)⟩,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4924,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R Z5649 u127 127),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨Z2988,(R (R Z7673 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z344,Z5016,Z344,Z344⟩,⟨(R u96 Z1458 96),(R Z5805 u126 126),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R Z6804 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z634,Z5255,Z634,Z634⟩,⟨(R u2 Z1730 2),(R Z6024 u68 68),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2410 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5464,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1923,Z6296,Z1923,Z1923⟩,⟨(R u49 Z2687 49),(R (R Z7335 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3862⟩⟩,⟨⟨⟨Z160,Z4940,Z160,Z160⟩,⟨(R u89 Z1292 89),Z5702,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2135,(R (R Z6714 u68 68) u74 74),Z2135,Z2135⟩,Z3045⟩,⟨⟨Z378,Z5044,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5829,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z6840 u68 68),Z2312,Z2312⟩,Z3393⟩,⟨⟨Z660,(R (R Z5312 u126 126) u127 127),Z660,Z660⟩,⟨Z1798,Z6076,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R Z7199 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3677⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5524,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1957,Z6372,Z1957,Z1957⟩,⟨(R Z2757 u50 50),(R (R Z7431 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4056⟩⟩,⟨⟨⟨Z276,Z4969,Z276,Z276⟩,⟨(R u89 Z1342 89),Z5734,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2185 u74 74),(R Z6742 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3105⟩,⟨⟨Z518,Z5107,Z518,Z518⟩,⟨(R u32 Z1579 32),(R Z5861 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6932,Z2340,Z2340⟩,Z3454⟩,⟨⟨Z705,Z5360,Z705,Z705⟩,⟨Z1834,Z6168,Z1834,Z1834⟩,⟨(R u113 Z2516 113),(R Z7226 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩,⟨⟨Z989,Z5555,Z989,Z989⟩,⟨(R u55 Z1993 55),Z6448,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2803 55),(R (R Z7572 u21 21) u85 85),(R u55 Z2803 55),(R u55 Z2803 55)⟩,(R Z4767 u127 127)⟩⟩,⟨⟨⟨Z310,Z4993,Z310,Z310⟩,⟨Z1411,Z5776,Z1411,Z1411⟩,⟨Z2227,(R Z6764 u68 68),Z2227,Z2227⟩,Z3167⟩,⟨⟨Z563,(R Z5191 u127 127),Z563,Z563⟩,⟨(R u96 Z1644 96),Z5950,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R Z7039 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3515⟩,⟨⟨Z749,Z5405,Z749,Z749⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6208 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7270 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3827⟩,⟨⟨(R Z1116 u21 21),Z5574,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2041 48),Z6560,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7653 u21 21) u85 85),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,(R Z4875 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4901 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R Z5580 u127 127),Z1140,Z1140⟩,⟨(R u48 Z2050 48),Z6580,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7659 u21 21) u85 85),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z330,Z4999,Z330,Z330⟩,⟨(R u32 Z1431 32),(R Z5782 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R Z6777 u68 68),Z2233,Z2233⟩,Z3223⟩,⟨⟨Z590,Z5197,Z590,Z590⟩,⟨(R u96 Z1653 96),(R Z5976 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R Z7045 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3533⟩,⟨⟨Z771,(R Z5414 u127 127),Z771,Z771⟩,⟨Z1900,(R Z6232 u74 74),Z1900,Z1900⟩,⟨Z2671,Z7297,Z2671,Z2671⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4929,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1210 32),(R Z5679 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6656,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2998 u114 114) u126 126),Z7774,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z349,Z5021,Z349,Z349⟩,⟨(R u89 Z1504 89),(R Z5812 u126 126),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R Z6815 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨Z646,Z5280,Z646,Z646⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6036 u74 74),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z7162,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3649⟩,⟨⟨Z920,(R Z5487 u127 127),Z920,Z920⟩,⟨Z1932,Z6320,Z1932,Z1932⟩,⟨(R u113 Z2713 113),(R (R Z7341 u21 21) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4945,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5712,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2156,(R Z6725 u68 68),Z2156,Z2156⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z5053 u127 127),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u96 Z1547 96),(R Z5834 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R Z6901 u74 74),Z2326,Z2326⟩,Z3424⟩,⟨⟨Z668,Z5334,Z668,Z668⟩,⟨Z1811,Z6100,Z1811,Z1811⟩,⟨(R u112 Z2478 112),(R Z7206 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3706⟩,⟨⟨Z971,Z5537,Z971,Z971⟩,⟨Z1963,Z6398,Z1963,Z1963⟩,⟨Z2764,Z7454,Z2764,Z2764⟩,Z4100⟩⟩,⟨⟨⟨Z288,Z4974,Z288,Z288⟩,⟨Z1379,(R Z5748 u126 126),Z1379,Z1379⟩,⟨Z2202,(R (R Z6750 u68 68) u74 74),Z2202,Z2202⟩,(R Z3126 u57 57)⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5147 u127 127),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R Z5866 u126 126),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6961,Z2345,Z2345⟩,Z3465⟩,⟨⟨Z724,Z5374,Z724,Z724⟩,⟨Z1847,(R Z6178 u74 74),Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3771⟩,⟨⟨Z1015,Z5561,Z1015,Z1015⟩,⟨Z2010,(R (R Z6468 u21 21) u85 85),Z2010,Z2010⟩,⟨(R u55 Z2841 55),Z7609,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4905,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1147 u88 88),(R Z5584 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u112 Z2065 112),Z6600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R (R Z7664 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z334,Z5004,Z334,Z334⟩,⟨(R u96 Z1445 96),(R Z5787 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R Z6790 u68 68),Z2240,Z2240⟩,Z3234⟩,⟨⟨(R Z614 u74 74),(R Z5221 u127 127),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3589⟩,⟨⟨Z775,Z5423,Z775,Z775⟩,⟨Z1907,Z6260,Z1907,Z1907⟩,⟨(R Z2676 u114 114),Z7304,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3854⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4933,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u32 Z1219 32),(R Z5686 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2116,Z6680,Z2116,Z2116⟩,Z3009⟩,⟨⟨Z353,Z5031,Z353,Z353⟩,⟨Z1519,(R (R Z5816 u126 126) u127 127),Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z651,Z5288,Z651,Z651⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨(R u48 Z2458 48),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3660⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5503,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1946,Z6340,Z1946,Z1946⟩,⟨Z2736,Z7375,Z2736,Z2736⟩,Z3875⟩⟩,⟨⟨⟨Z247,Z4949,Z247,Z247⟩,⟨(R Z1328 u25 25),Z5721,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2164,(R (R Z6731 u68 68) u74 74),Z2164,Z2164⟩,Z3077⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z5072 u127 127),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1559 96),(R Z5849 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2330,Z2330⟩,Z3433⟩,⟨⟨Z676,(R Z5338 u126 126),Z676,Z676⟩,⟨Z1815,Z6120,Z1815,Z1815⟩,⟨(R u112 Z2484 112),(R Z7214 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3733⟩,⟨⟨Z981,Z5543,Z981,Z981⟩,⟨Z1971,Z6416,Z1971,Z1971⟩,⟨(R (R Z2785 u114 114) u126 126),(R (R Z7504 u21 21) u85 85),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4979,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1397 89),(R Z5760 u127 127),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2208,(R (R Z6755 u68 68) u74 74),Z2208,Z2208⟩,(R (R Z3152 u126 126) u127 127)⟩,⟨⟨Z548,(R Z5171 u127 127),Z548,Z548⟩,⟨(R u96 Z1606 96),(R (R Z5871 u126 126) u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3500⟩,⟨⟨Z739,(R Z5380 u126 126),Z739,Z739⟩,⟨(R Z1866 u68 68),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2626 u119 119),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3794⟩,⟨⟨Z1030,(R Z5565 u127 127),Z1030,Z1030⟩,⟨Z2021,(R (R Z6488 u21 21) u85 85),Z2021,Z2021⟩,⟨(R (R Z2888 u88 88) u119 119),(R (R Z7645 u21 21) u85 85),(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩,(R Z4825 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4921,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u55 Z1168 55),(R Z5624 u127 127),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u112 Z2073 112),Z6620,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7670 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z341,Z5013,Z341,Z341⟩,⟨(R u96 Z1452 96),(R Z5795 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6796 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z621,Z5231,Z621,Z621⟩,⟨Z1712,(R Z6008 u68 68),Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5453 u127 127),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1919,Z6276,Z1919,Z1919⟩,⟨Z2681,Z7327,Z2681,Z2681⟩,Z3859⟩⟩,⟨⟨⟨(R u2 Z155 2),Z4937,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u89 Z1284 89),(R Z5697 u127 127),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2131,Z6708,Z2131,Z2131⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z366,(R Z5035 u127 127),Z366,Z366⟩,⟨(R u32 Z1523 32),(R Z5826 u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2306,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2306,Z2306⟩,Z3384⟩,⟨⟨Z656,Z5307,Z656,Z656⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6064,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3668⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5513,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1954,(R (R Z6356 u21 21) u85 85),Z1954,Z1954⟩,⟨Z2754,(R (R Z7424 u21 21) u85 85),Z2754,Z2754⟩,Z3880⟩⟩,⟨⟨⟨Z262,Z4966,Z262,Z262⟩,⟨(R u89 Z1335 89),Z5728,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2179,(R Z6738 u68 68),Z2179,Z2179⟩,Z3101⟩,⟨⟨Z472,Z5093,Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z5858 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,(R Z6914 u74 74),Z2335,Z2335⟩,Z3446⟩,⟨⟨Z694,Z5355,Z694,Z694⟩,⟨Z1822,Z6148,Z1822,Z1822⟩,⟨(R u113 Z2512 113),(R Z7219 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨(R Z985 u81 81),(R Z5550 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1977,Z6432,Z1977,Z1977⟩,⟨(R u55 Z2795 55),(R (R Z7568 u21 21) u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z4737⟩⟩,⟨⟨⟨Z300,(R Z4990 u127 127),Z300,Z300⟩,⟨(R u89 Z1401 89),Z5771,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2223,(R (R Z6759 u68 68) u74 74),Z2223,Z2223⟩,(R Z3157 u127 127)⟩,⟨⟨Z560,Z5187,Z560,Z560⟩,⟨(R u32 Z1635 32),Z5922,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2360 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨Z746,Z5393,Z746,Z746⟩,⟨Z1873,(R Z6200 u74 74),Z1873,Z1873⟩,⟨Z2647,(R Z7256 u74 74),Z2647,Z2647⟩,Z3823⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5570 u126 126),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z2028 u119 119),Z6544,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2921 113),(R (R Z7650 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4925,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R Z5652 u126 126) u127 127),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2084,Z6636,Z2084,Z2084⟩,⟨(R (R Z2993 u114 114) u126 126),(R (R Z7680 u21 21) u85 85),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z345,Z5017,Z345,Z345⟩,⟨Z1466,Z5807,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3318⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5257 u127 127),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6028 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7139,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5473,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,Z6300,Z1924,Z1924⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7336 u21 21) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4941,Z161,Z161⟩,⟨(R u89 Z1299 89),(R Z5703 u126 126),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2136,(R Z6715 u68 68),Z2136,Z2136⟩,(R Z3046 u127 127)⟩,⟨⟨Z379,(R Z5046 u127 127),Z379,Z379⟩,⟨(R u32 Z1533 32),(R Z5830 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z6841 u68 68),Z2313,Z2313⟩,Z3394⟩,⟨⟨Z664,Z5323,Z664,Z664⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R Z7200 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3699⟩,⟨⟨Z967,Z5526,Z967,Z967⟩,⟨Z1958,Z6380,Z1958,Z1958⟩,⟨Z2758,(R (R Z7432 u21 21) u85 85),Z2758,Z2758⟩,Z4060⟩⟩,⟨⟨⟨Z277,Z4970,Z277,Z277⟩,⟨(R Z1359 u74 74),Z5739,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R Z6745 u68 68),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3108⟩,⟨⟨Z519,Z5111,Z519,Z519⟩,⟨(R u32 Z1580 32),(R (R Z5862 u126 126) u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6939,Z2341,Z2341⟩,Z3455⟩,⟨⟨Z706,(R Z5362 u127 127),Z706,Z706⟩,⟨Z1837,(R Z6172 u74 74),Z1837,Z1837⟩,⟨(R u113 Z2518 113),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3764⟩,⟨⟨Z993,(R Z5557 u126 126),Z993,Z993⟩,⟨(R u55 Z1994 55),(R (R Z6456 u21 21) u85 85),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2807 55),(R (R Z7573 u21 21) u85 85),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z4768⟩⟩,⟨⟨⟨Z320,Z4994,Z320,Z320⟩,⟨Z1413,(R Z5777 u126 126),Z1413,Z1413⟩,⟨Z2228,(R (R (R Z6767 u21 21) u68 68) u85 85),Z2228,Z2228⟩,Z3180⟩,⟨⟨Z564,(R (R Z5192 u126 126) u127 127),Z564,Z564⟩,⟨(R u96 Z1646 96),(R Z5956 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z7040 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3527⟩,⟨⟨Z761,(R Z5407 u127 127),Z761,Z761⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6212 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7271 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3828⟩,⟨⟨(R Z1117 u21 21),(R Z5576 u127 127),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u48 Z2044 48),Z6564,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R (R Z7654 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28699 ok28699)
