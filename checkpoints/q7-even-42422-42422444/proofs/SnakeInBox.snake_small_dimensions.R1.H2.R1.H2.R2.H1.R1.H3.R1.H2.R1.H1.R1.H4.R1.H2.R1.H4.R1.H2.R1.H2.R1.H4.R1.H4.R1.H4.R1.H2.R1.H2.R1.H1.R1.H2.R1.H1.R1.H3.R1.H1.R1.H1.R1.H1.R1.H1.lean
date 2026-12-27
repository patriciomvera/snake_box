import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s10457 : Store4 := (node (node (node (node (node (lf 1335431) (lf 14564384967) (lf 102265521111098) (lf 1335431)) (node (lf 14698373277) (lf 1007723) (lf 111061680865316) (lf 14698373277)) (node (lf 16174686377) (lf 3318163) (lf 16174686377) (lf 16174686377)) (node (lf 178125984563269) (lf 3219847) (lf 178125984563269) (lf 178125984563269))) (node (node (lf 9597722763) (lf 14564368537) (lf 9298077833243826683932) (lf 9597722763)) (node (lf 160532187643941) (lf 1080994218401956012) (lf 160532187643941) (lf 160532187643941)) (node (lf 16510337207) (lf 3359007) (lf 16510337207) (lf 16510337207)) (node (lf 128107668906121) (lf 918823944382414872) (lf 128107668906121) (lf 128107668906121))) (node (node (lf 43433863553039) (lf 1826911) (lf 8707502790911056789516) (lf 43433863553039)) (node (lf 828759099802157192) (lf 2007157) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8389107741) (lf 3211591) (lf 8389107741) (lf 8389107741)) (node (lf 129756131049668) (lf 819747502097350696) (lf 129756131049668) (lf 129756131049668))) (node (node (lf 96766755192968) (lf 15705358498) (lf 1605700) (lf 96766755192968)) (node (lf 12752126127) (lf 135805122822326) (lf 12752126127) (lf 12752126127)) (node (lf 8523341855) (lf 3260771) (lf 8523341855) (lf 8523341855)) (node (lf 5436448841) (lf 95668451344430) (lf 5436448841) (lf 5436448841)))) (node (node (node (lf 13355835527) (lf 16577650887) (lf 109962102554696) (lf 13355835527)) (node (lf 119859250954378) (lf 16846250187) (lf 9224471026222716846154) (lf 119859250954378)) (node (lf 942133) (lf 3514795) (lf 942133) (lf 942133)) (node (lf 14228750533) (lf 3383707) (lf 14228750533) (lf 14228750533))) (node (node (lf 1663115) (lf 1827035) (lf 78074452492296) (lf 1663115)) (node (lf 98967322140834) (lf 7583948847) (lf 98967322140834) (lf 98967322140834)) (node (lf 8120639529) (lf 3178789) (lf 8120639529) (lf 8120639529)) (node (lf 1486246157188956235) (lf 756694358065217564) (lf 1486246157188956235) (lf 1486246157188956235))) (node (node (lf 113810124972175) (lf 8523603999) (lf 90169483231246) (lf 113810124972175)) (node (lf 1044936280432255112) (lf 13724936101522781667380) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16980091067) (lf 3195211) (lf 16980091067) (lf 16980091067)) (node (lf 1695823) (lf 981877088682983464) (lf 1695823) (lf 1695823))) (node (node (lf 12080873624) (lf 1908841) (lf 1933420) (lf 12080873624)) (node (lf 1450033) (lf 2056315) (lf 1450033) (lf 1450033)) (node (lf 12819292335) (lf 3211631) (lf 12819292335) (lf 12819292335)) (node (lf 1753300) (lf 927840490224205876) (lf 1753300) (lf 1753300)))) (node (node (node (lf 40133852274697) (lf 8120901717) (lf 1135023665269669972) (lf 40133852274697)) (node (lf 1286285) (lf 59930564993069) (lf 1286285) (lf 1286285)) (node (lf 12685058213) (lf 3490065) (lf 12685058213) (lf 12685058213)) (node (lf 1035941177416278150) (lf 783715955024183312) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 95118293082253) (lf 16846119115) (lf 127552476479496) (lf 95118293082253)) (node (lf 19730448430) (lf 13577312604388730732592) (lf 19730448430) (lf 19730448430)) (node (lf 12416639129) (lf 3211559) (lf 12416639129) (lf 12416639129)) (node (lf 1053962173263995018) (lf 810737553727979550) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 7600842271574514024582) (lf 14967038159) (lf 127552879132686) (lf 7600842271574514024582)) (node (lf 846773498580074636) (lf 16443408564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12684992669) (lf 3391835) (lf 12684992669) (lf 12684992669)) (node (lf 5302181903) (lf 918828892922937388) (lf 5302181903) (lf 5302181903))) (node (node (lf 153937533927449) (lf 66527500509225) (lf 135253084520516) (lf 153937533927449)) (node (lf 11879702701) (lf 138004414546106) (lf 11879702701) (lf 11879702701)) (node (lf 1564861) (lf 3342709) (lf 1564861) (lf 1564861)) (node (lf 1531287651155116117) (lf 900819991971561526) (lf 1531287651155116117) (lf 1531287651155116117)))) (node (node (node (lf 756688309946753158) (lf 14564384981) (lf 131952335110256) (lf 756688309946753158)) (node (lf 12819095695) (lf 139104396091565) (lf 12819095695) (lf 12819095695)) (node (lf 516151) (lf 3490073) (lf 516151) (lf 516151)) (node (lf 40136939708425) (lf 756694357796782104) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 918828891648401546) (lf 6241820701) (lf 127552476479496) (lf 918828891648401546)) (node (lf 7046766601) (lf 132506990739632) (lf 7046766601) (lf 7046766601)) (node (lf 137451705696443) (lf 3260741) (lf 137451705696443) (lf 137451705696443)) (node (lf 42336231399437) (lf 1134996726899245086) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 97316511015049) (lf 1818840) (lf 8707773007988211138574) (lf 97316511015049)) (node (lf 1062952877763625100) (lf 66528440148023) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 4228341815) (lf 3514795) (lf 4228341815) (lf 4228341815)) (node (lf 122059683872910) (lf 900815593925050414) (lf 122059683872910) (lf 122059683872910))) (node (node (lf 14563877001) (lf 128108541313192) (lf 135255768875116) (lf 14563877001)) (node (lf 11879686313) (lf 139105067245805) (lf 11879686313) (lf 11879686313)) (node (lf 1548465) (lf 3449251) (lf 1548465) (lf 1548465)) (node (lf 2007253) (lf 963870386754863158) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1335435) (lf 16577667287) (lf 102265521160250) (lf 1335435)) (node (lf 14698373279) (lf 876619) (lf 111063962566726) (lf 14698373279)) (node (lf 16174686353) (lf 3350935) (lf 16174686353) (lf 16174686353)) (node (lf 178126521434181) (lf 3416479) (lf 178126521434181) (lf 178126521434181))) (node (node (lf 1155211) (lf 977398781112287384) (lf 9298113862040845713436) (lf 1155211)) (node (lf 160532187676709) (lf 1135037413930401964) (lf 160532187676709) (lf 160532187676709)) (node (lf 3825655833) (lf 3440927) (lf 3825655833) (lf 3825655833)) (node (lf 1663051) (lf 954852741401444376) (lf 1663051) (lf 1663051))) (node (node (lf 43433863667727) (lf 6376087631) (lf 1146892) (lf 43433863667727)) (node (lf 1044936280432255140) (lf 68727597867093) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12685107381) (lf 3227975) (lf 12685107381) (lf 12685107381)) (node (lf 112713499443340) (lf 900812295390167080) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 96766755176584) (lf 16577798375) (lf 1622086) (lf 96766755176584)) (node (lf 11812593806) (lf 135805122822326) (lf 11812593806) (lf 11812593806)) (node (lf 12819325111) (lf 3309923) (lf 12819325111) (lf 12819325111)) (node (lf 5436416017) (lf 1135002774548742190) (lf 5436416017) (lf 5436416017)))) (node (node (node (lf 108861181722759) (lf 1108007568621101254) (lf 1080977171206242382) (lf 108861181722759)) (node (lf 119859250970762) (lf 1941613) (lf 9224480056511715786868) (lf 119859250970762)) (node (lf 942135) (lf 3547567) (lf 942135) (lf 942135)) (node (lf 179225630408775) (lf 734170311808974864) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 1155085) (lf 16846119115) (lf 8559928836122088685576) (lf 1155085)) (node (lf 98967590576290) (lf 8523472943) (lf 98967590576290) (lf 98967590576290)) (node (lf 8120639513) (lf 3227941) (lf 8120639513) (lf 8120639513)) (node (lf 1486246157188972619) (lf 819744752848519196) (lf 1486246157188972619) (lf 1486246157188972619))) (node (node (lf 113810124955783) (lf 14967070935) (lf 8560027918612425900046) (lf 113810124955783)) (node (lf 59926403915789) (lf 139104664330421) (lf 59926403915789) (lf 59926403915789)) (node (lf 12685058221) (lf 3244363) (lf 12685058221) (lf 12685058221)) (node (lf 5302214727) (lf 1080956280485314600) (lf 5302214727) (lf 5302214727))) (node (node (lf 14228357272) (lf 66528037642313) (lf 1998964) (lf 14228357272)) (node (lf 3288702993) (lf 139105067032763) (lf 3288702993) (lf 3288702993)) (node (lf 12819292319) (lf 3285391) (lf 12819292319) (lf 12819292319)) (node (lf 1786068) (lf 98966986227764) (lf 1786068) (lf 1786068)))) (node (node (node (lf 40134926016521) (lf 5973385241) (lf 117658683899990) (lf 40134926016521)) (node (lf 1548445) (lf 68726792233005) (lf 1548445) (lf 1548445)) (node (lf 16443154597) (lf 3375385) (lf 16443154597) (lf 16443154597)) (node (lf 1035945575462789254) (lf 819744752043212816) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 112710479126669) (lf 6241869901) (lf 134149546344456) (lf 112710479126669)) (node (lf 1384489) (lf 16175169768) (lf 1384489) (lf 1384489)) (node (lf 12416622761) (lf 3326247) (lf 12416622761) (lf 12416622761)) (node (lf 1053962173398212746) (lf 819744752982736926) (lf 1053962173398212746) (lf 1053962173398212746))) (node (node (lf 10035389090457605750796) (lf 14967038111) (lf 129751902421006) (lf 10035389090457605750796)) (node (lf 1062952877965025444) (lf 138554908508340) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16980091053) (lf 3318163) (lf 16980091053) (lf 16980091053)) (node (lf 122609439694991) (lf 810743601377476654) (lf 122609439694991) (lf 122609439694991))) (node (node (lf 1261056277933662216) (lf 131957033582792) (lf 134153707094086) (lf 1261056277933662216)) (node (lf 11879702697) (lf 68727732084845) (lf 11879702697) (lf 11879702697)) (node (lf 1564857) (lf 3252619) (lf 1564857) (lf 1564857)) (node (lf 12544308438262711230532) (lf 918834390481076278) (lf 12544308438262711230532) (lf 12544308438262711230532)))) (node (node (node (lf 900803498022609030) (lf 14564384969) (lf 138549404860536) (lf 900803498022609030)) (node (lf 14966841503) (lf 132507057627309) (lf 14966841503) (lf 14966841503)) (node (lf 974903) (lf 3522841) (lf 974903) (lf 974903)) (node (lf 57729259986953) (lf 783715955561054232) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 918828892453707914) (lf 8389369933) (lf 9076842994153359736840) (lf 918828892453707914)) (node (lf 128105521160357) (lf 958579) (lf 128105521160357) (lf 128105521160357)) (node (lf 1548349) (lf 3293509) (lf 1548349) (lf 1548349)) (node (lf 59928551710733) (lf 89620801896478) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 792713258540826760) (lf 23757471850) (lf 1343524) (lf 792713258540826760)) (node (lf 1433647) (lf 69826975031351) (lf 1433647) (lf 1433647)) (node (lf 4228341791) (lf 3162467) (lf 4228341791) (lf 4228341791)) (node (lf 5436465229) (lf 927837191689322542) (lf 5436465229) (lf 5436465229))) (node (node (lf 118759605084296) (lf 1925227) (lf 135256305746036) (lf 118759605084296)) (node (lf 11879686289) (lf 139105000128700) (lf 11879686289) (lf 11879686289)) (node (lf 1515697) (lf 3506553) (lf 1515697) (lf 1515697)) (node (lf 16443449557) (lf 1080963977066709046) (lf 16443449557) (lf 16443449557))))) (node (node (node (node (lf 10872766598) (lf 14967038151) (lf 1080973872671359048) (lf 10872766598)) (node (lf 102265185861770) (lf 16846266603) (lf 134153707094086) (lf 102265185861770)) (node (lf 3959873589) (lf 3449251) (lf 3959873589) (lf 3959873589)) (node (lf 178126521466949) (lf 3506557) (lf 178126521466949) (lf 178126521466949))) (node (node (lf 1171595) (lf 1794139) (lf 9298113888429124780108) (lf 1171595)) (node (lf 99517413531813) (lf 8523751503) (lf 99517413531813) (lf 99517413531813)) (node (lf 8120639543) (lf 3473695) (lf 8120639543) (lf 8120639543)) (node (lf 50033081294923) (lf 89620399194136) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 87420906365063) (lf 8523604047) (lf 108861046964236) (lf 87420906365063)) (node (lf 1044931881915941000) (lf 66528305913909) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12685107373) (lf 3293511) (lf 12685107373) (lf 12685107373)) (node (lf 129756131049612) (lf 918826693899681832) (lf 129756131049612) (lf 129756131049612))) (node (node (lf 14295474329) (lf 15638257863) (lf 1654858) (lf 14295474329)) (node (lf 104465417232526) (lf 13872496543863466033208) (lf 104465417232526) (lf 104465417232526)) (node (lf 12819325103) (lf 3342691) (lf 12819325103) (lf 12819325103)) (node (lf 7583965201) (lf 95668451393582) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 1122313) (lf 1777753) (lf 113260637388878) (lf 1122313)) (node (lf 156136825651229) (lf 68726792478797) (lf 156136825651229) (lf 156136825651229)) (node (lf 7852171301) (lf 3440913) (lf 7852171301) (lf 7852171301)) (node (lf 179226167279687) (lf 734173610343907344) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 24740957921293) (lf 1794251) (lf 90169080578056) (lf 24740957921293)) (node (lf 19730382888) (lf 1648379043382935598) (lf 19730382888) (lf 19730382888)) (node (lf 12416639157) (lf 3326245) (lf 12416639157) (lf 12416639157)) (node (lf 120410416455883) (lf 756694358199435294) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 6420178585566483398790) (lf 14967070927) (lf 108861181181966) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 16913440980) (lf 103915460010125) (lf 103915460010125)) (node (lf 12685058205) (lf 3293515) (lf 12685058205) (lf 12685058205)) (node (lf 43435743043599) (lf 92369916461096) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 14228553880) (lf 66528037642281) (lf 2015350) (lf 14228553880)) (node (lf 3288670225) (lf 138555311341786) (lf 3288670225) (lf 3288670225)) (node (lf 860289795624386718) (lf 3506545) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1786070) (lf 1135006073083625524) (lf 1786070) (lf 1786070)))) (node (node (node (lf 40134926082057) (lf 5973286937) (lf 117658683949142) (lf 40134926082057)) (node (lf 157234323775502) (lf 13429788191944845393964) (lf 157234323775502) (lf 157234323775502)) (node (lf 1098981675520925860) (lf 3408153) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1646665) (lf 900809545336029200) (lf 1646665) (lf 1646665))) (node (node (lf 774704907479523466) (lf 6241820749) (lf 135249057988616) (lf 774704907479523466)) (node (lf 2751766537) (lf 16175169712) (lf 2751766537) (lf 2751766537)) (node (lf 12416622745) (lf 3473729) (lf 12416622745) (lf 12416622745)) (node (lf 1679437) (lf 954852741804097566) (lf 1679437) (lf 1679437))) (node (node (lf 10035389090457605734408) (lf 1585318752055656528) (lf 7453367389375915655182) (lf 10035389090457605734408)) (node (lf 1062946280693858444) (lf 69827109511255) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16980091037) (lf 3375457) (lf 16980091037) (lf 16980091037)) (node (lf 122609439662223) (lf 819750800632234030) (lf 122609439662223) (lf 122609439662223))) (node (node (lf 1261056277933662216) (lf 131957033582760) (lf 137452510462026) (lf 1261056277933662216)) (node (lf 11879702673) (lf 14020088513050138345532) (lf 11879702673) (lf 11879702673)) (node (lf 1564849) (lf 3408249) (lf 1564849) (lf 1564849)) (node (lf 1777877) (lf 927841589735833654) (lf 1777877) (lf 1777877)))) (node (node (node (lf 900812294115631238) (lf 14564384921) (lf 10939777144) (lf 900812294115631238)) (node (lf 122058542669966) (lf 139104127393965) (lf 122058542669966) (lf 122058542669966)) (node (lf 12752191671) (lf 3391773) (lf 12752191671) (lf 12752191671)) (node (lf 57729259970569) (lf 819744752580083736) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 1171471) (lf 6241755165) (lf 9224470989938833129480) (lf 1171471)) (node (lf 128104984289417) (lf 974963) (lf 128104984289417) (lf 128104984289417)) (node (lf 8389107765) (lf 3342661) (lf 8389107765) (lf 8389107765)) (node (lf 59928551661581) (lf 774711505823563816) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 79724123619464) (lf 1892515) (lf 127554355527716) (lf 79724123619464)) (node (lf 385039) (lf 16577773782) (lf 385039) (lf 385039)) (node (lf 4228309039) (lf 3195235) (lf 4228309039) (lf 4228309039)) (node (lf 5436465225) (lf 954858789453594670) (lf 5436465225) (lf 5436465225))) (node (node (lf 12550660253) (lf 893035) (lf 137455329034356) (lf 12550660253)) (node (lf 16174686381) (lf 139105000063164) (lf 16174686381) (lf 16174686381)) (node (lf 104466222612656) (lf 3539321) (lf 104466222612656) (lf 104466222612656)) (node (lf 16443416773) (lf 100066497855542) (lf 16443416773) (lf 16443416773))))) (node (node (node (node (lf 9597689991) (lf 16577716439) (lf 109962102505544) (lf 9597689991)) (node (lf 119857371906186) (lf 15906726091) (lf 137454792163436) (lf 119857371906186)) (node (lf 450613) (lf 3482023) (lf 450613) (lf 450613)) (node (lf 14228717765) (lf 3539325) (lf 14228717765) (lf 14228717765))) (node (node (lf 13624270987) (lf 12765696389844770185290) (lf 8559919828922833928200) (lf 13624270987)) (node (lf 810742502202319010) (lf 8523751471) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 3825639449) (lf 3522847) (lf 3825639449) (lf 3825639449)) (node (lf 1486246156383649867) (lf 89620399243288) (lf 1486246156383649867) (lf 1486246156383649867))) (node (node (lf 96217938927759) (lf 6375989279) (lf 1163278) (lf 96217938927759)) (node (lf 1044936279962452104) (lf 68727329169461) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12685107357) (lf 3342663) (lf 12685107357) (lf 12685107357)) (node (lf 129756131000460) (lf 927833893154439208) (lf 129756131000460) (lf 129756131000460))) (node (node (lf 14295670941) (lf 16577781959) (lf 1900648) (lf 14295670941)) (node (lf 12752117902) (lf 13872496542763149099064) (lf 12752117902) (lf 12752117902)) (node (lf 12819325087) (lf 3244397) (lf 12819325087) (lf 12819325087)) (node (lf 14631485652) (lf 819754099167117364) (lf 14631485652) (lf 14631485652)))) (node (node (node (lf 22541666230281) (lf 5973385289) (lf 113260637438030) (lf 22541666230281)) (node (lf 1279072875734867980) (lf 68726792478765) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 134702591025317) (lf 3457297) (lf 134702591025317) (lf 134702591025317)) (node (lf 179226167328839) (lf 756694357259911184) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 42333143965709) (lf 2056411) (lf 1114120) (lf 42333143965709)) (node (lf 19730448424) (lf 1974385) (lf 19730448424) (lf 19730448424)) (node (lf 12416639145) (lf 3162407) (lf 12416639145) (lf 12416639145)) (node (lf 1053955576194228362) (lf 783715955963707422) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 7600770206283894702214) (lf 14967070879) (lf 111060204470286) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 16913440948) (lf 130303739076749) (lf 130303739076749)) (node (lf 16980091061) (lf 3391829) (lf 16980091061) (lf 16980091061)) (node (lf 5302214671) (lf 1134999476013858856) (lf 5302214671) (lf 5302214671))) (node (node (lf 14228553884) (lf 62129453998121) (lf 2048122) (lf 14228553884)) (node (lf 7583703057) (lf 138555311341754) (lf 7583703057) (lf 7583703057)) (node (lf 1441185969646010416) (lf 3277173) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1744981) (lf 837769597188259894) (lf 1744981) (lf 1744981)))) (node (node (node (lf 84122371432583) (lf 8120901657) (lf 131952335061104) (lf 84122371432583)) (node (lf 1288081174635470862) (lf 139104396091597) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1499191) (lf 3424537) (lf 1499191) (lf 1499191)) (node (lf 57729259987013) (lf 734173610880778264) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 918820095555379338) (lf 8389369941) (lf 111059801817096) (lf 918820095555379338)) (node (lf 7046766629) (lf 16175136944) (lf 7046766629) (lf 7046766629)) (node (lf 1531963) (lf 3178821) (lf 1531963) (lf 1531963)) (node (lf 59928551710789) (lf 89620801847326) (lf 59928551710789) (lf 59928551710789))) (node (node (lf 79724190736521) (lf 1827033) (lf 8707745986390446866446) (lf 79724190736521)) (node (lf 1062952877965025420) (lf 69827109511223) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1564735) (lf 3408225) (lf 1564735) (lf 1564735)) (node (lf 122059683872966) (lf 837765199141748782) (lf 122059683872966) (lf 122059683872966))) (node (node (lf 12416393353) (lf 1080992019110232232) (lf 135255500439656) (lf 12416393353)) (node (lf 16174686383) (lf 14020088509751603462204) (lf 16174686383) (lf 16174686383)) (node (lf 1548473) (lf 3424633) (lf 1548473) (lf 1548473)) (node (lf 1745093) (lf 954863187500105782) (lf 1745093) (lf 1745093)))) (node (node (node (lf 900812294652502150) (lf 14564368585) (lf 7822338307344378200092) (lf 900812294652502150)) (node (lf 1351843) (lf 1135039063399416012) (lf 1351843) (lf 1351843)) (node (lf 16510288055) (lf 3490077) (lf 16510288055) (lf 16510288055)) (node (lf 128106595131529) (lf 900809545872900120) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 43432789811215) (lf 8389369885) (lf 78074720927756) (lf 43432789811215)) (node (lf 128105521160329) (lf 1007731) (lf 128105521160329) (lf 128105521160329)) (node (lf 4094009373) (lf 3162439) (lf 4094009373) (lf 4094009373)) (node (lf 130305886871693) (lf 783718705078321192) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 96766755192972) (lf 1925283) (lf 135250937036836) (lf 96766755192972)) (node (lf 104465417232526) (lf 16577773750) (lf 104465417232526) (lf 104465417232526)) (node (lf 4228309023) (lf 3228003) (lf 4228309023) (lf 4228309023)) (node (lf 5436465169) (lf 1080959579020197934) (lf 5436465169) (lf 5436465169))) (node (node (lf 14698143901) (lf 7315742795) (lf 137455463252086) (lf 14698143901)) (node (lf 11879653521) (lf 139104597409980) (lf 11879653521) (lf 11879653521)) (node (lf 46734412161093) (lf 3187075) (lf 46734412161093) (lf 46734412161093)) (node (lf 1761367) (lf 100066497904694) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 524288 in
private def p10457 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7fc2478182870305e40bd81148463072c118832f031506be197833b031606bc0c041f783ee0e12130c1f90709035e10e806a81a3035c13080d0848f091c04b42158022048c10a807285730a7c25d82a0841f05240be41f383f207a20bfc20f02fe07ca0adc15b012d071e14b82b90702071a205c12300e50f9e10e8258840f081c0f642f785ee01aa1c5c395013e10b41f340138836003e007801307150a9e1ed840b054e103a077c3fb01de0e4a216c42d021a10ca218c0110785106e04f8431016e10b21cac11b0869004e009839e801f003c00a839488230f0400a83f087db05cc07043378006059419b4233846607a2162c41b08220b141f644cf80f201aa21dc3cb079a09ac1e1435181f2127214cc1490271031e14580cb0376031a093c09f01f2049a0a2c09f024f0514068408f824e01ca017c02f011d034e0a9809f053203f4069431781e20382121c0030286059a0edc1030569069612181db034901c618b807080ef030c0998076868f046c21d418783ee061a19bc087028e04e2056c3470159095619b8094804f001c0134233849607aa110c21d044207a2113c0ff00c506960d2823304aa0d4411344cd825a0472265c17102390ed61da800482a303e40a842c982620b22252c12d09491326081805e830f061c0f444c7843212e61258258830f12e40c344c584f209cc080849c82cf04e40b380868987000c0488086897312c40f5428984ba04cc13c424f810a093c044422b851208aa24ac007092906c601481b0836700a40d9447580f601b2156c13502290656156819485470be41514195868212340c58195015906c614481b083670a240d9438785f20a7a0cac0b303290abe00f801b01fe030a156c2af05590df617c82ec86f30a04141847486c309e41a9c101056907560ea8258869f05d406942318506096a0d8c23103610cfe0e6833f06c5027612b809c8637017c00c419786360e1a064c1bd032d029e06480a6836708c40d943398332062a19ac09100d500e607e810300710cae08a814d00d50bde09a82c9843a01ea14ac06100690a4e0a181148147028c14a82f706550a4618f81b281cb03d4072408d811a0df2147c199069d08ae115827584ea06ca083c0b7015f0d9419683030142041c057427f816e043405041a984fe06a2146c10d05260a340c2833d06720cb419a828f01450a36148828d06a50a4e1b0836506f20cd419682c90526028a06fc0f701bd031e04f84b8818b031c0bd80c485cb085c17242f5847e0bd2260c17502f6047225fc16901bd0c2e10481ec811f0c2c047416f860e05ba25ec01f00c10a3e14782c88977054c07880d0897303541e844b7845a07b21c4c289071109d60f6827503d512d6070804c81b309240b08096819f033c05540d581aa05e406c44b3895a007a172c12b05c912c612584ac895f06e40c0424d849a09440f644ad84360962255c1cf03550dc60b3809c84eb086418f41b584ba09d20d7c1b5039206ba1a9c2c906a60dc2251c22f010d020e12f82ed01060bba24ac057003500ee048803a87bf0cc424b42a5800e12620f2c3e5054a0f7a077c21103ca03ba130c28504c105460a880d684ef03dc15a4195832a09da248c0f500c5123e0f781e8836f08bc0f641a9836e06a2087c1cd034d02ee05d810f0151121e08d849687130bc4176814905fd04860d5822503d5047e0908173023d06a60d4822503d607bc0c24385845e07aa1c1c2b504e50e060cf818686e7061c1b7c21904b10dae0a982fe84c3027c1304367804602440444363839a063a0fec09100dd06260fe818886af04bc251435580520e021a8c38306a10cd61b5836e85ef0dcc1b3425b86c6096a12ac35704a909f61aa825482df0cd40b740e78502039a09ec13d05ed029609980a4814f027c05340ab813e02aa073c27d090d038e071817501cd0d6e1ad825a86ff0c040d5822503da07fc248433f892a06aa18cc33f06fe0c62158c2b103150e0611681b286f312ac0c2436186c2096a1b4c38106d10d961b2825a86bb0d7412d4197832e060203bc07700d90dd6081806086b3055417e42f582820bd219bc32106250c9e10d831f84a2096217bc237058e0bda188c1f903d507961b68359062103be07781e500a50c56131826086170e141ac831e811b0c2c193407580ea0c540464319866e0612013c02700090c5e1bc831686130dec184831900e10c3e1ac8318860f0c1c187432187120c82054c09f0151019e03382cc863b123c12d4315863a0e0c18a430d80520012182c055061a0c1418b8072869f0634158c18309260cfa108c0ef03ca0ac20f8c2c3042208dc17381f1069e0dd21a9c32d01450ca619480ae86770d4c19d431b86160c6a255c25b066e0dfc1ad44a9804a022a253c023000912660128004814b03e405280c083e7095424c81f2894b058c0be44a382d20472250c17b093f05cc06f449d813e030224dc02300690dde182837689330d5c1a7c383069d0a8e14282a2868b052c08a4333850a0982197c35306890ca6194832e86070c0c19943478666063c181834686970dcc1a5432d86060cb2198c25b06620e041ae449781ba02c2194c37f06510d361a9834c86030d3412d830106c512561a0834889270dfc19b40218042001c002449184b6063c247c35d06830e041a0435f86be096a246c3810661) (ReplayFast.packedGroup 6 0x27c1c0812d0462053c08a402f805e003c001805b0075023e06a825880ef037421f402f80b600bc00980010006023c03b8227017e01340db82510362076205fc09f01e60fb40604077811e00bc0db8001013e094419382590432087400d80ff017e01da047c1b7005e0944000808f01a70f9c259408f836e00bc04f808f04a20462047c05b036e00bc128801302e605ec07081b100c60004001804d03b1016e0db802f04a20c9c000809f04b2086410e805b065201b40bd813305120adc259812900c60b6421c405b811e06dc017825104b2087410c809f00660ca40098001000605cc0bd84b500b5023e0db808f005d016e0db825103b206b40df8388805f004c0db825f013e00bc07a817302ca00c41788259098e03aa017c02f0006004c0008051088d016604f8448805f004c02b804100060004028809f00b204dc0828085005e0e040a682ad022a0244099831b00b5016606e83db07ae06cc0db800104ba07440e78059028a12b40c8848280b3004c02080030002014417581e509861322018c1b704be092c178402f87a60fa402183b0801f004c0db800300b2003c018802f014b086c12c824b010d015e1d983f500860f52017c059001e00c400080a501a6015c155802f003d015e02c800f014a015c0db821d04b209440a280e305a9034e12e827300b2003c0528031036e034c0a282590432133a052c059001e029401881b704be027c18b81730526059411c82f905e20d14263806e814b003c07d806100b2003c0188013036e00040018051011f094412c80118432035a007c013036e000409f8219043a086c00d800f01de000400180db009a027c062823702520374228400f800206dc09f821b043a006c10c820d00b200ac04f825d001e03e40628351014a09cc0b980d3056a03dc1f1828b07220f641ee839b07a60044047400f84ba09e407680f1062e038c15b829302d200f414582df001d04a6136843a81db0b641c883d907c20e6c1df80ed03c604a4182413f836e0c7c09f80d3002600040018140836b0c7c0db413f828a0962093c25f05da020417740fd836e035610e80d1843201b202cc13f024e034404f80d5053a03f40a281b704be01640a981ad05d9016600180130002013c07180d1013e035414e80fd05360076000801d036a000c026804100b20aa20a9c373038501661368058828b06dc12f824b05d9050602782da824f027c06a80d1053a097c093413f813e0354068829d04be03ec09f4127824e0bba07ec1b704be12c417640d184be034406980fd027f051417740d1813e03540db825f0572034412881e481a3097404f80d504be0a7c0a980d102f609c40db811984b20dbc075c21d0651010602080dd07b50166153842a802708bc009404784b2087402f805d01fe12ca009c013036e097c1b882f08027004c024804703ca004c04f81b701d6086408c8059056a08f410e800104a612cc15b80bf817e0ca208cc0130092011c0db80eb0436087410c81e502060adc077c03700d903ae0db825304b1004e0db825307ce004a041c2df041500de12e82890989003e000801b0422003c136834701dd004e1378012806b0e6407583cc802701a40018013006a00dc041829d05960daa075c21705c90156129836e805b06dc1b7823c80270004184801b05ee0ba410a8013005a0404017c13300d100b604f83cd07820f0c1cc838f075204ac00881e3005a0ef401780d4805b04fc075802d02320152017c28b01a60a6c1e783c50476050401782f480270004184801b04ba02cc13c8012842b0004184801b05ee0974139838705160d3c108c0010036027c12e8273018a0f041e18399071e10ec1e5821106da0c3c10a43878002006c04f825d04e6031406a838707860e641de838f08760ea4008802d084d0e1e12e82730002006c1a7c00f04da10e2165c2cb00d50c260db825309590bde137816b023a04c40968068834b06941e342e582560c241724101813e097424e80c5020209ca0a7c14f05dd0b6e07181e485b3003c1c7843107310b5606981e4855f0b7408f42ad813e0ab2149c09f02e20d3a138c25f070d09be12f807f00fa0bc2124c26f0492104a137c293082a0b5c1fc426d84da105c137840684db09b41388404834b0f341cc83c50792085c0d2416f88b2115c0dc844081ef03dc0704119823205ba020c2af075e01041c642af808600fc1c842a987960f1c15483be81eb000400180e101c603d402742ab8002027c15740b9817202d420d40b9813e106c05c845c854f02e404f80b50895019e04f814d00ce0452149c2d505b20ffa124c41d05b60ff211fc133047d079615381e505560aa420c423f813e0a4a11ec2f9059908e60b282ee846f03f415b417f849205fa109c2f703d10716089806e832f024424d413d85f20712047c08f032e04f20f0c1e1042608dc11c84208427078420f823f0849078611a823b047a108a0e0c2970381023e109808e82ff078411a817e86fb03742234285850a0df2219c11305a10816102825886e3094c1b8432b850612aa118c1430949069e079849f0181042e0e782830372069a084c19b04610286085810901410ca6195806c81430ca405040a3837a032c051442d857a0aec23d4089810e0dc404441838306096a197c2bf057612220e6c1cd06fd063615f82bb0915060e197833b031a)) (q (ReplayFast.packedGroup 6 0x9740008007032200fc1d280b3001a005401b80a5079900fe16b812505ce0e9c059819b08c500c6007800300a202140aa82fb05820d6400383f5073a0ff41f783ff07660fdc1f882450062077401f815b06460c841bb827d05ce08d41358060807f0ecc00383f5007a00fc02b80e50725018e12e82df08d901861f9829707f500ce009803300b3092c01a4051801e0a62019c00f0006021c04581550271004e0038001000605cc0ba80610026096401980350496022c02c804980a2017c023c041088d00d612e82dd023e0252019c00304ba00cc0b1808b04960aba019c0950496130a00ec3e507c20b5c1ea4013801e05c417d81fb041a0184023800f02e20bec160817500020b4419a80350026017c00d8037013e05cc0ba80010036030416c8007006605a415b801c8067097416f808e8027011c0b88173001e0bec19a8061058205d40ab80070002000c01e804f00a6018c0b4800d055609a40098033006201cc189830f06420dec173840d048e0eda01ac0070002097410d804900e2014c0b482e3049201d401a4071800205d418d825d05ba047c12480710069018602381750002026c04c825900c202b410f8049066a0c6a056c0ad001e05c404d8259008e0bec0fd8222815b018404d82590132011c0ba800104360dbc00d833500bd018612e809b04b205ac16f8099008e05d40b9809f0182018404a821b0099025612e808385be00aa026c2d9011d011e023807904b208cc007817103f20bea023c04702e6095c03d400784ba001c19382af000e0c9c12e82e3009901d604f845f00e202dc0d0847680e3027c22f80b50869013600383270055012604f817302ea03040d080c2808f088412c402b849211b2003c00703da08b4126825d0002064c0eb4007800209440038259043a08640158335008d00ae015800104a2096410e801f05b210ba015c25107ce094412c800704a2000410c833500da011c099801b0201001e04f80ad01b600ac08f84c10196001c09780c10092080c05f40078056130406580ad01b60944000800304b20864068812d023a02640268335000d00ae06b8083015a00f4128825d04b2083410e802b020209e403a808f017a057403880b9073101c6080825d04f200c405c83ad012a01c419140bd88220e72047c25d04f20e5420d83c080eb094412c8219002307ac03f80108057094412c821d010602b406d8049005605b412e8259043a0aac1398001003e02f41348495001a0864106803d011e08fc16082cd038e00cc018807306260c3c190837b05ce107406c83b68057094412c821d0002007c04182ab017a09a424a8049001a0864106803d000605f409d80c5028605240a38087045a054c0f08075074600ac01940758062031c03a80b3075503161288259043a012425480c5045a075a063c00100060edc1da81f10771020e12880010106096410e8219003e04cc0364083810605ec05680db04a2000400180c704b208640088335000e013403f81ea818f020c128813301a902ce0af8255081502b6063825103fe072400080ad0166034c0ff81c9018e02b4059825d04f202e2041c2c904a2097410e81d50105035e12e82de819709441f340c788c6031610081d4817f0004001831f00a1012e26084be80270974139829700250126024804b003502c61008204814b027c0624097801e0994199400780be018c003801e80ef0cc4058406f805208aa02dc21d097101660b2820e80a70094028403b83a6096201cc21300dd00be0fd82d0805b0aec146402b83de00ba00cc2bd0319003e00c81b7001e086410e82d104ae00b410d800104ba00ac099810100360aac07f838280670e5c1cf83a3074e05fc1d04031824604ac1fe402b836e003c10d825d04f200ac09484668057003c0db821b04ba09e412b8019005a0aca009c36104e5003e00c800f00660a8c01c81b5005600f40098259006200ec0ed8040806700e40da802b007a00cc00c8013036e000c12f825d09720964148814500620a140e082b300a60dd401d804080a7067c13c4039836a00ac01e82da805706dc18f80130002000c015825900620b6c028816501e900ae12c80390032004c0db80010006097c120824b028a0a441428277056a0ebc02883db07ca03a408181610722077c04b8325060e014c015813d00b100ee0b280de8073000c00980db000206d402880dd036e097c12c824b028a0a4402d81e5036e00641258285001e000c15a8039031200ea02dc019050a036c007813d03ca0ad4081819680b3027c224844f08a6031c21f403b80b201dc01d83d102de06ec0de84548077032c2294033806600640db825904a2092c142835303c900ce07980e102ca00c412c402f805e0b1416183ea805f0b1c1624019805e016c05f81310032049c0344019817e05ec0b980e1005e04c40978177036e016c00780130002000c12f825d05fe006401982a1056e09e419380510076017a019c0e1002606dc000800301ae014402f84bd0066029206bc25101ab0dbc0364019817e05dc17f817b02e6038401781b700b6006414b81e504a203f412c40198026000405f817b02e60384001804d005e04bc0988019036e003c12f825d05d20a8415b8279064e086c02082590496069421480b500b102fe01784c1005e06dc04f80bf02fa058c0188118817f132c017405b84be) (ReplayFast.packedGroup 5 0xc7419c4021898e082c1298086802306bc12d4009804200240084021804202c425b402180421192014c22d005209d201ac10d05e6028a015c1f90865008622382830042099c10481cf0616089401581aa80430a0c01a803f004210b401e403f850600d41308187008e00fc2384047806a098408d842d07bd00fe2168046806b00d4133820906160894195802b8692123401582e2806b00d401f404786b60d7c1ae8493069612340d4848708f1010e054815101550106013845a807f068c1bc803d87be046c2364037857e0aec23e4035857a0afc23f402f822602ec0fc802f08e900ce0fa8258804f009c0db838503fe07bc00081f7006610bc147846080670e140db8219040a118a016c0a1015d009e0c38447004e008c048822f036e128c1298088804f110c0378465004e11840dc838504c207bc0c2833d065a119c13f846a804f11840dc8027036e0e140ff81ef06320d8a013c027070a098404b81ef08d600b4234402784c2121415d80268063121c236400d83a20374006402b822e125a013c10b05060c02010c1f9047900760cc82b1003a062a00fc1cb06fd00761a181ef06960482000c0010549006e0008026802b0004186401380020082008c0010931003e00084a6801b0da40ca40078372043a002c0010629000e0028001806a000410e825904a6000c125808700ca07aa000c00d013e09740078001000e0b340368329025a12c40414007801e131c01a40018022003c03f8091001a001c000800304ba004c00f8015009e0b6421480410942019c03682cf098e012c170838a802b001c000805d0922014a009c011001e01fc048800d000e000404f801301fe017c0298015098e0b3403681330651005612e83570105004e008800f00fe001c0008003013e013c00d81a7008d003e007800301160974009801505ba0b7c129811d04b204b40684015801e047c00a8259005608640f54015823e000c04582530055004e0088091001a000412e817302ea026c04c816b00ce096402f82df00da087c00d81010099003e00880910126001c0078001000601f40408139066e05d40244011801e01a400882590026016412140138006093a008c1f500d500360068013002a094c0088258802b07a4009c013001a015404a4013801a004c12e811d002a01541574015801e05dc09682d105f500360098051001e000c042815505f600cc12c803506de0b44266800f00060144042815505f60b4401a821d04360834160800700c600c401b8015001a103416b840e801b003401e804301c6007200ac3b705ae0eea006c159002a091c046800c806f100416b8402802b101c16b8408801b))) (q (q (ReplayFast.packedGroup 4 0x24231804f001a0154008401983f2044c169400d801a0a1c014400d8086002c00d804f006e013c073836506ba096c181833b088e00c4006804c802308b402b400b8016013c023400b830e118402780190016016402b822d003200ac004804f006e1194233804b08c5002e0058025003200ac004804f006e110c12d833b08ce118c217819d003a004425784648033061c00c8460803b013c01b803f085d0066027801900aa015c1148091006600e200cc00b005e0024027801d00320d741a0801f085e118c12d833b0332060423281b90885007e004822d06aa072401d81f503ce07fc0c78462803b00bc0278037001210bc01f84628017002c00ac18708c1002e00a800f0012002a00ac02b009e00541bc803d003a014c004825b069a11340858444803b072c027801d003e0aec15f843c8033001400c403d8012013c1bc832f086e120c01e81d1089d010e089804300a10056004801480b305e40bb8111019a029a02bc0910046059c1b3405582220334055404f8056013a029c2bb001211ca027c04f057611aa027c06f009d01460fc81c4809f0024231801f08c900c60188446809b110c23380c908d1005600580148097042421740498012118a01fc27b007d007e141801e808f0a04237401183320042006c263001900fe0cc8182807b) (ReplayFast.packedGroup 3 0xa1c232400988b602d400c40038046000c0fa8009012209641148207004207b2001c1fd066a04d400780910046005c001808700b607a200bc017012200e200bc38503fa052c02b8229066a01e412c40038122008c0cb8003008a0a5403d81750139000e0118197002e000a005c00b0069006e00581cc8033002c01640158016041a009c00b067d00460058076801b001c020400b8506001c023806f004e1202003c0150092001c006804f00220de4005401180aa044c00c80cf05f9002e02780370016001c009800d08ca073422340078092002c000804f005600341bc800d009e00dc12d8465069a111c0038442801b)) (q (ReplayFast.packedGroup 1 0xe0008003062207cc112822d03fe111c009846480070004006845b030e000c01b80150022046c237844708c2110c235846708da002c00284690036) (ReplayFast.packedGroup 0 0xe012422d8019016a000c217800106f9000e0018009085d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10457 : (runProg 5 (evenMask 217) (s10457,get4 s10457 0) p10457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h55 h66 h75 h83 h85 h89 h104 h110 h114 h119 h121 h124 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6245 u11 11) u21 21) u75 75) u85 85)
  have u80 := (R (R (R (R Z6246 u11 11) u21 21) u75 75) u85 85)
  have u64 := (R (R (R (R Z6247 u11 11) u21 21) u75 75) u85 85)
  have u128 := (R (R (R (R Z6248 u11 11) u21 21) u75 75) u85 85)
  have u74 := (R (R (R (R (R Z7176 u10 10) u11 11) u21 21) u75 75) u85 85)
  have u77 := (R (R (R (R (R Z7295 u11 11) u13 13) u21 21) u75 75) u85 85)
  have u19 := (R (R (R (R (R Z7320 u11 11) u21 21) u75 75) u83 83) u85 85)
  have u105 := (R (R (R (R (R Z7336 u11 11) u21 21) u41 41) u75 75) u85 85)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u51 := (R u55 (R u49 (R u19 Z2588 19) 49) 55)
  have good : Claims4 f s10457 := ⟨⟨⟨⟨⟨(R u65 Z26 65),(R u105 Z2217 105),(R Z4542 u124 124),(R u65 Z26 65)⟩,⟨(R u77 Z654 77),(R u55 (R u49 Z2692 49) 55),(R (R Z7504 u21 21) u85 85),(R u77 Z654 77)⟩,⟨(R u96 Z1245 96),Z3326,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3868,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u65 Z221 65),(R u112 Z2281 112),Z5163,(R u65 Z221 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2783 u114 114),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z3460,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z1864,Z4086,Z1864,Z1864⟩⟩,⟨⟨Z310,Z2401,Z6896,Z310⟩,⟨(R Z1036 u83 83),Z2946,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u32 Z1535 32),Z3644,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z1971 u104 104) u110 110),Z4266,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R (R Z7333 u11 11) u21 21) u75 75) u85 85),(R (R Z404 u80 80) u104 104)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z3049 u121 121) u124 124),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u32 Z1582 32),Z3771,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2041 48),(R Z4410 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u105 Z2229 105),(R Z4586 u127 127),(R u65 Z127 65)⟩,⟨(R u77 (R Z669 u73 73) 77),(R u113 Z2724 113),Z7816,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u25 (R u9 Z1264 9) 25),Z3337,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3881,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u105 (R u77 Z2334 77) 105),(R (R Z6736 u21 21) u85 85),(R u77 (R u65 Z238 65) 77)⟩,⟨(R (R Z933 u66 66) u114 114),(R u55 Z2797 55),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1431 32),Z3488,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z1896 u5 5) u33 33),Z4126,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨Z335,(R u48 Z2411 48),(R (R Z7083 u21 21) u85 85),Z335⟩,⟨(R Z1040 u83 83),(R Z2971 u50 50),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u96 Z1549 96),Z3663,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z1977,Z4294,Z1977,Z1977⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z2628,(R (R (R (R Z7338 u11 11) u21 21) u75 75) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1201,Z3105,Z1201,Z1201⟩,⟨(R u96 Z1603 96),Z3820,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z4438,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩⟩⟩,⟨⟨⟨Z159,(R u48 Z2254 48),Z4666,Z159⟩,⟨(R u77 (R u74 Z702 74) 77),Z2744,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u74 Z1350 74),Z3397,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z1814 u97 97),Z3994,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z287,(R u77 Z2341 77),(R (R Z6773 u11 11) u75 75),Z287⟩,⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R Z2866 u64 64),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,⟨(R u96 Z1445 96),Z3500,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z1922 u97 97),Z4202,(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩,⟨⟨Z352,(R u112 Z2432 112),(R (R Z7112 u21 21) u85 85),Z352⟩,⟨(R Z1142 u85 85),(R (R (R Z2996 u114 114) u121 121) u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u96 Z1559 96),Z3735,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u55 Z1996 55),Z4334,(R u55 Z1996 55),(R u55 Z1996 55)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u16 16),Z2648,(R (R Z7360 u11 11) u75 75),(R (R (R Z588 u10 10) u11 11) u16 16)⟩,⟨(R u96 Z1229 96),(R (R Z3157 u121 121) u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u96 Z1643 96),Z3849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z4474,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u112 Z2269 112),(R Z4718 u127 127),(R Z188 u66 66)⟩,⟨(R u77 Z764 77),Z2775,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u25 (R u19 Z1371 19) 25),Z3437,(R u25 (R u19 Z1371 19) 25),(R u25 (R u19 Z1371 19) 25)⟩,⟨Z1822,Z4058,Z1822,Z1822⟩⟩,⟨⟨(R Z296 u66 66),(R u48 Z2361 48),(R (R Z6823 u21 21) u85 85),(R Z296 u66 66)⟩,⟨(R u19 Z999 19),(R (R Z2892 u104 104) u128 128),(R u19 Z999 19),(R u19 Z999 19)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3637,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1931,Z4246,Z1931,Z1931⟩⟩,⟨⟨Z385,(R (R u112 (R (R (R Z2487 u80 80) u104 104) u110 110) 112) u128 128),Z7147,Z385⟩,⟨(R Z1146 u85 85),Z3009,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u32 Z1573 32),Z3763,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2027 u104 104) u119 119),Z4382,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩⟩,⟨⟨(R u74 Z606 74),(R (R Z2678 u114 114) u124 124),(R (R Z7390 u11 11) u75 75),(R u74 Z606 74)⟩,⟨(R u96 Z1238 96),Z3189,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1649 96),Z3861,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z4490,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u105 Z2218 105),(R Z4550 u127 127),(R u65 Z29 65)⟩,⟨(R u77 Z660 77),(R u55 (R u49 Z2693 49) 55),(R (R Z7652 u21 21) u85 85),(R u77 Z660 77)⟩,⟨(R u96 Z1247 96),Z3328,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3875,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R Z2292 u124 124),Z5176,(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z2785 u114 114),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1419 32),Z3463,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z1871,Z4094,Z1871,Z1871⟩⟩,⟨⟨Z320,(R u48 Z2403 48),(R (R (R (R Z6920 u11 11) u21 21) u75 75) u85 85),Z320⟩,⟨(R Z1037 u83 83),Z2958,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u96 Z1546 96),Z3645,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z1972 u104 104) u110 110),Z4274,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u113 Z2603 113),(R (R (R (R Z7334 u11 11) u21 21) u75 75) u85 85),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z3051 u121 121) u127 127),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u96 Z1599 96),Z3773,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2048 48),Z4414,(R u48 Z2048 48),(R u48 Z2048 48)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),(R Z2240 u75 75),Z4634,(R (R Z139 u75 75) u83 83)⟩,⟨(R u77 (R Z670 u73 73) 77),Z2734,Z7852,(R u77 (R Z670 u73 73) 77)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z3339,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3974,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z247,(R u105 Z2338 105),Z6742,Z247⟩,⟨(R (R Z934 u66 66) u114 114),(R u55 Z2807 55),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1432 32),Z3491,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z1897 u5 5) u33 33),Z4142,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z344,(R u112 Z2428 112),Z7089,Z344⟩,⟨Z1114,Z2991,Z1114,Z1114⟩,⟨(R u96 Z1556 96),Z3665,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u55 Z1989 55),Z4298,(R u55 Z1989 55),(R u55 Z1989 55)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z2645,(R (R (R (R Z7340 u11 11) u21 21) u75 75) u85 85),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1215 32),Z3141,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u96 Z1604 96),Z3823,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z4458 u124 124),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩⟩⟩,⟨⟨⟨Z160,(R u48 Z2255 48),(R Z4682 u124 124),Z160⟩,⟨(R u77 (R u74 Z703 74) 77),Z2754,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u74 Z1353 74),Z3432,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z1815 u97 97),Z4002,(R Z1815 u97 97),(R Z1815 u97 97)⟩⟩,⟨⟨Z288,(R u48 Z2350 48),(R (R Z6776 u11 11) u75 75),Z288⟩,⟨Z989,(R (R (R Z2887 u104 104) u119 119) u128 128),Z989,Z989⟩,⟨(R u96 Z1450 96),Z3506,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z1923 u97 97),Z4206,(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩,⟨⟨(R Z377 u16 16),(R u112 Z2434 112),(R (R Z7113 u21 21) u85 85),(R Z377 u16 16)⟩,⟨(R Z1143 u85 85),(R (R Z2997 u114 114) u121 121),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u96 Z1560 96),Z3756,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2018,Z4370,Z2018,Z2018⟩⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R (R Z2675 u114 114) u124 124),(R (R Z7367 u11 11) u75 75),(R (R Z590 u11 11) u16 16)⟩,⟨(R u96 Z1232 96),Z3163,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u96 Z1644 96),Z3854,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2162 u10 10),Z4478,(R Z2162 u10 10),(R Z2162 u10 10)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R u112 Z2273 112),(R Z4722 u124 124),(R Z189 u66 66)⟩,⟨(R u77 Z766 77),Z2776,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u25 (R u19 Z1375 19) 25),Z3439,(R u25 (R u19 Z1375 19) 25),(R u25 (R u19 Z1375 19) 25)⟩,⟨Z1828,Z4066,Z1828,Z1828⟩⟩,⟨⟨(R Z298 u66 66),(R u48 Z2362 48),Z6872,(R Z298 u66 66)⟩,⟨Z1030,(R u49 (R u25 Z2902 25) 49),Z1030,Z1030⟩,⟨Z1519,Z3639,Z1519,Z1519⟩,⟨Z1934,(R Z4250 u127 127),Z1934,Z1934⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R (R Z7308 u11 11) u21 21) u75 75) u85 85),(R Z400 u80 80)⟩,⟨Z1148,Z3018,Z1148,Z1148⟩,⟨(R u32 Z1575 32),Z3765,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2032 48),Z4390,(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z2681,(R (R Z7395 u11 11) u75 75),(R (R Z616 u75 75) u80 80)⟩,⟨(R u96 Z1241 96),(R (R Z3207 u110 110) u128 128),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u96 Z1652 96),Z3863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u74 Z2178 74),Z4498,(R u74 Z2178 74),(R u74 Z2178 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u105 Z2226 105),Z4574,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R u77 (R Z665 u73 73) 77),(R u113 Z2712 113),(R (R Z7657 u21 21) u85 85),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u25 Z1255 25),Z3333,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3878,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z2295,Z5800,(R u77 (R u65 Z231 65) 77)⟩,⟨Z920,(R u55 Z2795 55),Z920,Z920⟩,⟨(R u32 Z1420 32),Z3464,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z1873,(R Z4110 u124 124),Z1873,Z1873⟩⟩,⟨⟨Z331,(R u48 Z2409 48),(R (R Z6973 u21 21) u85 85),Z331⟩,⟨(R Z1038 u83 83),Z2962,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u96 Z1547 96),Z3649,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z1974 u104 104) u110 110),Z4278,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩⟩,⟨⟨(R u74 Z498 74),(R u113 Z2604 113),(R (R (R (R Z7335 u11 11) u21 21) u75 75) u85 85),(R u74 Z498 74)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z3075 u64 64),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1600 96),Z3774,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2050 48),(R Z4418 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨Z141,Z2242,(R Z4638 u124 124),Z141⟩,⟨(R (R (R Z694 u10 10) u13 13) u16 16),Z2742,(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,⟨(R u25 Z1316 25),Z3394,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3982,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z261,(R u105 (R u77 Z2339 77) 105),(R (R Z6765 u11 11) u75 75),Z261⟩,⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R u55 (R Z2810 u51 51) 55),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,⟨(R u96 Z1440 96),Z3496,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1899,Z4190,Z1899,Z1899⟩⟩,⟨⟨Z347,(R u112 Z2429 112),(R (R Z7109 u21 21) u85 85),Z347⟩,⟨Z1138,(R (R (R Z2993 u114 114) u121 121) u124 124),Z1138,Z1138⟩,⟨(R u96 Z1557 96),Z3668,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z1990,(R Z4302 u124 124),Z1990,Z1990⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z2646,(R (R (R (R Z7341 u11 11) u21 21) u75 75) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1218 32),(R (R Z3152 u121 121) u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1624 u127 127),Z3831,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z4462,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩⟩⟩,⟨⟨⟨Z161,(R u48 Z2260 48),(R Z4690 u127 127),Z161⟩,⟨(R (R (R Z745 u11 11) u13 13) u16 16),(R Z2759 u50 50),(R (R (R Z745 u11 11) u13 13) u16 16),(R (R (R Z745 u11 11) u13 13) u16 16)⟩,⟨(R Z1355 u89 89),Z3433,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z1818,Z4010,Z1818,Z1818⟩⟩,⟨⟨(R Z294 u66 66),(R u48 Z2359 48),(R (R Z6777 u11 11) u75 75),(R Z294 u66 66)⟩,⟨(R u19 Z992 19),(R (R (R Z2890 u104 104) u119 119) u128 128),(R u19 Z992 19),(R u19 Z992 19)⟩,⟨(R u96 Z1451 96),Z3617,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1924,Z4226,Z1924,Z1924⟩⟩,⟨⟨(R Z379 u16 16),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z7129,(R Z379 u16 16)⟩,⟨(R Z1144 u85 85),Z3005,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u96 Z1561 96),Z3758,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2021,Z4374,Z2021,Z2021⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z2676 u114 114) u124 124),(R (R Z7376 u11 11) u75 75),(R (R Z591 u10 10) u16 16)⟩,⟨(R u96 Z1235 96),(R Z3182 u64 64),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u96 Z1645 96),Z3859,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z4482,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u112 Z2275 112),(R (R Z4726 u124 124) u127 127),(R Z190 u66 66)⟩,⟨(R (R Z775 u75 75) u80 80),Z2780,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z3452,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z1834,Z4074,Z1834,Z1834⟩⟩,⟨⟨Z300,(R u48 Z2363 48),Z6882,Z300⟩,⟨Z1034,(R u49 (R u25 Z2908 25) 49),Z1034,Z1034⟩,⟨(R u32 Z1532 32),Z3641,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1943,Z4254,Z1943,Z1943⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u113 Z2514 113),(R (R Z7314 u11 11) u75 75),(R (R Z401 u80 80) u104 104)⟩,⟨(R u55 (R u19 Z1167 19) 55),(R (R (R Z3046 u121 121) u124 124) u127 127),(R u55 (R u19 Z1167 19) 55),(R u55 (R u19 Z1167 19) 55)⟩,⟨(R u32 Z1577 32),Z3767,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2035 48),Z4394,(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩,⟨⟨(R u77 Z647 77),(R u55 (R u49 Z2682 49) 55),(R (R Z7396 u11 11) u75 75),(R u77 Z647 77)⟩,⟨(R u96 Z1242 96),(R (R Z3208 u110 110) u128 128),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3864,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u74 Z2182 74),(R Z4502 u124 124),(R u74 Z2182 74),(R u74 Z2182 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u105 Z2227 105),(R Z4578 u124 124),(R u65 Z115 65)⟩,⟨(R u77 (R Z666 u73 73) 77),(R u113 Z2713 113),(R (R Z7681 u21 21) u85 85),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z3335,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3879,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2319 u13 13),Z6725,(R u65 Z233 65)⟩,⟨(R Z931 u114 114),(R u55 Z2796 55),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1425 32),Z3467,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z4118 u127 127),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨Z334,(R u48 Z2410 48),(R (R (R (R Z7056 u11 11) u21 21) u75 75) u85 85),Z334⟩,⟨(R Z1039 u83 83),Z2965,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u96 Z1548 96),Z3651,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z1976 u104 104) u110 110),Z4282,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩⟩,⟨⟨(R u74 Z504 74),(R u113 Z2615 113),(R (R (R (R Z7337 u11 11) u21 21) u75 75) u85 85),(R u74 Z504 74)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z3078 u64 64),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u96 Z1601 96),Z3813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z4422,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩⟩⟩,⟨⟨⟨Z158,(R u48 Z2253 48),(R Z4646 u127 127),Z158⟩,⟨(R (R Z697 u10 10) u16 16),Z2743,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1348,Z3395,Z1348,Z1348⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3986,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z262,(R u105 (R u77 Z2340 77) 105),(R (R (R (R Z6767 u11 11) u21 21) u75 75) u85 85),Z262⟩,⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),Z2840,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,⟨(R u96 Z1444 96),Z3498,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z1920 u97 97),Z4198,(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩,⟨⟨Z348,(R u112 Z2431 112),(R (R Z7110 u21 21) u85 85),Z348⟩,⟨Z1140,(R (R (R Z2994 u114 114) u121 121) u124 124),Z1140,Z1140⟩,⟨(R u96 Z1558 96),Z3708,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u55 Z1993 55),Z4306,(R u55 Z1993 55),(R u55 Z1993 55)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z2647,(R (R (R (R Z7342 u11 11) u21 21) u75 75) u85 85),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1221 32),(R (R Z3153 u121 121) u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3847,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨Z2136,Z4470,Z2136,Z2136⟩⟩⟩,⟨⟨⟨Z172,(R u48 Z2261 48),(R Z4710 u124 124),Z172⟩,⟨(R (R Z749 u11 11) u16 16),Z2774,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1360,Z3434,Z1360,Z1360⟩,⟨Z1821,Z4054,Z1821,Z1821⟩⟩,⟨⟨(R Z295 u66 66),(R u48 Z2360 48),(R (R Z6821 u21 21) u85 85),(R Z295 u66 66)⟩,⟨(R u19 Z993 19),(R (R (R Z2891 u104 104) u119 119) u128 128),(R u19 Z993 19),(R u19 Z993 19)⟩,⟨Z1466,Z3632,Z1466,Z1466⟩,⟨Z1930,(R Z4242 u124 124),Z1930,Z1930⟩⟩,⟨⟨Z380,(R u112 Z2473 112),Z7132,Z380⟩,⟨(R Z1145 u85 85),Z3006,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1572,Z3759,Z1572,Z1572⟩,⟨(R (R Z2024 u104 104) u119 119),Z4378,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩⟩,⟨⟨(R u74 Z605 74),(R Z2677 u114 114),(R (R Z7386 u11 11) u75 75),(R u74 Z605 74)⟩,⟨(R u96 Z1236 96),(R Z3184 u64 64),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u96 Z1648 96),Z3860,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z4486,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u112 Z2279 112),Z5158,(R Z191 u66 66)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2781 u114 114),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z3456,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z1860,Z4082,Z1860,Z1860⟩⟩,⟨⟨Z309,(R u48 Z2364 48),(R (R Z6889 u21 21) u85 85),Z309⟩,⟨Z1035,(R u49 (R u25 Z2911 25) 49),Z1035,Z1035⟩,⟨(R u32 Z1533 32),Z3642,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z1960,Z4258,Z1960,Z1960⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u113 Z2517 113),(R (R Z7318 u11 11) u75 75),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R (R Z3047 u121 121) u124 124) u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u32 Z1578 32),Z3769,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2039 48),Z4406,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨(R u77 Z648 77),(R u49 Z2687 49),(R (R Z7397 u11 11) u75 75),(R u77 Z648 77)⟩,⟨(R u96 Z1244 96),(R (R Z3210 u110 110) u128 128),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1723,Z3866,Z1723,Z1723⟩,⟨Z2189,(R Z4510 u127 127),Z2189,Z2189⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10457 ok10457)
