import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27358 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 1360121175547961382) (lf 8043537106642709839900) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1504253957957607498) (lf 13154656324) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 139654084739278) (lf 137455329034356) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 43433863553039) (lf 119859854393379) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9372026940224896368670) (lf 12685058213) (lf 12685058213)) (node (lf 9003002018649834406084) (lf 9224254817156718952456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372063017957968363702)) (node (node (lf 50031738707979) (lf 1116985074618228776) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 9298140900131284402234) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 111060204470286) (lf 6241869853) (lf 6241869853)) (lf 9445881521099733975230)) (node (node (lf 1324083581899038754) (lf 1135024762163740707) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 11953832472922519257092) (lf 725164211931660302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876163) (lf 115459727441956) (lf 1876163) (lf 1876163)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 2105452) (lf 7583965261) (lf 7583965261)) (lf 16443662547)) (node (node (lf 927837191354318991) (lf 1134986279256350736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655849) (lf 9150566937645734903848) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 78074720927756) (lf 5973401625) (lf 5973401625)) (lf 9445854496202495295672)) (node (node (lf 85837127663781805736280076) (lf 1144008871808360492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 90170288537626) (lf 16980353181) (lf 16980353181)) (lf 3293443)) (node (node (lf 57727112241189) (lf 1144052856904466556) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 1098966829294845966) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1892519) (lf 111061815083046) (lf 1892519) (lf 1892519)) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 9150341752166807830558) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1157559260223012968) (lf 50033618231379) (lf 50033618231379)) (lf 1675407238955171892)) (node (node (lf 7674638256168252850312) (lf 918820090991370268) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 9371864819434403758126) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 107761535320076) (lf 16711884953) (lf 16711884953)) (lf 140204578660539)) (node (node (lf 999887088878043278) (lf 1144021519950659638) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 516145) (lf 1157502079175065608) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 7748515301152875118618) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 128105521160359) (lf 8043708236831480463376) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829040082955) (lf 1157560354500165658) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803241) (lf 111063828348996) (lf 136905372803241) (lf 136905372803241)) (lf 3424585))) (node (node (node (lf 81000834017446539126980612) (lf 3342715) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950966136868) (lf 7896044219945569435678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230532) (lf 7231763262812585050120) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69827109511223)) (node (node (lf 152837888065560) (lf 963857187447791646) (lf 152837888065560) (lf 152837888065560)) (node (lf 16845889723) (lf 8855401025763917086774) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 8559982882616152113166) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792889672658288700)) (node (node (lf 29140078370853) (lf 1117004865827602499) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 725164211797442572) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 9224416956638909235226) (lf 1826977) (lf 1826977)) (lf 3277083)) (node (node (lf 1523884) (lf 6346391615862070296604) (lf 1523884) (lf 1523884)) (node (lf 59928551661581) (lf 1098968479837356068) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 134153975529546) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)))) (node (node (node (node (lf 548875) (lf 3228003) (lf 548875) (lf 548875)) (node (lf 1360121175480778766) (lf 6862999529118679597084) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027448523) (lf 1044942876494856260) (lf 14027448523) (lf 14027448523)) (node (lf 139653413453998) (lf 9224471026222716846154) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 9961593097067841052682) (lf 783705504496336912) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7986405415) (lf 8855256902879259574312) (lf 7986405415) (lf 7986405415)) (node (lf 12618104422856315822162) (lf 9127690248) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 66528440393833)) (node (node (lf 10404369013426501148682) (lf 810742494416699427) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 134149948997646) (lf 8389369933) (lf 8389369933)) (lf 1056889)) (node (node (lf 96218610196615) (lf 1117012562409111587) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 747675612126429198) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056343867586) (lf 135250937036836) (lf 133056343867586) (lf 133056343867586)) (lf 3522857))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703087) (lf 9371864809538799108124) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 17248993398) (lf 7583965201) (lf 7583965201)) (lf 2023667)) (node (node (lf 26939175854093) (lf 783709902542848024) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 9372080988917983051816) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 84671790792716) (lf 8120901705) (lf 8120901705)) (lf 69827377979451)) (node (node (lf 12684861581) (lf 963865983540813870) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 9150666042126304673878) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 9002749782979330211866) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 57727112224777) (lf 6862900443329807499280) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 738678859909857306) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 134151559610406) (lf 66528037642281) (lf 66528037642281)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 8043564129339985739806) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 135250735710316) (lf 120410953392339) (lf 120410953392339)) (lf 139104933028021)) (node (node (lf 14295670937) (lf 1134992876326117404) (lf 14295670937) (lf 14295670937)) (node (lf 67624059232283) (lf 9372062977818008420398) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 115458116829196) (lf 67626206978075) (lf 67626206978075)) (lf 1144052860663316666)) (node (node (lf 1318945) (lf 1135009369000796218) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 738678858701897736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 111061009776666) (lf 14966972575) (lf 14966972575)) (lf 3522833)) (node (node (lf 128105521160357) (lf 6862891440528599253016) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233316286277107722) (lf 747687706754334756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579048063144) (lf 134153572876356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162443))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 9297996769550045495326) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 84671522357256) (lf 121510330785989) (lf 121510330785989)) (lf 1684415537923153974)) (node (node (lf 12416393353) (lf 1116979577059827742) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 9372026953419035902006) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855819) (lf 7748371179367729233934) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975676)) (node (node (lf 10773132750418740527108) (lf 1144026468625399884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445588753034933305504) (lf 747674512614801420) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 91270471270436) (lf 1810593) (lf 1810593)) (lf 3490077)) (node (node (lf 11068316686594672459788) (lf 6862900449926877265948) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 882796797234806822) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 14093746258) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342675)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 8043600157037493141532) (lf 11879702695) (lf 11879702695)) (node (lf 13893197967) (lf 1126007669787672644) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132188794928) (lf 1108019656671527020) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113809185431687) (lf 918813493921603600) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060287959250) (lf 909801898767892488) (lf 122060287959250) (lf 122060287959250)) (lf 113643749955258445145505848)) (node (node (lf 119857371906203) (lf 981879282806915107) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091037) (lf 9372062992111659581512) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 9002920913168100835342) (lf 14832853197) (lf 14832853197)) (lf 2105593)) (node (node (lf 819750800968704134) (lf 1117024657037197379) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954875284611965122) (lf 17248141326) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16443547845) (lf 9224281854147646013476) (lf 16443547845) (lf 16443547845)) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1157540566511796298) (lf 14027448465) (lf 14027448465)) (lf 2007157)) (node (node (lf 82209907429036952849055752) (lf 711654507528044572) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9371864818334892130348) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 7453223273088327909388) (lf 14564384969) (lf 14564384969)) (lf 69827243630651)) (node (node (lf 2080595983) (lf 1135002771931029550) (lf 2080595983) (lf 2080595983)) (node (lf 12819292335) (lf 9372026973210245202010) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 7453232287984164061210) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 89464347826477860678582280) (lf 9297915697060171284496) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045380) (lf 17248239642) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361843598065704) (lf 909818391442309158) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522881))) (node (node (node (lf 5033287691) (lf 3506553) (lf 5033287691) (lf 5033287691)) (node (lf 16308986039) (lf 7896026205547059920926) (lf 16308986039) (lf 16308986039)) (node (lf 1089990970954113218) (lf 6051162634893771505672) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9298276040563618513108)) (node (node (lf 116560313417880) (lf 783713201077731358) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548475) (lf 9372026952319524274228) (lf 1548475) (lf 1548475)) (node (lf 67626072694811) (lf 135249326424076) (lf 67626072694811) (lf 67626072694811)) (lf 68727732084845)) (node (node (lf 270353) (lf 1080973869248479299) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 945844441561317384) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 134150754304026) (lf 761945) (lf 761945)) (lf 3326231)) (node (node (lf 8560081976655523119240) (lf 9371765728147973521432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113263389532354) (lf 11007172644) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150666052578913616040) (lf 9076707919149887209540) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342667))) (node (node (node (lf 112161729937549) (lf 3359103) (lf 112161729937549) (lf 112161729937549)) (node (lf 1548469) (lf 9371864810638310735902) (lf 1548469) (lf 1548469)) (node (lf 14295916741) (lf 90169080578056) (lf 14295916741) (lf 14295916741)) (lf 140204444672183)) (node (node (lf 1269787) (lf 774711499381112872) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8043681238323460374586) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 9224110705267177717774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089087)) (node (node (lf 125906229502117) (lf 1135020364117164099) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 17248124940) (lf 680003) (lf 680003)) (node (lf 2105553) (lf 9002758795676143108132) (lf 2105553) (lf 2105553)) (lf 3260709)) (node (node (lf 12684992677) (lf 7895918118056491204636) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 1044926383820439590) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734823) (lf 15570141288) (lf 17114734823) (lf 17114734823)) (lf 3424599)))) (node (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 12819226767) (lf 7822257242551085383708) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 17248698450) (lf 5436465225) (lf 5436465225)) (lf 16174948529)) (node (node (lf 113811198828687) (lf 981863889644052496) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 9298086847040151207976) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145746) (lf 1125974681821478920) (lf 135254830145746) (lf 135254830145746)) (lf 9445854497302812360920)) (node (node (lf 1286173) (lf 1116987273641295907) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 9224317870850037137422) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 1035927981531652230) (lf 1144046259834699888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1044923633766301710) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 107763280150566) (lf 1908967) (lf 1908967)) (lf 3391797))) (node (node (node (lf 110511187370119) (lf 3342709) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702697) (lf 9372026939125384740892) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1126010968322555978) (lf 16174948553) (lf 16174948553)) (lf 68727329169461)) (node (node (lf 114908697043081) (lf 837755297094647836) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622761) (lf 9150404811357684154414) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 747674511205515276) (lf 16711885013) (lf 16711885013)) (lf 13946306040904549089338)) (node (node (lf 4228112399) (lf 1135006070465789987) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 88520216551438) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 9076545766473557393434) (lf 14967070935) (lf 14967070935)) (lf 3293453)) (node (node (lf 128104447402149) (lf 9150404794865009737744) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 1157540563290570778) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1044926380263669798) (lf 132506789388457) (lf 132506789388457)) (lf 3260741))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 16241868980) (lf 7379535385880762466334) (lf 16241868980) (lf 16241868980)) (node (lf 64327135158341) (lf 8559919828922833928200) (lf 64327135158341) (lf 64327135158341)) (lf 9298262528114529304756)) (node (node (lf 5838725145) (lf 918821190502735902) (lf 5838725145) (lf 5838725145)) (node (lf 16845873339) (lf 9371846809433940754486) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139091) (lf 6051225688587089690638) (lf 138003542139091) (lf 138003542139091)) (lf 68727732019261)) (node (node (lf 1319057) (lf 981896874993221667) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 1157559253780561928) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 945840591391571994) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 12550791341) (lf 9372026936926361485336) (lf 12550791341) (lf 12550791341)) (node (lf 59928820162635) (lf 1044925284308811812) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930667) (lf 9224317900536851087428) (lf 68727060930667) (lf 68727060930667)) (lf 3457359))) (node (node (node (lf 25839664226315) (lf 3473791) (lf 25839664226315) (lf 25839664226315)) (node (lf 2007221) (lf 8855419026968287068190) (lf 2007221) (lf 2007221)) (node (lf 16443449557) (lf 9224119709167897591816) (lf 16443449557) (lf 16443449557)) (lf 135805995245751)) (node (node (lf 50029725442059) (lf 963862685005930536) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 107761669537806) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093889002893577273406)) (node (node (lf 125356406538405) (lf 1135023662652096579) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 1044923633632083980) (lf 1613893) (lf 1613893)) (node (lf 876579) (lf 7453367401470543560740) (lf 876579) (lf 876579)) (lf 3211559)) (node (node (lf 103915460010125) (lf 9297870667660967264284) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 1157559255793827878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114652879) (lf 16375513196) (lf 17114652879) (lf 17114652879)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 1360113478899384334) (lf 8043555121041219354652) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12322848423588720623630) (lf 13154394180) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654084739246) (lf 137455463252086) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 25840603750411) (lf 702640711203520528) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 9372080983420424912926) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 111059801817096) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934)) (node (node (lf 10404224882845128286218) (lf 1134999473396146216) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107357) (lf 9371927876426256826426) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 115458251046926) (lf 6241820749) (lf 6241820749)) (lf 2105473)) (node (node (lf 1324087979945549858) (lf 1135024762163740739) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 11953868501719538221060) (lf 738668406630522894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990887) (lf 127554355527716) (lf 1990887) (lf 1990887)) (lf 3424553))) (node (node (node (lf 91268995678343) (lf 3375473) (lf 91268995678343) (lf 91268995678343)) (node (lf 1450033) (lf 9371783744745506291740) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 16375881844) (lf 5436448785) (lf 5436448785)) (lf 2007283)) (node (node (lf 927837191354310790) (lf 1134986279256612880) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825655833) (lf 9298140890235679752232) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 7453124193896525578252) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 10478164998020239958028) (lf 918829986595848227) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 9372081013107238862932) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 7453223280784909303834) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 57727649128487) (lf 5829873768000938803216) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 1157559254183215118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 115459861659686) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 756688309946753158) (lf 3277175) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16174686381) (lf 6862963501421172195358) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958689046594) (lf 1126027460996972648) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 139104664576213)) (node (node (lf 7674638256168252833928) (lf 981870486713819164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 8043708253324154880046) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 7453367388276404027404) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 138005018534075)) (node (node (lf 999903581619609754) (lf 963872580610506787) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056831) (lf 725157614459142152) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 8560172040397571784730) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 128104447402121) (lf 9372026932528314974224) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979607051) (lf 1125988427864424474) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789159081) (lf 115461874925636) (lf 132506789159081) (lf 132506789159081)) (lf 3457353))) (node (node (node (lf 81000834017453136196747268) (lf 3375485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1387172460931514421) (lf 8043618172535514284062) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119311307530437) (lf 7453124191697502322696) (lf 119311307530437) (lf 119311307530437)) (lf 66528440148023)) (node (node (lf 152837888065566) (lf 981871586225446942) (lf 152837888065566) (lf 152837888065566)) (node (lf 1532059) (lf 9150548930943806783542) (lf 1532059) (lf 1532059)) (node (lf 122610245066907) (lf 6125057700878335901710) (lf 122610245066907) (lf 122610245066907)) (lf 114852675792889672121417788)) (node (node (lf 10773132750418941878306) (lf 1135019264605519907) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1450145) (lf 1157509776025010188) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1125984577426128922) (lf 1810649) (lf 1810649)) (lf 3293467)) (node (node (lf 1523886) (lf 6420178592157042720796) (lf 1523886) (lf 1523886)) (node (lf 100344827939109294114897932) (lf 1157559255659610148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 135253487173706) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)))) (node (node (node (node (lf 1161964990027087876) (lf 3260771) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 11879702695) (lf 8043591149838238384156) (lf 11879702695) (lf 11879702695)) (node (lf 14027448463) (lf 107762944933956) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 9224480033421971603530) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105864873598986) (lf 810727101253836816) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11437512784544570728486) (lf 9150404808059149271080) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415315) (lf 134149546344456) (lf 135804250415315) (lf 135804250415315)) (lf 66528440393817)) (node (node (lf 120409073885339) (lf 900814488306475052) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 8855401035659521736776) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 135249460641806) (lf 6241755165) (lf 6241755165)) (lf 1056881)) (node (node (lf 127005338443943) (lf 1135026961187029027) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377215173) (lf 882794047180668942) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 137449960325156) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703017) (lf 8043708243428550230044) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 16778535034) (lf 14027448525) (lf 14027448525)) (lf 16846315731)) (node (node (lf 44531361882121) (lf 927825091357073432) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 7896026213243641315372) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 6125057699778824273932) (lf 5973286937) (lf 5973286937)) (lf 68727732002875)) (node (node (lf 14832345229) (lf 981880382318559267) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 9372026971011221946454) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 9224110711864247484442) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 89462576903014139050622984) (lf 7600770206279531741200) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502109321) (lf 747686059164614682) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 135251071254566) (lf 62129453998121) (lf 62129453998121)) (lf 3440961))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 12550856885) (lf 6862999530218191224862) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739748034) (lf 137449758998636) (lf 981902380739748034) (lf 981902380739748034)) (lf 136905641074869)) (node (node (lf 14295670941) (lf 1134992876326379548) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450011) (lf 9371765743541136310324) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 127552744914956) (lf 67626341195803) (lf 67626341195803)) (lf 1135045111048782010)) (node (node (lf 270367) (lf 927851479636181059) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 10805641224) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 115459056353306) (lf 17114587295) (lf 17114587295)) (lf 3211543)) (node (node (lf 128105521160329) (lf 8043483061248158040088) (lf 128105521160329) (lf 128105521160329)) (node (lf 99740291233317385788735498) (lf 1157516374705487908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855486620552901755048) (lf 135253084520516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515701) (lf 9371783745845017919518) (lf 1515701) (lf 1515701)) (node (lf 134705007206611) (lf 7748326140072920563720) (lf 134705007206611) (lf 134705007206611)) (lf 1684412239320891446)) (node (node (lf 14563877001) (lf 1116979577060089886) (lf 14563877001) (lf 14563877001)) (node (lf 4094124085) (lf 9298276005921082507318) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 738668411462385678) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345000124)) (node (node (lf 99517413531813) (lf 963883575726948419) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 1157516373094875148) (lf 1597507) (lf 1597507)) (node (lf 1777873) (lf 7453232293481722200100) (lf 1777873) (lf 1777873)) (lf 3178789)) (node (node (lf 11068532865974057410596) (lf 7379409283991684235292) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 112713566560397) (lf 1157532867514368038) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314407980) (lf 134154512400466) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 9371765730346996776988) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378728590) (lf 13557309514) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13577380161131920359472) (lf 1126034055449444460) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113811198713999) (lf 927820693310562320) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292327) (lf 8043681228427855724584) (lf 12819292327) (lf 12819292327)) (node (lf 1108007568621101266) (lf 9002920909869565952008) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113643749955257345633878072)) (node (node (lf 981886983952629915) (lf 981891932693938220) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 9372081006510169096264) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 9076707889463073259534) (lf 16980353243) (lf 16980353243)) (lf 2105585)) (node (node (lf 1035927981531660455) (lf 1135039055815114787) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1026932878649893058) (lf 909815644944941070) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 9002956954059747770404) (lf 16443547813) (lf 16443547813)) (lf 3457327))) (node (node (node (lf 92918464454791) (lf 3228021) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 111061479817290) (lf 14027432137) (lf 14027432137)) (lf 68727597867093)) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 9372026947921477763116) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 7748371178268217606156) (lf 16711885015) (lf 16711885015)) (lf 69827243499579)) (node (node (lf 4228112411) (lf 918833285130780707) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 9372063014101892137072) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 7748380193164053757978) (lf 8523604047) (lf 8523604047)) (lf 3383707)) (node (node (lf 89464347826477860678565896) (lf 8043555114444149587984) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 972891882211803272) (lf 909815645750247450) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132506789404873) (lf 9224281855247157641254) (lf 132506789404873) (lf 132506789404873)) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (node (lf 12483739828) (lf 8043600158137004769310) (lf 12483739828) (lf 12483739828)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (lf 9298276040563618513076)) (node (node (lf 14228553880) (lf 837756396606275614) (lf 14228553880) (lf 14228553880)) (node (lf 12685107355) (lf 8043618185729653817398) (lf 12685107355) (lf 12685107355)) (node (lf 67626072629275) (lf 137448349712396) (lf 67626072629275) (lf 67626072629275)) (lf 68727732084829)) (node (node (lf 1319071) (lf 1117002666804314179) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 1157552656710696968) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 135250265948186) (lf 761937) (lf 761937)) (lf 3408153)) (node (node (lf 8560118005452542083208) (lf 8043618169236979400728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119860459299010) (lf 11006910500) (lf 119860459299010) (lf 119860459299010)) (node (lf 8255283307) (lf 9224281871739832057924) (lf 8255283307) (lf 8255283307)) (lf 3391821))) (node (node (node (lf 112161730035853) (lf 3383707) (lf 112161730035853) (lf 112161730035853)) (node (lf 16443220149) (lf 8043708244528061857822) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 7453223270889304653832) (lf 16443416787) (lf 16443416787)) (lf 136905775308983)) (node (node (lf 32437673631771) (lf 900812289283219496) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 8043699252721969889338) (lf 4094074925) (lf 4094074925)) (node (lf 8191345281055680184474) (lf 91268994875406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14093889002893577470046)) (node (node (lf 98967590600869) (lf 1144027563506122819) (lf 98967590600869) (lf 98967590600869)) (node (lf 1614019) (lf 909815644810723340) (lf 1614019) (lf 1614019)) (node (lf 1712289) (lf 9076545771971115532324) (lf 1712289) (lf 1712289)) (lf 3309861)) (node (node (lf 11611185293) (lf 8043492070646436053020) (lf 11611185293) (lf 11611185293)) (node (lf 990906280989769924) (lf 1157552658723962918) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114734799) (lf 134155988795496) (lf 17114734799) (lf 17114734799)) (lf 3440987)))) (node (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 1564847) (lf 8043618171436002656284) (lf 1564847) (lf 1564847)) (node (lf 7583965263) (lf 15570575464) (lf 7583965263) (lf 7583965263)) (lf 1153054011328954544)) (node (node (lf 783713206245908614) (lf 981863889644314640) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1107989974287311014) (lf 8855401018067335692328) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 9224470989938833129480) (lf 1777753) (lf 1777753)) (lf 9445854497302812360888)) (node (node (lf 33537051025421) (lf 1116987273641484332) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 1098956382189486094) (lf 14832803997) (lf 14832803997)) (lf 3252619)) (node (node (lf 1384489) (lf 1135043453861691427) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1157552657113350158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 882796793678037030) (lf 16577798375) (lf 16577798375)) (lf 3424565))) (node (node (node (lf 110512261111943) (lf 3162487) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702673) (lf 6862945487022662680606) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 1157560358258262098) (lf 14027399313) (lf 14027399313)) (lf 1675407239156768852)) (node (node (lf 6493974569610265067656) (lf 878304192388087836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 8043618181331607306286) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9002758782482003574796) (lf 14564368537) (lf 14564368537)) (lf 140204713140443)) (node (node (lf 6375858207) (lf 1135006070465912884) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 141302814277665) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9224119719063502241818) (lf 14967070927) (lf 14967070927)) (lf 3162383)) (node (node (lf 97318121824393) (lf 9371765723749927010320) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 1157552657918656538) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1098969576329019430) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 42333143965709) (lf 42333143965709)) (node (lf 16241868982) (lf 7527109338470707314718) (lf 16241868982) (lf 16241868982)) (node (lf 102762974726248130400632900) (lf 9076428662987640897544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9298276040562678857908)) (node (node (lf 5838921753) (lf 927828389891956766) (lf 5838921753) (lf 5838921753)) (node (lf 1564859) (lf 9371864823832450269238) (lf 1564859) (lf 1564859)) (node (lf 138003542139083) (lf 6125012664882062114830) (lf 138003542139083) (lf 138003542139083)) (lf 68727329366109)) (node (node (lf 303139) (lf 1080976068271767587) (lf 303139) (lf 303139)) (node (lf 2105533) (lf 1125988426656464904) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 9002956948562189631514) (lf 1827033) (lf 1827033)) (lf 3522841)) (node (node (lf 12483674284) (lf 9372062965723380514840) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710789) (lf 1157552658589745188) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 115462277578826) (lf 68726792478797) (lf 68726792478797)) (lf 3490127))) (node (node (node (lf 43431850270731) (lf 3506559) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622757) (lf 9150566932148176764958) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206597) (lf 107761266884616) (lf 134705007206597) (lf 134705007206597)) (lf 140204310192311)) (node (node (lf 50031738724379) (lf 981877083783626787) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 8043744288718243676218) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 7453367389375915655182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093889002893308837950)) (node (node (lf 125356406571173) (lf 1144030862041055299) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 141296640294924) (lf 46734412161093) (lf 46734412161093)) (node (lf 194620672196642) (lf 7748515306650433257508) (lf 194620672196642) (lf 194620672196642)) (lf 3227943)) (node (node (lf 846773498580074636) (lf 9371657643955939688476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 1125991177113255974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114652847) (lf 16509747308) (lf 17114652847) (lf 17114652847)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 1360121175547961358) (lf 6862972507520915324956) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1504246261309063182) (lf 17248583748) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 131956832059566) (lf 9224416983027188301898) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 43433863536651) (lf 711647910458277904) (lf 43433863536651) (lf 43433863536651)) (node (lf 16443154597) (lf 7379517376979811090472) (lf 16443154597) (lf 16443154597)) (node (lf 6376054867) (lf 115457848393736) (lf 6376054867) (lf 6376054867)) (lf 9372058511608756486326)) (node (node (lf 10404368998033204142090) (lf 1144006672785104936) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091067) (lf 9372026955618059157562) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (lf 1056895)) (node (node (lf 1324087980348203042) (lf 1144031961552699427) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 11953868503918561476612) (lf 738678859104550926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892547) (lf 11006738468) (lf 1892547) (lf 1892547)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 8043681221830785957916) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 17248977012) (lf 7583965257) (lf 7583965257)) (lf 16846348531)) (node (node (lf 1187857) (lf 1143993478645571600) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 9372026945722454507560) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 639588120148426764) (lf 8120901717) (lf 8120901717)) (lf 69827377979499)) (node (node (lf 10537361549) (lf 918829986596020270) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 9150566962934502342742) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 7748371185964799000602) (lf 6376087639) (lf 6376087639)) (lf 3326211)) (node (node (lf 57728185999399) (lf 6862891436130552741904) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 1107974028549603342) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 900803498022609030) (lf 3342711) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157712302146) (lf 134151224066156) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 139104664576181)) (node (node (lf 12147990681) (lf 981891931620196380) (lf 12147990681) (lf 12147990681)) (node (lf 9150418326558640242840) (lf 9150548926545760272430) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 9076680866765797359628) (lf 1794139) (lf 1794139)) (lf 1144052860663513306)) (node (node (lf 8191210140627843104910) (lf 981886979388424227) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499761) (lf 1157503178686709768) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 9076680874462378754074) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 97318121808009) (lf 9372080975723843518480) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385855918146) (lf 747687700647411745) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136904835670185) (lf 127556503011396) (lf 136904835670185) (lf 136904835670185)) (lf 3490121))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460663054372) (lf 8855274911780210950174) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 134704738771155) (lf 639585921125171208) (lf 134704738771155) (lf 134704738771155)) (lf 69826975031351)) (node (node (lf 1253401) (lf 981871586225709086) (lf 1253401) (lf 1253401)) (node (lf 2056379) (lf 9298122883533751631926) (lf 2056379) (lf 2056379)) (node (lf 138003676356811) (lf 7231862345302922264590) (lf 138003676356811) (lf 138003676356811)) (lf 114852675792886373586534460)) (node (node (lf 10773096719422698307588) (lf 1135019264605519939) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 2105521) (lf 738678858970333196) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 9224470999834437779482) (lf 1810641) (lf 1810641)) (lf 3391773)) (node (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1125990077601628196) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 137452510462026) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 11879702671) (lf 6863008536317934354460) (lf 11879702671) (lf 11879702671)) (node (lf 14966972619) (lf 141300398391364) (lf 14966972619) (lf 14966972619)) (node (lf 62129722695761) (lf 1099005860212736104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87420906365063) (lf 900799095143686160) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639143) (lf 9371765736944066543656) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068499) (lf 135249057988616) (lf 135804653068499) (lf 135804653068499)) (lf 66528440393785)) (node (node (lf 120409073901723) (lf 918828887084204067) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 9150548940839411433544) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 137448483930126) (lf 8389369885) (lf 8389369885)) (lf 2105599)) (node (node (lf 127004935774343) (lf 1135026961187029059) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 1157532865903755278) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 7748542328248197529636) (lf 15638241477) (lf 15638241477)) (lf 3359023))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702993) (lf 8043735265026314502172) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 17249026170) (lf 14027448521) (lf 14027448521)) (lf 2056435)) (node (node (lf 82209907429036952849072140) (lf 981868287690563608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9371765739143089799212) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (lf 68727731871803)) (node (node (lf 8117414157133615939724) (lf 1080959575597277230) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9372062999808240975958) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 7231871359099246788634) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 89464347826477860678582308) (lf 8043492064049366286352) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595131529) (lf 882794047985975322) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 137450094542886) (lf 66527500509225) (lf 66527500509225)) (lf 3473729))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 16308953269) (lf 8043591150937750011934) (lf 16308953269) (lf 16308953269)) (node (lf 1089988771796639938) (lf 141304022384748) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 139104664461525)) (node (node (lf 12080873624) (lf 756691603313459230) (lf 12080873624) (lf 12080873624)) (node (lf 1414164371881811994) (lf 8043618184630142189620) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626072694859) (lf 9396125708) (lf 67626072694859) (lf 67626072694859)) (lf 1144052310303523002)) (node (node (lf 270365) (lf 963880277192015939) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 17248092168) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 127553684439066) (lf 778329) (lf 778329)) (lf 3277079)) (node (node (lf 6789194545579406164104) (lf 6862900447727854010392) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 882795697723179044) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 137452107808836) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260747))) (node (node (node (lf 94568470151309) (lf 3506557) (lf 94568470151309) (lf 94568470151309)) (node (lf 16443187381) (lf 8043681222930297585694) (lf 16443187381) (lf 16443187381)) (node (lf 14832804051) (lf 8559982879317617229832) (lf 14832804051) (lf 14832804051)) (lf 1684415537855774774)) (node (node (lf 14564139161) (lf 1134993975838007326) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 9372062982216054931510) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 9002749776382260445198) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606779068)) (node (node (lf 125905692598437) (lf 981897974504865827) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 882794047046451212) (lf 565315) (lf 565315)) (node (lf 2105561) (lf 7748380198661611896868) (lf 2105561) (lf 2105561)) (lf 3195173)) (node (node (lf 11879686309) (lf 7600770212876601507868) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 11141390374) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429734148749316948012) (lf 135254024044626) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3260777) (lf 4630585349) (lf 4630585349)) (node (lf 11745419407) (lf 7379535384781250838556) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 17248632906) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 1126035154961088620) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 96217938911367) (lf 954842291477438480) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454263) (lf 9371846801737359360040) (lf 16577454263) (lf 16577454263)) (node (lf 135254427492562) (lf 9076707886164538376200) (lf 135254427492562) (lf 135254427492562)) (lf 136905775554793)) (node (node (lf 119859250954395) (lf 1080958476085461027) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 9224281842053018107918) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 1035923583082487942) (lf 1135039055815114819) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026937276696404162) (lf 1157536164438687758) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 9224317882944665042980) (lf 15369543845) (lf 15369543845)) (lf 3506479))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 141300801044554) (lf 16174948557) (lf 16174948557)) (lf 68727597867061)) (node (node (lf 97316511015049) (lf 774704902311346204) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9372080991117006307372) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 7231871351402665394188) (lf 14564384921) (lf 14564384921)) (lf 13946306041455445885018)) (node (node (lf 6375596059) (lf 981883680853491747) (lf 6375596059) (lf 6375596059)) (node (lf 17114325175) (lf 9372081028500401651824) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 747682207786909722) (lf 6375989279) (lf 6375989279)) (lf 3178765)) (node (node (lf 101716168335525) (lf 8043564121643404345360) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045320) (lf 1157536165243994138) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 128108608430249) (lf 945847188461338662) (lf 128108608430249) (lf 128108608430249)) (lf 3178821))) (node (node (node (lf 1155085) (lf 3162491) (lf 1155085) (lf 1155085)) (node (lf 133053390700724) (lf 9150404802561591132190) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327403610195) (lf 76974940848136) (lf 64327403610195) (lf 64327403610195)) (lf 9298276040563618382004)) (node (node (lf 14228553884) (lf 878304192522305566) (lf 14228553884) (lf 14228553884)) (node (lf 16845873339) (lf 8855337975369133785142) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357961290) (lf 9076707888363561631756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 68727732084797)) (node (node (lf 1319069) (lf 1135017065582231619) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 88519813726216) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 137449289236506) (lf 1056857) (lf 1056857)) (lf 3424537)) (node (node (lf 8560118009301034123400) (lf 8043699234030272217112) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593516738) (lf 17248321572) (lf 119860593516738) (lf 119860593516738)) (node (lf 7315742795) (lf 945863681135755332) (lf 7315742795) (lf 7315742795)) (lf 3359055))) (node (node (node (lf 918828892453732493) (lf 3408255) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482917) (lf 8043735266125826129950) (lf 1482917) (lf 1482917)) (node (lf 134704738771141) (lf 91268592222216) (lf 134704738771141) (lf 134704738771141)) (lf 140204310421719)) (node (node (lf 50029859676187) (lf 918826688060915747) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 9371864826031473524794) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675162) (lf 9076545759876487626766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889002893577470014)) (node (node (lf 1026919682631073957) (lf 1117009263874179139) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1663171) (lf 945844441829752844) (lf 1663171) (lf 1663171)) (node (lf 9445732885817342951584) (lf 9224119724561060380708) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326245)) (node (node (lf 12684992653) (lf 8855148809891132719132) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 91270270517286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734767) (lf 135255500439656) (lf 17114734767) (lf 17114734767)) (lf 3318163)))) (node (node (node (node (lf 9597689991) (lf 3260781) (lf 9597689991) (lf 9597689991)) (node (lf 1433743) (lf 8855274910680699322396) (lf 1433743) (lf 1433743)) (node (lf 5436465169) (lf 17248878696) (lf 5436465169) (lf 5436465169)) (lf 16577896691)) (node (node (lf 927828394321764486) (lf 1116971880478433296) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515577) (lf 9150548923247225389096) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 9224479997138087886856) (lf 5973401685) (lf 5973401685)) (lf 9445854497302812229816)) (node (node (lf 51129237069837) (lf 1135001672419213347) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 9372026966613175435342) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 6125057707475405668378) (lf 16980353229) (lf 16980353229)) (lf 3260675)) (node (node (lf 26940786663461) (lf 1135043453861691459) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321028) (lf 88520216379406) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257831) (lf 9002893904764476096550) (lf 15638257831) (lf 15638257831)) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3211639) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 7379454321087469649950) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1126015366369067090) (lf 16174948497) (lf 16174948497)) (lf 1675407239156768820)) (node (node (lf 7674566190327676371080) (lf 900805692213452828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9297996778346138517550) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 9076545758776975998988) (lf 16711885001) (lf 16711885001)) (lf 139105067032763)) (node (node (lf 122606218076303) (lf 981884780365135907) (lf 122606218076303) (lf 122606218076303)) (node (lf 516157) (lf 17247862817) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 107762474844186) (lf 17114587355) (lf 17114587355)) (lf 3211535)) (node (node (lf 128104984289447) (lf 8043618164838932889616) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829979623499) (lf 1098966830100152346) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108474212521) (lf 1107976775717978150) (lf 128108474212521) (lf 128108474212521)) (lf 3342661))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 9224002615577585745928) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023543)) (node (node (lf 5838921759) (lf 954849988058832926) (lf 5838921759) (lf 5838921759)) (node (lf 12819325083) (lf 9371900852629469298742) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 84671925010446) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366077)) (node (node (lf 319523) (lf 1080976068271767619) (lf 319523) (lf 319523)) (node (lf 1515697) (lf 725157614727577612) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 9224317877447106904090) (lf 1827025) (lf 1827025)) (lf 3195163)) (node (node (lf 12483674284) (lf 9372080980121890029592) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 90170758889508) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 127556905664586) (lf 68726792478765) (lf 68726792478765)) (lf 3539279))) (node (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 9298140884738121613342) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804037) (lf 882780301003620360) (lf 14832804037) (lf 14832804037)) (lf 135805189939383)) (node (node (lf 50029859659787) (lf 981891932425502760) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107741) (lf 8855419042361449857082) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 882783599538503694) (lf 6241869909) (lf 6241869909)) (lf 17114816759)) (node (node (lf 1368103) (lf 981902372551442467) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1157559254048997388) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 9076680879959936892964) (lf 1892581) (lf 1892581)) (lf 3260711)) (node (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 1157562554328760358) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15503843503) (lf 16778215532) (lf 15503843503) (lf 15503843503)) (lf 3473761))))) (node (node (node (node (node (lf 286731) (lf 3195235) (lf 286731) (lf 286731)) (node (lf 11142112670088899641358) (lf 8043564128240474112028) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1504253957957607438) (lf 909834887673495620) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139654084542638) (lf 1126010965705195594) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 43433863667727) (lf 774698305241579536) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 7986667603) (lf 127552476479496) (lf 7986667603) (lf 7986667603)) (lf 2039929)) (node (node (lf 10404369013426366930954) (lf 783720897659125804) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058221) (lf 9298276008120105762874) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 9530343438) (lf 6241820701) (lf 6241820701)) (lf 1056893)) (node (node (lf 100617059377319) (lf 1080983764853276707) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 738668412871671822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 134151425392676) (lf 1990851) (lf 1990851)) (lf 3506473))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719377) (lf 8043699236229295472668) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 16510099574) (lf 5436416017) (lf 5436416017)) (lf 16577880275)) (node (node (lf 9346855575561) (lf 711652308504789016) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 9372062974519473537064) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 6125012663782550487052) (lf 5973385241) (lf 5973385241)) (lf 69827377979483)) (node (node (lf 12684861595) (lf 927837185984978990) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9371927891819419615318) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 738675008532152346) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 57727112241161) (lf 8043483056850111528976) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 1125988427059118094) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 11140956198) (lf 66528037642313) (lf 66528037642313)) (lf 3375425))) (node (node (node (lf 900812294652559497) (lf 3375481) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 6862972508620426952734) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846519874) (lf 141303619682412) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 139104933028053)) (node (node (lf 14295474329) (lf 1116978477548199964) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 111060070252556) (lf 51133398278171) (lf 51133398278171)) (lf 1144052860663513274)) (node (node (lf 999903581619609742) (lf 981891933633462330) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 466993) (lf 725164211529007112) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 9224254827052323602458) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 101716168319113) (lf 5829873772398985314328) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 747687708901818404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 13154222148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539273))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 9150422816960100646942) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 9224011622776840503304) (lf 14564368595) (lf 14564368595)) (lf 1684415537923154006)) (node (node (lf 10330573028833030774792) (lf 981891931754414110) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845856923) (lf 9150666024534118629430) (lf 16845856923) (lf 16845856923)) (node (lf 122610245001371) (lf 90169483231246) (lf 122610245001371) (lf 122610245001371)) (lf 1153060609606975708)) (node (node (lf 10773132748219717271556) (lf 1144026463994478627) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 2105505) (lf 747674506507853836) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 7231871364596804927524) (lf 2105565) (lf 2105565)) (lf 3440925)) (node (node (lf 59926403915789) (lf 6715326497336932417564) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1157562554194542628) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 127557442535506) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)))) (node (node (node (node (lf 1589382) (lf 3342691) (lf 1589382) (lf 1589382)) (node (lf 1450159) (lf 7896026204447548293148) (lf 1450159) (lf 1450159)) (node (lf 122609439694991) (lf 1157559257807093828) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132188991568) (lf 1126027458379612264) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 96216999387271) (lf 918813493921341456) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577405111) (lf 8043618178033072422952) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568621101266) (lf 137448081276936) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 113643749955258445950812216)) (node (node (lf 102265185861787) (lf 918828887084392492) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091053) (lf 9372026963314640552008) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 7748542316153569624078) (lf 14832853205) (lf 14832853205)) (lf 2105597)) (node (node (lf 100617059360903) (lf 1144034160575987747) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 10805690382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 909817291930681380) (lf 15638241445) (lf 15638241445)) (lf 3408175))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 8043744272225569259548) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 945866983227408458) (lf 16174948559) (lf 16174948559)) (lf 1990867)) (node (node (lf 82209907429036952849072136) (lf 1134990677303123992) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 8043618180232095678508) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 90169349013516) (lf 14564384981) (lf 14564384981)) (lf 69827243630683)) (node (node (lf 1302559) (lf 1135002771930857507) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9372081014206750490710) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 91269800181786) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 89464347790445215167578120) (lf 9150341744470226436112) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128107668906121) (lf 10805788698) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 7748542329347709157414) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506497))) (node (node (node (lf 1812062219) (lf 3473785) (lf 1812062219) (lf 1812062219)) (node (lf 16308986037) (lf 6863008537417445982238) (lf 16308986037) (lf 16308986037)) (node (lf 1089990970819895490) (lf 1157562559697469558) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 139104664461493)) (node (node (lf 14228357272) (lf 783713199668355102) (lf 14228357272) (lf 14228357272)) (node (lf 1414197357364871227) (lf 9371864822732938641460) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 50033349713947) (lf 134149814779916) (lf 50033349713947) (lf 50033349713947)) (lf 2072701)) (node (node (lf 270361) (lf 981894675969933347) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 909815644542287880) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 10335649818) (lf 778321) (lf 778321)) (lf 3293463)) (node (node (lf 8560118009301034123428) (lf 8043492068447412797464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982156300482) (lf 11006148641) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9150666052579047833768) (lf 7748542345840383574084) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3293515))) (node (node (node (lf 112160656195725) (lf 3539325) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058213) (lf 8043699237328807100446) (lf 12685058213) (lf 12685058213)) (node (lf 134704470319301) (lf 7231862342004387381256) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672215)) (node (node (lf 972878685320454280) (lf 1144001175226703902) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 9372080996614564446262) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 9076536752677232869390) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609204125884)) (node (node (lf 125906229469349) (lf 1080977167783411779) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 10805673996) (lf 614467) (lf 614467)) (node (lf 1777825) (lf 747687705345048612) (lf 1777825) (lf 1777825)) (lf 3227941)) (node (node (lf 11879686285) (lf 7822131141761518780444) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 17248337958) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845393964) (lf 137453047332946) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3473749)))) (node (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 1433767) (lf 7600896313666168111132) (lf 1433767) (lf 1433767)) (node (lf 5436465229) (lf 14094180434) (lf 5436465229) (lf 5436465229)) (lf 16175145169)) (node (node (lf 113810124955783) (lf 963849490866397200) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577388711) (lf 9371864816135868874792) (lf 16577388711) (lf 16577388711)) (node (lf 135254830153943) (lf 9224416946743304585224) (lf 135254830153943) (lf 135254830153943)) (lf 136905775456441)) (node (node (lf 119859250970779) (lf 1080958476085649452) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341807) (lf 9372026965513663807564) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 945833994321805326) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 1035927981128999046) (lf 1144046255204073539) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276964839618) (lf 945844441963970574) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099005867796758692) (lf 1125990074984267812) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3522863))) (node (node (node (lf 92919001325703) (lf 3309941) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1157559258209747018) (lf 14027432081) (lf 14027432081)) (lf 66528305913909)) (node (node (lf 97316510998665) (lf 810733698323603484) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622839) (lf 7896026214343152943150) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 91268860657676) (lf 14564368585) (lf 14564368585)) (lf 13946297033705294348346)) (node (node (lf 52228882915343) (lf 981891933230809140) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 9002758790178584969242) (lf 8523603999) (lf 8523603999)) (lf 3244301)) (node (node (lf 92919941079177) (lf 7896026197850478526480) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 945844442769276954) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 9224317884044176670758) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 16241836212) (lf 9371765731446508404766) (lf 16241836212) (lf 16241836212)) (node (lf 64327672045651) (lf 7453115184498247565320) (lf 64327672045651) (lf 64327672045651)) (lf 9150688575524852891828)) (node (node (lf 3691241497) (lf 900806791725080606) (lf 3691241497) (lf 3691241497)) (node (lf 12685107355) (lf 9150485880549023481910) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439179) (lf 9224281840953506480140) (lf 121510733439179) (lf 121510733439179)) (lf 68727732019293)) (node (node (lf 1319065) (lf 1144024264971190339) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 141296371859464) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 8560235090792355086362) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473689)) (node (node (lf 8560118009301034107016) (lf 9371864807339775852568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 909817295487451172) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 9076743947946906239044) (lf 8255266891) (lf 8255266891)) (lf 3440975))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 8043744273325080887326) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 747672312182259720) (lf 14564368581) (lf 14564368581)) (lf 140204310421687)) (node (node (lf 32437539397643) (lf 918826688061136936) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107765) (lf 8043708259921224646714) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 9224119712466432475150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138711704186634616894)) (node (node (lf 125355869667493) (lf 1135023662652096547) (lf 125355869667493) (lf 125355869667493)) (node (lf 1728707) (lf 1157540562351046668) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 107763145932836) (lf 876611) (lf 876611)) (lf 3162407)) (node (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 141298385125414) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174932143) (lf 137454523727976) (lf 16174932143) (lf 16174932143)) (lf 3375457)))) (node (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1319020) (lf 5436448841) (lf 5436448841)) (lf 16846332147)) (node (node (lf 927837190414786694) (lf 1116971880478695440) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825655861) (lf 9371909852132142661672) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 5682236762817187397644) (lf 5973401673) (lf 5973401673)) (lf 9445854497302006923448)) (node (node (lf 10478164998020239958042) (lf 1135001672419401772) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309023) (lf 9372081009808703979598) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 7231862351899992031258) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 22542605918217) (lf 1144052852273938499) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 141296774512654) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023655) (lf 9224254833649393369126) (lf 2023655) (lf 2023655)) (lf 3473719))) (node (node (node (lf 110512261177481) (lf 3228023) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 8043537107742221467678) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 141302814310504) (lf 1728595) (lf 1728595)) (lf 1675405039931916340)) (node (node (lf 7674638256168252850316) (lf 918820090991108124) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9371783754641110941742) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 9224119711366920847372) (lf 14564270233) (lf 14564270233)) (lf 140204578857147)) (node (node (lf 855771900802187406) (lf 1135007169977540662) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 516153) (lf 137449759055994) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 7453367395972985421850) (lf 14967070879) (lf 14967070879)) (lf 3244303)) (node (node (lf 101716168335497) (lf 9371864802941729341456) (lf 101716168335497) (lf 101716168335497)) (node (lf 50032947060747) (lf 1157559254988521498) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803273) (lf 1125991174495895590) (lf 136905372803273) (lf 136905372803273)) (lf 3375433))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387141674337476644) (lf 7822257243650597011486) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 12544308438262711230546) (lf 6051171642093026263048) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827109511255)) (node (node (lf 152837887868952) (lf 963857187447529502) (lf 152837887868952) (lf 152837887868952)) (node (lf 12819325083) (lf 8043744286519220420662) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 7748326143371455447054) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658419772)) (node (node (lf 1351717) (lf 1117004865827602467) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 1157503178955145228) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1044919783193903130) (lf 2105567) (lf 2105567)) (lf 3244315)) (node (node (lf 1425580) (lf 6198817663272125448220) (lf 1425580) (lf 1425580)) (node (lf 59928551710733) (lf 141298250907684) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 13556875338) (lf 59930564993069) (lf 59930564993069)) (lf 3162451))) (node (node (node (lf 43432789811215) (lf 112163272884259) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9371927861033094037534) (lf 16443187381) (lf 16443187381)) (node (lf 16443416773) (lf 9002893888271801679880) (lf 16443416773) (lf 16443416773)) (lf 9372063017957968363734)) (node (node (lf 50031738740763) (lf 1080956277062393896) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9150566947541339553850) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 9224254820455253835790) (lf 8389369947) (lf 8389369947)) (lf 17114816703)) (node (node (lf 30239724216359) (lf 1080981565829988419) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868503918762827842) (lf 1125988426924900364) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1990885) (lf 111061680865316) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 11142112670088899641358) (lf 7379454319987958022172) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 13153894433) (lf 1695823) (lf 1695823)) (node (lf 17114456239) (lf 135256305746036) (lf 17114456239) (lf 17114456239)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p27358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d430a88250e521f4c1f1805b1426032c23f8acb0c6a311a798c70d0e260e24012857106ce0d94060808f0122181a797c389004a15c4796c56d07653c961c480250ae215b479283b282431c3c3868aef05fa14343898ae9085208d40a8871115da1c0c1b3812094af1c3c3868aef05fa14343898ae9085208d40a8871115da1c0c1b38633094a0486349884910961ca439587650e861fec09080ad0aae03c409b80771e0a295a792c70d0e1e2bbc792871115da1c0c1bc838715ba18cc25285051e5a169434988490e521fac2304f2d871200942b8856d07693cae10b819887131c343888aed0e262ba43878aef0ae215b41b28361071216942d48a8d1e562d5c1db81d70bc617842ca8aad15b605ac1c38acb0cb618d45ac4f298e1a3ca2795c70d0e262ba43888aed071216a4546803b1e5325040074f2781623c8e3a18e578e561d54073413b8e1e1c3457787030abe0d9c1a9850d05fa155c0908349027603c472b43898e1a1c4c574870f15de15c42b38c210bc617845568adb1e4a0e2479183fd00aa01a403589bb1426054411a850d05fa3c843a087290eca048a792c70d0e222bb42b68361055e3c9c74d89d087131c343888aed15ba12943878aef0c661c4c5748c210bc22b6c2f18aad0e060d941ad869310961cac3a1838916a63c545ac89bb0b1608d432d86511e42160c0fd816b0b910e26386871115da2b74252870f15de18cc3818693109e1cb43c2884b0e561d0c3898ae91842178456d85e3155a15c42b3836506b63c9479083fd03f60e241d6815f188206cc32d816b15193c8602a8069137605447904f27855a0abc546804113a13c961198235151a00fc4dd4f238e1a1c4c574870f15de0e1c56d85e116ae0eb461f4f21885202c2618c4d318613c7e17b86e49e3b0bf428686930dca3c6e4248f1990ce219278bc0c913a13c562b8836706ca01a40614f138c66129428286931e23117c76a884886ff0dfc00d87bd0eea05a2787c7730f771fd43dd475b8e621d6a3dac57b0f6a215c40242e78c5a0b9c12d4bf997c61c4c386836506c2073c5fc81a115493c362c98e338c4638ca3f2c00b0fca208438e4f0b8b3e1802784c23f02d60732757c4331d5d3b6e76d81229e0f1c343014f0586a6157c0a24f038b1a0e5a780c30d03c13b5e2ab8ed708c13bfe2ab86f71d9e1fda776c1550a2a3bb277ec79904cd3bee0aa830306520da277cc331030e3b8a77bc59502f13bd62c781789ddb14ec2ba4ee986e610b429d8eed1dd215d41e684b7072d186e38984390c353bce0c481cc9de3157c2b083689ddf1c4c30d4eed8a1e14441cb4eeb8f520d22774c42d08253b9e1e684129dcb0dcc1ca4ed19da20d22771c29b1dc318a412c4edf8e62200a76ec72b10953b6e2ab876510ce1fe23c5c8670f153b2e18a8eca9db3055428f806b02593b5e3fc8ed590ce1faa3ffc72f0ffe155a438c5570fee1ccc43886fa9da70d2437d8ed18f4e3b3e43988708ebb1d743a5c8590e953b366ca84cf1b213b2e175829f1d8b0d24762825e9d93219c3cc4ec786923b163cc88670f513b0e25e869e8fc704243f1875f90821d7a760c58d07293afe10981e29d7b05ac0fd4ebb8b8a1a8275cc32903c53ade1c3848097cf2f945f383689d6b055c74d856d06d13ace426879a9d6318942c44eaf870e0eca756c59d0b113aae183823f06d104fe0a9813e9d5314743774ea784f606d40bc4ea3819a3a8c06a47cd86e61f32752c5a10b113a8e25d8e9a9d4309d40664e9f8c5a162274ec157097e03ba74dc15701dd39860a9832d027d1de673087789d331f2c3f14e978002042435b87630fea217a74ac2fd1cfd3a4e2cf85889d230dd4742477b81161dec747c8410e7d3a361ba83d49d1709d412b4e898dfa167c3424e8786ee3a16011800e9d0721cc3d04e8185ca078a37dc7050df539fe383850d0692048c3d48e7d90ce1d9273dc70b0c260d24414882b0f591f36238844e8e3f001400081090ec21c7c3e683ca90b7210442d4e7983e601b273bc1e500d939d62c985889ce7208c738c8730fa9206642b88189cdf0a140bd4e6d9c8a0602403c8070af539ae3be874d90421d3272ac70f0e1a395238cc719001539a63b587769ccf38dc3af4e638e261c44731472380161c8639187208e4f1c9c3c04e65809e04c4084808b0e7b1d7442c873c95cf1c4c38885ab0b5a2b9a731c5ab0b5a2ca2730c8590fc11f2e42087ca9cbf012c72ec3850e2f1ed438b87158e2a002a72dc1f302f5396600d81689caf050c52b47758e4e1dd272ac62d1ca70b943634e5186ea0fac1cb444586e21112727ce2d0fbd389e0058e2702d11f9e3fa87e69c9b01745bd480b901615ea725c3710c7239262bd84451017202c723c8210fc939162bd877910b2201a721c1a1030539062be87130e2215c42b683b30ba138fe405857a8ed7215c3b5473590ae1cd271ec36f0baa38ba71dc7110e1e11cc3284e398792002c3e58e3790821c6271ac03501812b263328ac89c671c4438782770ca51c6e38d83ca8f9f1fd43e74e3186de0f6c1e44e2f87921c6e38d87ca8f931f24716c8570f6938ae13c86529c53002c713c76b10ae1c52712c01d001d1c6e38d8809901215ea711c4910cfd388642c87789c3f1c4c3868e1d842e180a70dc36f182938660ae81849c2f109411985ab0c25) (q (ReplayFast.packedGroup 6 0x1bc402803b076520162c587130e221c3c60685c7019620123d4c7130e2215c42b6836506c207341d9859d0b8d1e6623f8f2e811f1c344b487111632003c04782ad13a22a5a047c7130e1a2c5c3878b1b1842178c5588075011e01944df8429046a0544092805510ca16943888b190e06157c1b383530f322c5425286330d262efc425872b0e8602b4098814314e1023e3a0870d0e262c5c3878b1b12d2003c03a805510ca1c4458c87030ae20d9c1b28a2900de053428682fd02461d942e78729152e0e8c3d48233006a0304047808d158229c419182ad06911e6643285a50e221c3458c870f16361c0c06380cb13ae2b3c25682628b9f15c41b3836506c200cc2e781cc84c718d417b82630d261e64433884893a31c443868b190ada0d841578f2913ad26ee1d683928f430e1478781668c2b188c715407590ca16943a0870d12d21c3c58d8713162e1c0c2b3855f06ce0d941ad835303f62ac411785e305f62cf44dd89bf00ea10a45148615025a208c41680f1001e1ccc39787a10e8e2744012801d015e051c1718a7115ea04e416649d18e821c4c3868b170e1e2c6c1ad836503f62ac42f189bb137e25a40078b7b17be0d845ab80a7173e00840e68bf7033e2a5a4ddc70d06ca25a42b883670186389405f4749842a0652398c7310e9121963a087110e1a2c643898b1713762a5c2d48bdb12d2157c1b38353001e21940788a1317e6067c5a9801d13a121963a088650e1a25a41ad836503f6003c3888b190e262c5c4dd8a970b52157c1b3835317760494171806f021e02340a34a138e221c3458c8713162e26ec54b85a91776157c1b38353004227460a18b9b026229c24ddc7410e1a0d941b081d7039e007c4b4800e92830abc79148658e1a25a43888b190e1e2c6c3898b171562178c61f85a70b522c2454b88278f86003a402c5830ca51f0e2b8856d00760ed23c4c5931cdd1d06386874104ea2b3a3a0cf0d0e221c3458c870f163618d4612465b8e1e1c347294655900a15ea307c76510ce1d4a2e8c72d1051173e01080c080eb04640f285e300b201d45bd43a38ba215f42e7437b90561f0a09dc65b0afe1952090c7130e221c3c386870315de2ba4576838915b2109425485a7024227440a782af07462ab411785e30c2a209c395875501ce04ec02a870d024227441c48ad90ae20d9c1b280250056030c4dd413b8e1a1c4c574838915b210943888aed0b4e1c3c57783a3155a178c381822f0c2a20a439687fd0f5a2094394876510ca311c31a8acb02422744157814f06f612a4065813b14250e8e386812113a20dec3898ae90e222bb41c48ad90b4e1c3c57789410ae20d9c1b2836106b6310431a8acb07462b6c2f08c3f0e8207ec065860f001e01bc012802f01822a340108f088e831c4c388817102d61742307c70d0e262ba43878aef0bc21c44576838915b2169c09089d1055e12a421287030c1e053c72b882687471c343888aed02422744157814f07122b64254871315d2109456e83a300aa01ac0348a13137608d479087410e8a1ca439687650f5a1ff409d43a395ba1c343888aed0e1e2bbc6208635159604844e882af0e262ba41c48ad90b4e12a421285710ace0d941ad83fd03f60de40af816b07462a343e3823303661cc43c44c418e1a1c44576812113a20abc432871315d20e2456c85a7095210943878aef0e0615c42b38c470d2617844278adb0e5a1f0c56e83a31e3a0de41fe4add8e1a04844e8838915b200940158f15137504861bd870d0e262ba43888aed07122b642d384a90e1e2bbc381836506b6310456e80c9018e2b2c50982f705521a4c090884903f61ca40af8efc95bb0dec386871115da1c3c56e8aee988321941bd870d0e262ba43888aed0e1e2bbc55685e3188e2b7631a8c4090cb0dec386871315d21c44576838915b2169c212870f15de1c0c3188add0b16171c2c186531e2e2ab411785e305f61854412872910ca1b9428680cb14253c5e56e858b0e221c3c38983890b8e160c329859d0ba218c41bd870d06ca0d841ad8f0902d600940fd8f171e3b0154386871315d21c44576838915b2169c25484250e060abc349884b0e5604840a78743142601944dd82350161048602a870d0e262ba43888aed07122b642d384a90e1e2bbc3818f1d024217844dd806915b52b76318837b0e1a1c4c574871115da0e2456c85a709521c3c57785710ace30fc2f185e1155a2b6c56e83fd00aa01a403589bb1426048415782a913a231060648aca95bb11fc1bdc70d0e262ba43888aed07122b642d3870f15de250456e863306f6295e1ca8ec10b2231021bdc70f0e1a2bbc3888aed15ba18cc3898ae907122b642d389410ae215b42b3836106f62b6c1fe80551e4a303462385e3155a01a403589bb1426295c15682af151a27440078f29806e3a6a792c5670ae21c343878aef0e262ba41c48ad906f62b6c1fe80550e222bb42d3894106ca0d8461f85e3155a01a403589bb1426295c15682af05522a344e88acb02d6075c01b800e981b1c4c388870f0b1619442c185c686f717841bd8c0c87131c343888aed0e262ba43878aef128215c42b68389004a3c9456d85e11e522b743198c4707663cbe2c883969e531c343898ae91e4a2b6c210870f15de17842848389004a1c4457687030ae215b47978379076a16947948f311376) (ReplayFast.packedGroup 6 0x100c74d8ad9050a2e8a201c1191d410eee389870d13320d941b0835b06a600740108eb513b20eec06c80d7031e163c59581210b3619e42c441398e1a1c4c1a9855f06ce050c54080f3160a04d4098802f0ae20d941b0835b12d2218c43487330e561f54201801d0042030c75a81cd1386276455281390e81100e3868713005e15c41b38365017e270c20e840292d31c3438983530abe0d9c0a18a81005e1c3c59a8711166615c42b3836506b62a5c0fd83fd156616f44b48ad10c6a2f8c0f38b7c8b7b0bf428687030ace157c31885910b7a2b2a4b4c70d0e2626642b683610496048406b89d91d36032456c803912d23b045fc8a56952f1c3c3868713166a0bf4286871116661c0c54b86e515a2092c56c812101ae276258ac59507292c261fc85cf011d099e31a82a904cd2bd60148aa495d31c34389857106ca0d9c01780c313861fac3b2870f166a14340a687111666159c31984a51562118402d837915d12bb62868adc95d30ff403a4add829a048a56dcb2b0cc60482567c47f07f9212e0a7850d15611e1641587848f5707cc0bb47a98e1e1c343898b350a1a141451c80cb164116f6388870f08de18843284553909a1d52284c7ab069100be017870d0e262664007442383e6077a1a2c7130e221c341b283610b32171c2c78ef30c0506c6389870d0c0104e611880290e1a1c443898b33055e12b438185710ada1e0c42583b50b4a06c4348817d15b500be38687110e262ccc56789d9055e12b402a870f166a26641ad802f068a0bf417b82fb14722b44559812501963b64032808f1386108c4028025005600a45878aa50f8605ac78185bd0f5100be38687110e262ccc56789d9055e12b402a870f166a1c0c1b3802f0aa61434282850914722c840478125019601ac0338ad11566270c31a822d04c63c1454081390d261694402802b00522c3c3e18aa4900b053c7934139829e212c39587430f5602b409c834884c71c3c3868713166a1c4459980cb15a218d44ec856d003a008475783bb161e20140158b58805f1c34388871316662b3c4ec82af095a1c0c017801d00420eec2d282630d222b6e32e818e84c71c34388871316662b3c4ec82af095a053c02a870f166a1c0c2b6855f06ce0d4c42487290eca2ac451c812502862a0406c8b2b092210fc7898263155b2c840658ad0877715c42b6836506c207541da8740831f1c4c386856d0abe0d841a98497053604de59580db024100be38687110e262ccc56789d9095a053c02a87030ae215b42b3855f06ce0d4c0a38a81005e063c06c8b2b0826124424b8b1d0c4e19f409b844908e22cc41f9808f07762ab461a8b951db6173c03f8a3900ca270a09bcacf0e1e1c343898b350e222ccc59080cf0c66049409b467d8ae2159c4ed8e3b0b220fca0c7c70d0e26157c1a98367028e2a0456789d9031e0364595418f8e1a1c4c2af871116662b3c4ec82af095a1c0c2b68491092e10fc32e818f0c6211cc3478f111641063e2af856d0e1a1c4c56789d906a60d9c0a38a81092e197424886270e222ccc15784ad029e01543878b3513321c0c06b812115b619f42278f07031e008c01280e715821d4c31a8ad10e52032c3b28ab114712b6e38687130abe0d4c1b3814715021c3c59a8711166615b4248844909d62c843198137977e04c45d1402f8e1a1c4c2af835306ce051c540870f166a1c4459985710ada14ac29a853116622c7459584910826112427583cd164200bc3198bbf026e2e8a56cc70f0e1a1c4c59a8711166618cc31a8b2101922b42567c36506c20d6c1a98eb500aa1c4c386870f166a26643888b33001e00dc01c8a710062007455283a30f322a044e182ad16762e6c118813902623a545dd812514712b2e27a86a30dc12b06157868f01ce21443acc8010eb12ad6010800e95630bf40914aad8e261c34210841716392a5e31a8f1e93a327446024a8d8e5e053c3ac80e68f331c4c3868a8d0b4e1e62546c7130e1a2a3458747458ae20d9c1b28091017d1cb6396874494e315b42af836706c20d4c74d801d028d28a600f800e907b216441e49db811e1c4c387870d13b626644d085e118411c7638e800a9427164c32949db805e003a4e8cb4d073630722e7c7130e1e1c342e789db16691856388870f0c29219606189c28f3316b4552418d8b2605e2017c00d0f32284c53889d1018e28a4047871306ca0d8401781d5031a0624783402f8ae215b41db870d0e8200bc2f08865187e2a362d48a94818f1c4438780c7018a04ea538c00d0f32274450985710ada0ecc4024a298e1e1c343888b370e262cd42b8856d076620144328b129427007c509857d0afe1c44387870d0ada157c1b0835304f2095c09d829b08e6388a509c9d10c461c443878653019619424edc5e515690a161428593019a275e01b817893a3274413c80d493a31c44386856d0abe0d841a9847304f203344b4849113a215f42bf867f0536095a2e7c7130e1a173a4e8c7110e1e188c32949bf86ca0d841ad83531d6925a61b2836106b60d4c00f8eb490cb169c60e402f8e2215b42b883b30e1a2c444ed8aa7005e2d323a0c7130e220e8c3868b3313b22a9458785ad005e2d4a2e7c5e10bce2aca047c7130e221c3c38689690e82219403a808f0b161e6400785cf074617242c18e410ca6194401a80cb00dd173e2b8856d0b9e))) (q (ReplayFast.packedGroup 6 0x936017870d0e1e0a144e28429046a1c4459b870306ce15b42af8353007600e40a38aa913ba2a0c2d482ad095a184c414882b109e1a4432e824c87770a1438987110ae215b41b28361076a0ecc2c685c9031207345c883bb169a029c5b843bb83e60fac03841b18e1e1c3458f83bb050a27141b3856d0abe0d841a980ef028e2774541807f168a00a455487c30b6a06c21ddc02f08361c343878285138a08d40a88711166e1c0c1b3855f06a6009401d814715522a0c2d4807f0c2602bc416839590021d1a142c3670ae20d9471a42678e261c441b3857106ca030401a80330745098e11a84290159093606c8497165d063e388870d0b3619fa09cc9a1001d04de30e858b0b36162208fc70f0e1a036c59740c990021da2063c5910b11023e0478a37144603fc4fd408f811e29ac07a8b0281570e1c1fe408f81f603cc53f407582fe2fca017c70d0e262664007870d0e221c4c5998075147202ac04780c713b2053c01780250e0612b4560865d0ada157c1b08353003e0a6c24b8ada811f02ac612402f815600bc04780c916f9023e047802f0ace1c3c3888571023e2b3c09d411f8e261c34017856700ea28e40658b210f521c4459980c713b20abc256808f0156266438185710ada0ff41bc859108c20e543f583b50e521694424869281931c34389857106ca0d9c01780c3138602ac5ac80a717461c34389857106ca0d9c01780c3138602ac5ac8075147226fc4ec8029154a023c4cc8361001e008413181cd04ea034a047c70d0e2615c41b28367005e030c4e180ab0ada0d844ed8b59011e2a940148e9b13b102ae386871300ea28e43878b350e222ccc31986351559023e38687130ae20d941b3802f0186270c047870f166a1c4459980c915a218d44ed8c24811f023c01787130e1a2acc2e78e4c80eb00bc387870d0e262cd43888b330ae20d9c1b2836106b60d4c05580c31d6a270c4ec8075011e016c5a08029154a276c5be863515a203242e78b7a81930d941ad8ebc80eb15c401780750ace0fe2055c70f0e1a1c4c59a82fd0a1a1c445998025026e2c8409c80c913b212b405540c9827201d4387870d0e262cd417e850d029a00bc3888b330e0615c42b3836506b62b640648ad1023e1d9c3b4872b0e5e1e6c43682670dca057c0fd8b08827301d401787130e1a15c42b3855f06ce0d4c0788143150203cc07a8b05166213dc27986c30776276456c867d08e22df46078c3707ea0f74047413780ea1c3c3868713166a0bf4286871116661c0c2b3855f06ce0d4c31984a5026e03c40a18a8101ea2cc427b84f30d4610fc37088690e56100a09bc70d0e221c4c59984a50e1e2cd4319807505fa14340a6802f0e0615c42b3811f0ece1da4395872f0fda21b423086e506f20fd404789db07c22df2055c14d055e039c307811e80eb1c343888713166604dc59084a50e1e2cd43198075015603c417e850d029a04644cc8703023e003c0678765006e00e43948aa50f3221241568692826f01d405587130e1a04e459884eb005e15c42b68567050a1c4c38689990ada157c1b38353001e00740a3849115022cac06c89d915b211fc612407588be1c4c38680ab01e216f459080750e261c3405580f10b7a2c840c7871116660d941a9835b06c23ad44ec82af095a15c41b3802f0186270c09c8b3109d61c3c59a82fd0a1a05344cc87030ada157c014811f154a1d943948849104e169434986910c6a19745688493049a04da2dec70d0e221c4c599836506a60d6c1b08eb513b20abc256857106ce00bc06189c30e1e2cd417e850d029a1c0c2b6863315d2047c39487670ea6212439580e70d261fb401585a508c22c3c1bc83b6831f1c34389836506a60d6c1b08eb513b215c41b3802f0186270c0558139166213ac4cc856d0abe003c22f807500522a943e185b50922063c59580d9150101d638687130ae20d941b3802f0186270c2b68b4100b63abc03a445f8e1a1c4c1b2835306b60d8475a89d90ae20d9c01780c313862c3c0158b4c8273131409c418f8abe0d4c1b381470e261c44386856d14e200844ec84910cfe063a09cc0ab02321c4c38689990abe0d9c1a98e8d0222051c04b800e815700bc389870d0abe0d9c1a98143150204e459880f50a562d8c22f89d90e1a1c443898b33055e12b43878b3505fa14340a6802f0e0615c41b38365023e1d9439487530ff2039c2ab80250156219222fc70d0e260d4c2af836702862a0407a802f0ae2159c56c8bbf13b60ff42c8861482731c3c3868713166a0bf4286814d005e15c42b3813908be276456c811f177e1da44ed872f10da16f41fe445f82721c3438983530abe0d9c0a18a810e1e2cd43888b330ada159c06c80d716560484399845f1642112427a84930cf21b1a22fc7110e1e114c22f47338e1a1c4c3888b3302721c3c59a83bb1642117e3198bbf04f204ea201c7ed08bd04e63868713133204e400743bb8e1a1c4c1a9855f06ce050c540870f166a1c4459987030ada159c25682af01b2035c59581210892124c27a865d0d460eec31a824b15a10eee17e850d0dc23c6c347428589020ff44ed41398e1a1c4c1a9855f06ce050c5408131005e26641b2836106b60a1409c808f07a21d144e1805b16be00740108eb51682073457a89d882730ee4389870d079a04e458e4285826204642b683610776) (q (ReplayFast.packedGroup 6 0x79c1bf402f8c2605bc614802f183905be1b2836102de073a309c5710ada0e2c1d8438980ea1c44386856d0abe0e242b3c6291c450e2638680750e26180c10e8e5506ce3c1470f8b910ada157c247856709ea1da41c48c3b189e2f0409886b087131da41b08353053615b42af849117621d540988a50850b0dc460c407580ea160c1b2836106a616642d0859f039e0a6c74540758b42167c6148599183a0d4c2cf858306c201d4171872882431a243354075850a17f472a80750b3e00be017856d0abe0d841a9849705360e24090407580ea167c2cc85850b0615c42b685670abe0ec424b8451089a13dc1c383d0850b0a142cf8c2887ab13ac1ea4285850a19741b08353053619742b6855f092e184a142c59905091cce0f983fc850b0a145f746ab9042210a332c15b1cb10a161428c1c8cb7208442e428586ce1e6c03b81e305c63c1432e836106a6196c14d8285005e0e263328746850b16143cd80770e22003c14286ab0cbe198c1c446ab8d5605fc52a807d13711aae520807d135d196e2af865d0ada125c32e871106c20d4c355829b0cb605fc3308a9c8d63134453b40758b4201d232dc7130e221d0a03ac59f00ea30a21adc2e304b50486388835b0fd501d603a85fd0cb615b42af848f06c20d4c14d81208cb7160c32d41218e7e1ccc389870f0ace157c17181d909ea3a340908aab15c22b9456f85e30f863132090c55f0ace13d438686b10ece1f0c593407586c20d4c14d83670f3601dc0f182e306ca15c403a81df03e602fc740857d1c6615b42af848f0c260d9c3cd80771e0a15b42af848f0e221c3c3aa81210e82197c6108aeb185a1b44612475585122fba3a0c9b700fa294203ac55f0ace0d841a980750bfa1d540f082e505c613d4746829b0abe0d941b08599039e15b4247873f183a1c4435587650e821d9e2af856709ea1c4435886610f862c923aac36106a601d40ec829b0e67160c12d46b185122ff203ac36106a60a6c03a435b8e221ac4731873280eb3a040f182e303be16642b6855f091e184c3cd80770e261c342b88607082616142af856709ea0f4c1ad836506c2073c3b380750f8a1c4401786610cca1d5203ac7110e1a202c017807515290d6e2b8856d07620e1c1ad480b8cc21994586479b8b421e6a1adc57d06ca0d6c72881fa8fd71ac458685a915211f561b68c048f8b0a245f947c38f8630c45dc47c389a213345da479b9caa2e442cf879a8f53174c2bd479b843a1e6c0f182e30e261c3430383ff0822386c6168bef18322ec460a815d09a2014c2eb871a8f3716142c1879b08a21c4c38685670abe087430381e308220b8c27b472180161c843bf479b8abe15b424b47998af6002c390880c8ed31cfc61447678e8e30723b2c7130e222ca43308ae08eab398c54e473f890e3062358c7131536398c585402f8e221c3401787990e7e16ac58846ab8e221c340178b2d0b522a7a077c6ab0d6203ba3a9c80b088d1d1e38987110e8e2b9c56a85a915ad1d1e389871115122a2c2d38a848e8b39140c1474395c21d0654385a915c51cfe388870d0f322a9a309c7110e1a184c39f86610cbe2ada39fc70d0e22184c0908663158d1cce2d38a9c8e5f203c2bd472b86c20d4c394c29b04b51c0e2c2857d07251b962e986c382ba39b233ec679135a021c4da467980fe0204524408b8262022c0058e370e7d19360a682ab01cd190e321864d0b11185612080be8c272ae45648ac48c1f03a406945cf86ee045c2288545028d16f621e8249018116d618886ec8a1710ac77344a9886614442ba445f8e16184a212c70f057a192434e44038c5211421fac2fd0dc509362c689ba836315642ae83f8827312c42a0842d0ae9048e0a8805b0a16048a081c00b1cce040a08fc62106ee11cc22740ef836203bc00e870f0e1a04e2077c70d0e1e15c41b28367049a030c4e281510e222cdc2b6836101de277415784ad07ea21343aa811f162600ac073411f8ae2047c79643f58e1a1c3c2b8836506ce093406189c5023e00bc214823502a206c403b856d0e8602bc01583f4849b1c3c38689a1049a003a1fac3b31625093608f81b10e1e1c3438987110ae215b41b2836100420ecc58989d1074607342c7818f83e609d40bd411f8e1e1c344d0800f06ce0d840d8856d003a03bc010824d0b1a1c4c388855f06ca0d4c08f829b0b3618a42e4818f039a124413a847101a5047e386870f06ce0d840d8856d003a03bc4ee824d15de047c388870d0ada157c24884970c5e166c340424d836201dc387870d0e222cdc01785710ada0fd459184a5183a169c2d48b1315520ed401f8041004a09344e289dd02a210a44a080ae87eb30740d880770e1e1c343888b37005e15c42b685a70b522c4c55483b5070e00fc012824d00822c6c4e289dd0842054415784ad1e4602ba1ddc21503c50d1615681b284cf0fac037424d805e1c3c3868233046a2aa401f89c483631c3c38681390e1e1c343888b37005e06c458985a7183a1c3c386824d004a00bc3888b3703622c4c2d384250e06099c4e282350c261c3c3868711166e12a401785a7084a20b440087c507410936017870f0e1a1c4459b81b11626169c1b385710ada0d941b080c1138a03bc4ee802b16a61c4c3888345074506c6389870f0e1a15c42b6855f050a27140d88413049a0ed42cc83bb1e0d) (ReplayFast.packedGroup 6 0x1d4a4e8c01d13a12ae63b58664956f13ac1e94ab394c2293c06d89cc956307ec0f04aad87d60f42555c6dd0acd21ce3178872955318ac2c44841908217ba553c01b07092a960d08180953f06dc0bb485d8036217254ec36f1c5d2a6e143825d04ad26860cd89a09517056c00d8a8a8ccf1a243334a9787022a5678781689523066c5414a8d8cb61ae2545c7b507052a2678c8724950f13342234a85825a03323f6c0490fd92a0e00d816495031db4710818294ff06dc53545538aa6039a538ca8d069129ae00f81948e570adc34f40998132051a1a3c1510e561ca43968553015e0d1c0734a57825a0c240694a558a1e13da528c337028929065c58b8d0ae928e631584ed089d28de243844294470f6c1c283c913f7114c262844e93bb0a240c149db8b3216224ecc2871c3127461bb800e938b0c1c11b836893872ddc5ba8368937f2ee45db83689377116432049b98d1218f24dac4351ddd26be1ef83db1969268612e81788efb1aac3be49998b3a2662408c487102126660dc819492d33b4437c461b8b2a186c123824302ed250621b861490e711c4226486987b60e12362c6cd0d8a0c14352486786161a92432c2b70d39218e315844c90bb0e04787816490b307f470c485788de3b92426c1a703052126236844e908b16442378396908711c437444e18962125a26cc4d909c215d2420c8190ca920d63b587d8906311bc226482b8c56114238bc717070120a600a8718904f3a6422248218c3e206e2c5858890270eb437448118512038a3ecc19f0fb1203e0098722901b0a2470c47938f261caa405c3d708a60e5a3e4c3730b1a16221e3c7c9078d200e0cf86c290030e6c63447fd836e05ca31fc6890c7d1ec63d8857a84fb0054391418d84fa06d40c647fb886e03023fcc4c101a50a06140817a8fef212478c86e08feb0fc41cb47f18666051a3f6c0a700c11fae21782471ddd1f6e0d487d9802605923eac30f0d491f4e00b8164818f0dcc30f80c68f8b1ffc43d47c38d9e182c2f447c1824a01ca3d9c595072d1ec63f384428f5f3a641e447ad8c3e39d23d4c5ab0bd91e9e26784468f4b0acc77c47a3829a39fa326c4a70c990fd638383f48f430534558479d85723aaa388c7111d750e161b683848d271c2434946918e121a4237bc7050ded1be638286f88de71c1437946f58e0a1bd21c1c36d07050e061b683808d1f1c2434746df8e0e1b7a0b2c15b02c905a60ad816882cf056c0b3416382b6058a058c151016102b60a880ac81cf053c07346e18e0e1b82371c7070dc50f1e1b783c687930dbc1e443c586de0f121e5c36f0795184638586108f2f1ecc3cb479b90021f6a005c7a500151d463d287508ec71fd43b1474f8fea1d3a39cc7f50e711e4e41587d88f1b20ac3c94783909a1fc23c0c84d0fd91dee42687c08ed321343ce476790ce1f4a3b2c8670f451d8641088348eab20843b047479082206a39bc8410e6d1d0e42c88128e83215c418473f90ae20422bdc80d0af5155e40185568e571ff42ab47298ff6155a392c7f90aad1c4e3fb855686931ebc1a4470f8f5a0d22005c7250015110e1b88442888f0dc4223470d86e6003a057c151015d060e0ae8182830305740c0450b8a76142a380c7111d8516d638785b48c2b056430a440386ee100a131c15104c51bbe1b98f028ddb12dc75746eb85723c22374c3731d811b9e3878ea88187056406140bd82b202f205dc159017503060ac80c087270dcc1c940bf82b202fa096c15502590f461ba83d0828f054c0a3414382a6050a1c8c37307210e5e1b98396889b0ddc226444b86ee112a358c70b1c2d0e3e1b9838e889f0ddc227445186ee11421e7c375079d0f4e1ba83d28d4b1c3c37746a18e221a8234fc7110d3d1a76388869c8d371c4434d46998e221a620a0c153028105160a981448cd71c3438046698e1e1bb2309c70f0dd5173e38786e88b931c3c37345bd82b216f2126c373049915c61868ed88adb21343c145678692155c76f87b08abf049408a43898f4e0d221bfc3490f661ec21b3c15d1c85022e027808a86cb014c1b0c3db1c790d4e439878c850b0b1c0f281e0830b0b8c0f1416f842a00840cc40ef86ea162203ac2e903c500be03a87130e1a15c42af86010c060874209802f01de05bc1b383530c4e13ac17185ce82df03bc03a87110e1a15b42af856681df01d470f8bef00ea1c343898603043a057401785710c02157c209837503fa387c3888e5505c603bc0b785c90b12066c3178c2d050a06043c087a5101e0d920b7c36106a615fc39440ef8e1a01d43898603005e0b8c72a815d03fa387c388870f0e56188c3178285185230746168c250d1205bc14381850f021e9440788450af619a407786a5160d05be614856d0abe123c38887690eaa2b8a065c0cb022900be38680750e261804301821d03fa0ffc70f8711071218bc0178681050e2fbc0ae8b911762013c098877b030900be03a85710e1a1c4c300855f0c0608742098375071218bc2c48e5503fa387c2b6836106a6125c14d8451089a095c12d850b08a609740ec802f0b1e163406580730faa1c4c388816f07320e8c0cd837f17ee2dac5e58beb002e056c1f087a086ff05740c087810f4a203c61683658f5230820b7c7d502de2fdc5b58bcb17d6079c0ad83e106fd05be3ea815d17aa30846028b7107c2)))) (q (q (ReplayFast.packedGroup 6 0x15e4e18a0f135605640a98057010a008404e405786a20d7c14d843f0ade1584247815902aa2dbc6138bed090e0a2402b49ab87a20f5c0ac815504ce26dc4d54a0f86ea270c21f856f02aa15a40ab81370b3618a43e48481019d26ae4d58ba1009e2dac5de49ab8ad2270c2b785610ae613144d58a41009e2dac5d649ab8002386a042cb6f00922e3a03cc15902a6020c04280791355270e75d8ad9141e270c02489b71701283e75d8ad9009e012c5ae89b782b2054c10e84110141015e4db8057141d2e065cb84eb17012a662c589da936315bc0ac857302ae0ec475c804680f72a6403d89b09d773aec56c8b8f182e013c2758bae9d772b6410e8eba9cd339a40b24edb833e21724e1c35f06b20d8c1a889c309d62d8276cc15902aa01b2768c15902aa01ba56ccad91da22e4c0278b6b17653b4602980511d8f2dac5c04ad982b2055456c806f182601340298ec396d62d8256cc15902a62b6475ec21d01352b6656c8ebc9d8308740f14ebd9826014c5d746538d2a194a56ccad90ae615a41fc4ad9804205540a9810f003a056403681e507ae131473c82e903b202841ff8c2b18262f445f68b4b0bae1f6456c83c490831b444204ebb82b2054c0aa80a1079a01ba54bc01b152d3ae61af836303ae007c0e74eb585fa1b82758c62304ad3abe22980d09d5709740684ea987362d2a16ac62d05aa1b1a049c43101253a8615c82b1032d205e1cd86890706205c2d84e9584ea3bd2140c1f105013a2e2688446893308d4214845e892b12642ad84949cff12c42474e75856608e40c381d49cdf152c0a34e6d900e20f43364e6786da0dbc6e04e638c5e398c730825a9cc718bc1998bb1028a14fc2284b2589a21112381c3eb0e0507e6249862f164907de0fb81f906d1205e3dd88169cb33b1c1324e57846e0da272ac41107a1394e25986989c9f114c0674e4d824a043a54fc1b7003e163c2ce899902f22a7c722c1970662390e158802e9c8307cc0f04e3b9d4e0da271bc33b0a96051271ac5130cd138ce13d81728fd716843f54e2b83da38aa717c1e103c607c40f6821306d138ae0f8859d0372163c0ec8193065205e415883688f5707cc3d54e1f885e387a711c58f0b363ac270fc5f716e23bba3d5c7ab03bd0fee28e83fa812708ec04980be9c3711645ab4e17886a3c2a65ac6a90d66262a627c53d0d8219aa626c339065e078a623c4bd09722c52620c3311d7130fe3648c3b8d9a187c3524c378b2a30821fdcb1f07f619a261ac3350cd530c65fe83d0985b18043048c1d847a3bba606c5390aea12c42578b1497fb16545fe4bbb8a722eea467c08100fe233a3d5c21b03c207cc3d58c0d183a05ea544ca890dc130860f081df02ee05ec60c82ff184130a62608e9a983b0bfc60e43c7800e000c2bc83dd078e0e12612c1e103be30861958c1d84720da260cc17b057205da60ac27b181f071c0bc4c0d83e61eac15c817a980b150424b4bfd8726104458383d297f312bc24b4bf7897a1a825f9c0210b4208840cc4bef923a232402c88a09327145c2ba495b83e207821fdc30503c10fde1fd856507ed245648a895b121a178c4b14915922a17942f0891c922b24542f3899297d712d474d4195842a00842d0819507752f8e274882a97bf078c18081de97b7082c12181de97ab085c0ef4bcb85ae2f06093810e838716f41248eef0b42070c5354bbf8b4218225ddc4b109512ee610b8074832b06545dac1df06520acc5bd4b7d96fa078a5d8c333174715140a34b9f8a7e051a5cdc2170b422e4459d8b95865a051a5c8c5490a9618225c6c1f503c12df60ef8b7b847e0c041b44b778b4206525bac2b306d12dc60f681de969b00845a64b6382b2055c00f8b6296d7054c0aa82e3021d2d8e0db804296bf05640a98b4c96a72d4c5acc15502ae3a825abcb4507092d4e0ad8bd0969b085404d488f80b2223a5a2ce4f088920d60cf8181106a1dda5a0c15502ae033a59ec62f08992cee10b81e2966f15140a04b35895e2cce2a085749663167c37e867e8fd7180c30487eb03292cbe3168258821b0cb429f810d02852cb62eb84d307951c6e1b7871a9597006c5654b2b8476077a594c4b30d3d2c9e2cc8820964b0c1c18082588e230b0438842a9855218d43474b238a860cd433d866a9643078c0ef8301048207ea58fc30f0cd12c7612480c28b673bbc33485b3163720843524b1989821a8258bc58f02e91916322858896270ea42e64b1189d20f4a587c6251d252c360ef832b03c12c2e2888517089d2c26039806f048203024e2c3ed07a100be01789c489b300bc26c44a9805e12a209cc02f02712c1e0178ee8960b00bc776479d805e1e72581c02f1df515d6017857486d300bc1b44af5858e078a564c5eb0bd207945644af395be29f2577c0f514412afe0248722957b2af455f86a715752bae3dd883695d3190422287e7106d2b9e1f5824c95cb07940ef4ae38a6e0c9c77f4a4587fe18023dac7b50709289e5138a6f01e62bca521c4ed022127864f08a4501f6290a570c2e903c11ed60ad87b48e8b05743a24adf960203cc51a4adb8c46162256cc7cf0ee52b5e267844495ab006c1c04ad19dba1ca2567c76b02d12b2e1c18f0f15052b261eb81e107a60b1c26286b6958f07f40ef4ac5824a03523aec131009e04243ae80e295830b8c08b4753890e) (q (ReplayFast.packedGroup 6 0x21f442986f50d1e12940478631145a0e1c240862904b619ec201434185e21c1c367815302aa27cc18c8159134e1acc165856f06be05242b9836306821b2404784cb1dde1a7c3508a310cba18c411a86f510ea21f478c837f0dc20a9c2828a0b0c9628b2265c2cb02aa05644d3815313e6132c5ad802b005228942e28a00899705640ab84cb0b82171402145c182b2055c02244cb803a04c45d34347808e00a45ad43418d9e15bc2b0835f06a20d04335869d0c3e1b2a1a0c15302aa27cc359867101ae2842165c56102aa0d4435183470cd60b2c338866f0682132c35985c101e628bc06e8a108b83054c52980db14ed132e0a98a6315f6037456943418d4615a41ac866902a6055c1a08343099603d455944cb82a605544f484c981ae28321a0c15302aa1322165c3470ad20d64351866902a605541658341099303fc07d86ad13f10d06351856106a219ac32e815902aa272c1a084c90b8203d44d28429083a28742f98a1689930d0c25682af0ad20d64351866913921c1c26584c902b205240aa857306c61a9c3ff85a510a23bbc34786d50ace1b4c07a89a5046a2872369c15902a626a411a8a64868315a41ac86a30cd227241a1856106a219ac32e86d30681272e0a9815514ce03d450f49c982a6055457746d382b205542e080f50646269450284290bea28722e0c15902a626a4214841d14ca17cc52e434382a605540ab89c901ea27321a0c341067e0d0c26584c902a605240aa857306c612b435387ff0b4a21444168eef0d1e1b443088a6501ea2872165c6a30ac20d441a3866b0cba15a41ac866902b2054c0a4857306c6055c2e08eef13960b2c53189bd1602274c57f8afd0e0e0bf415784ad046a10a4369813306fd0b2e0ac815302920b2416586b301e629ec53e89ad15a229e24e5c159029205540ab8a1b146a28cc4d389cb14620b241658ad18e0e0abc256823508520dfc369c853105e1a3c36886108b831a8c2b08351068e19ac32e856906b219a40a981550b4a170416482cb0da62b4451980f314f52b46359865d02921c2415784ad0d22213c42985d106fe2b44353813502b2054c4d68499044e29e42fa8a4895a305640a98abd01e626b424c841d14f217cc5394abd82b205544d38499083a28c42f98a2a8da715a41ac86a30cd2054c0aa89cf118a28d436986d7026e31124e7c0f30a1a29f2359c15302aa055c4e780f313951a9e38482af095a2b4434845c182b2054c0a4815502ae298c4de8b011436274c57f87070a1a0abc2568691109e21442e8849915fa17cc57b8535083a1ffa1a3c56906b21a8c334815902a605542b9836302ae023c38286b30d4e298c4de8b011436274c29b850d1c3608d4118822715fa2a3c55e8eef0b82170c2fb8aff15e22bdc256802b084e01fc1a34e1b82aa286c2b483590d4619a4580850d05fa054c5318537064e055c4e98159137a1c140a4857306c6386c1bf887d10a61bec32e8e4915fa3bbc2d28e7715fe16fc57884270956159a73bc56906b21a8c3348b0102ae274c25686930da2307a724c14906fe20bc0ab89d302b226f42b7835f085212642b385a5095a1a7c57f4e1b82a6298c29b832702ae274c0ac89bd0e0a15bc1af814905560a8c15782a7151e2b4c57f8acd181a2bf42148e1b0d3e2e1432e867315f21bec57d849d0f89386e2d285c508be2bc441684ab0ffd30362b983630b823bba579c0af0e5a1c3a359c15302aa1acc3548af28d4f054c0aa86a715df2bbc5344c0b85620a6a604c23703f50b4e169825897fb0b440f04bfb8b0a38925fac53909212fa600b801b07c5129625286330d1d2f9628a812c977b2c9c3354b85857a192c35040c38482030a5c0c04f001511ee23a847b0ae917762ee86408fc73a2c26887e296f30f4c5bac42b1d192d062ca8471072d2cd6171827504a609642bf818503c205e411b833103e22dd258ac45301a92bd617181e08a97152c3354ad98a221edc2198c0c948309dc311865887ab0dd41ea4a0f843208341b449c384b20ac412d482b879a2ff2410c42b0c562c2c315882b166a113a3e9c4630dd11ede1b98b148f6b0db43da409d86e2392202bc05715b102160f387d280f305640a98b4c80af015c1e68ed116de012c5b58bae80af26dc1e883d700ae05640aa800100f22e640248b7904ce3024042807b070901e60ac815500f2099c04e8b5d00963b1a372c1fd15e9027603c815902aa099c024804f1d8502163dc8e4713861314222807b88a62d0203cc08507a20f5c02b856f0ac205640aa85730ad2055c73c807914822e1403d809d10ba066c0d48b431362010a04ec5690ae615842b78a4107320e6c04e8b4280f705640aa8e7680f301e40ac81551cf2015c2b983631dde0f441eb800100f62f7460586e507021edc7108aa513562fd2372cc0b07320e6c04e8b5480f701e4027815902aa39e402b857306c63bbc1e883d713561b9441085d300f62fec2778baa80f7015c1af83630ae63bbc4d581cf009e283c03d4821800e002400086551c5a2082507c4ef175d01ee2e9807902b20d642b480010cd22f9455281a10eee01ec3b585dd02c91b960048bcd175a2fa427781a10dca30424d5c5a1042e1812410c38107323aa404ec15902ae26c402240578b320dd45078057138613146138821090e111c3f38007001230ac60f85d30af5) (ReplayFast.packedGroup 6 0x2bf40c583270646023c2fa8aba8317055407b8a1b02a6298c4a3857306c6046c57e8eef026a2b7c17e850d02ae274c0c58aff095a0abc18f8159137a0b2c0a48425011e14dc37c887b10fa1ffc1bf841d044e2bdc2fb8aba884b05644de815314c605242fa85f315762bdc1138535083a159a19fc7f70d2504d61ac85690cd22c9c352411b82ae03dc4e9818b15fe12b4157831f128e055450d8159137a054c531835f02920d642b48363046a10a419f8adf0cd21a9430f8425026a0bd417c811b159a2abc402864f004a00a4547816b0dd63ab40eb442582a604cc5314135826a10a411a8567069204741ca813104c50cfe09a82fd0a1a10a411a84ad055e04cc2b3418b863e03dc4a3815713a6055450d8159137a054c53182cb0ade0d7c0a483590ad2132c0c582ab05460a9c5478ad3159a30341678afd011e10a429b833f0d4a1a743888adf0cba2bc428684ab15c50cfe0ab89d302aa286c0a98a63029218c4325864915f22b7c28384a715110c7e07b894702a6298c165815506b215cc2b483630e161c143838b3f15fa023c56f8eef0be22c6a0c5c0f7063e132c0c5815713a6055450d8159137a054c53182cb0ade0d7c0a483590ad20d8c1a48eeb0a120e543ac84251e3215b45788461151e00a43268af9067e1a943508adf0b4a16fc28683f503662bf40af84290bc602c4557805503f5118607b831f0996062c0ac89bd05963034230842915f90c7e4a3815314c60554193831f011e0b3c56944cb82aa03dc50d815314c60d642b482f505fa2b342998ade88c3055c4e98155143605644de815314c615bc0a483491dd63c642128af10e220cfc57c8507094e04d42b344258eb212ac348433f8c62191c56f850d0dc1062e0ac89bd046208d45478c0d15f903de165815902a605240aa86b3031603cc17788e7135a03dc2a685550aa2129c25084ab095a29d453b8a6d14f60cfc1a2808f084a11841bf8231046a28fc2e18a7888c315bc0a982ab054e28fc526864b0e2110962b7835f02a621f443786f70cba1a74318864708c10d162b7856106be0d44337869f177a1a7219fc15311ce055418a831b14a60b3c04740f782a6062c0798159135a239c17786b30292055407b8a3f005208c4155833f011e109453c870b0852132c18a8a53059e29ec2d48805055608c4014815302aa0d641b1805500b2278407381fb0eae057c3c2834489970aac265442582b2054c4d681490be617d453980a11492107433c831716722bca19fc6b3055605640a980f3135a0bbc0a487050636132a07bc153031603cc0ac89ad11ce1acc165814902aa0d642b4867b01ee0cfc15182af054e294c53d8a4d181a29e421482cf011e109432e867314ee14bc37b887b0ffe273c299c6490d4910960a980f302b226b4177856f06be109434f8865139e29f42d286310dc221ac2e88498859f15bc2b0835f06a219c434f8bbd10c903de0c580f302a6239c07b82cb02aa0b3c18b831506362924529808f0bea29e42998a7d0bfe1a3c2b083510cd618b4365468f96a61bf462585d90bc23a3454e8c388a670d642b486690d4a129434742cf831603cc33d815902a626b4165814902aa0d642b482cf044e08d45248a790b8617dc2fa8a6d14e6023c61f84270a6619a437c89cf0f8911863708a7c859f062c07981490cf60bbc1c48e83059d048e073812308c2009c38b42cf83160bbc16582ce8b8715cc1b185c31ddd1a4601580e68cf7054c385870914f2303453d434182aa055c757418b82aa0d642b48157068228d4352818b0c92191c06844cb805208c4538418b8ad20d640aa8341146a19a4352861f0c62054c4f9831902b2269c46286b30ae60d8c51982af095a132c7778a31046a10a433d869105da0bac5018a0b0c9e16240c58a01005216a4349884f04ee1cb40fd80550161062e1af836302d6073c0c581e28d2305540ac89a7046a12b415787090c62054c4f9814906fe0e2442983530d2616a4500869100fa01fc50385ff14551a460a9815513e6231406b82051422281c347c35f06c617ec0c387ad039d19ee0aa8341146a15a41ac8c3b0cd1170630f86cc899705542b483590cd21a9430f88c50d9a12962b08351026e2ef21a0c15302aa27cc18c8159134e1acc36782f1068228cc15784ad094a1b2426585a50b82089c11a8a070bea28c22e0c6cf0d920abc383815502b2269c0a989f302920dfc1c4882f06a62af473d8a310be617d45158a0700fe0812265c2af095a1294383815502b2269c0a4857306c63bbc518823508520dfc73d886f0d9e0b2c26586df0d123124282c6250d95132e0aa83630ae63bbc51885a7144a05644d38429095a1c1c0a989f30292178451384cb026a155a265c56f02aa15cc2828a2d070e0ec2252c70702aa05644d3815313e60b2c2b081490ae60d8c1a88c4b094a19ac0478537099616947778a31046a25a2265c15302aa27cc29b870702b2269c0a484cb146208d4214837f0ace214c36d86928997054c0aa89f30a6e1c1c0ac89a702921be443b887b10fa3b741bf8693044e1b6c50387ff0bee107451544a58e0e05540ac89a70596054c0a4865d094a1694348884710a63b3c1bf8227046a281c51885f50dea023a252c65d0596312c383815502b2269c2b78153029215cc2b483631dde310c51882350b4e17841bf8a25144e))) (q (q (ReplayFast.packedGroup 6 0x46e27f84fd13f2062c4f740f9819205540ac8153134610a43858157138e05242a98728804f05540ac8153134610a43858157138e22c45a9856f02920d642b98569004a009c1db8723018e1a944fc84ff05e215ec39285d91e321b8a073c15502b2054c4d185fb0bf2278c05089ed01022e3a064c15502a622cc0ab89c7094212b44f8834513ed02c60aa80f7015603ec07f81530a4e27b4294808f11660d642b485f901620bc417589f913ca1a943278644816302ac07b80ff01f6054c0aa8529011e149c4f685ff13c60c5c0ab89c7116614944f8834513ee0abc2a68159134602b44fa8429046a1c2c2b781490ae639ec1a485a50b4e1d644f583b5004a039a056c0f7015603ec07f815302aa02b42948527011e17cc4f640ad81ee02ac07f80fb016202b40a98155116615cc1b18eef026a27e417884ff0e0e05644d18157138e0b2c2b7835f02921ffc2ab886d0eb61b8431880c913d600ac07c89f7181a1a74023850516b503e60a9815702aa271c15780e6819302c40a9815502b2268c0ab89c70246170c4fb89df055e00a407340b182a6055c0aa89c7095612b44f5812313ed02b6055815301ee03fc07d8155116615cc1b18eef026a27e4178870702b2268c0ab89c7059605242a7841d084e27b44f585f30bee048c04789e313ee0c6c11382af12d102ae07b82cb02b2054c0a4815506b215cc2b483630686046c46a89e91352081c05889cb055e02ac2a78429083a109c5328a5d14b217cc2fb85b3011e291c4e48325044e0bf44b440ab81ee0d0c05889cb095a0abc103815302aa046c4f4850102b226a40a480ab011e14a42ab875b015a1a440af8a590052170c51d40ad81ee0d0c05889cb095a05240a98155023627a428082070156023c29487ff105a21b443d815913520b2c1ac856914ca126418f86f90de619a419e86890dc22722055c20701ee0d0c05889cb095a054c0aa811b13d214040a480f90aae1d6c39887ff10a20abc0ac89a911aa15cc1b181b314ba032477785f50b4a04d452386931392089c04086330d2202b452f80ab14b103260a9811b040e03dc1a180b1139612b40aa89e90a02052407c85570eb60abc0ac89a90ade15cc06441b3840e03dc1a180b1139612b40a98155023627a4280814901f2155c3ad82af02b226a42b785730be60326064869114b2057c01283b482bf1d6c07340f981ee054c08d852714ba17fc0f140c98b4a046c0a98a6501ee0d0c05889cb095a0abc0aa89e90a0205644d488d50596166409a8499139220b441282fd01923c6419f83f50c6618d42f085e314be292c52d81b313c102c610381530236235407b815502be02c407c85250a5229841a2808e840f054c08d88d502aa0d642b9856906c61c2c382870714ca023c5348eef094a1a92058c153023605544f488d501ee0d0c2b7835f094e12842558a5f14c229641a2808f02461b4c05580b10d3e1a845c286730c8e292c52789c905ee0a9c19087a28163048c369815314ca057c0ac89a90b4a171451d802901620e54416845e8157054c0ac89a902aa27a42b9856900aa016c0558a5a824715cc1b1812282bf054c0ac89a90ae60d8c214842714ca2964091c5bf1ddd03e607b815302aa046c4f4850102b226a41a181490ae60d8c3ff87250aae21b43c38e7d1daa1d6c07c8a651dde30342df8a3b14b20aac34840f981ee054c0aa811b13d203e4280815913520d0c165856f06be0d642b985690c1608d409186310d4a1a8434e89c90b4a166c1fa85e10bc6296c4f0815f14be06cc52582a710961a4402a80ab14b106ce0a9815513d20bf40d9805515d906ce1ac85730ad20d8c0fd83fd0b1e05ac1c385ca82bf054c0ac89a902aa27a41ac83630c721e84525805503f6057c0b58a3b00520aac0d9412382a605644d4815513d2234c5a983590ad23ad453486a50c8e192452f8a4b054e0bd43488122823705640aa80f701ea26941038a1d085208d40a9811b011e1c14099852b06860b2c2b7835f02920d642b486f910f221ec2e8845f0b4a0c7c33489c909fe1ffc25689cb059e1a8218fc3590ad230fa167c63110ea3c6443d814902aa13fc37087ff05ee129c504864b1431081e0a981550236023c382813302b203dc07a89a5117614ac1a182cb0ae60d8c0ab8eef0b4a04d437c89c90d9221dc43d887d09fe312c76e8207139630342df834713f9081e0ac8155134a052415784ad0d261ffc36e841d06fe285c11385f71409046e099815902aa03dc07a89a5117614ac165856f06be054c0a4857306c6046c50e8eef0bea17c42f98135140a285c050831f1392089c03e841d173a2e9c38386fd164e2e9434e8ba113961a2c3468aaa823704cc0aa80f701ea22ec1a1811b059e05640aa80f5134a281403e8429046a1c2c45c80fd0a560d0c5a98149095a0ec43ff85570f2a20b4398820708be02bc2d480d70306009c39043b182aa22ec2b7815902a60d642b9856909fe13f42638a2114321a9409a831f0bf202845cc8b970b4e11bc1d88a14823703dc0ac815501ea269445d852b068617ec2ff8a1700fe0c7c08d82cf93960b3c264411b895a046a18fc15511760d642b484ff09fa288450c818b8c861a9208dc15902aa269421482350e1615bc0a485730ffe155c416873108be02bc2d285a7004a0ed450a40f782a6055407b8a630236) (ReplayFast.packedGroup 6 0x144427a46d580da1fec03946d385762faa349c119020d193618483070d261932361c28d03251ace206866a8c9b0d5c1848307018201b22fdc3d10aaf14ec27a45298382064a142c2970325081618382ff03c1038607082050a52114c1428ce71a123404683801b02b615fc22784c50baa0f6c2ab8a3906ca33722abcb8f04ba3434368854f03ca155a2d9c6d10d6d155e58684fd03c20bfc282454f82d217bc2a5c7470edd0a162bf8453089e131412e836d09d2339c00d8d091a1a056c68385330da2195471f876b0cb605a414286b68a5303841028ce71a12155c5c7825d0b7e14cc294450584d60da2102c6b304090f061078368840b03842828ce7040a16cc12e83c11a0d14160708ce70a0a340a1e0c01b0782152c2a7450582b609742828d091a0e006c2fd854e8c2f0cc40174341952a2a9a070c0e106821932236c12b00e50d061a084530afe2b14359844d089e034c23684b50a7215d41bc85970c2e125a359cd0908b2340a349c073086e01b2286c3e70a191936326869301c11ab60d484c88d271a4c35685578aae339a356c57f089a119c228868d08da137c2ee85748d271a4c23386ad092e150c2a083428d5b15fc2f846a79d1a2de4599469386f2165c346846d0afe2b14069844f096a14e424b85750c2f15f42ee861709ee1bf470e46918afa087c0cc83350c111a3e19b814688db11b409580d48d1b055c0aa80cc8d1708ec060467b891615d233cc61708660e8a338c5130b91193e10b8bde8c9b340c0708ce70aae056c326850487072d141c1464d8a66192e10b8e808c8f14042224645899e0f22321c57f0afa1a0c34084b50a8612422fdc3d707a613142228ae90fbe179c56745f1852e095a2efc2c10d4117661b6815b0e5e006c20f45c382b61cbc3ba819f0fb2174436144ff89b60f4a255c50f0a2e0f4a070c4ff09560382263c1a1033912ae229857f1a1211642e18d0281c3339c0708556883f014c00542059a1e154468b419d8512060c3be812081c313fc07084530afe342422c82051a05038667384ff01c2342c0ce84830afe107c2558450833b121c68140e199e603846858d09033a2e3c20f84ab07a63a34410853289572e3c2ee84d709be176220fc57f040b113c22684df0bbd06762ee801b02b60db471f857b0e5e129c35587bb07ae0e0c1e9841f09ae137c5c7857509361c9c0ad8289101a131c0c18121064a067c0ce820481c3342c0708d028743067c71089dc81c3342400d828908861f843ef874b1c4220f4716881101c220340c18121154e0e0c19184ab033e067420f8205840a0e843bd87908bbf125c25a80d28bbb10241f383d08b87170c22645db85ca0aa22ecc4670ae917460f28ac68b8b056c28245c381a6113c25a8539092d16fe2748b1110423a322dac779088516ce68885511a35159e26780531c71155e68085511a0d0efe1df84448aab0b8c12c455382ce18dc2d845518baa0f6c253454f870a1ef43dc87750ec217740b443c18036056c1b68e3f0e5e129c3b087750c82179c0b443bd877a0f04265454b8036177c2ed816913761d843b8453783fa2a9229ac4cd0bae0272299cd0d0ba6341a294c01b1a1a341c3688641106e20cc41c87bb0e8e216c3ba8aa7159217940b4450d87da15d2283c7e91649141604e84a70a0313141eb83d289ff13f42bf8b8f09fe0b6c1688369051e095a27fc4fd0afe078c0f08255043607d4147836889fb07bc27dc20f03bd13e628987d489971f9422244c9802a205a263c36d1cd912b61b887b0862b0db438b411b862a046a253c01b0f6912961b98ad889430db4414449982b6203a230c0110fd9117e2c68b12884b082c5b841c3887a070a055c59b01550fd60108748876f164c52043b18b2211fc77241d38c5e11420e8c1d306ba07421bfc3a90fa506560ca8bf28693014c59643478c4a3a221a2c62516610d0e10b8bbe86770cec2a5433f867639ba19ecb63153d0cbe25e871086430b0c58c431f86e6311a17ec43d16390b3e1978c4e8597147458f42af8c5e096a155c59507250aa63178258854f14842da4283802a0e6c1c14207886202fa0e7c5190cd106ce2c9828302e9062e1688a0e82bf13ec2ac84f88293188c32b41358a26184a091c14f054e3baa08dc2eb053e1c3a089c57d07ca0e4c21683d08203087405040ff8cd603ee30e8e9281f31d0432040f782b205544d9805b1405039e2cc87c8819305640a98a73138201f456140b188223a32056c62304f20962055c58b0d2a171a013c15302aa044c0138bae811f174c42040278ade0d7c0ac8153029205541ac856902ae0b2c07b80ab01fe03ec4e389a3015a27d43858235085202c4013808f063e0c6c33486f913f221d443c8ecf09fe0bc478c85d10e261b8422f84ad0c62169435089f6804f02c40aa80f7015603fc0ac815301f6268c05689f508521c2c459814906b215a406480e7004e1264416811b0ffd009e07b80ab01fe03ec06480b102aa05640a989a3015a27d421482350e16055c4e38101059615bc1af814906b215a41b185a5004e197437e8669189627e427f82f10bc61c9439487ff13c23c6476e86e10c621a844fb82af0b520aa41a489df13ca0c540b589e7052e073a013c5a501ce03240aa81531166055c4e3856f0ac20d7c1ac856906a219ac34f89f7055e169c4f5802701f2)) (q (ReplayFast.packedGroup 6 0x1a403281f303ea25641e988c30182261c0f582ed85c60452060c0c102b605740e18eef117635ac12683db1acd07ae1a988230f1e1d945a9870b084218442f0898b0b9e19a42ac814111c607ac3898945055b03cc17782cc83d7053414e826d07120bd449a41e98aca105421b843d12b2261c30885e1163e262a0d7c34f04460d5c10781af113209241208245062623ec0f4813f11c507a618989111256056c0ae814b064608043c781eb0f1601540f4872d05f60be44c58263854e230a0f5c9870e1624440ad878f06a61e2c13188c305f20e240f481eb054a0ab402f85e3126a26244ac898b0c921b9a131c91102b604b428f85211316245417d81ea835f083c4958357044605740d788fb047e091c4888313130e1074471807d064607fc3ca839504c6015402c805d1186256428f812c835f0d3c0d78147067e101c4c741af86ba1e5c0cd820f1256088c0ad815d11c601f419181ff0f2a1e441ca856d05da338c62f80af035e06ac53584270b4a0ab42d1894f0e0226223cbc02910f222b2176c20f1256057411188e300fa0c8c0ff835302a207b4488842517120bb449e80d7054222b43cb838885db2444107892b02ba088c471807d064607fc1a9819b02a202945c482ed049624d417982a507110bb6488820f1256238c1918ac1128a0bb444c88fb02a2056c0ae879b126a09d42914879804a00b474e894e8f37088c0ad82a51d891e5e17982f9126a0314461453184ea05ca291c8b90262338a20ec34f027d101e291854912da101c107892a880f1074111815d01020c9410087950f36101a189c2e303b505164be815d119e14c467a8cbd015221e42a4868f030a24ac71b8145131e0c4c29786fb04021e5c43e487982ba2b0447181311a7114c60ae8217173624ac4718227064601f429882030f1a2cec43c86fb131e151c50548cf82ba25b46d582171736233c6854a118c523a4a506c249017d282e16d82e50cd52826310844d0b2227ca503c621089d1a66198823d06d10d1e25e8698812301bc218809116110d161a28b0f068e0adc2c686a0940b0f4c22784510a2e280e25786a69403143c25785390ae927ce4f98ee493fb1fe432b49f9809a0f741e449f7899a175c35a49f597760fa409c8e8c93e70e5c5dd844e93273b941c984af132527c61f5839293df134441249ed83fa06124f5c58b15b527a60f28af493cf116432349e393c636124f2c51f07f91c5e208871693c7174c6c5441f86de107a4f0c3751d3d129625287b29097163c42546538b16194a34ac58b0d29277e1bb8aa89063168479545f18c4e17c20cac621106101e603c819493b3175451149d3824a078c2af810f0436139c0a349cf898a045a4e6c375001d272e10b8b769393103474649c79c3e180a407cbdb1ddd088601082210822203c05140e58342204206fc0e501bd27067128c8682df00840b749bd83ca0b1c0ed40e581ca033a4d9c04f135338a43ec4805900a37ea3d7c7af1b4d269e74d85630259212e006884a8c8f1fa43de8646934b0dd455a46538c3a194a1dfc36d0af60efc3cc49a3895e1a0a3a8c3e11975020e3a8872701051f261b680190f91212e2ce884a8d2b187434a86508b67174c2d949998c52166c077437d899e014c1b6809d06fa2a724b4c4d1099e37924a3c7270ba123562688de491a713d41e948c59c421dac2e8419d890e067207ec0fd0e4522ee0ae815b1add131e24384c6917305740ad8d1c8fc704c43f148b3848a030207ec4870e9e1f9c07e48b1850238ea43dc3dd19710df61be879890eb014c0278d0e84fb0db413e486f82620422436c4cf104e19123b8c25d0ee2195a435c45901390e0e268838290cb133c6d9481195020592395c72b0cad152e2a581648ba306842e840fd81fa2042429c04f02621d3438e4825809e04c4412871c8b6b203424385b481072044406808300151d363a680e290a3187434a8656909f07cc3c447d380321f4a425c999037205e47228176908f196432882bd16511de60ae87789083104410e8b21013d208641085930b1e37ca41ec36d02ba39723e9c36d0fa520e600c8cb2877f00043dd87e7077e0e1241bc4ef07a520ce0708ca4905f012c651482d82ba056c6b4482986da39721b2c4cf06c920963aa81088c8f191c1c247938f26100207ec0fd088d20866c1858b1b0d205e2c58da48f5f17543d7480f9722050a402c053099e1754718464580a619123d7c3db0f5d1fbe196814286f70dec3f747af80a6133c3d7845915ad1ffe00d801919611fee39c87728fef15240a147ed8e6e018a3f2c3e90d891f860d08e6915491f4e1f08e5e8f93012c00547c584863bba3dcc21714fd1ed611f81fa8f6313a474647ad8efe38623d1c4ef1d191e8654081668ef3013c3cc47718d0e16c23adc1a10ee61dfc2e8c1650ba22a921fac0b300d9071e0e38e32877709740b3416f96be15f410a816f07ea2ed41dd45538352154a1c1c45907051d661cd81a910b9152e2a585ec8eaf1164565474b88ee1d261d583908b5f1f6c2d78ad48e5b0b940f044cb899e014c2654729843a077a390c1fd13b11c5e74683d1098a0f5c5ab45af8bca16ba389c2db06d11c460fa8bfc8df315642b184908def150474646f586d23bc42b784908de714ec52a46e3824a033a370c57f05b6096c36fc33103c51b7674683d10a72) (ReplayFast.packedGroup 6 0x56c0ae8b3b040235d2101c02f0e59080659d81e30c5a2d4c107821b04b62cbc158829b06d21bf418582d483d70c3c5fe41e99a4e1b4469441db84d20a3412941af84ea094c12c857f0f4a05e20d6ce4304b505ae760816a835713d428883d082d7078c19b8b9f00510196120806503f5053e30486070b323bba06dc10f01530ccc12d403d9b3e1b446cd402980523b0406d803d00522d4c16882db02d602a40a7816d884a0da20b5c2db05a22d4c1478a0f16e20da204fc09b0fee027a0a7c03d05b60a6c054c2e502d624ac0a78325064602a20a7c03d056623ec0b5892b044a0ad4456814f056e2624384829d049624d4172802900ee05740ff818706a6262c1c482a705ea230a0b5c03d0566092c08d80db8052087401e816b049624d416d82d1005201dc5a980db051e0da40ef822316a6056c0ae8b7b0482090c47d8899130e0a943cb8429035602bc1ca878681b724ac01e816b049624d416d80db005201dc0ad815d1ae60a6c0ad815d053a0adc159898911f6089410187910ada3acc0d6868904c905ae760802881b701e4014403d805201e40ae803d02b6036c0c88d6d02d61974243816d12f90646317825682db10fc24a416b927a05ac495831d01b624d414f815d035e0a2a0b5c21d0051036e13580db00522d4c1028a0e82a30b6c0f140db807a00a406d82b916a6078c16d8b7c81b724f4495831d00ee056c0ae88fb044a0a840ff87910ada1da40d6828b01b609ac13c865d0b4a056c0ae869b1ae21a244c440db8042064201ec275007902a60b688e2807b24f4054803d0f22036a01ec03d115a24f412980a905ca24d414f815d0ed20a2c32e816b058605444c488e30cc205b619d898e82d724f41298935053e3acc16d816d16a6056c1b481ed02d500f649e825301520b6c49a829f02da00a403b8b5302ba053c01e8a0f06d224ac11181ed03fe24440a2835305e6091c1c4870b130d00f649e8253015200f40d7c79f0f1a036a0b5c16b1221036e014807702ba0874104892a815300a418e821d125500f616d82e302a2238c06d81430a8a25f2014c0a9007a00a4137816c805302a413a803d04a606bc5a982db06d202a401e802903b209a4091817a828b05d4091c57f04ad00f60548029035e2d4c19881c306d209a4159803d128a046e0ec8172807b06bc014833116a602a40e18369056e2624384811b11c609a415a88ad126a00f41758319024605143b282cc83870b444ad416d85a2094a0a2c8e3029600a419880a9007a06bc5a98369053a09a415b82b3126a26240c3898b028a0b940ec81750b26173a0a2c8e31582251472080f3118604ce290812c82370cc45a98b35027d02a60ad815d0152338c08d814517620a5c0e9897d19de121c674411b8152056c5608cd911c62e1c0ae8ce31706046c01e8029035e2d4c099816d06d20a74146893d01ae22b416182bb057e262449a88fb03860bac179894503b224420e1c15b02ba1c3c77585090f0a3b243b481ad04c21a24145418782b60bdc31a8e5882db02a40ad8ac119b2238c168894501e6230c1868bfc82d70bcc12f40a98152085c0144145823606bc5a981eb04a609ac13883688153046c0d78b530152238c0a2816b06d205b4171820082db24f40ad815d04b6094c314862d057a35cc19d89890cc2263a0b5c2d1028a0784168894506aa24f40ad815d17922f1408d803d00522d4c0178ecb1269051608d81af16a6056c0ae8bb103a625f46b6816b06d20b44780814482d7056c0ae828f090e35ca0a2c115027d02a60978ac10151046e014815b02ba0cdc1098ac10a46238a054c131117100f6014821b007a226411888fb005208b448881d9023605140d78b5302b605743ce836903ea094c0c38ce3015232aa0a2c2b903b5046e014803d113208b448881d9046a261c11888fb035e22040b5816d03e60aa408d82b30582072449e89891dde17d4508855d0ad6263c24986610289046e01e8899045a24440f88029035e2d4c10d8368807b06bc440803d130e08bc119891111f6070c0f9811b0175070e01481d916a6070c0c382130f3a094a0e1c02903b206bc0e181cd0dd6076e15982528387220408dc033001d030619b813e807b00a40d7843d017e00f410b8e41105900f62de81af00522d4c17182d105b6076473083691222238c11588fb007a0acc45680d7127900a649580290452089c4c381c3113100a649581e9035e2d4c0ad815d0182226417788e300fa07fc3c8856d0ed2046c16882db06d20a740a8893d05660ad447d88ad005206aa0a8c29d02ba0a2c06e80d70cba25f445682c3131219844c785431415046e495815d03d2030444c82ef11c601f40ff878f0eca0d4c0a881af1d022d4c4a282ad1186076c153898b0e0e0bc41c4829d02360da20edc30d03b5046e49581e905de238c0ae80c1113201f40ff878f0eca251415688c30f1a0d4c0a88e8104c624f44a282a713161c1c178811b071224d415180c51159098e4a2892b03d2030444c82ef11c601f45608e8102ba0cd4149898f19b633dc079826319690bbe0f581e284030d3409f41eb85c639820f4c325062e0c8c4c7894511c60b8c71b40c1925605740608200838706bc740888102b6057421e81c3017e3bbc2cc8bdf03be27ac0f98d710b9e35d445d86d1131503067408353104606bc0ef81e9017e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c402a8003098a2d4c0ad815d117235d426984d11ad600a46b64071800613145a98ac100e201cc0848333030a00bc57a407384d601c61718003098a0454560805516a6056c0ae82a904a60ccc0c281e1046e0c341b4828d1aea35b42668d6b1d1a152404c405596a62cd402a8269028a01c4159817280e3051402a811b00e609a400184c516a605740c8807107a630dc5bc83fd02461eaa0a2c055023609a40a28ef700e60afc1aa81f31509051602a8355023601cc0f9812d04d2000c262815d028a0f4c0388191056a03320a2c1f30e662dd41fb411b82da076a039c05504d2000c262807307a612ac28f80d48213000c2628ac105c62d4c129818503c20cdc017405596a601540f681f106d2034616d8151066209d4129405583860152039c003098a0574038862f109101c60388db71a66134c6d7407180e213442668d3080e3219469d405596a63094298403d8c5e113a014c62f1409001e2558a0280072d4c0ae802902d60b8c16882db05ca0514111811b045a01545f28209000601cc003836903da01c401e8cbb1b7636741f08915049208ca01ec22302d60b6c1688b53000e0da40f6803c80e3088c0b582db05a22d4c003836903da0b940148135007b30940ba400782d60b9416880291c6a088c1348b53005205ac17182e5028a046c039820900060b4402a8be5045a0574003803d03220764159817500e236ea039c22d105629543d9403d84d20a740ae80070c5e089c0c882cf05660adc086803d142636ec3a88d9c807b258c45f89331246259c47a895f11b21c1c0a68327044a061a003c4f50a1e0352001c16b05ca0b440148631026a0b8c02a8be5028a046c1168007000600f448a842f00e61b44068887f04660bf47128a0c81a300a40b582e305ca051408d822d04462d4c0ae83df07c236cc6188d9e80e723244b1805f123900f60038003044600a40b582e305ca051408d822d05a218c409a805517ca0b6c5a981ed06d209a40398a5502be1ecc0c8803d056e24e44bb8637133501ce111816b05b60b445a981ed06d2001c001802905c60b940a2811b045a18c409a805517ca0dd4618803d00e610c40618e25040d00f6134815d007a0f84499863512be0b0c06640739192258c02d88a0800f088c014816b05c60b9408d82d10c6204d402a8be505b60b1c5a9800702ba15e45b38b69194e32fc65c85b30da2217c42a88c90ec62064084807103ca07640f685eb125e0da41918229053a09a449c82f50e1e1e340ff807700fa081c4504071805205ac17182e5028a046c11689150bee077a02ac02902d60b8c1728145023608b41118b5303e601cc038851509ea13dc31789cd04ea1eac0ef817304ae163c0198e748007088c0b582d105b62d4c001836903da0802001c00302d60b8c168802900aa2f9411182e5028a09a415b82c3032213d428780d0800705ac17182d10052057411182e5028a046c1168631026a34d46df83ff05b62d4c1158231186208bc6cd81ed06d2000c6dc81c983923a52001c15d04d209046078c7700061a241cd8dbd0706089c6da424184d205742bf858f04ae36e414786891b7908be014816b05c60b94111811b05a218c409a822b00aa2f94117809303bd08be5f7863504ea08bc4458059116d08ce486888f117d08c60ae8a551b621ecc6cd83c707ba18cc4b1422d8a220f3427b422b82d60b8c168802900aa2f9408d8223028a0b944638b5304ea035452a850f019a0f3425d895f0aea016c218889c8237088c0a2816b05ca0b6c16882e300522d4c0d5822b06d209a40c882b3023608b2117c909123218d448e422d82d60b6c1688b5304560da401482e305ca05140d5822304d2064415a81df03e62f94066422b844607b427d422784d20a3c0c8417584ee164c0ba4223841220b20d5c1ab02bd0826104816b05b600a45a982cf042e1684314829703262df415c82568413085c0b582db05a22d4c1a185a10c0610bc5ed8369051a06be0c981c11ddd0516014853b0a7a0d0c111816b05b60b445a981df078205ac014853b0a7a14fc0a281af0446077c17188b90412064414382c702b6057414782b71ae6089c10e8ce2844f1d7409888ef0cbe23a2111c16b005214ec29e855d03b2181c121814e841305ac014853b0a7a0b6c168820903b22d4c30382430a090826135820182d60b6c1688b5309f60da20d7c27505b60b445a98191035e05cc15983690472091c30341af8aba07640f6814e828b00a429e853b0aba05ac0a2835d035e07640a741af835e0514014853b02d60b94171815f07a209a41008257035e2d4c2bf8c20828b05ac17282e30052057c29d83d1035e080416d82d116a60da40f68c2504ea0512100c2db05a22d4c125820105662dec61242018aba15640bc85950e6605ca0b6c2db05a22d4c2128369051a0b6c5a9816d0afe093c610817903b206d45be416d96a60b4416d825704d205b20d7c029105a14ec0d6c53d0685028e1e8821d0146028430381df003a01a417e416b8052078c0b58ec11676080410d820f0d4606bc0ad815d19c62d4c10481311a3a2f040f08369035a270c6b982230c4635b409a8487045619ac24a8226845714f429c82279302261435489428413086c0f081ad0412088e1578c0b055106b65a98629035a3b82104c15d02b635b46b98487092a237a100c1e3035e) (q (ReplayFast.packedGroup 6 0x15a427b841d807a114c20e44a189a60ce2210c4d304c1107600c823086832dac72a8340879715842b488d286830d042b0856907a6108427a434181ee00641b6849307a613141308b8e81ef124c5b58ed116da12b407b83d3098a12845b584ad136e107207bcbad009630442b0815902a615a41a08c0709ee134c2eb8027083a002c15087d10ebe0f2c1e4810707fe017c05081d901ed13ee2438394895b005c256442188422eba265cb5916c912b65ac8bcc89270b1c24944a186da3002249cb591da20d641b18ab0820b04c408244779da22dba19cc3390791109e2138ed088db09e42ed446b802e0bd221ec4c50659109e07a8ed8884313ac196441f8ade15a475b441d975a09845c5425584aa007420f43f38c5a0b9412d438985ca0aba12ac255169503f61b880fc84ab05640a98b4d17da2dac1728e81004e07f402b841d04aa13a460b837107121dfc0c0880d034e067c6138c1b1c462f421c4c49907e5095601380570ac215a42798255055e0e2414382690f59107e0ac81531d7910762b0856906ea0ddc27944078342058a1f9cb5917a10f1e027816c8783013c2688394877f2dbc00b8bd0872b0dc41ca43bd850e0b1c15743b38036059a1cac353088d0e2600a8c01070705540ab8471019d0df616385b286cb004c0cf81cd839a059a1b0ce4f08890d5e025816c86a7002c3f4434186da0dbc603426587be099219cc7cb0541048609086ab05150cb60a98155022103260ac81530cfa032212fc56102a605542b48111021e0ba4278425586de304a0e6c2690ee503d612f837506f215cc2b4873303ca0f5c07a8255004e0de41b6835f06b20d8c1a8800f136207341968be105ca2f9c0478bdc865b006c0aa81570671095607a81e507ae015c196825486731a34067825d08a60d02196c01b06da05640ab823905460e643b58a91008d000e0018abe82db000c0b6432380060d8218ec003077d020e00180828633000c3e440fd800603f218bc0030a690c56001837c8627000c1b2430f80061f4a17ec00310d50bee001875285f3000c42942f780062e0217ac0031c4d0bce0018e5c85e3000c2b342ef8006132a175c003083d023e001808e85ab000c1de42cf80061e6204ec00301390b36001871a8583000c25642ad80062a72152c00309410a8e00187148543000c38c429f80061c7214ec0030e5d0a2e0018e3e850b000c32a42838006202213ec0030af509de001880684d3000c391400b8006002a045c0030115040e001810284cb000c71e42638006392a12ac3790ae615a43998bd0845f000c13e40f584be03d41e683790ae615a4399805706da07940ac815304aa2d34117826517d9095612a805703ca098c132cbd1000600541b689a884c7015c1b681e5045f2d2400d8003045d09561ba800f04aa2fb2130c0031049095610b83750ae60d8c0f1814f0d820b3c508859f0c0a008c77785b904a9097e1bc82498ae615a41f940f58006054c0aa8027022207641bc85730ad21ccc1b681e5016203d45a48b43168e006c027822f9c4e097434640f587ae054c0aa811106ea02c4746802706be15cc1b1822f0492073477781d701ea168430182e504ab15841a882090cd5092600a824904aa18a460f8bed17a2308c61582970ba61b4412b825d0a9d09560138015058e0db45d78b8f1856081c1208c1684930b94013422f800600541b68bd1175e26cc5c741cd8b3227aa07ac36306be07342b983790ade0ecc0a98155045e0954124885d147a27fc54980f5175109565ec8edb17e109260d481a7178d090600189ee8473000c18a423386ea3892118c003105108be7548c1a845b11dc23e857484570a0c575863e81db03b406942298c52095a091c1b504d2048c0bc422789721fe2111c58f0445089623f8591029102a6317832d0151088e77a8b7b02f5084613a81908413168c142420783a600f42578c0484071a7c59484b9089908063b08814832f065c11c8198830f173c71a81870cd107fe25a84bb089906e60dc8ef483f30c2c30941db83b6352446a8dda83b7076c6f784d31a95076e26784cd1aa9070e11c8042837b133c08241af83da07140bb40cb8496032c01e418788d6281a0baced90aea1434236416d86e21c8a0b5c2b10e5a185c740415b851e09ac12b411b819a034c28d812c8133143c29e857480e708440de819280e3013c437405584360f02014c02900aa133c2688dd280ab37642698dce8053351c6a084cd1a7d000e02a802900061314172862d0d9a2d4c038807304aa0cd40f08e5703c501ce0148e8100e200a400184c505ca18b43668b530672080a038c02905ca18b44e14055805218b400184c505ca07ac365402980062d4c0ad805500e200a404c815d02d6064415782db02da046c039416d8b4200a20b5c15b00060154038809902ba18bc2628451164600a414b8293051a00f42578b5302d60d0c0a8854106d20b440fc81dc82a316840a8416b80520a4c1468b53041605ac1b4415d82ba34ac69284cd1a45057676684d309a2363204cc0290b4202620a2c4871b1102660a2815d005204245a9866b0c520a5c04c825682bb00a40848003098a2de45a9815d02d60da41468217035e180a0b5c64f00510576105815197b6180a0a2c003098a272208dc2170051042616d8ebe813319ac2d1821700e7064c3ce81de8053) (ReplayFast.packedGroup 6 0x31340aa44278a82109a1c1c58f07063ab2272c32902f605e415982f2888712e44d1435386a6110a1afc35f070e13941e946a786e628a234ec5d30516196c2d9469b85ca12b612c84ad04b51a66313844f089a135c2458156877f11c43e6857f07a63b941c383bf0895158631185910cae0dcc1d880d30586158400744ad856212b40f142458bae134c15640bb848a02ea100c689137208042d8468d9d4e148614085208cfb306402a81de8cf71e0c43b465587263b94215822c8c7f20046a6454f83ce153a088c111172a045216bc1e103be0b7c16b863e8c9306841d9463f8416055231aca57019d18c636980ce8c2f10241e84615896a033a309c1250121184629d850b07220e5c216857f0826113426b81388bd7074c003803c82b3094c0ac81e08b7f09644e1802e85cf18b4173816b0aa907e609a81f90af70c4406a450d896214320f5c1eb0b9d15e623483970afe21222bac38f0afe113a2b9c32905e515be29e84f08adb0b840aa456987521ba22b3c2c31851158601c8e9c8a9310cc0ab40c9886e0322214c4c105861a72057c429015d151617f832b02a914d626682ac8a6318e435b452388c6055a290c42502aa0b7c1a8450d885a0ed2284c3d102ea0f4a282c3eb04bd13ce23184bf03fe15fc772441d88de107226cc0150032314225eca8d051508d625e842d02ad02be11a80ae804f11c401344cb86b61554171818504d612b60f08331005d12a617181e3005e2bd2252c53f0a8a074a0dfce191cd6038a0ddc1bb037e0552250c42b074a0e4a249c44d0de6114223dc3550572046a23bc4af091d11ae26682cc804f009c226443d834e1322013c02713e501560138054884f009c4c9422d804e08b2210c0270d31001e0138006883f009c353441d804e28220b5c02702d5026601380988797009c50043bf804e27d2111c02704450e0e013884a86d3009c4584363804e16fa1b0c0270a190d7e013847a8317009c0c54359804e2cd20fbc02703ed0d460138e2e8693009c5074345804e2eea1a0c02709490ce60138e2a865b009c5be430f804e3092179c02716f50b060138c3684bf009c618402f804e00ba12ac02709b1092601384a88273009c09c4175804e2c1a0acc0270f39055e013857482ab009c1b44153804e189c7468b7908a2103433d40f58582114c77240c980d2030a05fc36d01170e1403dce2d0509015e05f8615165501163fd8460804f011421e8026808b015c02280c900161fa4045815502ae0e0c1b08c1680af009c02b832c804f01142b785610ad2009c24b807b01ea13dc0e98c27175e304c0ed8c1700a613ea07ac0f50193032404540f5975e022c0aa815904ce2dbc025804504d201ec61580f7183d01ee5d78255011601ec064c3710706305a03dc08b171e032402282f70fd20e0c60b848700f6110a064cc27004f022c1c1802701160dcc2b785610b3e031c07a402781160dcc508808b0706022c013815502ae0f2c1c680ce804f03242b0856909ee009c045858d0ade0d7c2c886a10afa18a41ac836306a21bd41878682820313341e440f589220d12064c383011501160228101011605540ac80f504ce0dcc2b081530ae62dac0ba8027169a0b9476c8b8f03b2104c06483831452057400982f282eb03d4045815502b2099c2b08569070613ca022c0f51db205d4080808b02aa05641338ed10ac215a40ab8383049213cc01381d904be0bcc34680cf08fe107c022824f01cd097e012825e861f092c34642f38ac215a4045815502b203d413384f3004e0b1c0a98b55169e2d445a385d50262133c52489ad01021c7a12fc08b02ea01dc1b98e8482eb05d45c742498492022a0bac0f5011605540ac826702ea09261c1825e82eb03d4045815502b2099c76881570202087412480cf08a6054c05082550ac215a427b817517a2004c5a78b51062e2d6a0bac08b06e6081c01e838d142104060aa81591cf203d65ac83be808b05640ab80471d720112045c1010116300407a856f0ac215cc2b4817507f909260ac8153003a026a081c62f08e609e432c41018492022a07bc5d304f9022e600808b00323b4420e408b81ee040441b83d307a2095426283ff171e0db45d782610dca022a080c0f702a605540808a4304bd04065d784770096040c1ee8100820711dc025842102030db403d82f281ef124c07b8103061e0ce4213836d02b2054c5bf8b7309a610741308b5d05d61f441a483ff02010ce608180f706720d0420ec01b09950d0619c80f702060c3c1e984c506da124c1308e5516b90ce621380f6861f040c07b8b6b084e2d82081c34116d6040c026804b1765040e2b0856906822dac27b80f700320db4249815902a6040c5a6830f17662f0c5d583dd0bae0ce42668bb7007a114c41e430f86822dac07b81530ac215a427b801906da055c235830f083a128461e84cf095912862eb84a0861f03dc1a08b6b0ac215a427b846b003230e42828c2f007a114c1878c328a0b054c0ab84d1095b0e5453780d913a911ae1ee842187c230ca081c5610ad213dc00c836d095a0f745d98b9302621084081862f08a2017c24182f916b20a1c5eb825704ba11aa256c01906da0d7c1ac836306a212b42828bb3178626fc2eb84cd0671141628284218a1230bc2108c3c8a13098412084cf187114165c98ba7172e175c17844ad8ac2))) (q (q (ReplayFast.packedGroup 6 0x37040638de508e20ec42bd8e531bc2199e36886398d1226721bfc7fd06de0db46e0858d0c66210c1b6836f1b820dfc1d281570a7211c401e463388d21fd22d4c5a91322254c2d589008b5316a447985a711fd16a62d685a912a118660aa80550c32181230fc54f00fe15be44f86331145153e475863311d913fe09888db110a0204468448f8a72107a0dec69301a9031e0b5836d06e2370c1b78ddb037a031c24784ff092a18942b786c50e121f945fa44ff86de0dc46ed836d1b860fa427f44e9874e055a247c36f06e2376c1b68dc3155a0fac1e984ff08ef04e43848390837b031c1b7836d06e215dc24186f10a861bf40de8ddb1bd2370c23b8deb1bda123c73f87b709663604274858d1bce1a243338953107e20ec3a3876b07220f5c1f58cc903ce1ea404244e986e20db47728dc2837b18ac37e86f1018e0dbc1b6800509060d8c6e08ddf1bc2378c0de858d0b2a37747298d7f0d12199c41d876b08e21f344ba86bb133a18e40b481670bc6179c0d0899112c2368421a880e837b0dbc1b1836d037a37021afc36d06e2370a063c0c70c3e195c73384e9018f187c1b683710ffa0d7c6e18cc9018e153c2cf848f0a721bda3fec36f0ff70dc46ed435f86da0dc46e1859106bd153e1b683711b8616446f480050aee12c425984af071e194430687b707ae1b3c12e854f1b011bd61f486f480bb04c4468405b80ba016402d890e80bb230402e88b48ff314e42a083ce8fef0b1c25647ef87020f4a3f5c36f06da11c46e047e5896a18d23ecc59503791e763e8879c8fab189c01346778cee30d23e9c25b05fe095a3e4c01b10711c3e29e870e8f873a341c0c4df07011df62f88e8c8cdb0a244ee877d0cd91eb63d68017002231ba3d6ccad0026314a2dac4590b691eae1ed85ee8b770b6c0aa45458b762fda10cc2030c5a13d2106c20d043200bc2a281e0894b12943f747a580a6014464f45478afa180c30285470cd502d60aa8349016907160f681c4816b007405a809e827711cc09d47958f16046a339c57f0afa29fc13a87fd03b209622a9c73f0ed60e6c0d4855309910d4e1b68285053a1dac39383b3030609741438190865b175c14e431188b2121c1a942dd841e1e52169c36f00a209a2099c311054e20dc099413b8afe113c2c582590d7a04ea15cc1a105121e8214bc27905b9082614b8209142200344184209842e15fc14b82090452096c15c82db06590a6613882d2840715fc3708298827718bc226819102760adc33982028f3f15fc00d82a100161f2c3cec7bd13b11e6e1f783908f3312d42f84797886e17c23cac2b90a891e4603489408f1f0aec017478d85660ae40c8449989621242086c04f093103260588e5508223b0410e810d03be032405041bb837629aa3c5c57f056a0aec12b46138c26003a3c3c2db02b605523c2c1df17be090c3e285dd03f515be41b84ef0fc90cee19d810f022e14542b7440f895612dc20781568f070fac72a4769881a055a1f8c3f107211d963ba89468c6318c406a438189ae055a055c3db10d20e04229839901551b961438228813312dc04c44138a82104a354c49f073d09fe13f860e83f3144c0fc4369869e0da207fc37501fd1a9628986a488f311e44fe424580a6091219ac5a1066915860f886a88a6b175c29a424186e20902250c4a10dc9052e029814a85bb11fc2b040ed84f603b206dc2dd01b5028e20880a28ebb13ac1df44d980361362250c58d094116761ba8a1082a3082c0a8422584f20892039c59d00e51d4e2c588508ae70acc2b946bd860a1af23a8c0791735154e009855285ab0dbc16a42f186de0bc2177c36f05dd1cce34185430d0110ee21d803f11650d4e1b883528e131c241e5472f83ce1f62033c06707f91cb62a085430c111856257861487ef10cc1d883f68e4736ac2438da28817102c5824695865600ba2f8c5110a72055a11dc23b02a90bee1b882fa81571a543e180aa832f17c414b85a3032d176e29c84970ac613da2dfc2b1049608141c4c05503c505ae1c4816b0bb50a6617181850b7e0782148c29905220552318c631089909ce136827302a91c7e13c847301a510b61cb8393085a08b20fbc15503ee07160e281728e3b18a4265470f8aba1c3a38dc2e304a51c661aa81f505ad1c56092806c8d930784364851d0fa91c4e39a8e2d00c60e1408c8b148dcf0cdc5d1457b87620e4428e88670af61b9a161c2c301a51c1638288708e1f1034616470b86da35da161c4c105861a7a35ec6bd1c691c262ae856b09211c0602682ac8deb0f940ab435f955a27c4728842d06bd1bce0d087a08d230dc41424197832e0aba0ccc46f140d065e0cb81991d421512110c57d04421044010869089cb165413a84e504ad13a6274811e8caf1644013460d8afa160c32b43d98baa18341ec85e88dd7131404e46e58b1a109a36ac62f004d06f63158026829b15fc226414b829a052c0de46d387ca08b2235c5d708d51b2e23e80d28a37146c24046c184f23ac2321c12304ea096412b8ea3084a2c0a109c0150036084c63844238642190a1b4c545066e043a19ac21f0fd60cd40cc4213802a00641098c54842b168c0da82910325084e21181f3084a084c10a83690daa1604094800f02aa062471941bf851206fa091c28d024518b6316869a895309ac25446ab8606042c09946a983da) (ReplayFast.packedGroup 6 0x1fca07fc36f120625c44aa84011ce61ac202cc3cb06da0dc46e180ff0de200840a980590b3237140bf85630ad612c425983fd068216a20bfc3cb06da0dc46e1823f092d01661e5836d06e2370c02c817f047f156426f841e80b30f2c1b680210ac615ac25784b109660ff427e8059036716a41d18dc480b30f2c1b683711b86031c6e681b300b200841eb85770c1626d42f685cd103a15fc2c5865b089e372426287f70b6505fe1e5836d01fe1bc41b88dc3092e054e246862709162c2c0a9823f079a385a07fc3cb0042031c1b683710496150c07f860b1b863134335866f0cea122c5858153047e0d1433c85a91b8903fe0bf8543018e2c8c0d98059079600841eb851d0b9219a41bd834b01fd05fe06383cb06da373459181b300b200841658dc90da2247c4818995127e10d43e285f50b3224c40c9817f1b310b2e1e580c7164606cc02c802107ae0b2c1bdc36d0aee00142be85930b161c2c6e2854b0342366417fc21703250b2e0638543189a03fa125c1b300b20f2c063836d06d60dc449082cb133e092c4cb84350f8a16646e68dc30da23724310881a8497031c02c89210596267c0d983cb06da0dc46e68dc30da2372408f80c700b22484165899f03660f2c1b68dcd0dae1b441b88dc3004224141e68345089225cc4ab897b083616ac251839d06f6116a0d9c36d0796371a06bc6d111d901661e5836d06e2370c1f884eb0a7211246e380c703ca07841fd81df0656016425984b5028606cc069836d1b9a092c1368dc90da2010445780d7127d06ce168805480b3031c1f883fb03ca07841a2853907960db41b88dc309d611246e38dcd004217c43cb8361086a33040f38d7703662f941db8dc90da2228c02c88ca83670db41aa82ff03662c5c6e286a10b510fc61e5836d06e217ac6e14197832e228a1e5c3e507d20bcc09c83451d190d0627e89b485e70bcc1b7837106820fac1d2c7eb1bb50d061798517071a109c1e58e8d07f10bce37482f306de0dc46ed8ee50afe16442278519091617c2179c2f307d60fa41a08e8d09d61e6431a43418dd20fac17987b707ae0d043be430f86e20c3a1a0c02106e212cc187cde907e23602179c7b706e20bcc1878d810a821bd4259834107d60f5c01083a507e30dc400285771992379c0f385a90c161f142a5890b0b5a246a1d2c4b30042166422f434186e237a2187c36f0ff60bce2a0830f05e62c2a187c54102ae122c18784a11dca164428c430f8a820f3422782f38afe1952010c0e30041091e2f08916825b04c4053888481471be41f58aad08ee0f4a010c021092a1be405180c70c521c7436e8541092213d41e983eb095a0b440968614844333246f4819b1b0202143b68e21030207f40ef8bdf0f69038e31780e30959028e11080a306da0dc46e1848b091a0084204823f82ae12ac34c422181460db41b88dc30c4e00841b5823f1b32168c1ea85891a7a088467c8b3717aa085c1e8879109fd08fe0cd802106da031c6e680a306e2370c24583d10c4e15dc2cf8e8d098a0e043fb84350c02181437881fd0d720604393886081470db46e580210146125c2ac848e8147028c24a82470ad63bbc2cc85b906d618bc2c440e38f1a0b4416d82f3061d028e06380a30a86313433540a386da008424a819b0906028c2088cf901c636642d08e1c81c72774144877f0e9e038c0988d3d037f13ac2f540a386da0f5430086071a7a16840fe8d99037e04bc09880a319f100860108e668083153c46e40218ffa0dfc01083410079008602087fd047e1c3401081d1068f163436a423f808208061b58e248083010473341b186de1e4a0cbc8af0056255205dc56f1129010611f81970ffa066c063836f1bc60dfc05d88131bba0cbc0d88de10a320e64020834704020a9c75541b18b22211477281b109c10cbe1b78ddf018e379436786d11bc21644310884681770dfc1b78197198e34046ef80c71bca1ff464180bb014e0cbc45186d1083a3782197c7fd018e107419785c90afe14741cb434786de37846f183ad068e18e21bfc4710ff908fe3fe847106de065c3fe8cc71bbe031c6f2848b0c4e0e94409837f1bc2177c36887d50b2a113c6bf867103ce26744bc891f0c6e08fc0fd830712750e961b781970ffa331c6808627018e320c05d80a7065e0dfe2c887d4865f0dbc6ef8de51bc21b444518671089d065e3fe80c706de0db41bf848d091637946e08ddf1a0215246f086d1032e1fac1d285650b920cba1d2c1570c660fc42c683b4865f25e43cd83a50a1a10ec19789711146187c04086e71261065e1b787fd018e1234245836d1b8211c41b78ddf1bca0db46e085491bc21b44313819b000a15dc40985df09d215f42ca844f1afe13143388979133a18dc0b3876f10b61ad43788681050e1e846d0801f032d13a631984e91dc915262c8846f108a18cc2a48ee486ff0dfc2bd86671ccd18e631c8ddc8ccf0dbc6f18ddf018e37943fe869309620eb424b8ddd0ab214e408f83470ccd1a4e3fe86930b22215a349c7fd108614622bdc36f19050dfe1bf857a87e311a41f8457b804a1ff4063836f06da37946e08ddf1bc637742bd84b1076a15941f788451ca6199e6f085c90ccd15ee2bd87fc8a330dbc6ee8de31bbe0db46e080c71bca394c6f086d10d12267433885c90a3214742ba457b86de37746f18ddf06da)) (q (ReplayFast.packedGroup 6 0xaac6bf80871bba06a41bf8575071e15fc2c8844d1bbe378406380211bca19c43688902810f0dbc1b888431bb501fe015807f06fe1bba03fc36f190601fc01583b51bba159421c8087018e00846ef80a90f6635fc0d488ff11ee17842f28903163e23c2043c08701530dbc1b883a4810f0dbc1b88b3d1bb501fe1b783711bb6118c03f808189622cf203fc36f06e2376c231802b071e15fc2c8858d089a122c28c407d80560f4a02cc61b0555010605d807d008100ae015836f06e201646ed40618b2a063a02cc0a900560dbc02c81991bc20184063802101e6377c6f286d10c5e00f458583870b920bcc4c68971082a10d429380ff13290166015836f00b2340406e80a90a22142c27184ed1bca045c6f0810b010e10dc6ef86710da225c4451808100fe24c434788ec82170dbc01581171bc203742768de50a2202a401083450892377c33882f30da210d421b8955132a240c08585ab1906204c6ee41178c5e195c05440dd81ba02a2079c059005610ac209405980560dbc1b880591bb502f62c1860d017a194206cc5110a2e112a02cc36f06da00ac6e0802b00b20dbc06e80d907de00ac4e88c83086603cc3178b0b07ee042e1b780c71bca00846ef8de10b921b4408540d98c5e2c2c06c808681bb037408b80c710e5045e2ae862f161600ac27b87eb089d042e4518955005a240a079c4370152037603080d980560bcc3f58345007902a60158e66810f074c59e84e30a450186015805990e6399a015c05900c203cc0e984df167a021c1ea802b015210dc06bc467070102a605080a90285025e1b681b2810f025c1b68cf90216016403080f307aa398c0e9862f010e25ac46d807d112610dc1c081ff01b222aa043c10b00b2018407983d51cc6074c59e862f16161ec404b836d01ba021c21b838108ca37346e48dc70b92035a085c05900c203cc1ea8e6303a618bc0158097124e24a4468810b00fe222421b838103fe0364454410b86da33e206ec08701022212015c21d005502be31784ac8057016405780f300561bb459e402b80c203cc01584df1d1900ae03080f307aa294404b836d19f202bc085868b00b20184079809706da33e41ea8a5102161f0c0578c7b1a7a037409888d70056229c25d8b3c81bb0db404b806119f203cc1ea80dd1a79042e057809706da31ec03080f307aa34f421b83e7025a330206ec131110902be057843300c203cc3e1805901e602bc25b8b3c815f016403080f3015e1f0c2338b3c815f0db404b805900c203cc3d88dcd07aa34f46018bff004a0dbc20a855d086a10dc2ee8cc11b8e045c085854d08021f7439880dd093e254444680af00ee01fc52888d681bb25fc44b80dd015d042e1b7836d021625341cf87bf1ce2101406ec07714a20372085c36f06da14b40d884010dae04743eb877b0216255415388bc822f0db44b5894b12de224c24f839f0f8e1cc4057807714a204c446d410b88321aa2079c09706bd03b6231838081bb225c4b5807f11c102f61858668812f016403080bd07aa0fa41f283eb012e11c41c084f30c6902f61f583711bd2332408b80bd07d60fa41f2836b01ba139c37a822d001e03cc085812703c2078c60485950f6e03b434683ab0692008a079c0cf097e086477240dd86e2352c05e84c51bd201841eb857701ba1a8c0d583fb0a7e051c2f7891f11da20742b8865b119603cc35b414786e21b4414b8dea81bb0dc43168dee817b3a34030c40d00c102c62b380d2812f11c4225406186da01846e383711b860f34215805917c6100c228844b1b9a372c31085171b9217240ab86d10972260c4ce86630cbe24fc33b899e80c30f34215805907ae0dc41f586f502fe37a4664809702a6379c0308d81047e321410086f506e2016421583cd07d605fc1eb8de91992054c6f38097016201846c0823f190a0eac0f380bd1b460684110830f11e213043c88046817b007c19a814680c305fc24d8595063e0d041b880611bd102c602c842b079a0fac37a817f06e2054c6f38097199237a424d83d701ba321411f8d81063e01860588371190a33241ff8d03017a029c030889b112e229444f852b064e197c37d867b091108fe1b881e70fb61dcc39c84610822340a06ec059079a0fac37a817f06e2054c6f3836b075628a46d180dd0b2a195206ec371199237a40028d810442079c19f8811119a037447c415384961bd2030c00906e2001405380890e761cd4030811783ca079c1608d80812f1bd4125805908560f341f586f502fe0dc404b8cc91bd20f5c00480051bce17cc0a98117047e36040f380850ee61ce420880611a06029c1a08c84847f01641e686f502fe0dc46f38153047e0d061d58654847f0dac00783cd047e02c4011423f86e2016421583cd07d61bd40bf8de702a6025c4d2823f0d1a352a08bc36b06e2066c19f8d81063e16a41d58c85034e368c4d2823f0bf217fc6a585890326045c35f8676867f0dac1b8833e82a701641e683eb0dea05fc04b8371199237a41eb836b0b2a0e342c88d811bd6054c19fc1a10352368c165ca291909054e0f38371001200142bb80850ee61dbc39c87470822018c2f78d0302321b6c368811102a6352a125c58d0752195204bc33f012e1c3211fc371190a332405e812d1a0505fe231844a82a70dbc1b683710262239447088dd0a4a127426a845d0f02) (ReplayFast.packedGroup 6 0x31c6a5862d1a9203fc690800504fa1f3c1428e2d050e01f400d8d490c5e04d61bb8d4f014e01444ec4133807a04b62ed8b3c824f355c6ae81a1065a1c9c4ee411d800a03fc13b8e2105120d9c6a641178342022a085c36718d9031e3168d4b1a9203fc0638d2081ff175c076c5d51ac5031e002829d0eea064412e866503ca001413b8e21158e2032061c85903b902c61ee870113f6129a053ccdd1c4a31a204cc4590036024a04bc453098a00f2049c31d05aa08c41e18b5681170a2402c407f8342016203ec19f00b10086002829d050a00843ba873f08a61dc41d9405d800a016414e82870eea0eec758405b844a09e423f80b080b300143a240418ea60264329403f800a0f84045403b8a2a13da017c5950da900ae00285d5051500860028a8a8013097438940078c4e113c0038402800b0dbc1b680051b8200ec238803b005600f401f8009061638d2004c03f000a0dbc01d8ddf0012016415782b1066200bc04b827108410026002803b167a18bc0108009008224c202cc00506de00ec59e8ddf007a14e4317802b05c6076427b80970aca08f40738eee807f00fc01d8b3d007a18bc002802104b21af449d804181ce0cba01fc03b007a2cf4317825d000a00ac01085550bb500ae01d80c710c5008614b800506de01046d0803f018e37946ef8021007637843688059120600ac238803a80570014015836f0f660e5c6bf858d0342377202cc5c90ce211a401e40418076189c32b800506de00fc0638de51bbe00ec31380091bc21b4423887cd03f2085c498403f807600ac02d403b8ffa001601f8041046e00ec015800506da0dc46e1825f03f608141e883d30a760764216857f04b100fe0028371007633240158059007e04cc0028371008200ac6f480970bee0f4201fc02b007d0166020803b0056024c1e8404183be00141b683711b8600ac020824d001200ec02c8889005600141b683711b8600ec0208cc9049a32140538e551a050166061843107a1010600283711bd200141b8803b19920db46e180090056010449680591b02079c48387c5085e0f42020c02b001224942f0807f126100ee2ee800506da0dc46e1802b007620dc6f7807d09ce13740ab8de900ba37ac2e480410da203b425b84b9072625544ce858d155a379c2fb85a7132903b6002837106da370c01d807d09ce37a401588371bde13740ab805d1bd61b4402085c907222ab47288569046a12c42ff857d0afe379c4ce867f0d1237b202ec59108ea3942020c00506e237a46f780091bd617243688930807700ac1e9800506da0dc46e1802b1caa14145568d811bd214ec02081750b2216344e68de7067e01742fb803b11ee23fc2f085e5120613e4478403b807606240e8405d800a0dc46818d4b0012050402e4041800a0db41b88dc3155a14ec02040bd8c4e1a6426f844e815310243b44099860a073a002c02b07a6135c1e8836d06d602a431080ed01fe371c00281e10d7a025a002c02b156e0db41e883d309ae02a407f8d3d0c4213141ff8009000a079404c858b0b261fdc6e2870b0fc236640b78e6519f1026601580a901321194043409981521884077802b07a6135c04c80bd167a00ac259808681ff1644237819502720e3a076c42f0bee077c54c87c4815300ac1e983d101fe10bc1c085f703be1f14054858d075203b41c740ff813207ac01583d309ae0f4407f80dd022d025e01580970216178c2f3895c821700ac085411780560db46e68dc71b921b4404b810b92ca17944ca40ff80560f4c26b83d10152037602d847102720e42054c09903d600241b68dcd1b8e3724368893103b22524052c62f0fed025e015891f048e243a03fc3d30d7a078a02dc471029a0e5a01fc05b1122220c02f888680130dbc1b6803f1b8200fc03f836d06e2370c317802b156e34f472a8cf907a20f4c3fb80e3010e0ffc26281ff0102011c0528009026201c439e8088810312dc040407f86e20db46e180991b9a00ac72a81fd18f601fc05481d317be038c04384b7097612e423280971b9204d42de8dc70da2065a054c07f06e20db459e8dc280ff00ac1b683711b862adc72a87f9010e00841b68c7b1a7a33e425884b3012e05042de813111ae221401688cc807f00ac03f803f015207f406e80bb07220e5c2be857f089e113426f84b10272055c21c860481bb00ac05483d1081200ac1e983d10a760e441cb858d076a158c10c40a9805607f4238847d0c5a0f441e981850aad02660158b10807f037403f802b007e02a404c83a707020f3c2bc8768813300ac2388390807f00ac01f83d301fe00ac126870f0c2e0106015822d072100fe07f802b1caa0dc4681824d07560e9c04c8591071637a46f5807d0e1e055c28984dd09b637bc3688903007e177c0a0804081330e9c07f802b1caa07f41cb8099079e10342164099813205d430440ff805639542be80f38a120e4a06ec02b049a01fc1b880dd0afa0e4c1cb84b7074e1fbc6f385a101e6368a06ec07f03fa066c535802b049a0dc406e8da31bce03ce0d0825f1b01037605480868177135c2bc40a988c61d22043c3d107a610241c0407f83fa0dbc1b88ddb00fe11c41b783711bb600ac4228de1049a37743d98391072e35fc1d583a70afa15fc6ef844f089a09540108de50ce229ac3688da10342240a03fc36f06e2376c0158c8300fe)))) (q (q (ReplayFast.packedGroup 6 0x16c06b859d0b2e04d42ce40d78c5e035c239830f03fe1c7a06bcd831ad206fc690805b1aee36240ec8d8705120c640908caf090617740e980d7167907a67128c7080b718bc6b4862d1b16360c02d80ed1b0e36140ec872703d231c44268287055e1f3416384c5047d07a60df81e880b7016c6c4862f0c5a362c6c384710f9a2cf42628d85090608fc1de812084db0a3c136437188e20efc05d861109be2ab41e8863509e61bd205ec38108ce02f20f4c62d015e17ac20e8233058e13140cc81cf0ec6196c0f4807119e233b42d98cea83d334ac0f486b686df0fac06e8aac86db014c0b6436b82de00a21b4c3df0a690d96069851b0199024e00c809286bf26bc43d41dd8e9a0772137c12304dd09b61368256812f0f7400c80bf012e1c021a9c3190fa10d261ee824482232794088426f852609ba1a3c7ff1986005c6bc40fb88da03ea1a2c28902410d06163823e867f0cfc62f801b18c10cfe009801519c90cd600b8cc4865f09744dc432d83e6046a193c2f302590c8e2ea85d71b2d0c7e2ea85d71c290c7636887aa8637038467f426f884a055413782d105510c3e31781350d8209e4395422f845e066207dc13501f500fe00c803e86170b443c34305869a0da215fc2bf08f5019e28f806681770fa405d42f9809a1e9217bc4d90f59040e09a810280cb0c34032415b8c52056a17ac0190e250bce31784ca8157014405542d5899e0ab604e880b05590b0e161860c859f0bc440582ee8583389464242b1990601ec6e0400983ce0f84004412f825e273a155c1a11be10a9e16384c504690a8e00d8dc285430eb41d88dea853f1a94363429d83de055214ac053028d021610c8084851707f44de400980120802142c053009e20ba022c1e7008a1cba141cad5154e0e6422984c284c31fb40fc425f803a21020dec453088206f2125c233019108660ca87728013002410c417587d62ab41e9858d02ea0e4a114c2290afa1c0c7288aad0226103a114c57d0e060fac28441d784c2060a0bfcab9036504ee2cf8d5281ff005c013c1950eb50086014859f0052009c01085a11a7100866a4802902d605fc69080270042160c2be813a804300842eb85a11a7500860d985830afa34bc07f839b0352154c01040ff8b0a075a013c0290b0615f4013817f1a4205ac6a480ff0342065c710835313ba351209dc5a10275075e5148c6882ff058c6a6416f8b4234ba010c0211aa1058e2cc80288277009c69640fb8206047c05683051c6900a631680fb0052352435380791a423554634813b19b9050e0eb81928277175c028810a82732f6c2a3410b8026051a07dc0fb0052352469e862d1aaa353c1ed807919ba014429a40fb9a9634f407d80291a92189c690801b06ee353c1348051156a337207dcd4b1a7a042c31580291a92277c0b78d211a7a006c07d413584f204ea085c10b1a4104ce31082688217352409984530aa2353a07dcd4f19ba01441344029805234ba076c3730b2203ea063c017000500a601480c71a92050c07f8197036638843b58d4d1a420684552818303fa0a1c07682288077189c23887cd089a18c4246803a81db0974572816280f700743864029818e00a402ec62901cd00a603d825f026a10fc0638d4900ba347c0148d471a86175c0e78e47032e38843148367150e0a1c24186850de208f4163825a80bb031c03d813504be352402e80ed0506175c12540ed887e3524695815d027234a202ec07b018e18a412f8d491a42006c07685d700fa065c0cc8e2104f208a47708287051e0a5402e82d30216068467082d1016903b66b081a1003603b402e407b9a7a097c09a807b018d02ae2eb814680f705fc00d8d4901fe02ac03d84cd05fa3542055c0ff00361a4471688190156353a141c01b00f7358c03d8d6482ff10fc6a48d2b02ba175c69383230362066400087470f7605fa09acd3d026a352a13ec4fd0e221b840aa413584be031c6908d4901fe189c00d819900fa1eec3e7813484ef0c6c382426980161e72130c1950efd097e0a180c684ab065c46281b2849706cc3b58d4d0342192402c825d0dc90016002832c821b001408641cd800a0732123c005100504860028120847f001434e423d800a12f207bc00501ed000e0028002846b00141304083800a020a118c00505f1089600287788443001417b4219800a0bd2047c005011d080600282a283f3001415041dd800a0a7a0ecc0050539073e002828a8367001414241b1800a0a0a0ccc00504f9065e0028276832b0014134400b800a002a0bfc5d500f602ac694407b800a175422c807b10d1051e00282ce8287189434d411d800a1e7a063cd2f018e354a02dc18900b5031e3168d211a92031c08e405b8c46164423f805b044a09e423c827f0d3d049e0a38812818f031c0938d210c5a352407f81431aaa0c5c229881318d1050e00283a104ed049e0028d21018e18b40a18d49024e04b63178471025a1f320a1c0050b1a35240bf85d703120d1c6ad832d05160a14393876110323564368814318d60eb4409824d08a60f5c31d85e90d0e182c2e341898c46039a0bfc58d0daa35720a9c00506c901f6002829d0eea067c009807d1536059a0a6c0050b85050e0cf89dc818f34f46a9862d0286031a0a3c453062d050e0028d491aaa175c1458e470283121c54341398bae0bf2063cd531a5e) (q (ReplayFast.packedGroup 6 0xda20ddc5d3063906b61bc835e834b0e2c187415d8c520c2a0a8c1c9044504e63c18174803b00740ee40f78c3a09b2033c43700cd01e603c801e81eb17ac05784c506f901460288ce681230f5c37583d280a302446c0801f1ad2014409c8d8b0c4602b413c82c70996348414b8d7701ea13f46578019074103d602782c706160b2c6c440518c5a0142044c0891421037e2eb84cd062e0ab4229827d04d61e2c069405181ea362c2eb84cd1b0e01441dc809101ee3614015823f0cb6076416381430e4e2e340fe80551c3209ac06f40f7899a32bc1328d8481eb03d46c38d8b1aee361436884590ba603dc0ec81cf0fce1c9c3b08b251376348412e81850e421c6a01fc5d3007d03d607a8d7e828706140f1815d06f903d600f805b02ea32bc0248175195e16344cc8d8b028600446388d85075a174c0a280f48287362c0ca80f71b0904e617280ac825f03cc3698ee48213007c171818515ea086c60484a906aa0a6c12940df850e094a048c16b021204bc3138d8b012211c436a87cd089a080c29c84831b0a348427b80f7026214543a780de825f0c9c048c0910213007c3168d8b0772016c31785eb015e131416385a506ee16646c28589047e2082048c16b1b1635fc6bb862f1b0a0f6c12284cb1a4102260ad827c805b04c474b8234803f00b400f8d8104120222039c5eb054e02ba016c209005a007c673402d887e0e9c00f802d1aee18b46c58213028a0f041db8d20805b007c673801f1b020edc1b985a1005a163474f801f028a1254039837f02ba057c098875114ed01ce1b985a1005a163474f8150805b1a9c3168495003e05142d0809106fe05740af813114ee04fc1a6834f0526042200fc209003e0bcc0168073003d022632583b700e701cc3258088821b1d741b84109843e050a044c5a10c5e085c08485db01122cf2084c1d30e5a0bf2044c493011102ae00b82348113143c0d684f680e71684071808905fd00b60b5801f805a007c0558d0f00e618b468c801b000a0bac1db8cde815700b4039801b0c5a04240558dee821300b400f8dda805b08240168d0b00e6007c084801b02fa0edc1b58053099e13ea084c02d003e3402016c109005a01cc00f801b041201440fc87cb02fa0edc402836a821300b400f82091bc500b6039801f003605f41db836b009e00b427d83f312d100b6243817d050e0a4c146823106d60b8c0c2812f0416014402481550e32331a00fc01f1a0601cc00f802c8113085c0f1864f02120a34128815502720ec2016c5a10036042410b83b717aa193c0f181bb1a9607941638c85009e04c411a810d054a13143b98e8f1d1a0f4c54183ff07ae02240168238803f18b4039801f1a1a168400d8109042e08241db8bd50c9e342c66e81e5090e134474584fb0fbe012c3b58ca1150613f40cd86c302a9007e31680730412006c00f8e03076e09046a9401f80360eec2d083750212085c1d283b717aa193c00f81e518d208641c684fd02aa0a340c981a5033607046a8863f0ead086600d8311043235444f58d4c8483088412089e7058e02b46ff43bb890e013c118839506220a1c26886c11c010ede10b81848123192c0a8407380e602441d3838e8597121c3f1409184120dcc00982cb01220dcc00982170c9606140ed8a29191a320c64785d705f502461b98013002e18b40488a2918a901ce0398cf90412340c3258d0d1a16085c0c28cdd090e3a2c72381511a02175c0e740738c5a0edc6e1820900e60e9400f8c851bce05445ea8ddb03ca014410c43b7841218b41db8dcb1b9a121c10b8185078234f205ecddf028237ea039c5a1042e039c32781e305b6094403980bc876f085c0c2817d03c60b1c0a881db046a0daa0a8c21703c60b6c5ea864f012207ec5ed81510d6626aa1dac2c704a50c8e77789aa82430c8c09041a387d6177455683d31612103428a81a309e90ece1b68198817b14a40aa4007817a001a1d8c3751d490ea62e98dde874f007c1d2c21717aa20c44e5857303c50e8602781f90ebe13441ad81bd072902461f58091156e0dc2048c37507d62ab4514861306ea0fac5568a29012227321cfc5d3191106a60d4839b033207640d987bb0eea1cfc2d7439d87ba371a1c9c01b002e33021c7c01b002631ea1c6c049009e32a2187c30f18e5002600b8008866b006c19a421984321f6a1c5c0170026315a16ac05305a90e1e02982ac86ff1684014413d827a13c20eec0b3008504be24381dd025e13ea1adc2210a0d032e31782e306b615540658e4d09c61fc21bdc18518122bd21a2c62309950c962e086c8861f0044658412b8096002a048c3d3012214ec09584f485fb00f45fc81d2834b09cc758408d8e2a023472641a386ea0fac3098aac80b7016c31689e2824336442e98d8e81db0a1c38d40d78c5e07fc233826b01a5016e6c18bcf1afe2f4c6b4862d1b16016c6c080d70cba1a440cc81cf03b21d043f3865b0e4e04840768d7705fa361c05686c11b0a0b1c14386b70d721b640c184471c3206940d1852f064a3b4a076c59f0c5203b46c38d850da2111c35b86b509060b1c3788ee10cfe0974343863c824318b46c584d10e3a348206bcd6900b636046c18d8901ae35dc0e781d91c8e1c9c51b845308b2361c05686c106520a1c4268c7104fe0a6a06bcd891b02360c06b82971b0d035e243834480b7) (ReplayFast.packedGroup 6 0x4062eb810082bb38b43bb818082b320dc3d184ef05d201d42ff832482a7137c4e4415187be0e7205fc1d9028e0c640268d488123024405f414f9dc6094a07cc6d10ba603e40d9414b872e3b941d586f4824f174c6e340d187a2053c21a8606817305f40a580b90afe0d6413a825904ae071409381508173052c06880b882a30b6c0ae829a829709d40a08359027a15fc12c825705a2046c15a80d8827b09d40a08359050204f406c41419cb607cc388857f0b1e05cc58681df04ae0acc0fb8e7481b3036408d413d84f60afc0bc412d9c06174c6fd412786aa03a419681c6821b01540864121850a0be46a4410d8412077a07fc44306c903ce00c801518a903664d38ea2818f270468240ab850202e417086ff015502f600c82f5040102e614081af182a0552049c459012502ae14f86cc811307242c7832b02a20b7434a8176800318b4000405d80aa1822022c231043d00ee05d836e800300042388373007a1b543178b3d040614e401d8e250c62145409e84f680770004238803d167a14e436a8203021a04b427b803b0a2a1444067839100721c32015c49701b100060b1829700020dcc09e800100560fac55683d3139a02240d1402b808a00ac0908def1bce37a466485d3002e0952022c121000200ac0ba858d01e60f5c02e8c851bd2340c0228cc880bb00040be805c80570a5c01540898a7602242b280b909ea049413340898a761d2c1168b05072200e4067402b800204841b9817d017a08cc02e812f024e022405580ff09a200ac2e98df11bf2131c6fd402b833207640d8809d0eea1c9c42d80c70eca2a9400b81fd0056333a063cccb018e3412097c23307d62ab41e985dd01e61d2c2068b05045a09f4084c26b01a902ae17189d30211022638e80890c52056c2cf84ad058e0b4402a87850c061bc407f84d1047a174c29980ab199903fe6a68cdd01fe32a2093cdf71c0234340d0819d1c061c740448cd301ff0e3407f405d846616342cc83ad049a017409c812f07ca103402b8e8d0a7a182410d80df03960a6c02a82d102b1037e2e68429008d02f60008085939a05f402cc0c90045000614b80011bb6048404281a100b200041b980df1c4a3784680819d1bc6022438e8cc7071a352400b80bc81bf02140908059024e00040be81d101be057c6a484d102823b046f082c7047e377a0a0c0df1a9213440d08373028202240f58aa30296004c64886d11925052e05e875b009e03f46894141834a0a1405e40df83421c741118c93033a325205ec4d1034206540fc800b072a07343b9877f0ebe1fa412e8165154a2c9414581bc810b049c0008ddc80b3000470480010242049c70281a100b20dcc044871d19ae352400b8e070096021202cc19d1c15000614b8127024200041b98de71bde06842eb81d900b21c9c0a08d4b017a33240a18de8817b02241448dec8057077c0f181e5058e14c420340018056049c09081530296000405e8ccf038237e205ec4cd01be06842eb81990fce1a443a080bd099a175c0e0820b0da20cbc66841418a6e061206fcdf103ba332a000c5d703b21c9c0cc87e70d221dac0a085d10002037a0a0c1411be9052e1b98e25011218a40ad859f0e3a00a417c84cd0bae0de41228317033207640e782cd07ae140c20b87630fce1c9c32d874b02963a2c3508483093a14b4341867f050e1bc44fb87071dae1b441b38df082a7049c09081531bee380c2638e0082a70dcc044871d1aaa133c6fe81dd19a500ae0938121005605f40e881530312175c0cc819f0fce000400b80df150e121c62d419f899a175c0cc831708a6067c265836d18d1067e0cc87cf0b0615fc7728387072e00a41eb8433030a0b8c1e28c1d067629120c4cc9b192e131c64e41538242004c093819f0bae1334111823500a60bbc167815303f20e542bf825d0ebe062412c42358052160c03e419f8026067c111815f1aaa014c26782ef02a60534229825d0baa0c7c0698e0f1c261a241908aa080570dcc044815b0b3e284438e8029099e08d401584530472175c0298629048a06641eb87e707222a1c2a284830d060a1c0ca807f002e316211ccc9903ba3172015c4cf088a391c18b802b193108d626780530026054c17781f9072a09743af8ee103130b1c0de416784ba034a093c189024e376c093812102ce093440982a107ae114c6f785d70b1a0dcc5088ded1bd20a2401586d1011e01643b081610c81059e09381211bd63214009819f1bde175c00282470eea07f40b3818504ba076c1058de8824f0484093821f024e08c62eb85d51bf9088e0c282e303fa07840f28834843f0ea46f2412786e61634508814d039e391c0938c831026114c51b8de2824f049c64781411919049e409812708a628dc70142198b3a342a0bdc27502f504866c28163024105ee272825882c71654140827502f607b41ac8ef71cb60afc0aa82db0dbe094a0a1c3df048904860288373024204f671280c882430a5c0908143027a362c0e78e470362216c3a38d831afe2f3c6c384cd0da2050404e823f088e1ad41ec845708aa121413b414380a204846c98d95043a06c442d8142827b35fc6c58d87099a16340908051047e077418b8387058e32bc22981631c9a157c3fa813c84270154303420b80b208fc14383b48413078c0f682df02a90776026826483a7013c16541c1809a))) (q (q (ReplayFast.packedGroup 6 0xcc05c812f004e174c0b78de9017201442e98dc71bf604e4155808a806b05bc3168532806705bc3168533017213f401385d3025e00cc3118345095a0b1c16d82731bd20e846a74033810602e431683790222125400284fd02de014403380ef00660f4c74683ed015200d407580cd040a09ac1278388806b0f5c03581df03c22c340fe82d104a2093c0aa80e9044e0b14141819b02b900ce002806701de020c316837909fa00cc28a8125034613d4035855b03c22c3424082d1049e183c0aa40338c5a02e40418379022205bc013812f00a200cc01a80e505c601240c240358ba637a42e9803508a6116406a8e111c1a097415c40358ba60d6c32387651abd00ce002806701de020c4e68039079a01bc01880350066172c2fb817503c500e605c800501de020c4e6862d06f2044427e816f00a20f444e283d700d201b40f281f500ba072c06f8399075e00e454b848102cd01760aa8c4d00b901a61e88083139a00c403481e102eb093c066406786f202e400280830c5a080c13e85970f16072c0ba83d11d1a27140d5853d0ab6180424085b7008e019c067417586f202e42cb8083139a10340ba83af006a0d84054806f0a2a0f4a0bac3790172165c041827d03961e2c2bf804704d6095c15b83a30bee077c093c065019904460028375142218a438e827d01ee0a3c2cb86970396067a040c62f01c602040ff804681070e7c0134073800231ea013c16f02fa009c74840498d1e043a013c0b902de01443168d0d0002373400d80271bde06fc0398d54804f02e40b780510c5a00046e6801b1a1a10fc002802713ce191c70084530c4609e4307800904fa03ba013c0830442380c38e8d5480130024316802719a50026088816f0c5a049c0288009009214ca088c0270c5a37f2013c5d3199a174c088800502de04bc093837500a205d46a7804b004e002c6f48df113ce27ac6fc417581ca06141bd868f179504460a985d3000204bc0b7862d0222353c039853282230f542758ab708120442093c001024e05ea097c1750ba605bc028801b0c5a01e400b812f02f718b40008dcc825f367c65f812f18f105d60b78051002e006c03c817518ee32e40978d9a82eb05bc028801b0002371a0b7c62d049601120a5c1df0316078209dc099036a07cc7194099884a0262068c9c701a1044e6d381e7196d02f60f280bc813302641a840ab856a046a04cc2d90ad900fe316801b002600046404005800a00042d08da7007e174c3168dac807f02ac2d08da7000a02641148cb703ce005c01f85991b4a06640ec87750fb631d408983571a5d044e2be811301ca08b40a540998b4200fc002857d1b4e368404c85d505a902ae05585a11ad1045e69b8d35011e34ea072c40d09ce3a32055c0050b0605ea01fc5a11b460004002c0e5000a02ac01f859f017235ec3168dd91bae37542e9811681cb00142cf8dcb000a039408fc62d1b99039600280e51a7a13446e385d305f503962c184ca807f00142cc8dc4800b16640028de70156001401f811f01c904b60018d02823f18b46f78765035e0762072c005015602e46c0403f8172006c6c04005800a02ac05c859f0b3216140b28d891bea18b43b2812d03b1001631680ab017216142cc803f027603946c180511b1635fc7608e25099a00142eb82c718e21c9c0cb823d034e0e6c42687430cc216c2072c0b90b0a05942cc858301ca047c6fb85d7099606641b68d4c823f02e42c281650342160c26586c1050e01fc0c185d70efe0db46aa40e58b32160c6ee81a109961b046a4828701ca047c0f2804f0e5234020b2c01b02c904ee01f80ab049602e4028801b0b32160c09d816f050e1b020b7c01b0eca1ef42cf85990de6039412e81e503be17f41e883d7070a114c161413b9a0a37dc25684cb04f20b1c1d08d4c818f092c02840ab815616846cc80c719e6092c6d0813b0131031e06380aa82770c4c6d340c78b42167c6d58583013218b42568dad058e074a04cc583027500fe04c803f015716846d1403f8b4202646cc803f1b5a16846d484590b3e36ac2cc8da50b0a160c0558d6900361ab463a84cb1c4a34bc679804f062102ae2d08da90b3e36ac2cc8da50b0615f40558c7509922684115403f8b4202646cc8da908b215f40638d69031e32dc01f8da6818f160c00d80c70277132c0b740c788b2168418b8da102ea0d6c67940998b3e166405c80991b8635dc6e28dcb098e3722045c4870106022c33687e90d5e111a04cc0990b3202e46f9859f1b0e18b470081a11bfe022c2e98df88133031c0de81c10342006c2cf8099038a11642cf85830afa06746f184cb02760d6c0ba8218838b0684316819d1c05070622c80b90b3e01446c4843d17f631c20dec0c70b3e02e46c0862d1bde37b4144807f035f174c6f440c7818e16646f340c78b3e166405c8d8308b2160c316801b1bee37d4063807d0ba637c2063c585018e28dc04187e881a3077c303824301a106961a084ac834717ec1e9419f8d061a0439986dd0be612641d141959952000c66e418189fa06020c4c6290b3a12b416886e10b3e056c00384090c3106063948ec103ea16ea0bbc28f04ae0af4341417588b21c5a0b2c051002a07a208fc1d715360732081c0ad04f2040c239811f0d5603520b1c26b02a905263c58154826b0ddc2398279026a1c7c71285670291) (ReplayFast.packedGroup 6 0xc2405a81df161a020406b823a816b097403481e5008a3662043c087006d027601b805501d6021e0a98361010d0156064803700d23a1a01bc03700d2368a01bc0690c5a36b402a80410fce021404e82d105b60b8c01b80c7087e0dd401784591b5234bc7458723026e03dc00d8da5044233cc05a8da701c631d204ec055095a188c6d48459006e00bc06340559b3218b46d68037018e10fc14b8da900aa027416382e305b60b4469a80bb194e079c11f8501022d02ee316843f155a0fac27e85dd081a0f4c0d18155045a1454084409d8c5a12b40f081e30afe08dc04e81fb00da03ba04ec34b06aa0c1c0a740558c5a36b426880f1052e36a401b80c7087e027416382d101d202ec1f584fd04fa068c02a826b0d9502ee31680bb1b5903a60788dad01de02ee042823f01d232e204ec62d1b5a13440788037087e12b40f081e30afe08dc07781fb013a0c1c1868b14806f18b41ac8036811702ec1df84710eba137c31a84f30dea022a07ac35100f1012605c804881df39441f584ab034503b600d80b281d3005c09540df9b0202e46d1408985a60102027c04f004900de6d68099006e07b40f88275139a046c02a89d7027901563708148806f34bc6d380df1b4202640ef820f006e19f402a82750f2900de0f081df01120d54102830302e607544e680370199037e04c8143196d002e00587d10201036e04c8d6901b6037c679862f01d2081427e85bf04b60b6c0b140e99b5205ac6d6862f04b215541638d2f09a600b43688da681bf007406f8c7481b7014c065c06d1a5d02566d0808d809a0092036c06d024a0b8c176808d1c9a14fc0f189cd012a1a3a046c12505ce0b8c1768e4d0a7e13c428785110dc62b143e082bb04e207bc0aa8305030901b6317812501b60ddc007808d019500c6094835500621934751403182520d541a5800d001e09c4066803100da0c040a7408d85321554171826b053a0232048c15503de052a004c009012102fe00480be81cf002416a402d801200b2072c0090765038e00481a8812f002404b40e18012176206fc009021501f6004807c81bb002438040d1801227e2062c00910d9030e0048224816f002432240b380120bc204ec009013902c600481ce815700240d840a980120f22051c0090d6d027e0048262813713344138100813309d40a0408b81ba0f42042c00903b101ae6a480438096009200ece25001b16040c7800d00ce00740218085016601ac04f8587041a062c12c408586ea1614014805118820ddc316837503b6057c1b9813f11ce04c467c800906ea04c42ec8d00808700742c3825b0fa6095c00682db02aa02dc0f7806d03be03140e1401d84d60d741ba858500ce00a41bb800d0b0e095c12c82b50566007402180510c5a057c093808512d224dc47e8161122502161bb837510ea0ddc1b982a30049020e004829480ff0f6c6d3401d80fe0ad4159801c80ff0ca4581815506020fd2035c00d00d501be004831480d70cc4199809a80cf161c265405d8ce600d202cc009045d011e00481b2808300240cc403d8b36162c056827913c20102017c0090b890086004814c803f00bc317862d06ee016400f8cf30172014402e83b900ce01ac0108053007a039c4ed811d19fd00f602e83b9005e016400f8cf3017201ac0108067008e342412284d307ae08fc12682c7007a0aa2035c067005e016400f8cf3008e34243178555000200f2033c00900ba011c0178059003e33cc05c80510c5e0ddc03380b11066276a033c62f005e039c67e405d9a020174013805880bb00bc02c801f19e602e4023862f06ee01744ed80e701c233ea02ec05d00b200bc573801f19e602e40238d090c5e0ddc4ed85eb01c213140d28cfc80bb00bc02c801f19e602e431680470c5e0ddc68a80e713b60c6c013401f867a007a02cc05d00b233ca02ec02f0c5e0e0c00f40598012011c68480b900a200bc317837700fa06cc0d88e2d0f96216c02c8c6301ce276c2658c65067e3184070812113b101663168c6701ea3192023c02f0c5e0ddc54c402f808e00bc0008cf2805f007c0178047808e33cc00f8211008e33cc137801e808f03ec02382871a0a002405c807f00a1011e684817d0322097401e8009017201440d9876b1a0a192467e403d84ba00f43168d0c808b00240bf403d99e633e400480f908a600f4262823f058e0abc14381b303b21c9c3b580b900a219940f280c2806b06dc0bc40258012051a001c00319810026022803502b200940048079027600d2012c00900f200942be8035013206d41aa821700ba2f52012c00900f200d47538098801301144e680450012009402c403580ce011401a804680d301e45ea803902461582033c04500120094042405d832605c405540458c5a011202bce1904ba03b2024c001068d00160108005005100e603c8bd5042e078c19c85a1138e0d0a004c62d008a00e4004862d008f36b42e98da6807318b401ac079084a2f5410b803503c615742068339064500d603c85a117aa085c0f1833901a231342b082150cd5009e2f584df015e0b4407180350ad610240438249086e10d4023818901d200e2004c0b9004e002201cca0b042500d62f5805701020e02013c027006717742f58381015e0b4427e82db01ae0552013c375010602e43168005004e2844314811104fa028c0bb4027806a)) (q (ReplayFast.packedGroup 6 0x3403b801d00da002422c80170032002c3b289c1003e00f464540198c5a0ee405c817d00b6362c6c38e8b007a051200bc375000e02e4690800b014d003600380b900a2000c1ba81650c5a005c017845308b200346aa80c31a19003600380b900a2002c042817d0eca00346a68d5118d200f405686c104fe0b6c14d400d80821f9c0618e8b1a123414243803d1a1500160018007017200140068caf003600641ba8017001632a462a80c31c4a328200cc003000a003400380b9195e006c66380190112328200cc00d198e001c31680b9195e002c0118c54801b003400bc017000e2bd40c281e503fa0214022872700ad005e00380b90e3a0d140c28d891b0e07f42da400d801e003431681db003202ac3e580d100d5003600380b906ea00340288d211c4a012c02c8c70801b0064005800d0082010c0ca400d86ea38940218c68800b003c001800701721f246648005001e376c003817d01be010400580130259001600780071992000c05c87c9001e01341ee83b9000e18b46f780b9069202ac06e80050e6e1314176811913d2018a001c00f1b86001c08f80b91aee02ac020875f0fce00346e08375001631ec7128cf9000601b469e84d1088e01c424382c71b9618a42564003817235dc1c98002801b001c05c8d77001a34f40368393011a3302006c00f00a6370c003811f099a300c5ff80b91aee00940558041048a0c5c2358c7b0ebe1f9c28184170f4e12742968ed70e4a39f43b380270592020c00680171c4a2b740828cf8804f02143ba80ab10b61d7c2d9810701462fa41f1805f013e05a2012c0070172002c6bb401f8496007c158801f004a009c03d811f198213340a880dc804f007c0394025803a01ca00fc24b003e007464180b900de008200fc24b003e320c62a862d009a0f7429a8c8e803f092c00f80250c5a008e007802303b602ac3e580d119520c4c66640258092008c02080fd1a91008e0338e24803f092c6468e2500f6161c2c2801d0172007c6e88d7d09960cd40728028803f00742c3801f19aa012426580be803f161c2c280b900de132c0144013801e0dd4160400d872600341c7400f800e02e401383b9001e014c1798004801f0094016801b004e0ee400380b906ee003c712802b01621d5400f8393023e01b400284d3014a01c2007c0070002009c003802d007e02e41dc82f700da0014269817d06ee003c011801b00263b041638c7d047e04d463f402d800e02e4028862f043a3b0439484cb005a001c05c8027195e025c0008d76805b06040ad80d704d612940c882b5019a0194050840b040d00ae0008006804f18bc2658027000e02e46bf80011b82006c317807d19060ddc712801f009e0012013c02d0c5e132c00380b9000200ac00f8085001600cc0138393044231a2016c0af058e17ac26280070c5a02e40288d8b026a361c11f8d84804301b4002401185a20b6c048400b8042001e0058099000e002c01680110b2606342904011800e002c016868d002200c401680370016001c0dc803503e2085c086803917720d3433585470aba1f1201bc00b0076165401b403b800e1a340054037800e168c00581b9084a15fc01a81f10522108c07f80d2806b002c0038173036a0b5a016c007001600c401a8355036a3a9c08d857d005900d6018800b000e00dc2be8281006a036201bc00b000e1ee400380311d46036418180f4806309d4005402d856a0bfa008c00b000e18bc13a805d0c85002e03c8007800e36840088d9900fe001c6d0802d1a5e00dc6d180111b32002c0188cb7109e03b46b440319b460d4c05b402d805a00446cc806d196e001c6d083dd009a00c46b4804702260bd2018c02d002236640038da100da32dc1ee804d001602f43c4402d84f2002a008c2970017001c6d0802d196e002c1ef8da68017001c6d080371b4636a40168cb7012636640058011002e31d46b48595182a0a0408680e71a5d002e0038da1006e368c00580b31a5d002e0038da1005a32dc01d8453009a002c57082e900ea00c408780cf01aa0cdc3c7400b800e368401b8da3005a32dc026800b1b5900ee0038da1005a32dc02680371b4600ec04d8dac807700dc6d180071b420314697802d196e013457082e90062045426284451d3202a2018c1e502320982016cda9006e368c003802d1b32032c3d78da0805b00dc6d18da9000e36841b98da700c235a43168dad099a1b440368d2f02be020c0098c751c4a33cc0188131005a173c1638a7d0182078a01bc0071b4200ec20e803701b632da01bc03b000e368401b8011002e31d46b485950fb22d041408c151b5a0f5c122810d1a5d00ee6cc8055196e00640038da1007602246794055800e368407d80da807736640038da10076013402980cb196d00ee3948ec10602369c31681871b5a001c6d083db06ee00ec0b28d6903ca01546d486210f3a1dd4332825d13a211cc63a86590eb2205a02ac1bb103e1eec3e7862f13b100ee39481e506ee001c6d08e2503e603cc0d68da7196e013401d8dad0c5609a201dc0071b42013404781331b5100de00380948057032400e825e804f097c0134007800e131401b803b00d20d8c6d680af020600aa003c3d3006e00ec0458b7907fa054c2b1800680570b1c6d4823f1b4d001e003802b02ad00ee04e8037013201544e880510076021c23380cf01a6) (ReplayFast.packedGroup 3 0x70002003c0048003000a37b2001c00f0012000c003817d01be00346ed801b010a002c39380131a06088440689ed1a95001600780090006001c0be80df0036001438e86291a9612b40ad8011009e340a006c00f0006001c0be800901be006c00280410016321400e82d31a0500260028003000e02e40048041001a006c00a8021078e05b40298d00802b00240028007017200840038003000a0024006800b0006001c0028009001a00740708c82801b010405c80511afe0074638801500da0db46904009800e02e4001837502ca001402080850fce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27358 : (runProg 6 (evenMask 217) (s27358,get4 s27358 0) p27358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h35 h50 h51 h57 h66 h69 h73 h74 h75 h85 h89 h99 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27358 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5083,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R Z1998 u35 35) u55 55),(R (R Z6534 u35 35) u99 99),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7795 u35 35) u99 99),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z310,Z3954,Z310,Z310⟩,⟨(R u74 Z1350 74),Z5309,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2183,Z6847,Z2183,Z2183⟩,Z3047⟩,⟨⟨Z638,Z4303,Z638,Z638⟩,⟨(R u96 Z1547 96),Z5745,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),(R (R Z7137 u35 35) u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3260⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4685,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1735 u50 50),Z6110,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2509 113),(R (R Z7532 u35 35) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1193 119),Z5146,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2044 48),(R (R (R Z6584 u35 35) u99 99) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z350 u69 69),Z4041,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1418 32),Z5409,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),(R (R Z6892 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3104⟩,⟨⟨Z695,Z4367,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5849,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z7402 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3325⟩,⟨⟨Z993,Z4732,Z993,Z993⟩,⟨(R Z1843 u35 35),Z6158,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7597 u35 35) u99 99),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3589⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R u96 Z1241 96),Z5205,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z6664,Z2084,Z2084⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5558,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R (R Z6992 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3147⟩,⟨⟨(R Z772 u75 75),Z4512,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1629 32),Z5956,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),Z7446,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨Z1024,Z4878,Z1024,Z1024⟩,⟨Z1881,Z6344,Z1881,Z1881⟩,⟨Z2672,(R (R Z7733 u35 35) u99 99),Z2672,Z2672⟩,Z3654⟩⟩,⟨⟨⟨Z270,Z3872,Z270,Z270⟩,⟨(R Z1329 u25 25),Z5262,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2162 u10 10),Z6738,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3006⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4231,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u85 Z1507 85),Z5694,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2333,Z7076,Z2333,Z2333⟩,Z3181⟩,⟨⟨Z894,Z4611,Z894,Z894⟩,⟨(R u96 Z1654 96),Z6042,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z7478,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3446⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1943,Z6390,Z1943,Z1943⟩,⟨Z2748,(R (R Z7773 u35 35) u99 99),Z2748,Z2748⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3769,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5116,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2006 119),Z6546,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7816,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3995,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u11 Z1380 11),Z5359,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R Z2210 u35 35),(R (R (R Z6851 u35 35) u99 99) u118 118),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3054⟩,⟨⟨(R Z644 u9 9),Z4317,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1557 96),Z5760,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R (R Z7142 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z968,Z4697,Z968,Z968⟩,⟨Z1750,Z6119,Z1750,Z1750⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7537 u35 35) u99 99),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3515⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,⟨(R u32 Z1210 32),Z5164,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R (R Z6596 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z356,Z4067,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5417,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z6937 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3109⟩,⟨⟨(R u74 Z714 74),Z4399,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1599 96),Z5857,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),Z7408,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3331⟩,⟨⟨Z1005,Z4773,Z1005,Z1005⟩,⟨Z1858,Z6294,Z1858,Z1858⟩,⟨Z2646,(R (R Z7602 u35 35) u99 99),Z2646,Z2646⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1247 96),Z5230,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z6682 u118 118),Z2110,Z2110⟩,Z2985⟩,⟨⟨(R u74 Z501 74),Z4181,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨Z2305,(R (R Z7002 u35 35) u99 99),Z2305,Z2305⟩,(R Z3155 u117 117)⟩,⟨⟨Z777,Z4547,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5974,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R (R Z7453 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3399⟩,⟨⟨Z1030,Z4910,Z1030,Z1030⟩,⟨Z1896,Z6351,Z1896,Z1896⟩,⟨Z2676,(R (R Z7738 u35 35) u99 99),Z2676,Z2676⟩,Z3661⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R u89 Z1335 89),Z5266,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2167,(R (R Z6784 u35 35) u99 99),Z2167,Z2167⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 Z605 74),Z4241,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1512 85),Z5704,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2338,Z7088,Z2338,Z2338⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z908 u50 50),Z4620,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1658 96),Z6051,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R (R Z7492 u35 35) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3456⟩,⟨⟨(R Z1116 u21 21),Z5062,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1955,Z6410,Z1955,Z1955⟩,⟨(R Z2755 u50 50),(R (R (R Z7777 u35 35) u99 99) u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 Z1181 119),Z5133,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2019 119),Z6566,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2864 u55 55),(R Z7846 u118 118),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z333,Z4015,Z333,Z333⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6858 u118 118),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3077⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4349,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5787,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z7149,(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z983 u81 81),Z4711,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1760 u66 66),(R (R Z6136 u35 35) u99 99),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2556 113),Z7545,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3539⟩⟩,⟨⟨⟨Z172,Z3842,Z172,Z172⟩,⟨(R u32 Z1218 32),Z5183,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6604,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2946⟩,⟨⟨Z379,Z4123,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5480,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6951,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3120⟩,⟨⟨(R u11 Z735 11),Z4415,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1603 96),Z5865,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z7415,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3339⟩,⟨⟨Z1014,Z4797,Z1014,Z1014⟩,⟨(R Z1865 u99 99),(R (R Z6316 u35 35) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7607 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3863,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1293 89),Z5252,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2135 u73 73),Z6717,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z2993⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4199,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5649,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2314,(R (R Z7007 u35 35) u99 99),Z2314,Z2314⟩,Z3163⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4575,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z6002,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R Z7458 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3430⟩,⟨⟨Z1038,Z5001,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6366 u35 35) u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2680,Z7746,Z2680,Z2680⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3880,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5284,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u74 Z2171 74),(R (R Z6797 u35 35) u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3032⟩,⟨⟨Z618,Z4255,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5712,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,Z7094,Z2342,Z2342⟩,Z3211⟩,⟨⟨Z927,Z4643,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6068 u35 35) u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2484 112),Z7498,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3493⟩,⟨⟨(R u85 Z1126 85),Z5067,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1968,Z6426,Z1968,Z1968⟩,⟨(R u119 Z2818 119),(R (R (R Z7782 u35 35) u99 99) u118 118),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1188 85),Z5141,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),(R (R Z6576 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z2876 119)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,⟨Z1404,Z5395,Z1404,Z1404⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z6877 u118 118),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3099⟩,⟨⟨Z671,Z4357,Z671,Z671⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z7157,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3321⟩,⟨⟨(R Z988 u81 81),Z4720,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7588 u35 35) u99 99),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3564⟩⟩,⟨⟨⟨Z176,Z3849,Z176,Z176⟩,⟨(R u96 Z1232 96),Z5189,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6626,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2965⟩,⟨⟨Z392,Z4147,Z392,Z392⟩,⟨(R u96 Z1450 96),Z5529,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z6966 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3131 u57 57)⟩,⟨⟨(R u11 Z741 11),Z4461,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1607 96),Z5883,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z7421,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩,⟨⟨Z1019,Z4846,Z1019,Z1019⟩,⟨Z1871,Z6324,Z1871,Z1871⟩,⟨Z2667,(R Z7618 u118 118),Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5258,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2144,Z6725,Z2144,Z2144⟩,Z2997⟩,⟨⟨(R u11 Z519 11),Z4217,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u85 Z1501 85),Z5671,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2327,Z7068,Z2327,Z2327⟩,Z3167⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4601,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z6020,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R Z7469 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩,⟨⟨(R u85 Z1070 85),Z5053,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1927,Z6378,Z1927,Z1927⟩,⟨Z2736,Z7753,Z2736,Z2736⟩,Z3684⟩⟩,⟨⟨⟨Z303,Z3884,Z303,Z303⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5303,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2178 74),Z6817,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3041⟩,⟨⟨Z627,Z4291,Z627,Z627⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,(R (R Z7128 u35 35) u99 99),Z2346,Z2346⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4667,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u49 Z2501 49),Z7523,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3500⟩,⟨⟨Z1138,Z5071,Z1138,Z1138⟩,⟨(R Z1974 u118 118),Z6440,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2830 119),(R (R (R Z7788 u35 35) u99 99) u118 118),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5097,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R Z1999 u35 35),(R (R Z6535 u35 35) u99 99),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z7796 u35 35) u99 99),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,⟨Z1351,Z5312,Z1351,Z1351⟩,⟨Z2189,(R (R Z6848 u35 35) u99 99),Z2189,Z2189⟩,Z3049⟩,⟨⟨(R Z639 u9 9),Z4307,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1548 96),Z5746,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R (R Z7138 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3264⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4687,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1736 u50 50),Z6113,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2512 113),(R (R Z7533 u35 35) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3826,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1201,Z5147,Z1201,Z1201⟩,⟨(R u48 Z2045 48),(R (R Z6590 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R Z352 u69 69),Z4043,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1419 32),Z5410,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),Z6893,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3105⟩,⟨⟨(R Z697 u10 10),Z4385,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1580 32),Z5852,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,Z7403,Z2401,Z2401⟩,Z3326⟩,⟨⟨Z996,Z4751,Z996,Z996⟩,⟨Z1844,Z6160,Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R (R Z7598 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3855,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1242 96),Z5211,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6670,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2978⟩,⟨⟨Z405,Z4169,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5561,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,Z6993,Z2292,Z2292⟩,Z3150⟩,⟨⟨(R Z773 u75 75),Z4529,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1631 32),Z5958,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),Z7447,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨Z1025,Z4900,Z1025,Z1025⟩,⟨Z1891,Z6346,Z1891,Z1891⟩,⟨Z2673,(R (R Z7734 u35 35) u99 99),Z2673,Z2673⟩,Z3656⟩⟩,⟨⟨⟨Z272,Z3873,Z272,Z272⟩,⟨(R (R Z1330 u10 10) u25 25),Z5263,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2164,Z6740,Z2164,Z2164⟩,Z3009⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4233,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5695,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩,Z3182⟩,⟨⟨(R Z905 u50 50),Z4613,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1655 96),Z6044,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R Z7482 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3447⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5059,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,Z6392,Z1950,Z1950⟩,⟨Z2749,(R (R Z7774 u35 35) u99 99),Z2749,Z2749⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3771,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u85 Z1175 85),Z5122,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2013 119),(R Z6550 u118 118),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2840,Z7817,Z2840,Z2840⟩⟩,⟨⟨(R Z326 u3 3),Z3997,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1382 u25 25),Z5360,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2218,(R (R Z6853 u35 35) u99 99),Z2218,Z2218⟩,Z3055⟩,⟨⟨Z654,Z4331,Z654,Z654⟩,⟨(R u96 Z1558 96),Z5775,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R (R Z7143 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z969,Z4701,Z969,Z969⟩,⟨Z1752,Z6130,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R (R Z7538 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨(R u32 Z1212 32),Z5167,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R (R Z6598 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2936 113)⟩,⟨⟨Z366,Z4091,Z366,Z366⟩,⟨(R u32 Z1430 32),Z5448,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z6946,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3114⟩,⟨⟨(R u74 Z715 74),Z4401,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),Z5859,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),Z7410,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3333⟩,⟨⟨Z1010,Z4776,Z1010,Z1010⟩,⟨Z1859,Z6298,Z1859,Z1859⟩,⟨Z2647,(R (R Z7603 u35 35) u99 99),Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 Z1281 89),Z5236,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2131 u73 73),(R Z6686 u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2988⟩,⟨⟨(R u74 Z504 74),Z4183,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1482,Z5597,Z1482,Z1482⟩,⟨Z2311,(R (R Z7003 u35 35) u99 99),Z2311,Z2311⟩,(R Z3156 u117 117)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4559,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),(R (R Z5994 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R (R Z7454 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3424⟩,⟨⟨Z1035,Z4916,Z1035,Z1035⟩,⟨Z1897,Z6352,Z1897,Z1897⟩,⟨Z2677,(R (R Z7739 u35 35) u99 99),Z2677,Z2677⟩,Z3665⟩⟩,⟨⟨⟨Z293,Z3877,Z293,Z293⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5267,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2168,Z6786,Z2168,Z2168⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 Z606 74),Z4243,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1520 32),Z5705,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R Z7090 u118 118),Z2339,Z2339⟩,Z3207⟩,⟨⟨Z920,Z4627,Z920,Z920⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨(R u112 Z2481 112),Z7493,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3488⟩,⟨⟨(R Z1117 u21 21),Z5063,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,⟨(R Z2756 u50 50),(R (R Z7779 u35 35) u99 99),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1185 85),Z5137,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2025 u99 99),(R (R Z6570 u35 35) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2865 u55 55),(R Z7847 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,⟨(R u89 Z1397 89),Z5377,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2238 u75 75),Z6860,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3078⟩,⟨⟨(R Z668 u69 69),Z4352,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1572,Z5788,Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z7150,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z984 u81 81),Z4713,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1761 u66 66),Z6138,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2557 113),Z7549,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩⟩,⟨⟨⟨Z173,Z3845,Z173,Z173⟩,⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z6610 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2958⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5505,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6952,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3121⟩,⟨⟨(R u11 Z736 11),Z4433,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1604 96),Z5870,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z7416,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3341⟩,⟨⟨Z1015,Z4808,Z1015,Z1015⟩,⟨(R Z1866 u99 99),Z6318,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2660,Z7611,Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5253,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2136,Z6721,Z2136,Z2136⟩,Z2994⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4211,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u89 Z1498 89),Z5658,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2315,(R (R Z7008 u35 35) u99 99),Z2315,Z2315⟩,Z3164⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4579,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z6008,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R (R Z7459 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3433⟩,⟨⟨Z1039,Z5007,Z1039,Z1039⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6367 u35 35) u99 99),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u49 Z2686 49),Z7747,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3881,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u89 Z1340 89),Z5287,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u74 Z2172 74),Z6798,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3035⟩,⟨⟨Z621,Z4275,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5720,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2343,(R (R Z7098 u35 35) u99 99),Z2343,Z2343⟩,(R Z3232 u55 55)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4647,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2485 112),Z7499,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3495⟩,⟨⟨(R u85 Z1127 85),Z5068,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1971 u118 118),Z6428,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 Z2821 119),(R (R Z7784 u35 35) u99 99),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5143,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2038 48),(R (R Z6578 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2892 u118 118)⟩,⟨⟨(R Z347 u69 69),Z4031,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1411 u75 75),Z5404,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2242,Z6882,Z2242,Z2242⟩,Z3100⟩,⟨⟨Z679,Z4359,Z679,Z679⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z7164 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3322⟩,⟨⟨Z989,Z4721,Z989,Z989⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R Z7592 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩⟩,⟨⟨⟨Z177,Z3850,Z177,Z177⟩,⟨(R u96 Z1235 96),Z5197,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6648,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5537,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6968,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3134⟩,⟨⟨(R u11 Z743 11),Z4463,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1608 96),Z5930,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z7422,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3382⟩,⟨⟨Z1021,Z4848,Z1021,Z1021⟩,⟨Z1873,Z6328,Z1873,Z1873⟩,⟨Z2668,(R Z7624 u118 118),Z2668,Z2668⟩,Z3639⟩⟩,⟨⟨⟨Z262,Z3869,Z262,Z262⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5259,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2157,Z6729,Z2157,Z2157⟩,Z2998⟩,⟨⟨(R u11 Z522 11),Z4223,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5679,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2329,Z7069,Z2329,Z2329⟩,Z3175⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4605,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1651 96),Z6026,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z7471,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3439⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5055,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1930,Z6380,Z1930,Z1930⟩,⟨Z2742,(R (R Z7769 u35 35) u99 99),Z2742,Z2742⟩,Z3686⟩⟩,⟨⟨⟨Z304,Z3885,Z304,Z304⟩,⟨(R u74 Z1347 74),Z5304,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2179,(R (R Z6839 u35 35) u99 99),Z2179,Z2179⟩,Z3044⟩,⟨⟨Z628,Z4293,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5738,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,Z7129,Z2347,Z2347⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4671,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,(R Z6084 u118 118),Z1723,Z1723⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7524,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3501⟩,⟨⟨(R Z1147 u118 118),Z5072,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1975 u118 118),Z6446,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 Z2831 119),(R (R (R Z7789 u35 35) u99 99) u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5104,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2000 u35 35) u55 55),(R (R Z6536 u35 35) u99 99),(R (R Z2000 u35 35) u55 55),(R (R Z2000 u35 35) u55 55)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7807,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z316,Z3983,Z316,Z316⟩,⟨(R u74 Z1353 74),Z5353,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u11 Z2202 11),(R (R Z6849 u35 35) u99 99),(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3051⟩,⟨⟨(R Z640 u9 9),Z4311,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1549 96),Z5749,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R Z7139 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4689,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1737 u50 50),Z6114,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2513 113),(R (R (R Z7534 u35 35) u99 99) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R u32 Z1206 32),Z5152,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z6592 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2930 113)⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5414,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R Z6896 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3107⟩,⟨⟨(R u74 Z702 74),Z4387,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1581 32),Z5854,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),Z7404,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3327⟩,⟨⟨Z998,Z4757,Z998,Z998⟩,⟨Z1856,Z6162,Z1856,Z1856⟩,⟨Z2628,(R (R Z7599 u35 35) u99 99),Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3857,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6678 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2979⟩,⟨⟨(R u74 Z497 74),Z4172,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1463,Z5574,Z1463,Z1463⟩,⟨Z2295,Z6999,Z2295,Z2295⟩,(R Z3152 u117 117)⟩,⟨⟨Z774,Z4533,Z774,Z774⟩,⟨(R u32 Z1633 32),Z5960,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),Z7451,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3395⟩,⟨⟨Z1027,Z4903,Z1027,Z1027⟩,⟨Z1892,Z6349,Z1892,Z1892⟩,⟨Z2674,(R (R Z7735 u35 35) u99 99),Z2674,Z2674⟩,Z3658⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R (R Z1331 u10 10) u25 25),Z5264,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2165,(R Z6743 u118 118),Z2165,Z2165⟩,Z3018⟩,⟨⟨Z565,Z4235,Z565,Z565⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5696,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2335,Z7085,Z2335,Z2335⟩,Z3184⟩,⟨⟨(R Z906 u50 50),Z4615,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1656 96),Z6046,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z7487,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3452⟩,⟨⟨Z1095,Z5060,Z1095,Z1095⟩,⟨Z1951,Z6398,Z1951,Z1951⟩,⟨Z2750,(R (R Z7775 u35 35) u99 99),Z2750,Z2750⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1177 85),Z5127,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2017 119),(R Z6552 u118 118),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2852,(R Z7834 u118 118),Z2852,Z2852⟩⟩,⟨⟨Z331,Z4011,Z331,Z331⟩,⟨(R u89 Z1388 89),Z5362,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2227,(R (R Z6854 u35 35) u99 99),Z2227,Z2227⟩,Z3056⟩,⟨⟨Z660,Z4333,Z660,Z660⟩,⟨(R u96 Z1559 96),Z5776,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7144 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z972,Z4703,Z972,Z972⟩,⟨Z1755,Z6132,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7539,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3536⟩⟩,⟨⟨⟨Z160,Z3831,Z160,Z160⟩,⟨(R u32 Z1215 32),Z5173,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R (R Z6600 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z377,Z4101,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5453,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6949,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3115⟩,⟨⟨Z721,Z4407,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5861,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),Z7413,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3335⟩,⟨⟨Z1011,Z4779,Z1011,Z1011⟩,⟨Z1860,Z6310,Z1860,Z1860⟩,⟨Z2648,(R (R Z7604 u35 35) u99 99),Z2648,Z2648⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1284 89),Z5242,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2133 u73 73),(R Z6688 u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2989⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4191,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5603,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2312,(R (R (R Z7004 u35 35) u99 99) u118 118),Z2312,Z2312⟩,(R Z3157 u117 117)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4567,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),(R (R Z5996 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z7455 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3427⟩,⟨⟨Z1036,Z4926,Z1036,Z1036⟩,⟨Z1899,Z6362,Z1899,Z1899⟩,⟨Z2678,(R (R Z7740 u35 35) u99 99),Z2678,Z2678⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3878,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u89 Z1337 89),Z5272,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2169 74),Z6787,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u74 Z607 74),Z4247,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1521 32),Z5706,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z7092,Z2340,Z2340⟩,(R Z3208 u118 118)⟩,⟨⟨Z922,Z4629,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2482 112),Z7494,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3489⟩,⟨⟨(R u85 Z1122 85),Z5065,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1959,(R (R Z6414 u35 35) u99 99),Z1959,Z1959⟩,⟨(R Z2757 u50 50),(R (R Z7780 u35 35) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1186 85),Z5138,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2030,(R (R Z6572 u35 35) u99 99),Z2030,Z2030⟩,⟨Z2866,(R Z7848 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z343,Z4023,Z343,Z343⟩,⟨(R u89 Z1399 89),Z5381,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6861,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3080⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4353,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z7151,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3317⟩,⟨⟨(R Z985 u81 81),Z4715,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1762 u66 66),Z6140,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2558 113),Z7551,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3542⟩⟩,⟨⟨⟨Z174,Z3847,Z174,Z174⟩,⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z6612 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2959⟩,⟨⟨Z385,Z4131,Z385,Z385⟩,⟨(R u96 Z1445 96),Z5508,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6961,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3126 u57 57)⟩,⟨⟨(R u11 Z737 11),Z4449,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1605 96),Z5871,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R Z7418 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩,⟨⟨Z1017,Z4821,Z1017,Z1017⟩,⟨(R Z1869 u99 99),Z6320,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2664,(R Z7613 u118 118),Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z3865,Z247,Z247⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5255,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2139,(R (R Z6722 u35 35) u99 99),Z2139,Z2139⟩,Z2995⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4212,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u89 Z1499 89),Z5668,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2316,Z7014,Z2316,Z2316⟩,Z3165⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4583,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6010 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),(R (R Z7460 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3434⟩,⟨⟨Z1040,Z5024,Z1040,Z1040⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6368 u35 35) u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u49 Z2687 49),(R Z7749 u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3882,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5293,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2176,(R (R Z6809 u35 35) u99 99),Z2176,Z2176⟩,Z3037⟩,⟨⟨Z622,Z4277,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5724,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2344,Z7105,Z2344,Z2344⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z931 u81 81),Z4663,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6074,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2487 112),Z7500,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3496⟩,⟨⟨(R u85 Z1129 85),Z5069,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1972,(R Z6430 u118 118),Z1972,Z1972⟩,⟨(R u119 Z2822 119),(R (R Z7785 u35 35) u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3814,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5144,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2039 48),(R (R Z6580 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z348 u69 69),Z4037,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1413,Z5405,Z1413,Z1413⟩,⟨(R u48 Z2243 48),Z6883,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3101⟩,⟨⟨Z680,Z4361,Z680,Z680⟩,⟨(R u32 Z1577 32),Z5834,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),Z7398,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3323⟩,⟨⟨Z990,Z4723,Z990,Z990⟩,⟨(R Z1839 u35 35),(R Z6150 u118 118),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2605 113),Z7594,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩⟩,⟨⟨⟨Z184,Z3852,Z184,Z184⟩,⟨(R u96 Z1236 96),Z5198,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6650,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5540,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6969,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3141⟩,⟨⟨Z765,Z4493,Z765,Z765⟩,⟨(R u32 Z1627 32),(R Z5934 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z7444 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3384⟩,⟨⟨Z1022,Z4854,Z1022,Z1022⟩,⟨Z1879,Z6338,Z1879,Z1879⟩,⟨Z2670,(R Z7625 u118 118),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨Z263,Z3870,Z263,Z263⟩,⟨Z1307,Z5260,Z1307,Z1307⟩,⟨(R Z2158 u10 10),Z6730,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2999⟩,⟨⟨(R u11 Z531 11),Z4227,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u89 Z1504 89),Z5692,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2330,(R (R Z7073 u35 35) u99 99),Z2330,Z2330⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4607,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1652 96),Z6030,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z7473,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3443⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5056,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1931,(R Z6382 u118 118),Z1931,Z1931⟩,⟨Z2743,(R (R Z7770 u35 35) u99 99),Z2743,Z2743⟩,Z3688⟩⟩,⟨⟨⟨Z308,Z3886,Z308,Z308⟩,⟨Z1348,Z5305,Z1348,Z1348⟩,⟨(R u74 Z2180 74),(R Z6843 u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3045⟩,⟨⟨Z633,Z4296,Z633,Z633⟩,⟨(R u32 Z1535 32),Z5743,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7132 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u119 Z3248 119)⟩,⟨⟨Z936,Z4673,Z936,Z936⟩,⟨Z1730,Z6092,Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z7529,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩,⟨⟨Z1148,Z5077,Z1148,Z1148⟩,⟨(R Z1976 u118 118),Z6448,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2832 119),(R (R (R Z7790 u35 35) u99 99) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3767,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1173 u55 55),Z5110,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6538,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7811 u118 118),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z320,Z3991,Z320,Z320⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨(R u11 Z2205 11),(R (R Z6850 u35 35) u99 99),(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3052⟩,⟨⟨(R Z643 u9 9),Z4315,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1556 96),Z5750,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7140 u35 35) u99 99) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z967,Z4693,Z967,Z967⟩,⟨Z1749,Z6115,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z7536 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3514⟩⟩,⟨⟨⟨Z152,Z3828,Z152,Z152⟩,⟨(R u32 Z1209 32),Z5160,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R (R Z6594 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u113 Z2933 113)⟩,⟨⟨Z354,Z4055,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5416,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6933,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3108⟩,⟨⟨(R u74 Z703 74),Z4391,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1582 32),Z5856,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z7406 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3328⟩,⟨⟨Z999,Z4763,Z999,Z999⟩,⟨Z1857,Z6166,Z1857,Z1857⟩,⟨Z2645,(R (R (R Z7600 u35 35) u99 99) u118 118),Z2645,Z2645⟩,Z3614⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3858,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1245 96),Z5224,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6680 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2984⟩,⟨⟨(R u74 Z498 74),Z4177,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1466,Z5576,Z1466,Z1466⟩,⟨Z2302,(R (R Z7001 u35 35) u99 99),Z2302,Z2302⟩,(R Z3153 u117 117)⟩,⟨⟨(R Z775 u75 75),Z4536,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1636 32),Z5970,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),Z7452,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨Z1029,Z4904,Z1029,Z1029⟩,⟨Z1894,Z6350,Z1894,Z1894⟩,⟨Z2675,(R (R (R Z7736 u35 35) u99 99) u118 118),Z2675,Z2675⟩,Z3660⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1333 u10 10),Z5265,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2166 74),Z6747,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z591 u10 10),Z4236,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u89 Z1511 89),Z5702,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2336,(R (R Z7086 u35 35) u99 99),Z2336,Z2336⟩,(R Z3205 u118 118)⟩,⟨⟨(R Z907 u50 50),Z4617,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1657 96),Z6049,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z7491,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3454⟩,⟨⟨Z1114,Z5061,Z1114,Z1114⟩,⟨Z1954,Z6400,Z1954,Z1954⟩,⟨Z2754,(R (R Z7776 u35 35) u99 99),Z2754,Z2754⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3774,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5132,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2018,Z6560,Z2018,Z2018⟩,⟨(R Z2861 u55 55),(R Z7836 u118 118),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z332,Z4013,Z332,Z332⟩,⟨(R u89 Z1390 89),Z5368,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2236 u99 99),(R (R Z6855 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3075⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4335,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5785,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z7145,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z979,Z4705,Z979,Z979⟩,⟨Z1759,(R (R Z6134 u35 35) u99 99),Z1759,Z1759⟩,⟨(R u113 Z2552 113),(R Z7541 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3538⟩⟩,⟨⟨⟨Z161,Z3832,Z161,Z161⟩,⟨(R u32 Z1216 32),Z5178,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6602,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5459,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z6950 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3119⟩,⟨⟨Z724,Z4413,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5862,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R (R Z7414 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3337⟩,⟨⟨Z1012,Z4796,Z1012,Z1012⟩,⟨Z1864,(R (R Z6314 u35 35) u99 99),Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),Z7605,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3862,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 Z1287 89),Z5247,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2134 u73 73),Z6712,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2990⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4197,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5624,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2313,(R (R Z7006 u35 35) u99 99),Z2313,Z2313⟩,Z3158⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4569,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5998,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7456 u35 35) u99 99) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3428⟩,⟨⟨Z1037,Z4932,Z1037,Z1037⟩,⟨(R Z1919 u69 69),(R (R Z6365 u35 35) u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2679,Z7741,Z2679,Z2679⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3879,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u89 Z1338 89),Z5280,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2170,Z6796,Z2170,Z2170⟩,Z3031⟩,⟨⟨(R Z616 u75 75),Z4249,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1522 32),Z5707,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,Z7093,Z2341,Z2341⟩,(R Z3210 u118 118)⟩,⟨⟨Z924,Z4635,Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6066 u35 35) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2483 112),(R Z7496 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3491⟩,⟨⟨(R u85 Z1124 85),Z5066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1963,(R (R Z6416 u35 35) u99 99),Z1963,Z1963⟩,⟨(R Z2759 u50 50),(R (R Z7781 u35 35) u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5140,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2032 48),(R (R Z6574 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u119 Z2872 119)⟩,⟨⟨Z344,Z4027,Z344,Z344⟩,⟨(R u89 Z1401 89),Z5389,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2240 u75 75) u99 99),Z6873,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3087⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4355,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z7153 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3318⟩,⟨⟨(R Z986 u81 81),Z4719,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1763 u66 66),Z6142,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2574 u118 118),(R Z7560 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3543⟩⟩,⟨⟨⟨Z175,Z3848,Z175,Z175⟩,⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6620,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2962⟩,⟨⟨Z391,Z4137,Z391,Z391⟩,⟨(R u96 Z1446 96),Z5526,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R (R Z6962 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3130 u57 57)⟩,⟨⟨Z739,Z4452,Z739,Z739⟩,⟨(R u96 Z1606 96),Z5872,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z7420,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3375⟩,⟨⟨Z1018,Z4843,Z1018,Z1018⟩,⟨Z1870,Z6322,Z1870,Z1870⟩,⟨Z2666,Z7617,Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5257,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2142,Z6723,Z2142,Z2142⟩,Z2996⟩,⟨⟨(R u11 Z518 11),Z4215,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u85 Z1500 85),Z5669,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2326,Z7015,Z2326,Z2326⟩,Z3166⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4587,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6012 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z7468,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3436⟩,⟨⟨Z1041,Z5028,Z1041,Z1041⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u49 Z2698 49),Z7752,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3683⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u89 Z1342 89),Z5298,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u74 Z2177 74),(R Z6813 u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3038⟩,⟨⟨Z626,Z4279,Z626,Z626⟩,⟨(R u32 Z1532 32),Z5727,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2345,Z7106,Z2345,Z2345⟩,Z3234⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4665,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6076,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),(R (R Z7522 u35 35) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3498⟩,⟨⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R Z1973 u118 118),(R Z6432 u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2823 119),(R (R Z7786 u35 35) u99 99),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1192 119),Z5145,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2041 48),(R (R (R Z6582 u35 35) u99 99) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z349 u69 69),Z4039,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1414 32),Z5407,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),Z6886,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3103⟩,⟨⟨(R Z694 u10 10),Z4363,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1578 32),Z5837,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z7401,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3324⟩,⟨⟨Z992,Z4731,Z992,Z992⟩,⟨(R Z1840 u35 35),(R Z6152 u118 118),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7596,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3577⟩⟩,⟨⟨⟨Z186,Z3853,Z186,Z186⟩,⟨(R u96 Z1238 96),Z5203,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6656 u118 118),Z2083,Z2083⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5541,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6970,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3144⟩,⟨⟨(R Z771 u75 75),Z4507,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1628 32),Z5951,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),Z7445,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3385⟩,⟨⟨Z1023,Z4875,Z1023,Z1023⟩,⟨Z1880,Z6340,Z1880,Z1880⟩,⟨Z2671,(R Z7626 u118 118),Z2671,Z2671⟩,Z3652⟩⟩,⟨⟨⟨Z267,Z3871,Z267,Z267⟩,⟨(R (R Z1328 u10 10) u25 25),Z5261,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2159 u10 10),Z6734,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3005⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4229,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u85 Z1506 85),Z5693,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2332,Z7075,Z2332,Z2332⟩,Z3180⟩,⟨⟨Z883,Z4609,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6032,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z7474 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3445⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5057,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,(R Z6384 u118 118),Z1934,Z1934⟩,⟨Z2744,(R (R (R Z7771 u35 35) u99 99) u118 118),Z2744,Z2744⟩,Z3697⟩⟩,⟨⟨⟨Z309,Z3938,Z309,Z309⟩,⟨(R u74 Z1349 74),Z5306,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2182 74),Z6845,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3046⟩,⟨⟨Z634,Z4299,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5744,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),Z7136,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u119 Z3252 119)⟩,⟨⟨Z941,Z4679,Z941,Z941⟩,⟨(R Z1733 u50 50),Z6098,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2508 113),(R (R Z7531 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨(R Z1169 u21 21),Z5078,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,(R (R Z6533 u35 35) u99 99),Z1977,Z1977⟩,⟨(R u119 Z2833 119),(R (R Z7794 u35 35) u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27358 ok27358)
