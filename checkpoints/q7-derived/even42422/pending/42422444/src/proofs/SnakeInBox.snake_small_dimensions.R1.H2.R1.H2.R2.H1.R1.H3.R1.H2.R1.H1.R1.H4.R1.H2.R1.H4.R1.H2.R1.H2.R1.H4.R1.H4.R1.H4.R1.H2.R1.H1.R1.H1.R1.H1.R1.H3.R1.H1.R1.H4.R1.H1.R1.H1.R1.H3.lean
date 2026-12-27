import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s22791 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 90168610930724) (lf 1204363) (lf 1204363)) (node (lf 104465954168982) (lf 1044950569250865172) (lf 104465954168982) (lf 104465954168982)) (node (lf 6376054815) (lf 9003074065242245660740) (lf 6376054815) (lf 6376054815)) (lf 3490145)) (node (node (lf 14161207443) (lf 8707601870102859120652) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 137449020801046) (lf 8523341855) (lf 8523341855)) (lf 16175169712) (lf 734172511369134104)) (node (node (lf 86441664369572614550798358) (lf 7231799294908138962958) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8634004080183119200394) (lf 1098968476816916516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 14020102025499227619388) (lf 1135001675037114412)) (node (node (lf 1062952877965025444) (lf 882790193923571732) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 65427317907539) (lf 1126010965704917030) (lf 65427317907539) (lf 65427317907539)) (lf 3244331) (lf 1117009266760155220))) (node (node (node (lf 11275534480) (lf 639588116256112652) (lf 11275534480) (lf 11275534480)) (node (lf 12416622761) (lf 1126035154961088532) (lf 12416622761) (lf 12416622761)) (node (lf 1990819) (lf 9076897071433748742214) (lf 1990819) (lf 1990819)) (lf 3408241)) (node (node (lf 47832447000599) (lf 882782497342373900) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548465) (lf 1062934181702844442) (lf 1548465) (lf 1548465)) (lf 136905641074869) (lf 774708756574732316)) (node (node (lf 29140078370853) (lf 78068681326606) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871693) (lf 9076689887159191650340) (lf 130305886871693) (lf 130305886871693)) (lf 17114775742) (lf 963869287243235380)) (node (node (lf 7583703087) (lf 1062939679260966932) (lf 7583703087) (lf 7583703087)) (node (lf 1108003719927611542) (lf 1044942872669356082) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359031) (lf 7600743184681767469072))) (node (node (node (lf 5167620109) (lf 909804095509004300) (lf 5167620109) (lf 5167620109)) (node (lf 94905178124558541550665754) (lf 882787994900414486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1080992019110232232) (lf 137453047332946) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342715)) (node (node (lf 12349284502) (lf 9002902897670079692812) (lf 12349284502) (lf 12349284502)) (node (lf 116561924366530) (lf 107762474844186) (lf 116561924366530) (lf 116561924366530)) (lf 9372063017957968363702) (lf 1134996726765027356)) (node (node (lf 31338833174565) (lf 7453367389375915655182) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465229) (lf 9224434976534976888868) (lf 5436465229) (lf 5436465229)) (lf 3457297) (lf 918836589504331834)) (node (node (lf 1378133375436881971) (lf 108856349179924) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 67626072694811) (lf 1126010965704917042) (lf 67626072694811) (lf 67626072694811)) (lf 3227975) (lf 9371657643955939688476))) (node (node (node (lf 1216014783430770703) (lf 9224047653772882788364) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107381) (lf 9076680872263355498518) (lf 12685107381) (lf 12685107381)) (lf 68727060930605) (lf 878288798419763216)) (node (node (lf 15944730714125) (lf 693632409685622798) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 90163309232164) (lf 57729259987013) (lf 57729259987013)) (lf 69827377979451) (lf 810740302842593320)) (node (node (lf 3288703013) (lf 738672804676943892) (lf 3288703013) (lf 3288703013)) (node (lf 8929206032956583854226) (lf 909834881834975270) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3391773) (lf 1117002669690388552)) (node (node (lf 103366442524836) (lf 1126007667169984532) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794253) (lf 108864805060676) (lf 1794253) (lf 1794253)) (lf 3162451) (lf 9371783754641110941742)))) (node (node (node (node (lf 1597587) (lf 409633) (lf 1597587) (lf 1597587)) (node (lf 3825655849) (lf 1126015363751493652) (lf 3825655849) (lf 3825655849)) (node (lf 729169) (lf 137452107808836) (lf 729169) (lf 729169)) (lf 3195235)) (node (node (lf 29139004497941) (lf 9224110704167666089996) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 7305649328194964455450) (lf 17114325179) (lf 17114325179)) (lf 16846332147) (lf 878304192119652376)) (node (node (lf 105014031999119) (lf 9224047654872394416142) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928820162635) (lf 7453367401470543560740) (lf 59928820162635) (lf 59928820162635)) (lf 16980599029) (lf 918829992434565166)) (node (node (lf 1433647) (lf 1044919782924828692) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 1126015363751493670) (lf 65426780905495) (lf 65426780905495)) (lf 3457325) (lf 1135024764781297750))) (node (node (node (lf 109962438312080) (lf 7748272099076415275020) (lf 109962438312080) (lf 109962438312080)) (node (lf 16711622825) (lf 84672461881366) (lf 16711622825) (lf 16711622825)) (node (lf 16577781959) (lf 127556905664586) (lf 16577781959) (lf 16577781959)) (lf 3211639)) (node (node (lf 1252047979033116695) (lf 1062926485121548300) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1630403) (lf 882790193923768346) (lf 1630403) (lf 1630403)) (lf 1135041812513849524) (lf 837759151358033948)) (node (node (lf 1315079681447624741) (lf 9529769998) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 15906480269) (lf 8707773020082839044132) (lf 15906480269) (lf 15906480269)) (lf 1056881) (lf 1116991674574110772)) (node (node (lf 7583703057) (lf 3355754516) (lf 7583703057) (lf 7583703057)) (node (lf 5973385289) (lf 1107993268392067122) (lf 5973385289) (lf 5973385289)) (lf 3350935) (lf 6862900447727854010392))) (node (node (node (lf 112711552868493) (lf 9395404812) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705696443) (lf 1107967979624382486) (lf 137451705696443) (lf 137451705696443)) (node (lf 8255283307) (lf 137455463252086) (lf 8255283307) (lf 8255283307)) (lf 3441021)) (node (node (lf 50031738724379) (lf 111060070252556) (lf 50031738724379) (lf 50031738724379)) (node (lf 179225630408775) (lf 108861986488346) (lf 179225630408775) (lf 179225630408775)) (lf 66528440393833) (lf 810737553727979550)) (node (node (lf 128104984289445) (lf 9076680867865308987406) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436448785) (lf 9224471005331995918372) (lf 5436448785) (lf 5436448785)) (lf 3293463) (lf 963872585778118714)) (node (node (lf 1482805) (lf 129749620244500) (lf 1482805) (lf 1482805)) (node (lf 14698569931) (lf 1108000964973576242) (lf 14698569931) (lf 14698569931)) (lf 3375433) (lf 6715398556030482104350))) (node (node (node (lf 783713206245908618) (lf 7453178237092054122508) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058221) (lf 8707754997987748134934) (lf 12685058221) (lf 12685058221)) (lf 13429734148749316948012) (lf 878301992559493136)) (node (node (lf 10478020867438799962124) (lf 882783596853755918) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490512069) (lf 945846087204519972) (lf 13490512069) (lf 13490512069)) (lf 13946306041455445753914) (lf 963877533915988008)) (node (node (lf 7315365933) (lf 891795194289242132) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158341) (lf 1098986069003108390) (lf 64327135158341) (lf 64327135158341)) (lf 3359007) (lf 963882483530252364)) (node (node (lf 1499191) (lf 1062958370958917652) (lf 1499191) (lf 1499191)) (node (lf 2072789) (lf 8707773037675025088580) (lf 2072789) (lf 2072789)) (lf 3293523) (lf 9298140900131284402234)))) (node (node (node (node (lf 565261) (lf 945863679390810145) (lf 565261) (lf 565261)) (node (lf 8120639541) (lf 1099008059235991572) (lf 8120639541) (lf 8120639541)) (node (lf 1925351) (lf 8707773038774536716358) (lf 1925351) (lf 1925351)) (lf 3342691)) (node (node (lf 46732801155093) (lf 909804095509151756) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325167) (lf 90170288537626) (lf 17114325167) (lf 17114325167)) (lf 16846315731) (lf 954852741401444376)) (node (node (lf 104464276209806) (lf 738668406764765198) (lf 104464276209806) (lf 104464276209806)) (node (lf 59928551661581) (lf 107763145932836) (lf 59928551661581) (lf 59928551661581)) (lf 16980484285) (lf 1135014320159031342)) (node (node (lf 11142112670088899641358) (lf 1107970178647539732) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 135804116164807) (lf 1126029657402867750) (lf 135804116164807) (lf 135804116164807)) (lf 3195187) (lf 1135026963804553306))) (node (node (node (lf 10403045515) (lf 9224011624975863758860) (lf 10403045515) (lf 10403045515)) (node (lf 4228341811) (lf 738672805616582678) (lf 4228341811) (lf 4228341811)) (node (lf 1621361843598065704) (lf 134153975529546) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408249)) (node (node (lf 118208171548823) (lf 7453367388276404027404) (lf 118208171548823) (lf 118208171548823)) (node (lf 46734412161093) (lf 10335174682) (lf 46734412161093) (lf 46734412161093)) (lf 1684415537923154006) (lf 918823944650850332)) (node (node (lf 98967322140834) (lf 882783596854001678) (lf 98967322140834) (lf 98967322140834)) (node (lf 52232104534087) (lf 9224281854147646013476) (lf 52232104534087) (lf 52232104534087)) (lf 3416479) (lf 900819991971561526)) (node (node (lf 16174686383) (lf 115454224154644) (lf 16174686383) (lf 16174686383)) (node (lf 5973286937) (lf 13288128562) (lf 5973286937) (lf 5973286937)) (lf 3473729) (lf 9371657641756916432920))) (node (node (node (lf 918828892453707914) (lf 5682272791614206427148) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124085) (lf 945838390623223830) (lf 4094124085) (lf 4094124085)) (lf 1007723) (lf 3359103)) (node (node (lf 1270064576834273307) (lf 8707809035685718540300) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 127008023060679) (lf 115459056353306) (lf 127008023060679) (lf 127008023060679)) (lf 136905775554793) (lf 878304192522305566)) (node (node (lf 1044936280432255140) (lf 8707773007988211138574) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1728595) (lf 111055640870950) (lf 1728595) (lf 1728595)) (lf 3473689) (lf 1116994973108994106)) (node (node (lf 29140480991253) (lf 137447141163028) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698504347) (lf 15838576690) (lf 14698504347) (lf 14698504347)) (lf 3244363) (lf 7600878300367170224158))) (node (node (node (lf 10035244966473436872716) (lf 9002704739286475030540) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980091053) (lf 111060741341206) (lf 16980091053) (lf 16980091053)) (lf 1135039063399416012) (lf 918823943845543952)) (node (node (lf 12684861595) (lf 1044913185855012878) (lf 12684861595) (lf 12684861595)) (node (lf 1663051) (lf 1107975676205776932) (lf 1663051) (lf 1663051)) (lf 9372081034555501134042) (lf 783720904101576748)) (node (node (lf 97318390243469) (lf 1062931982679457812) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 1062958370958917670) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260711) (lf 1135019267223158860)) (node (node (lf 34638307680295) (lf 1126008766681628692) (lf 34638307680295) (lf 34638307680295)) (node (lf 2072733) (lf 8707809066472044118084) (lf 2072733) (lf 2072733)) (lf 3490135) (lf 134148203487252)))) (node (node (node (node (lf 11342651537) (lf 1098993765584617505) (lf 11342651537) (lf 11342651537)) (node (lf 12416639157) (lf 16509747220) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 9003074066341757288518) (lf 1990891) (lf 1990891)) (lf 3178861)) (node (node (lf 5704687637) (lf 9395552268) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 882790193923670042) (lf 1564861) (lf 1564861)) (lf 66528305913909) (lf 1134996726496591896)) (node (node (lf 270361) (lf 7453223274187839537166) (lf 270361) (lf 270361)) (node (lf 130305886871749) (lf 7453376408669798318116) (lf 130305886871749) (lf 130305886871749)) (lf 14093889002893308837950) (lf 900818892459933748)) (node (node (lf 12752117902) (lf 882795691481792532) (lf 12752117902) (lf 12752117902)) (node (lf 135254360342726) (lf 1108019656671526950) (lf 135254360342726) (lf 135254360342726)) (lf 3326259) (lf 1144052854756982908))) (node (node (node (lf 1155085) (lf 76968364245004) (lf 1155085) (lf 1155085)) (node (lf 3959840795) (lf 90170020102166) (lf 3959840795) (lf 3959840795)) (node (lf 132506789159081) (lf 9224471026222716846154) (lf 132506789159081) (lf 132506789159081)) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 9002893890470824935436) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 117111747322053) (lf 7305793443383040573466) (lf 117111747322053) (lf 117111747322053)) (lf 140204444672183) (lf 963877533110681628)) (node (node (lf 161631833489447) (lf 1098956382189010958) (lf 161631833489447) (lf 161631833489447)) (node (lf 113813078204559) (lf 9224317882944665042980) (lf 113813078204559) (lf 113813078204559)) (lf 3547567) (lf 981884785264377910)) (node (node (lf 11879653521) (lf 134148203528212) (lf 11879653521) (lf 11879653521)) (node (lf 67626341195859) (lf 1062960569982206002) (lf 67626341195859) (lf 67626341195859)) (lf 3178821) (lf 7600878297068635340824))) (node (node (node (lf 43432789811215) (lf 7305586270103599759372) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 7305793441184017317910) (lf 8389107765) (lf 8389107765)) (lf 16846250187) (lf 3539327)) (node (node (lf 8043492070650799079562) (lf 9003074034455920082956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035945575462789314) (lf 9224434971037418749978) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136905708339384) (lf 981874339568369694)) (node (node (lf 163834346455084) (lf 9002956941965119864846) (lf 163834346455084) (lf 163834346455084)) (node (lf 185823505596499) (lf 134148203626534) (lf 185823505596499) (lf 185823505596499)) (lf 3277083) (lf 918844286085726280)) (node (node (lf 93091568025198314593337364) (lf 1044942872669356052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855771) (lf 1126034055449444402) (lf 138003407855771) (lf 138003407855771)) (lf 3391821) (lf 9297996769550045495326))) (node (node (node (lf 97316511015053) (lf 7231862344203410636812) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341883) (lf 9224317875248083648534) (lf 8523341883) (lf 8523341883)) (lf 1974385) (lf 981874338628845584)) (node (node (lf 17044242358287) (lf 1107963581577723918) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246157188972619) (lf 909817289648783396) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9298289549712696230074) (lf 954857689941966892)) (node (node (lf 130304812884133) (lf 1125982378402168852) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443416773) (lf 1126008766681628710) (lf 16443416773) (lf 16443416773)) (lf 3424553) (lf 1135020366734786638)) (node (node (lf 65424633258007) (lf 13556596756) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604059) (lf 9224317900536851087428) (lf 8523604059) (lf 8523604059)) (lf 3490139) (lf 84671052791834))))) (node (node (node (node (node (lf 1335435) (lf 11006148641) (lf 1335435) (lf 1335435)) (node (lf 135252279746710) (lf 1062964968028782612) (lf 135252279746710) (lf 135252279746710)) (node (lf 8523604047) (lf 9224434994127162933316) (lf 8523604047) (lf 8523604047)) (lf 3514795)) (node (node (lf 14161240211) (lf 90169349013516) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 9224480004834669281302) (lf 12819325111) (lf 12819325111)) (lf 16175136944) (lf 810737553325326360)) (node (node (lf 86441664369572614550765582) (lf 7453160223793056235534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058123378647646346) (lf 1107975676205875236) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 14020102025499227553852) (lf 1144008874291871788)) (node (node (lf 1062946280693858444) (lf 891797393312530452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65426781003847) (lf 14093533222) (lf 65426781003847) (lf 65426781003847)) (lf 3260715) (lf 1135023665269669972))) (node (node (node (lf 13423018128) (lf 7231763265011608305676) (lf 13423018128) (lf 13423018128)) (node (lf 12416622745) (lf 693636808537489430) (lf 12416622745) (lf 12416622745)) (node (lf 1089999768120737954) (lf 9224471024023693590598) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3457393)) (node (node (lf 47832447049751) (lf 909804095509250060) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515697) (lf 10335076378) (lf 1515697) (lf 1515697)) (lf 1135043461982863572) (lf 783715955829489692)) (node (node (lf 3020234789) (lf 882783596853903374) (lf 3020234789) (lf 3020234789)) (node (lf 15906480325) (lf 9224263839749136498724) (lf 15906480325) (lf 15906480325)) (lf 1056895) (lf 963877534721294388)) (node (node (lf 3288703017) (lf 11006148628) (lf 3288703017) (lf 3288703017)) (node (lf 5973401685) (lf 1062957271447273522) (lf 5973401685) (lf 5973401685)) (lf 3506487) (lf 5829873772398985314328))) (node (node (node (lf 42334217805837) (lf 945832893064839180) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393243) (lf 909809593067290646) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117020816129196200) (lf 137454523727976) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375485)) (node (node (lf 1269787) (lf 9076689873965052117004) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9002893898167406329882) (lf 1630279) (lf 1630279)) (lf 9150697582724241866934) (lf 1135014318951071772)) (node (node (lf 57727112241189) (lf 7748515294555805351950) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 134151425392676) (lf 5436465225) (lf 5436465225)) (lf 3522833) (lf 918841538850160698)) (node (node (lf 168228903354419) (lf 111055640870932) (lf 168228903354419) (lf 168228903354419)) (node (lf 67626072629275) (lf 1062964968028782642) (lf 67626072629275) (lf 67626072629275)) (lf 3260743) (lf 9297996768450533867548))) (node (node (node (lf 113809185431691) (lf 6051225687487578062860) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107373) (lf 9224254824853300346902) (lf 12685107373) (lf 12685107373)) (lf 62129722466349) (lf 878294295977984016)) (node (node (lf 33537051025429) (lf 738668406630416398) (lf 33537051025429) (lf 33537051025429)) (node (lf 12101460473106039095364) (lf 882795691481808932) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 68727732002875) (lf 837761900606865448)) (node (node (lf 7315267629) (lf 82465922400276) (lf 7315267629) (lf 7315267629)) (node (lf 8929206034056095482002) (lf 945863679390810150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3440925) (lf 1135017068199903304)) (node (node (lf 134153036562613) (lf 909835981346619412) (lf 134153036562613) (lf 134153036562613)) (node (lf 2072795) (lf 9076689904751377694788) (lf 2072795) (lf 2072795)) (lf 3195219) (lf 8043618185729653817398)))) (node (node (node (node (lf 106663500726410) (lf 1056818) (lf 106663500726410) (lf 106663500726410)) (node (lf 3825655833) (lf 15570108436) (lf 3825655833) (lf 3825655833)) (node (lf 1056857) (lf 9224471022924181962820) (lf 1056857) (lf 1056857)) (lf 3228003)) (node (node (lf 46731190542357) (lf 76969169698828) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 7453223280784909303834) (lf 12819292319) (lf 12819292319)) (lf 16443662547) (lf 900809545872900120)) (node (node (lf 855771350710796430) (lf 693632411296284686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928551710789) (lf 7748515306650433257508) (lf 59928551710789) (lf 59928551710789)) (lf 16980599021) (lf 954858789453594670)) (node (node (lf 3288719399) (lf 1062934181702746132) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 15570108454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506477) (lf 1135024766928781398))) (node (node (node (lf 9597722763) (lf 8707502790911056789516) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 9076491721079005593622) (lf 16711622809) (lf 16711622809)) (node (lf 1908841) (lf 129755928952906) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 87421443301523) (lf 9395650572) (lf 87421443301523) (lf 87421443301523)) (node (lf 1663171) (lf 909811792090644506) (lf 1663171) (lf 1663171)) (lf 2023543) (lf 878304192388087836)) (node (node (lf 99517413531813) (lf 1098956382188912654) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 111061680865316) (lf 1695823) (lf 1695823)) (lf 3219847) (lf 1135006073083625524)) (node (node (lf 11879702701) (lf 107756703236116) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 1126007667169984562) (lf 8120901717) (lf 8120901717)) (lf 3375425) (lf 7379409281792660979736))) (node (node (node (lf 774704907479523466) (lf 1098955282677137420) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451571470490) (lf 882787994900512790) (lf 137451571470490) (lf 137451571470490)) (lf 7315742795) (lf 3473789)) (node (node (lf 50031738740763) (lf 9002920912068589207564) (lf 50031738740763) (lf 50031738740763)) (node (lf 179226167279687) (lf 111061009776666) (lf 179226167279687) (lf 179226167279687)) (lf 113643749955258445950943288) (lf 878300893987373086)) (node (node (lf 12416524453) (lf 9224254820455253835790) (lf 12416524453) (lf 12416524453)) (node (lf 7583965257) (lf 9224480012531250675748) (lf 7583965257) (lf 7583965257)) (lf 3375385) (lf 963877535123947578)) (node (node (lf 64325255864371) (lf 409620) (lf 64325255864371) (lf 64325255864371)) (node (lf 16846119123) (lf 1126015363751493682) (lf 16846119123) (lf 16846119123)) (lf 3424585) (lf 6862972508620426952734))) (node (node (node (lf 927828394321764490) (lf 7748326142271943819276) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058205) (lf 108861718052886) (lf 12685058205) (lf 12685058205)) (lf 13429788191944845393964) (lf 837759150552727568)) (node (node (lf 10478020867438799912972) (lf 891790796242714638) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15638012103) (lf 1044925280483065892) (lf 15638012103) (lf 15638012103)) (lf 13946297033705294348346) (lf 981877088682983464)) (node (node (lf 7315234829) (lf 909809593067159572) (lf 7315234829) (lf 7315234829)) (node (lf 46734814781461) (lf 1107993268392067110) (lf 46734814781461) (lf 46734814781461)) (lf 3473695) (lf 981896879892283468)) (node (node (lf 31339772796967) (lf 13288128532) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745053) (lf 111063828348996) (lf 1745053) (lf 1745053)) (lf 3342675) (lf 9371927876426256826426)))) (node (node (node (node (lf 303125) (lf 1044942874347372612) (lf 303125) (lf 303125)) (node (lf 3825541145) (lf 1108015258624950292) (lf 3825541145) (lf 3825541145)) (node (lf 1990887) (lf 111063962566726) (lf 1990887) (lf 1990887)) (lf 3178857)) (node (node (lf 3557007381) (lf 945832893064986636) (lf 3557007381) (lf 3557007381)) (node (lf 17114325151) (lf 9002749782979330211866) (lf 17114325151) (lf 17114325151)) (lf 2007157) (lf 963877532842246168)) (node (node (lf 104464276177038) (lf 738668407570071566) (lf 104464276177038) (lf 104464276177038)) (node (lf 12249124497688531386380) (lf 9002893903664964468772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2089087) (lf 819754099167117364)) (node (node (lf 104465417232526) (lf 1125984577425457172) (lf 104465417232526) (lf 104465417232526)) (node (lf 118211661586583) (lf 16375513126) (lf 118211661586583) (lf 118211661586583)) (lf 3227955) (lf 1144034163059310682))) (node (node (node (lf 13624270987) (lf 675616911396077580) (lf 13624270987) (lf 13624270987)) (node (lf 34638576115739) (lf 7231862349700968775702) (lf 34638576115739) (lf 34638576115739)) (node (lf 136905372803303) (lf 135253487173706) (lf 136905372803303) (lf 136905372803303)) (lf 3424633)) (node (node (lf 118209782210711) (lf 7748515293456293724172) (lf 118209782210711) (lf 118209782210711)) (node (lf 5704851525) (lf 1098962979258777626) (lf 5704851525) (lf 5704851525)) (lf 1684412239320891446) (lf 927831143905607708)) (node (node (lf 98967590576290) (lf 1044913185855258638) (lf 98967590576290) (lf 98967590576290)) (node (lf 43435743043599) (lf 115459727441956) (lf 43435743043599) (lf 43435743043599)) (lf 3449251) (lf 900827140072210486)) (node (node (lf 11879686313) (lf 127550328455188) (lf 11879686313) (lf 11879686313)) (node (lf 8120901657) (lf 1098987168514752562) (lf 8120901657) (lf 8120901657)) (lf 3506497) (lf 6862972505321892069400))) (node (node (node (lf 918828892453732493) (lf 6051207673089068548108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124061) (lf 10066739222) (lf 4094124061) (lf 4094124061)) (lf 876619) (lf 3383707)) (node (node (lf 1270064576834289691) (lf 115458116829196) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 127008023109831) (lf 9002956948562189631514) (lf 127008023109831) (lf 127008023109831)) (lf 136905775554745) (lf 918823944785068062)) (node (node (lf 3959808045) (lf 111060204470286) (lf 3959808045) (lf 3959808045)) (node (lf 50033618231379) (lf 115454224252966) (lf 50033618231379) (lf 50033618231379)) (lf 3490073) (lf 1135009371618508858)) (node (node (lf 64324987412517) (lf 891820483057057812) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119067) (lf 1099008059235991602) (lf 16846119067) (lf 16846119067)) (lf 3260747) (lf 9297978755151535980574))) (node (node (node (lf 82209907429036952849072140) (lf 9224065668171392303116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 9076707893861119770646) (lf 1564735) (lf 1564735)) (lf 1135039063399415980) (lf 954852740864573456)) (node (node (lf 12684861581) (lf 1062927584632930318) (lf 12684861581) (lf 12684861581)) (node (lf 50033081294923) (lf 1125990074983694372) (lf 50033081294923) (lf 50033081294923)) (lf 9372081034555501134010) (lf 810742501865848876)) (node (node (lf 130304007577765) (lf 10066509844) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916741) (lf 13288128550) (lf 14295916741) (lf 14295916741)) (lf 3309863) (lf 1135019269370642508)) (node (node (lf 34638307680279) (lf 945866977925742612) (lf 34638307680279) (lf 34638307680279)) (node (lf 1135026967093543068) (lf 115461874925636) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3539287) (lf 134149076582420)))) (node (node (node (node (lf 13490135185) (lf 639588114242846732) (lf 13490135185) (lf 13490135185)) (node (lf 12416639145) (lf 16778215444) (lf 12416639145) (lf 12416639145)) (node (lf 1925315) (lf 9076861042636729712710) (lf 1925315) (lf 1925315)) (lf 3244397)) (node (node (lf 1237015) (lf 1098955282677284876) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 891797393312628762) (lf 1564857) (lf 1564857)) (lf 68727329169461) (lf 1135014318682636312)) (node (node (lf 270353) (lf 90169483231246) (lf 270353) (lf 270353)) (node (lf 112713566560397) (lf 7748524313849688014884) (lf 112713566560397) (lf 112713566560397)) (lf 140204578889919) (lf 918833290969448500)) (node (node (lf 3288719405) (lf 891802890870751252) (lf 3288719405) (lf 3288719405)) (node (lf 118211594469526) (lf 1126034055449444390) (lf 118211594469526) (lf 118211594469526)) (lf 3375413) (lf 1144052856904466556))) (node (node (node (lf 24740957921293) (lf 76969169551372) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873651) (lf 9076536757075279380502) (lf 8254873651) (lf 8254873651)) (node (lf 136904835670185) (lf 9224480033421971603530) (lf 136904835670185) (lf 136904835670185)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 9076680866765797359628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 954875284611965122) (lf 7453367395972985421850) (lf 954875284611965122) (lf 954875284611965122)) (lf 136905775308983) (lf 981874339434151964)) (node (node (lf 161631833538599) (lf 1107963581577969678) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893189830) (lf 127554355527716) (lf 13893189830) (lf 13893189830)) (lf 3211535) (lf 1135007172595253302)) (node (node (lf 16174686377) (lf 135247849373716) (lf 16174686377) (lf 16174686377)) (node (lf 52232909840411) (lf 13556596786) (lf 52232909840411) (lf 52232909840411)) (lf 3293509) (lf 9297978751853001097240))) (node (node (node (lf 43433863553039) (lf 7453160222693544607756) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 7453367393773962166294) (lf 4094009373) (lf 4094009373)) (lf 137454793089226) (lf 878285499884830736)) (node (node (lf 8043618171440365453450) (lf 9224434963340837355532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 135250265948186) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136905574121656) (lf 1134996726899245086)) (node (node (lf 163834346553388) (lf 127552879132686) (lf 163834346553388) (lf 163834346553388)) (node (lf 8929206034056162730178) (lf 135247849472038) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3293467) (lf 954873083104755784)) (node (node (lf 93091568025198314593222676) (lf 1062957271447273492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407790235) (lf 1126035154961088562) (lf 138003407790235) (lf 138003407790235)) (lf 3457357) (lf 9371783745845017919518))) (node (node (node (lf 11879456909) (lf 7305649320498383061004) (lf 11879456909) (lf 11879456909)) (node (lf 4228309023) (lf 129752439291926) (lf 4228309023) (lf 4228309023)) (lf 13577380161132188794928) (lf 1116982327450206224)) (node (node (lf 34636696870935) (lf 1125977980355641358) (lf 34636696870935) (lf 34636696870935)) (node (lf 113813212455051) (lf 945846087204618276) (lf 113813212455051) (lf 113813212455051)) (lf 2072701) (lf 981879287706239020)) (node (node (lf 130303739076749) (lf 738675003700232212) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497220) (lf 945866977925742630) (lf 134154714497220) (lf 134154714497220)) (lf 3457321) (lf 963886881576763476)) (node (node (lf 65425170161703) (lf 1098989367538040852) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376087583) (lf 127556503011396) (lf 6376087583) (lf 6376087583)) (lf 3318163) (lf 1125984577425514522))))) (node (node (node (node (node (lf 1597579) (lf 11006910500) (lf 1597579) (lf 1597579)) (node (lf 135252682399894) (lf 14093533204) (lf 135252682399894) (lf 135252682399894)) (node (lf 6375989279) (lf 134153572876356) (lf 6375989279) (lf 6375989279)) (lf 3539297)) (node (node (lf 115459056910483) (lf 9002749775282748817420) (lf 115459056910483) (lf 115459056910483)) (node (lf 12819325103) (lf 738675004639838234) (lf 12819325103) (lf 12819325103)) (lf 132506990739632) (lf 878300893584719896)) (node (node (lf 87421577519247) (lf 82472901722126) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634058124478159274122) (lf 1125990074983792676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 14020102025498824900668) (lf 810743601377476654)) (node (node (lf 1062952877965025420) (lf 909811792090447892) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 47834326425623) (lf 1098993765584617510) (lf 47834326425623) (lf 47834326425623)) (lf 3309867) (lf 1135023667417153620))) (node (node (node (lf 13423149200) (lf 7305550241306580729868) (lf 13423149200) (lf 13423149200)) (node (lf 16711622837) (lf 693636809342795798) (lf 16711622837) (lf 16711622837)) (node (lf 16577798375) (lf 115462277578826) (lf 16577798375) (lf 16577798375)) (lf 3482023)) (node (node (lf 1252030385236410391) (lf 945832893065084940) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 104466222612656) (lf 1107970178647638042) (lf 104466222612656) (lf 104466222612656)) (lf 1135043461982863540) (lf 810737553593761820)) (node (node (lf 3557105701) (lf 891790796242862094) (lf 3557105701) (lf 3557105701)) (node (lf 13758931085) (lf 7748542328248197529636) (lf 13758931085) (lf 13758931085)) (lf 1056893) (lf 981883685752750132)) (node (node (lf 7583703085) (lf 1098968476816801812) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 13153894450) (lf 5973401673) (lf 5973401673)) (lf 3359035) (lf 6715317487938654404632))) (node (node (node (lf 95117487743115) (lf 1044912086343385100) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001528610971) (lf 945838390623125526) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117024664621220008) (lf 137454792163436) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391869)) (node (node (lf 32437673631771) (lf 9224263826554996965388) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 9076680874462378754074) (lf 47834058006599) (lf 47834058006599)) (lf 9372058511608756486326) (lf 1144003926019784732)) (node (node (lf 10920940896786848227364) (lf 8707745986390446866446) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436448841) (lf 135250937036836) (lf 5436448841) (lf 5436448841)) (lf 3211543) (lf 927848738104918074)) (node (node (lf 168229171789875) (lf 115454224252948) (lf 168229171789875) (lf 168229171789875)) (node (lf 12765696389844703002698) (lf 14093533234) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293511) (lf 9371783744745506291740))) (node (node (node (lf 96217938927759) (lf 693631310979350540) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107357) (lf 7453376400973216923670) (lf 12685107357) (lf 12685107357)) (lf 68726792233005) (lf 774708755769425936)) (node (node (lf 85835946946058649289785356) (lf 78067875872782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12101532535098593321028) (lf 891802890870767652) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 68727731871803) (lf 900827139132686376)) (node (node (lf 3020201997) (lf 82466727706644) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1062957271447273510) (lf 1744981) (lf 1744981)) (lf 3473693) (lf 1135017070347386952)) (node (node (lf 134152768102564) (lf 945864778902454292) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794205) (lf 9224263857341322543172) (lf 1794205) (lf 1794205)) (lf 3227987) (lf 7527172402059630149686)))) (node (node (node (node (lf 172045) (lf 134148203626529) (lf 172045) (lf 172045)) (node (lf 3825639465) (lf 1099005860212703252) (lf 3825639465) (lf 3825639465)) (node (lf 12987084340326780502048) (lf 9224480030123436720196) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3260771)) (node (node (lf 3556974613) (lf 882782497342275596) (lf 3556974613) (lf 3556974613)) (node (lf 17114325175) (lf 7748371185964799000602) (lf 17114325175) (lf 17114325175)) (lf 16846348531) (lf 900827138058944536)) (node (node (lf 87421510402190) (lf 7231817309306648477710) (lf 87421510402190) (lf 87421510402190)) (node (lf 42336231399437) (lf 8560172045895129923620) (lf 42336231399437) (lf 42336231399437)) (lf 16980549869) (lf 963877534318641198)) (node (node (lf 4228243495) (lf 10334978068) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215052822) (lf 15838576678) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359023) (lf 1144031966183538774))) (node (node (node (lf 10403029131) (lf 78074720927756) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 9224065673668950442006) (lf 1531963) (lf 1531963)) (node (lf 1621361844068098088) (lf 9003074068540780544074) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309943)) (node (node (lf 118207768879251) (lf 1098955282677383180) (lf 118207768879251) (lf 118207768879251)) (node (lf 1728707) (lf 945840589646479386) (lf 1728707) (lf 1728707)) (lf 66528440148023) (lf 900809546141335580)) (node (node (lf 810742502202319010) (lf 1107963581577871374) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535523139655) (lf 9002920925262728740900) (lf 44535523139655) (lf 44535523139655)) (lf 3252619) (lf 1144013272338382900)) (node (node (lf 11879702697) (lf 108856349081620) (lf 11879702697) (lf 11879702697)) (node (lf 5973385241) (lf 945864778902454322) (lf 5973385241) (lf 5973385241)) (lf 3408193) (lf 7600770210677578252312))) (node (node (node (lf 918820095555379338) (lf 1107962482066096140) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451705688218) (lf 891795194289471510) (lf 137451705688218) (lf 137451705688218)) (lf 893035) (lf 3506557)) (node (node (lf 1270046982769180699) (lf 9076707888363561631756) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 179226167328839) (lf 9002920919765170602010) (lf 179226167328839) (lf 179226167328839)) (lf 113643749955258445950812216) (lf 819744752982736926)) (node (node (lf 128105521160357) (lf 8707754993589701623822) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 107756703334438) (lf 5436416017) (lf 5436416017)) (lf 3408153) (lf 981886984287633466)) (node (node (lf 33538661834789) (lf 134148203626516) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569883) (lf 15570108466) (lf 14698569883) (lf 14698569883)) (lf 3162443) (lf 6863008537417445982238))) (node (node (node (lf 927837190414786698) (lf 8707556834106585333772) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091061) (lf 9076689879462610255894) (lf 16980091061) (lf 16980091061)) (lf 139104396091565) (lf 900809545336029200)) (node (node (lf 103914386186381) (lf 909805195020632078) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012101) (lf 11006165028) (lf 15638012101) (lf 15638012101)) (lf 13946306040904549089338) (lf 1134999476013858856)) (node (node (lf 59926403915789) (lf 945838390622994452) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 1126007667169984550) (lf 64327135158293) (lf 64327135158293)) (lf 3178789) (lf 1080976071694614604)) (node (node (lf 31339772796951) (lf 1098987168514752532) (lf 31339772796951) (lf 31339772796951)) (node (lf 2072781) (lf 9002920942854914785348) (lf 2072781) (lf 2072781)) (lf 3391829) (lf 107756703195156)))) (node (node (node (node (lf 565269) (lf 13153894433) (lf 565269) (lf 565269)) (node (lf 8120639529) (lf 1126029657402867732) (lf 8120639529) (lf 8120639529)) (node (lf 1892547) (lf 115462009143366) (lf 1892547) (lf 1892547)) (lf 3211625)) (node (node (lf 5704491029) (lf 1044912086343532556) (lf 5704491029) (lf 5704491029)) (node (lf 1056817) (lf 9224110711864247484442) (lf 1056817) (lf 1056817)) (lf 68727597867093) (lf 981874339165716504)) (node (node (lf 270367) (lf 7231862345302922264590) (lf 270367) (lf 270367)) (node (lf 12249124497688531337228) (lf 9076680879959936892964) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 115457138711704186634616894) (lf 878301994975412276)) (node (node (lf 12752126127) (lf 90162503909396) (lf 12752126127) (lf 12752126127)) (node (lf 135804116164759) (lf 16509747238) (lf 135804116164759) (lf 135804116164759)) (lf 3277107) (lf 1135039058432458864))) (node (node (node (lf 13624369291) (lf 693631310173995020) (lf 13624369291) (lf 13624369291)) (node (lf 4228341787) (lf 7305649325995941199894) (lf 4228341787) (lf 4228341787)) (node (lf 136905372803273) (lf 137452510462026) (lf 136905372803273) (lf 136905372803273)) (lf 3449251)) (node (node (lf 963870386419851410) (lf 8707745985290935238668) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 5704884293) (lf 1107970178647736346) (lf 5704884293) (lf 5704884293)) (lf 1684415537855774774) (lf 954852741669879836)) (node (node (lf 30239724216359) (lf 1062927584633176078) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104501263) (lf 9002956954059747770404) (lf 52232104501263) (lf 52232104501263)) (lf 3482023) (lf 954863187500105782)) (node (node (lf 11879686289) (lf 129749620146196) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1107994367903711282) (lf 1794139) (lf 1794139)) (lf 3522881) (lf 7600842268271616311320))) (node (node (node (lf 1171471) (lf 675616912469835788) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 1107967979624480790) (lf 8389107771) (lf 8389107771)) (lf 16846266603) (lf 3408255)) (node (node (lf 87421711769747) (lf 9224317869750525509644) (lf 87421711769747) (lf 87421711769747)) (node (lf 963883583378350274) (lf 9224317877447106904090) (lf 963883583378350274) (lf 963883583378350274)) (lf 136905775456441) (lf 927848736225869854)) (node (node (lf 163831125229612) (lf 9224281842053018107918) (lf 163831125229612) (lf 163831125229612)) (node (lf 185823237144659) (lf 129749620244518) (lf 185823237144659) (lf 185823237144659)) (lf 3522841) (lf 1135014320964337722)) (node (node (lf 64324987412501) (lf 909834881834975252) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 1126029657402867762) (lf 138003407855819) (lf 138003407855819)) (lf 3293515) (lf 7896044219945569435678))) (node (node (node (lf 10035389090458612408332) (lf 738667307253137420) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228341807) (lf 115458787917846) (lf 4228341807) (lf 4228341807)) (lf 1135037413930401964) (lf 954870333050617872)) (node (node (lf 103364630364300) (lf 9529622542) (lf 103364630364300) (lf 103364630364300)) (node (lf 1486246156383649867) (lf 882795691481907236) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9372081034555501002938) (lf 837764099630121004)) (node (node (lf 130304007577741) (lf 1098960780235292692) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443416787) (lf 1098987168514752550) (lf 16443416787) (lf 16443416787)) (lf 3326247) (lf 1144026466477916236)) (node (node (lf 30239992635415) (lf 1044946171204288532) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 9002956971651933814852) (lf 6376087639) (lf 6376087639)) (lf 3359067) (lf 137447141023764)))) (node (node (node (node (lf 13490266257) (lf 5534662810227242549260) (lf 13490266257) (lf 13490266257)) (node (lf 12416639129) (lf 1108019656671526932) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 9224434995226674561094) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 30238650343447) (lf 1107962482066243596) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 909811792090546202) (lf 1564849) (lf 1564849)) (lf 1675405039931916340) (lf 734173611149213724)) (node (node (lf 1351843) (lf 9002749776382260445198) (lf 1351843) (lf 1351843)) (node (lf 15906480331) (lf 108862657576996) (lf 15906480331) (lf 15906480331)) (lf 140204511772862) (lf 927840490224205876)) (node (node (lf 3288719401) (lf 909817289648668692) (lf 3288719401) (lf 3288719401)) (node (lf 135254360342678) (lf 909834881834975282) (lf 135254360342678) (lf 135254360342678)) (lf 3391797) (lf 5829855753602429288464))) (node (node (node (lf 42333143965709) (lf 882782497342128140) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 9224110709665224228886) (lf 67623924949019) (lf 67623924949019)) (node (lf 1117024664621465800) (lf 9003074072938827055186) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244411)) (node (node (lf 10330573028833030774806) (lf 9224254819355742208012) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 112163609419970) (lf 7748515301152875118618) (lf 112163609419970) (lf 112163609419970)) (lf 140204310323415) (lf 1080953531236483100)) (node (node (lf 1384489) (lf 1125977980355887118) (lf 1384489) (lf 1384489)) (node (lf 13893189774) (lf 129753378816036) (lf 13893189774) (lf 13893189774)) (lf 3293455) (lf 1135014320695902262)) (node (node (lf 16174686353) (lf 137447141064724) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694859) (lf 1098989367538040882) (lf 67626072694859) (lf 67626072694859)) (lf 3162439) (lf 9371765728147973521432))) (node (node (node (lf 43433863667727) (lf 7748308127873434304524) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 7748515298953851863062) (lf 8389107757) (lf 8389107757)) (lf 1941613) (lf 734172510832263184)) (node (node (lf 8043618172539877081226) (lf 137448349712396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 137449289236506) (lf 1646665) (lf 1646665)) (lf 2056315) (lf 774711505823563816)) (node (node (lf 163834346553390) (lf 134149948997646) (lf 163834346553390) (lf 163834346553390)) (node (lf 8043744303020015894674) (lf 137447141163046) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326235) (lf 954873085252239432)) (node (node (lf 134702591025317) (lf 13153894420) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020317460381850) (lf 7453376426261984362564) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490125) (lf 9371927861033094037534))) (node (node (node (lf 96766755192972) (lf 7453223273088327909388) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228243487) (lf 134150485868566) (lf 4228243487) (lf 4228243487)) (lf 13577380161131920359472) (lf 1134996725959720976)) (node (node (lf 52228882915351) (lf 675618011981463566) (lf 52228882915351) (lf 52228882915351)) (node (lf 129207314800843) (lf 1062939679261081636) (lf 129207314800843) (lf 129207314800843)) (lf 68727732084845) (lf 1080958479508570156)) (node (node (lf 130304812884109) (lf 84664945688596) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 13556596774) (lf 1761367) (lf 1761367)) (lf 3506473) (lf 981901277938794580)) (node (node (lf 65424633159703) (lf 1107996566926999572) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 9076843027138708570180) (lf 6376054863) (lf 6376054863)) (lf 3375457) (lf 1125984577896005658))))) (node (node (node (node (node (lf 1335443) (lf 1125990075454144548) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 1098993765584617492) (lf 1515577) (lf 1515577)) (node (lf 8523603999) (lf 135253084520516) (lf 8523603999) (lf 8523603999)) (lf 3162467)) (node (node (lf 1946361877) (lf 9076536751577721241612) (lf 1946361877) (lf 1946361877)) (node (lf 12819325087) (lf 7231862351899992031258) (lf 12819325087) (lf 12819325087)) (lf 16577896691) (lf 837759151089598488)) (node (node (lf 105014032031887) (lf 9076473702282449567758) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679437) (lf 7305793448880598712356) (lf 1679437) (lf 1679437)) (lf 139105067245805) (lf 837765199141748782)) (node (node (lf 1062952877763625100) (lf 945840589646282772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003799) (lf 1108000964973576230) (lf 65426781003799) (lf 65426781003799)) (lf 3326251) (lf 981902377450422358))) (node (node (node (lf 13423149208) (lf 7453124193896525578252) (lf 13423149208) (lf 13423149208)) (node (lf 12416524441) (lf 7231817313704694988822) (lf 12416524441) (lf 12416524441)) (node (lf 15638257863) (lf 9002956974950468698186) (lf 15638257863) (lf 15638257863)) (lf 3178869)) (node (node (lf 1252047979033067543) (lf 1044912086343630860) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1614019) (lf 1125984577425555482) (lf 1614019) (lf 1614019)) (lf 1117027414004367540) (lf 819744752848519196)) (node (node (lf 3557138469) (lf 909805195020779534) (lf 3557138469) (lf 3557138469)) (node (lf 130305886822541) (lf 8560199067492894195748) (lf 130305886822541) (lf 130305886822541)) (lf 1056889) (lf 1080962877555081268)) (node (node (lf 3288670225) (lf 1125990074983677972) (lf 3288670225) (lf 3288670225)) (node (lf 5973401625) (lf 1098986069003108402) (lf 5973401625) (lf 5973401625)) (lf 3522875) (lf 6420178589958019465240))) (node (node (node (lf 95118293082253) (lf 1062926485121302540) (lf 95118293082253) (lf 95118293082253)) (node (lf 104466222637210) (lf 10066640918) (lf 104466222637210) (lf 104466222637210)) (node (lf 1925227) (lf 137455329034356) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 50029859676187) (lf 8707773006888699510796) (lf 50029859676187) (lf 50029859676187)) (node (lf 1468220762757857351) (lf 9224254827052323602458) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2039929) (lf 878294296917508126)) (node (node (lf 11879653541) (lf 107761669537806) (lf 11879653541) (lf 11879653541)) (node (lf 7583965261) (lf 137449960325156) (lf 7583965261) (lf 7583965261)) (lf 3277079) (lf 954865386523361338)) (node (node (lf 168229171806259) (lf 127550328553492) (lf 168229171806259) (lf 168229171806259)) (node (lf 12765696389844702937114) (lf 1098993765584617522) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3342663) (lf 9371927859933582409756))) (node (node (node (lf 113810124972175) (lf 693631311784656908) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091067) (lf 7748524306153106620438) (lf 16980091067) (lf 16980091067)) (lf 13429788193594314407980) (lf 810737552788455440)) (node (node (lf 10478020867438799962132) (lf 78068681179150) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 128106595147973) (lf 909817289648685092) (lf 128106595147973) (lf 128106595147973)) (lf 69827243499579) (lf 954855490918711336)) (node (node (lf 7315234853) (lf 882787994900283412) (lf 7315234853) (lf 7315234853)) (node (lf 48933972369477) (lf 13153894438) (lf 48933972369477) (lf 48933972369477)) (lf 3490077) (lf 954875282128011340)) (node (node (lf 134153036538020) (lf 1044943972181000212) (lf 134153036538020) (lf 134153036538020)) (node (lf 1745101) (lf 7748542345840383574084) (lf 1745101) (lf 1745101)) (lf 3277139) (lf 8043735281518988918842)))) (node (node (node (node (lf 303117) (lf 137447141163041) (lf 303117) (lf 303117)) (node (lf 3825639449) (lf 15838576660) (lf 3825639449) (lf 3825639449)) (node (lf 2900074) (lf 8560199086184591867974) (lf 2900074) (lf 2900074)) (lf 3309923)) (node (node (lf 5704458261) (lf 891789696731234316) (lf 5704458261) (lf 5704458261)) (node (lf 12819226783) (lf 8707601877799440515098) (lf 12819226783) (lf 12819226783)) (lf 16577880275) (lf 918823944382414872)) (node (node (lf 104464276209814) (lf 84671925010446) (lf 104464276209814) (lf 104464276209814)) (node (lf 59928551710733) (lf 8707745998485074772004) (lf 59928551710733) (lf 59928551710733)) (lf 16980549821) (lf 1135002774548742190)) (node (node (lf 3154436111) (lf 1098962979258581012) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038389123694614) (lf 1099008059235991590) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162419) (lf 1117012565295038554))) (node (node (node (lf 13624254603) (lf 9002650696090946486284) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487963) (lf 738672804811276310) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621357445551554600) (lf 9224434997425697816650) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375481)) (node (node (lf 100615985504407) (lf 1125976880844259340) (lf 100615985504407) (lf 100615985504407)) (node (lf 1613893) (lf 1062934181702942746) (lf 1613893) (lf 1613893)) (lf 69826975031351) (lf 900827138327379996)) (node (node (lf 94569275629730) (lf 1125977980355788814) (lf 94569275629730) (lf 94569275629730)) (node (lf 44535523106831) (lf 9076707901557701165092) (lf 44535523106831) (lf 44535523106831)) (lf 3350935) (lf 837769597188259894)) (node (node (lf 11879702673) (lf 111055640772628) (lf 11879702673) (lf 11879702673)) (node (lf 8120901705) (lf 1044943972181000242) (lf 8120901705) (lf 8120901705)) (lf 3440961) (lf 9297870665461944008728))) (node (node (node (lf 918828891648401546) (lf 1125976880844013580) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548349) (lf 909809593067388950) (lf 1548349) (lf 1548349)) (lf 8255266891) (lf 3539325)) (node (node (lf 1270064574955225115) (lf 9224281840953506480140) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 127007486189767) (lf 9224281848650087874586) (lf 127007486189767) (lf 127007486189767)) (lf 113643749955257345633878072) (lf 837759151492251678)) (node (node (lf 15637749925) (lf 108861181181966) (lf 15637749925) (lf 15637749925)) (node (lf 7583965201) (lf 108856349179942) (lf 7583965201) (lf 7583965201)) (lf 3424537) (lf 981891933633462330)) (node (node (lf 64325524299827) (lf 135247849472020) (lf 64325524299827) (lf 64325524299827)) (node (lf 16846119115) (lf 1099005860212703282) (lf 16846119115) (lf 16846119115)) (lf 3195211) (lf 7379517371482252951582))) (node (node (node (lf 927837191354310794) (lf 84671790792716) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12684992669) (lf 9224263832052555104278) (lf 12684992669) (lf 12684992669)) (lf 132507057627309) (lf 900827137522073616)) (node (node (lf 10537361549) (lf 945833992576466958) (lf 10537361549) (lf 10537361549)) (node (lf 127556839325892) (lf 1098968476816818212) (lf 127556839325892) (lf 127556839325892)) (lf 140204713140411) (lf 1135014319756378152)) (node (node (lf 90673421238059478307602444) (lf 1044917583901540372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135043605) (lf 909835981346619430) (lf 64327135043605) (lf 64327135043605)) (lf 3211559) (lf 1117004868713644108)) (node (node (lf 65424767508519) (lf 1107994367903711252) (lf 65424767508519) (lf 65424767508519)) (node (lf 1679517) (lf 9224281871739832057924) (lf 1679517) (lf 1679517)) (lf 3359063) (lf 115454224113684)))) (node (node (node (node (lf 565285) (lf 1098986069003108385) (lf 565285) (lf 565285)) (node (lf 8120639513) (lf 16375513108) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 9076743949046417866822) (lf 1892515) (lf 1892515)) (lf 3309929)) (node (node (lf 46732801187861) (lf 1062926485121449996) (lf 46732801187861) (lf 46732801187861)) (node (lf 96718788214909369626001440) (lf 84665751093274) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727597867061) (lf 1116982327987077144)) (node (node (lf 270365) (lf 7305649321597894688782) (lf 270365) (lf 270365)) (node (lf 13758980293) (lf 9224254832549881741348) (lf 13758980293) (lf 13758980293)) (lf 14093889002893577273406) (lf 837768497676632116)) (node (node (lf 11812593806) (lf 90163309215764) (lf 11812593806) (lf 11812593806)) (node (lf 135804116066455) (lf 16778215462) (lf 135804116066455) (lf 135804116066455)) (lf 3309875) (lf 1135043456478969976))) (node (node (node (lf 909811796654784651) (lf 738667307118788620) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 8254906427) (lf 7748371183765775745046) (lf 8254906427) (lf 8254906427)) (node (lf 136905372803241) (lf 9076897073632771997770) (lf 136905372803241) (lf 136905372803241)) (lf 3506553)) (node (node (lf 1253401) (lf 107761535320076) (lf 1253401) (lf 1253401)) (node (lf 1459212463857270853) (lf 1125984577425653786) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 140204444672215) (lf 963859940924637212)) (node (node (lf 161631296618535) (lf 9529868302) (lf 161631296618535) (lf 161631296618535)) (node (lf 12322848423588720590862) (lf 9076743930354720194596) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3514795) (lf 963877534855512118)) (node (node (lf 16174686381) (lf 311316) (lf 16174686381) (lf 16174686381)) (node (lf 52232909905995) (lf 945866977925742642) (lf 52232909905995) (lf 52232909905995)) (lf 3547567) (lf 7379517368183718068248))) (node (node (node (lf 25840603766799) (lf 7231799293808627335180) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 1125982378402398230) (lf 4094074909) (lf 4094074909)) (lf 15906726091) (lf 3506559)) (node (node (lf 6862900449933387776138) (lf 129751768203276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035941177416278210) (lf 9003074042152501477402) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136905708437688) (lf 963877533244899358)) (node (node (lf 1342130966965370924) (lf 115458251046926) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 185823505580115) (lf 409638) (lf 185823505580115) (lf 185823505580115)) (lf 3244315) (lf 1144016570873266234)) (node (node (lf 64324987297813) (lf 945863679390810132) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 16778215474) (lf 120410684874907) (lf 120410684874907)) (lf 3342667) (lf 8043618172535514284062))) (node (node (node (lf 9731956877) (lf 738667308058443788) (lf 9731956877) (lf 9731956877)) (node (lf 4228341791) (lf 9076743922658138800150) (lf 4228341791) (lf 4228341791)) (lf 1135039063399170220) (lf 963877532305375248)) (node (node (lf 1302559) (lf 1098956382188765198) (lf 1302559) (lf 1302559)) (node (lf 1486246157188956235) (lf 891802890870865956) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9372081034554964132026) (lf 918828892922937388)) (node (node (lf 103915460010125) (lf 1107967979624251412) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319301) (lf 1107994367903711270) (lf 134704470319301) (lf 134704470319301)) (lf 3408169) (lf 963883583041880142)) (node (node (lf 65424633258023) (lf 1062960569982205972) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087631) (lf 9076743947946906239044) (lf 6376087631) (lf 6376087631)) (lf 3391835) (lf 137447611514900)))) (node (node (node (node (lf 13490266265) (lf 6051171644292049518604) (lf 13490266265) (lf 13490266265)) (node (lf 16711622839) (lf 1126034055449444372) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 134153707094086) (lf 1990851) (lf 1990851)) (lf 3375473)) (node (node (lf 47830836387863) (lf 1125976880844161036) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548473) (lf 945840589646381082) (lf 1548473) (lf 1548473)) (lf 1675407238955171892) (lf 756694358065217564)) (node (node (lf 1351717) (lf 9224110705267177717774) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 9002902910864219226148) (lf 13758980237) (lf 13758980237)) (lf 17114808510) (lf 954862087988478004)) (node (node (lf 3288719377) (lf 945846087204503572) (lf 3288719377) (lf 3288719377)) (node (lf 135254360244374) (lf 945863679390810162) (lf 135254360244374) (lf 135254360244374)) (lf 3424565) (lf 6420151563962208682000))) (node (node (node (lf 3020136461) (lf 891789696731086860) (lf 3020136461) (lf 3020136461)) (node (lf 8254873627) (lf 82466727837718) (lf 8254873627) (lf 8254873627)) (node (lf 1117024664621465768) (lf 9076861049233799479378) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3277179)) (node (node (lf 10330573028833030774804) (lf 7453376395475658784780) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 116561655931074) (lf 8707745992987516633114) (lf 116561655931074) (lf 116561655931074)) (lf 9372063017957968363734) (lf 1116982328255512604)) (node (node (lf 26940786663461) (lf 7305793436785970806798) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893157006) (lf 9003074047650059616292) (lf 13893157006) (lf 13893157006)) (lf 3408145) (lf 900827140340645946)) (node (node (lf 32439284441139) (lf 107756703334420) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033349713947) (lf 1107996566926999602) (lf 50033349713947) (lf 50033349713947)) (lf 3211591) (lf 6715326497336932417564))) (node (node (node (lf 1216014783430656015) (lf 82472767504396) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8389107741) (lf 107762206408726) (lf 8389107741) (lf 8389107741)) (lf 68727060930637) (lf 878287698908119056)) (node (node (lf 1286173) (lf 675618010907705358) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 9224470999834437779482) (lf 48933166964805) (lf 48933166964805)) (lf 69827377979483) (lf 878297596123529256)) (node (node (lf 1417261) (lf 693636807732150292) (lf 1417261) (lf 1417261)) (node (lf 8929188018558074372242) (lf 891820483057057830) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3375389) (lf 963880284506996808)) (node (node (lf 134702859460773) (lf 1098986069003108372) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794261) (lf 7748524331441874059332) (lf 1794261) (lf 1794261)) (lf 3359055) (lf 7896044228741662457902))) (node (node (node (lf 10403111059) (lf 7748371178268217606156) (lf 10403111059) (lf 10403111059)) (node (lf 8523341871) (lf 135249997512726) (lf 8523341871) (lf 8523341871)) (lf 111225898279994892218925104) (lf 1135014318145765392)) (node (node (lf 52228882915343) (lf 675618012786769934) (lf 52228882915343) (lf 52228882915343)) (node (lf 8043708269824413548682) (lf 11006263332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 14020102025499227619436) (lf 1116987276527599660)) (node (node (lf 846773498580074636) (lf 84665750994964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426915254355) (lf 1098989367538040870) (lf 65426915254355) (lf 65426915254355)) (lf 3195179) (lf 1080980469741125716)) (node (node (lf 93696104730989123407757334) (lf 1126010965704917012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604055) (lf 129755526299716) (lf 8523604055) (lf 8523604055)) (lf 3408225) (lf 90163309215777))))))
set_option maxRecDepth 524288 in
private def p22791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c2d2833704820efc17c47dd831e062464e8139126604f400b800f1742229c015807700da1f74012832b175e0b741644d918b560a5a6c7c1f70c19363614b85b70b69362e0fb8d89828635aa2cac1c702ba160e2c185948a8b07dc30685451665361e082806a8a8b103c304863b0ade07dc64d85451acf054c09d4d65805601dc0274545993608e411681f7081e182c31585810c1e17ec2f485d50c1218ec2a2860d02b206240c7891b152235941da8d1514720e1c0538355011e268a6b2c35905f20e1c1958cc51471345603f81051a29183620786090c1a18ec30e856f0b2a04e409281c28c7b103c640860f0c1617ec31585e90c7a35941ac4cc58062359a0ccc3831989065e0cb829d0331321e1858c869b0b122c211461f8c3e1636329858c998b0ef46624c65870a31926c1c491084536060a18d7a9aff07240e24d7d847a32126bdc1d3025114f62fd853c9af30e241664d7787820d626bac4c9096535ce1eb83048c7f187431f4d17827a333a2fccc530b0d14562078d170ad90f161e285150bf2180c32b4d718b8a0b326b7c4ed19a60d626b6c07f020a02d2655ccab06b135ae65281389ad307d46404d67820a01ba308c611081d359625784ec9ac70ed462c4d61847e31726afc415057935760c78c509ab70c1c6274d598786113c6384c63881e318c16446518a46152c32986510a2d355e08b808b042602fa6aac1b500f9354e626815688fb14a423e447b834211ea6a8c1b50309353e12f85029a9b0ac41a283149a97045c12980c901cd352608d803d01d5351e08b825b007603aa6a2c525093614126a1c1d303ae270266bc18d19ad35060418d3680e706a41a780729a7f121c69ec42508451fae68f87c50a091f6e15482e905791f1e12f850501ce1f1632685678c06159a3e0c2e9004d15862b087c70f8a032c3e045618ac21f6c06387ea98ab0aa4040848b18a9335666a847e8fbb0ba40124561819203143ee454d847e056a15fc2a905d20afa298c11701ce1584298854d017d34ee12f85011a3a1332691c0311a4515ee10881170766022405d45518aa218942bd4d31823234c269cc07f1a6f00b4005454f8c6a153a2d0c6530b4117b62f680e89a6b18dc2a9c6030aa534ce0d0847e9a3f097c0754541892e347a29ac5350a8115a632985689a6302fc69280ea9a5f18ec3144d2d847a3202695c3551942070a022c045001504c608e81308a870bb415e45398a72150a694cc63081d14b6207822d0a59167e08b859e9a4f181c2074c4f881e313c17a4d258ac2191c2a646238a6a188a691c07f0015348601a800a9a3f09642824d1d8c62191632386449a3714d42bd81448b7717ec2dd45558a72155268cccd90c61345e31c86069a2b00c406e4d1384761f9a665cca5027515d62ba8ccb059534460fa852a8f4f020c018800a8bbb057c6284371886e136a16dc2a905b5016e20685dd06e1016602d80590f4d343e24484229a170a9c6854d0d83f207f44454d0b87be0f8416047b58f5a015c3da45ad8b5a0a5a628c40f18a20562684c18f026d341e15382be9a0b07d44dd4d03805a012a64fc23b038d18ce29c86048c03327c2a245338a6618ca2f6c40d0ac2191c2ff40e599da03922eec5ff0c8e17b229bc5370c0210322c5c25d08ca05bc18a858b0c061772680c5890c4a192a67fc6530ca133f631d854496632ce41df8b308b3b191c2ce4cfb81a633e62f285578c56155a67bc45508e933d621d84da825706cc134812b02fd167e07581db0ac618d42cf4cf3891a108a678c455084533be19982c899db159c14b85370b6533ae1418246997f32fc2a24ce98ab2160e30e858299cf114c0ac4ce588a60bd463bcc7702b5338e226815a99c317442f24cdf9896173a661c38519860b2a66dc25f19b5337632985a48a33148c28c4cdb8a4a0a5c07585ad19b3191c2b04cd78a5211f466ac2970c4618942d844678a4a14a42334cd38bca3346315863c8bdf194c2f746198c721862667cca5026d317e304840e8a8f18742a345c58bf61712296c60b0a5a317a2c3c18f02b914be297858698db31b41644ccd8a5e15d2665c52f0b8d14ee31d853a99930e4c05a4cbd866632f2295c52b0275331e66082cc998b0b34661c359198316fc65fc63b0bc532f62258c588ba318ac2e84cbb86d232b265cc2ab06360b0265bc5810a5a17941ab4cb581c20342659c1c5196332841ab4caf8bf617a2655ccab081d32b62078357195718342f3c61d0bcd32a6173843c994f08e46404ca5881e15bc31d860899470d640e38ca18bd217ec2cb4c9f8c76164264ec1430271326e0fb8c81881e32040e3452b8ade14ac2c881c69933070409d8c979896164264ac1c30b2214ac2b78138992707dc0e34c918c1a103a647c6390ad932366448c8b9902103a644c1d30389321e2258c70989f313c2e84c8583aa320e20781c51903183463fc61d0b2931f6629815a98f700ac0364c79860e31c262ccc5905f131de2c28c758bf61752639c30b05ed31c617b8c5998b21742637c2cd18db31842e745b98c7216e2635c239038d31a6015807700d9319e015800a98cb103c1668c638c12318631d85be98bf16040ad4c5d881e31440ae4c5b8c56160262cc52d18af182c207441b8836106462ac39306c5314e2078c518b02313e315860a989b15fc625c63b0add) (ReplayFast.packedGroup 6 0x13dc62b8c5b02b2063c0c4840f18ea023c22e8307061e0c2c45b8947005601dc0368069009e0134195826f05f206041df82a303662b040108105018113de576808f058d13d600989aa858f005c5b3408f811e0b1a1d6c52f02b1085627b841909e9023e63784dd0c3e2c741c1840f195e0d641c18c5f18c20b34199891b081e32bc2fa8a910656315c62d8d2f189633f41da8633147207f4053813b096a12cc09c8355075a023c0c682150bbd31be1a8840f195e31bc0b182ed1b3931be0b3861f18ae316c0ac818f0312103c63a835107060e1c4a78a6b02c60e0418382f505ee0cac1df8cc51591187e2078c7506a2058c21382e70bfb0b5c195847d8c120bd20b1c45d05e213740b142c795da059c23e8c5f081e315c6308c75195e316c2cd815b02b209d42fe842b058e0e0c5b9447d88fa10446da8d1e88fb36dc23e8413081e315c63a8c5b0b3635cc6cc447d9b6e059c6dd8c5f081e315c6308c75195e316c2cd815b02b209d42fe842b058f2dcc1ac82c705ea11a4637832d034211f430f8190858f182417982dd058d36ee6db8d1f881e17f417382d70656347a6b9c40f195e35ca6dbc3831b6e104c2078c5718ea316c2cd8d9916e636e618387da9b33059c6cc4db7870617dc6dac37d05d20b626d9c015132936c667e80a89acf07dc2ca462d98be32046258d668c1f183c31641fb831e04ea0ecc1fb03de07626d7ccaf06aa0acc1654d299a520b2a6d6c30b189d36ae6838da987ce0af26d3c441087a369611484d69a3f31d465782f5060e347c15d4da38bee2b926d0c1d30385367e1b28d069b3b347c6834d9b82d60c3c6ccc309076a0bda6cbc18f02b10c260ad846b045a0c226caccaf18ea364e1df841b06ae0c1c1b282c09ae70c1c68f82c09a9f057c6a78d57827a04ba6a7c30708c60af416e842e893b132424e4d458c1e103a637c33318de0bd269dc2bd05820b741b282cb1a6733041aa4d1f86ca0d5266dcc571922316c63f861a993b090c64e4ccb838602441aa4c9d848a0a92628c6310c8a14025d7c5790b1d2e8619282c09267072425348a787060e1c51a4801802a265a3ffc36906da26623f5cb1306d626923eecb07002a266a3e3c5f505f21ed61be832b05b5194e1df82d705b20cac1be82f919c217d2328c0131415191e009801713b118ee244850909f118ae11c83368c3708e4314461598be34bc25945df8bbe02fa2fecb8b081e31d465786150bfa2a8c1df82f706ae0c1c185836505822d9a2fecb570c56324463f8c5718b6103c6578c7518be34bc630835506ca186c52381f9038612cc0e484c7099217f45c9461b86b20ed431c861d16e6186c17a832b066618cc4944639913218d600689b68c67331468a8189045a057230dc35905e60b3430d462b98ae166c62d840f18ea0df41c1838716e6291c30e889902d60c3c312815b08360bd427d822d076a0cac16d8411082613e2314c1c502b6189e0e4815f0265186e187830b111e2d7c153861a8c4b05ac187846a8c3b0aa430dc11d1a7118562f48aec8c270cac17a460f995e0d52305c2f505ba182618382bc8c0f338417b4605823a343a300c099011e070c30080a68c070aa469c45ff85d2008a2fec489094d17ee1df823905f2071c2cc85d68bef004c4d645f5877e0d622f8c333059917a600989b68bbf100c32840e5822e03922edc5251a75176608b87ea8b3f095c2cf45d5822e1f1a02cc0590f69172e08b8cda8b9300d46b945bf875a355a23dc52908f516de2928d4e8a83149c2a045b58a5234ca2d9c1171a3d133e29384ce8997149c26540e9822e03a2073c11701cd03ae08b80ea8a2f148c28b4071823601c2266c527099901d608d807488ff14a423f40bf823202fa05dc119017502e608c80b8817b046405e45018a4a1402282c5250a0913fe29284fe8a07149428145a98c0617c22ccc5a90b3115762d4855c8ab717ec2ad45498bf615222d8c6250bb5162631285888b5f18d42e545ab8c8e17da2d3c6470bb1169632985f48ab318742ac459b8c56186a2c0c63b0c2915e631c86268adf18e4309440f8c1e103a206c605081915b62ff840c8a8b17f420642978b660a5a1fcc5b1052d0f1629283f909be0f122a1c2a718cd040608a810082070454081442d84b23512039c11b00e50af615382bc86030aac18042c1854e0b021afc2ad06bd0d76156835c86b70ab41ad441b88a60bda15dc2a705750b6615482d885ab0aa416a42d785520b5a1b0c2ad06c10d8e1568362860b0aac18242ff85560bfa181c2ab060504be08e812e876f020420d412d823a04b2099c11d02650e06153854286ff0a5c2d7834b8c6a15e219bc1c70b06056a184c4fb09f1076614b840d0c6616d20b1c16303b20b8e57c8013138507666c78b2a82c715140b18afd002627220b1c16302d32bec00989c482c707640b1816718a1058e3ff8801081e183c30585fb0c5617542f4858102b205740b18169199607ec0f782970b5616d432985b70b4a181412083bf06b20bdc1c0837f061210320ecc18d031e2bfc0b3840f0c12183c30586070c7617ec31586390b7e15bc30a86290baa17a42c0856d02b61f740f781350252005c00989c704a20b8c1ac83b7077e09042d385a50b6e194c32c859b03b2132421684b10a52145a171c38107060dfc2568431085a0d2c17185c90ca6)) (q (ReplayFast.packedGroup 6 0x60c15081869c9f0aa4155833a84fb101420186d705261e32081c05704fa040a726c217099936be2e28dae9c970f041ab417982f205cc152417182e205dc152430180660ce41804e49870a0d52723c293022106c60d884729c8b0b041ef83029c8713f424f4c6f877a31ba6eec4271bb939060a5812e9c7f052c098455d8aba175a71ec12f04d204c271dcdc5114533861de8ce09ae30f546b84ce185f233841ac40b3851602cc089439788520e5a71cc48308e538de19287da9be711446f94e3587aa0c0a25dc4bb0b3538ce0408395091e0d7a67ac22919e938c602184651c5f03a43e28502815f02bc0604e2d8422125c2664397872e0b6a692cd25017538ae19382bc849b0f841f38360849708ec11f897e83cf092c14c824c83cb079c14f81e49c530c1c195830082af355c0ab4e278476320a712c5990389388e19582c89c430ce41824e1f86da32b23dfc2810a2d1e963df809f0f49387604183d901b1386e03b80229c330e1c6a24e1780ee0132039c0e900e614d42b24e15860e3592709c23f02b938460fa81c29b0f00c46c34e0f84761652706c39306c5382e1df83569c13113419b47d5806a0f5c181453d82ba14f403047a98faa1f3405087a89c0f00bc0054c4f8896313a636c33318d938161c18d448c2b07e430a4db584be17b601e85ec88d736d42354e038af2349a700c23b02b915ae29a856a9bff050c09b43ad88a60eb26dfc13d1b7d0eb61d682f49bfb0b846314dfb86d235126fcc30d189d37de03b804a9beb19142b64df384763202655c3bd195537c664581c285f70bec0054def8476114464d4cb19962070a2c0cc5f0b0210c2636cc6d05e937b622a86049bd700cc0054de989220f6404183608c27109c3094de7802a20ea6f2cb4d002a26a26f1c01512c53786097813102be07241684d678472359a6efc6450b5937760a786131b8204ba2eec18f0bb9376e0b58c7c9bb3063c49b4dd7802a272a6bfcc5718b6056c0af8c9118fe35fc0994dd5831e2d9a6e9c2c106ca127a6e8c3d9010635c26abc15f1aad04b60968dcf85420a8c0f14dcd83f2071a6a0c2ad1a811e9e15687a69b9709a40d582a49b9300544d8443f890210fa6e3c14f025d345e0fb81c28bbb345c2ee812e9b8b0c3c18588a09b870da44dc4dc1836e12026dfc1c9026136f60fb8db7827204f46db4dbb98ae103c2e885c5057136e60a781309b6f33140984d9b953200544be48e5924600544724d9994b200544b448d391a600345024d9586660bd26c8c9471b17005447a4c73877e31ca6bcc93f002a23aa0f7c38703dd357e1c182ca997b0b9c6d54ca798ae103c2e88caf05ea0d54195837d05a9324e6ca840e8f8f0efc62b840f0ba232bc3e3480390062d7a402c14d03bb07740984803802a26b2316cd950c4b16142cb861a8c27053c1758440875b0eb42eb460b83ee28c2304c49107960d822fec4f3051a14822cdc21f09ad12c600a899e85730ccc15c4331802e0cb600989d68613004c50042d182b608162c181c48407081414d82028573182c16441d98472324a047c2b904820ae40478b110c260ae40ec808301022a4451c8ca715fd076630982b90bfa2c74401880518be34bc20785c518ae166c2e88c5b05a2246c184841d0a86220c0b5830f0c4a056c0ac82f505ee13ec12a822d03160cb419883b5042a35c4289837d09620b2c25a83af03b10c2615c86130bfa2c7420785c50922315c2cd8c5b15fe07dc65e8609079618b41844cbd85ba0b2c1be83cb1ae1329e0fe8ca6811f0ae40474be183f2329a2fec2b904820ae4047849118ae316c2e8859b162217f42088d9b11060ba41928d5e8c330dcc160408f811e2cca309c2b915d917361b98ba08573005c15c447983fa07dc47f42d1866632f416683b506fa35c215cc08f05a217343098167095617a462b840f18b617442cd85c502b206240c7800f057222dc4a38be118d20cac16682f91af20df41da8a5f010235c2234c089017d0ae60b3849107020c1c17b84691b320ed423c84110c320ae41bb8da697e70c1c160461397e6059c62b8c5b02b206242e88b83031e255c00782ed11a618243098c688b9b17342f44d73802625ca30cc36106b602041cf45cd8026282c6c589ca88fb004c4f542d7802626c2168cd9105ae1044209842705a2315c62d85d10b3636643048d7285af36440b3808f1b6e11f4248839305ae2d9c52f81fd0c1a2e9216bc4ab05ce0b5c195860905ea1734647861908d611a427d8479088210f409e82290252135c0e48377095111f65f982e705ae315c195847c9b6f315c2e88d730bfb0ba42fe4db58c32349a23ec5d108f936466c884110826109c62b8c5b0ba2166c6cc8db91ae5364616c82eb1b2136861f484f89b3b0ddc1604d9185b20ba46b9cba516ce362c5fd4d7189220d8a68fc2eb05ad33761998d70998b07240e14c6f85f2205667083568c670db41aa461f83a231fc0e2453d8a7a16122efc1f91b41058e1768d06811f023c0b1846689ef0bac16c44679622090600a89a283df07f4054416389ee023c26e816718be103c62b8d2f18ea316c2cd815902b6119c0c6818b045a177c17b846b076a0efc27d8255042a144c0b184b503ee07bc1208cdd002e20546c8416389ee103c63a85df05ea0cac047835106fa0e0c00b8be102c6109c16d45df82ce) (q (ReplayFast.packedGroup 6 0x3dea7c2c01111253e0e2788f81851214827bfc611199a25cc4db8f7b13953df60ef81329ef707d46f88dbf02713de625484a3044a13627bbc4591ae93dd662d85990c353dce11e8c9a9edf13ec7b74f7183f237ca6c1c4591b053dbe0e484a89513004c5444ad183aa2c7a2c7c58f0af2127253aca7500fe02045684a759452020c53a4f31802e3cc27b6ca05010225ca7b5c01110fd3da616c8cf509853d9e0ea8df082b3059c0ac4e1582be38527b2c07701de01327b1c3cb06ea0d6a7b0c39105b53d7e1ed8e708abb106c2ae80d29ebb3bd40e34e7f9cfe00927adc18f1bfd3d660fa8f57994a07ea7aac3db06053d4e0fa8b709ea3000474a4d75879e3d42307c38703f2183c6ba4f51863e0c0a7a7c0f919f53d3626483870c2933ee67d83569d2b0c0419c8e949e9708e46884f49831e14aa7a3c4c31e8b0a3428f46078896181a7a1c44b1a89292e5258081173d3c4600a8f108c0f0c2c303421f843e136a7a0c01312cd3cfe585808114653cf604a80d09e77020c03f8a5c9e73259c04089d69e6f258c04089b09dfb3bf44b14a27957a02045134ea788a63a9a79ac0c3010936be1c285f4991326c4041897c8b07160c644458d8152032c0e342c58616103c6388daf06a60b120c8c58d03213cce4f9808313093cc64b08081133d3cbe0fa89949e5b0b8475b4f2b9406020c4c54f199e563c64040895e9e57030c0418f189e53261403f896a8c0f0efc3038e0b86d2382a793c017002221f2792ce2318d120d600a801110693c8e00a801110813c8600a89fa9e3f005c7814de78022379a78ec1d503893c5e00689d6816f02dc78b4f1b8026210a78cc96d00fe261a78bc2dd004d3c5600689be9e27003c009883a9e1b003c7864f119a6621e2787caf5001e2282699c00f1a653c36009883c9d73005c75c4f0b83ae2f4a784c3691c913c1e00b88768b4b16942814cc19d6e33047244ddb889a376a699c00d1331215e1c283691a663ada419c833002200344b3483390ae00544194f059e0a004400689da9e0b22d400a8846917b22f4008800d13c122f645e8015109d3c0e0088015106d3c061b5836914213bfe1b5836910953bf603f897c9df720cc03f88349df307444254ef78026212a2d2c6430b4a0f1a64bc5bb192e3b4277ac0d30ab6165a779c01715f534460c78d109de33b9457a4eef844a078a400c017100136ce00b8db29ddb00544d24eeb802a2712196c32d161512c600b84b09dd30f6c1824ee7802e3b9600989be9a5b11246964ee380020c7c7558e749c4b08e47124ee1889a059c11c8c7c9dbf2b1c11c8baa97ff11345ff4ed182863b426d8cdb10b213b7603b80209db7259403f897e9db308e40ad4ed7878211246564ed592c23b4e03f897a9da307d409c497592ea01fc4c74989931601fc4b8496f92de01fc4c44ecf92e63b3603f898c9d972ac403f8a529d9311345e84d5f98c2357a763ca3900fe2a42762c5c5059919062cc86409d87005c4ea4e1b80ee386a760c36f1879386e70d8e7d9cfa009275fc0c100413af60008ebc859b0e141664cc7870a331c7244ebd80ee31a40358ebb851e043a75cc01512c13ade1c282ca9d6b005c75a4e7b9cf62452748ce91122a3ad600988e8809f012c1f7804e9d670df427b4eb185d6009a757c26903013ab611284da92ab114c22889549cef13f42248e7692a3114c4a84ca199420d52755c3e500a13aa614182a49d4f08e46464baf88a6254a49cc35f07be0d8a0becbaf11ee074449c417582fa05d41524ea58a2613025d7c1d303ae239a24fcbaf093d3a8e1df823919653a4e1df82f6997f32fc0534e8d87be0f9c1814951889a25424acce931d1a2562749c3691d253a860e98d169d3f0cac68f4e5b9cb638d274ec37d1a8936b667e80a68b77074c70842c588960c2c20785bb056e36b41628dae9d370ef42278cac9d3308f41e08ca29d2f08f41e08cb29d2b0f841824e9386de23ba748c0171cf53a3e06f815f00a13a361b4836b11ed3a2e22985dc8353046c0d441a78236069a6d6c44b1b5917ee22985fa874f08241d3408f8896023a2ecc25f0bb1398608e8e609c63097471845d58a4a1752736c4251cd939a622b8e6884fb0ff413e4e4d87663932706c0811c1939760178e5c815f08740574e3588b238d2744c45305e90dc611483709a3f109c68f4e8785261472742c29302253a0e11580c09d030ed41be83629cff002c011807f1cfb089c0604e7b802a238a73cc1ab032516860bd812e8a970a8c15081e0874f09fc1d380a1095e04d405e81ff0b42152a29cc39d013602f2206c34d0a72103266ac43709050d3e2468cf0835306a41a78cd4834f069c1098d1b9a360fe273bcd270af2127a73ac02f060539ce19387da9ce3115c0178321060539be0a782ee9cdb134421e446b889211aa29cc5550a7239b23dfc4070f7d314662884ce9cdb02fc07080749c8b0c6c7224633870618ca3ffc3e10c751fae3ff87ea9a530b846944e6b801e005c18a4e6986320c0a733c26903c139966bb83c119f5398e22a84890a0e13e2730c1830ded172615580830b920f5c20c83629cbf128c11284a89cbb0c6c17f4e5b8922093272cc36b06ad334e1ab8cd309d5395e21382e7088139561168cb29ca71344252446b89fa11aa63bc41b08a631da728c25f0a01061e0bd81328307) (ReplayFast.packedGroup 6 0x7240e285910b26312c62d8157026d04660988133027a057c6a98136814b045408c80a49137226c5778187171d3a8e16e8eb69ccb0ef41858c769a27260c03f896881c7038c6898d77802a2742689c0e3055e005c00a89a7117a336c2238453089a27fc50a817b1dc529261c18a489a0300544f8463d888e03f22d1c5c5195e3adc1598e4881c7375c2d184931d46114431e8d0106d63b5c0714d0188a2336c4ca463d88a2344c1e0823d0c79229e32285048c7b18f445389ba8b470f042288cbb002e168c77648a7890e229c6564cd3890e13442514a699ea629a2453c365192218fe63f863f114e071265ac0a31aed229e7b784ea8337229c0fc8e9881c70f04725823f0bca334c2ab8c5b196a0344709815b01c6066c2828d0102dd35be2298f648cab113c7b240fd870a3e0c6a240fb878208fc6bb8e651ade179407d80fd0aae316c28c80d102b6004432a825b19b203aa7c1cc5f18c20acc75b4f7f829e16827b2c3bf1eca32b274ec3511d393d9615a8c7097af113c5eb49cf802a273a7a8c45115013a760e78dd689db190427641cf802a073a70cc4a51c7e13620e7c1cf1c32026c74e4f4d830e168464ac1c9027a325270ccf6d039f005400b81ce99f3078411284a299470a4c2904ca1889e1f1a0e7c1cf13452a9648d82391e91292665081d892673a34254460f9c3207e41c38932898f005c4d144a79f5a25e20e7c015094e073c26389b703ea109c20984111d9a283c7bf8a0b070e3ac430783591be6285c1da86591435284e27884f90512091a253c015094d264667c8cb48cb3141c7c18e62894f131c25381cf136e19642088f508c2b08e430a49898a0e12a2263c0151312131c0e7844708a226dc0048a1914363d643028fc6931300547d084a7098e111c7a881cf0cb33b3c11c8a1911ea18560fb8f48898f131c7bd8015154a131e00a84c70c2a129c66d81f71d9a262422b8f511eae3eba30ac015094e073c263861508ae3d444c888f9047217e230acecd002a284a263c01519b63bf210bc2170cb1129e25384531f25129e0e78a491946104c2138f7b002a26ec4d9838703f238647a68df10c2a0d940e484c7094e26e27acc3871d620d52651cca31ef62922758c1f51f51328e00a8a49154b073c76689bb136a2a9405689b2954b07e40048f4d1be626e46f689bc949300547ac47b5954a01fc52445fb877e08e42fd87b5194502b67c484f7029e02b47584f59881e31d479a8ecf077e3a4c15a8cac9e6b336c79441cf802a073a1a7c4871f15073e0e7809b069e3a7679a8fb09acb05ec1948d64988b03e40694c2f88a23112575c45108a630ba40ac3bf102a3a4a4acc65305d62baa1a7c34f12b2001c2148009084612340e7809b010a3a747e48eff9f96286a74ececd141d25660e7809b010a073c00b8fc1069e3f2421481cf002e001c004834f0846123477f89591f8a3a741958c6f13f13a7674e82da92b310a40e7800700120d3c211848706d225647ac89b89dff10a400b8fc10022001c0048423090e12347e28eff195a0ef47b288409f97113c4fc4fc980020c741e883029dff3d9477f4fc786d2285a1a7c1cf002e10a42238fc1069e3f1c7e24f6586523d927e3c23b1ad226da7e2c9a71ef626f27e0cecd13423dec4da4eab827a16824bac4291e89168e2288cda839f00547b68fc1000e10a40048423091a121c0088017002a073c2d189751d470f0411e84511f9525d600384290012108c243848d1d9a269c50f884f142a0da40c3827b03923a8c4ff45a38022005c00a8007085200247e08423091a121c76682af1daa26242d1807f1df60dec4c9827b07ba25d22d1cecd13123b547e38efb04f700040ffc17b1ce20c8475541cf89563bf44dc8369137a08f41e08e971c9633ec0e781cb0bca17ac2ab859901a2071c13d81ff0b46159c0754fc1802a3b3c7e48fc1088e005400b8fc5047a0f047e5c015002e004462b8c91190232ec2ab8c7f03d603442cf81c49f8b111c66d89a69f833f2400a8ecf1d9a3f2c1cb832b1f8a3f027e5c0151e6a3b3a7e4c017002a3b3c2238ecd08aa336c4d0438d8bde0e32689c1d106d63a5a4bac07f130a25d41de836903ce344a1a7c009000e0d3a7e3cfc7002a3ca44ba844f077a32ea7e3c01512f13f1622b8b8c9f870efc5c04fc1802a111c4de89af078231627dfc45114353ef6540844f14e13eee2298a709d5f06d47574ecd802e3b327dcc1f503f22e1a7dbca4700fe2a8a7dac1d31be13ece504808313253ec65028083131924ce6f8861506ca24ca7d7c8df00fe23827d6c07f132539b62688e6d1f57110c0dd84809d9b005476689a283df0e1c0fc8c911902151c2f381ef01960d62766c0151d99196605f85550cb13b3676689ca9f53178c2f58c4b0b3204e46df8d169d9b3e8c00a8ecd134526464c8807f12ed3dfe2148a189267131c4994ecd9d9a3dfa307c3690c1d3e9e22c83049f4b336c4d44fa3889a336a7d0c015136d3e7e1c38ca11b993e7600a89ae964f0bac5934f9b920a01fc4874f7f889a3dfa7ccc45919e53e5e26884a69f2b392c7bac5e51eea17aa7b2c0011ec93e4e00a89f89f23134425f4e0f831e383a7c4c14f05d63e247584f8f9ef63c627c6c3c305ed3e2e26884a707d212927c4ce8308853e1e11d8aa69c8707547214f4589863d1425f4f7b994a)))) (q (q (ReplayFast.packedGroup 6 0x4c40e481ca81fb005400b82c301362bc40cd80cb042e0b7c66040fb814a10ac00a81c701f603f44d7862b1b5d072e11c81ca81fb10ac0e3801715ce114c07e40fb814a0aac07d81ef023a18f469f41ef8856076e0e38db2839707142d1859681f70aac21580a5038e005421284ab070a36cc08e814f1f3204c40e481cb06d22e6c22880fa8397392471285ea838f005400b838503ea168c2b98597027604e40e381c3033a08bc10681450afa15dc2a9859d03b63c2442b85e305be100a052c1cb0136080c0ff8017002a27ac154842704660e1c0fc8e99014a07bc263848905661814223860e856717ec57341ef8552030c04d89bd091211643028423149204341bf8910814b07e41c38e99084e0aa400b842b03de111c17d80a51a1e181411c84531f3e2c9c1598730814b005c27d80a50be90bee22381f9084e0aa400b82fb1a1e18145248aa485f7030c0f3823903f2038c7cf872f05f508ce00a809b040626ec21382a9002e07d41198607047213a46f68ddc89d3030c1a881e707ba1f8c1e083bf187508ce0fa801701c613a45a282b50566047411944c781860d440f383dd170208e41df87e286ff03e436641ff839607fc1b4837f002a131c1b485948c57114c7ba46078bf62cba2cac9bb09d3109c0fa823919ed0dfe0ff83690396004400b837f098f08e47cf437f96ee2c840fa8239029e04bc461815f1c1107fe0e581ff084e005c00884c706fe16542748b7e8b2b07e41c381ef0b2a3ac42fa88cb1e9a3e8c616459588a62cb21bfcb9906fe30da263c0150136080c50e8b43137204740fc80e31eb20bee15a82b304670aa468f82eb05f61f920ffc1cb18422dd40fc8017163e00444608f4d1f4630620e5c1cb0b2a005c00a823303fe131c2128c1f08a60aa42158ded12b117862298f7a83ff07fc0fa89ac83ff12341df81ff0a0e27a4185844b18e620542e9836518fe33147cb41ff99a607fc1b281c9196108ce2ca8233084a13a22dcce9f05f113a617584530ca5131e212837f83ea17ea119c017002216541198b75111e2b94303814f0b422dc2119c1f5002e00442ca82331c1617ac2cc8c6a8467230458f814f025e16840af8c19089618aa0e5c4c70b2a005c00a81cb0b7213a411980a5137908ce2128eb30be902960fa85e30bd633f46258599014a071c0e18233045e072409c820d06fd13a61df84e88397165400880170c0e382c2f185eb19fa312c2cc865503962bcc44f8f7f1721072e0fa80a5038e070c119822f0392072c1bfc42b027204ec09e819d02620514403837e8b73005450f8011077e08f422785b9056a3a4c2e9855918fe179c0698cb5038d16e622785b91d2e205474c81c9061607d444d44c78b2a005c1df8015098e27c4274c44f09d20d942f044c780222c8c1b486071c1617ac2cc895d038e070c11e81c9098e30740c388c492bb026c0fa8a6916f225745724b2380222c7c4608c23047a053c09785a102be399460c45e1847a17822cac59516462e3c00b8d2f1a020d941b48c3119a6141c60f4d2f855212342128ae7023a33c46ee4d01847210940fa8cf7838e165c6578eb306a9307e21282eb1cd92e3e2ca8b23002e2c645b781f50472004445f814f025e16840af8e0918212c8e22c82ab094e005c001811d002211646ba88829493000c74a44fb802a27fa274c4d1090e08f41e084251c963a5c2f285eb039233442cc81ff038e13ec0f48ea509d1257611e8e4b1d2e17ac0e48599030e071c0fa8011111d19060198e948b2b165400a8a1a8b2b08f41e0859516fa07d40e38597195e39644fc4595847a0f0421284ab0c820d941b583691646292411e8b9303ea11442ca80fb031e0df42dd895c9647307c524c4510bc1190611e8e4b0bd616640e381f516e619044948a178672347a320c23d07823d3a2f0c4871f2e334c0e484fb038a190427545bb86720b6a2dcc3c1047a392c2f58599038e028c67d44c796f22c8c2dd8c22856f004440f41ff890e394a0ecc50719ed038e00a81ff1d9e00544e5801501c60764223845908aa0adc7b28fa313ed0ade07181d908b2115415b84471ec90ade4ce8ee113ed07660ec84c70b72114c15b45b983b227e215bc1ff1eca3cd20ecc9b7171e076415b4321999a36f20ecca4903b20acc6af8590856f005c07182b7134634040088fa3141e0c8442442b7802e268c7d180e31a022e3c0008a1706d2283c50582e100220adc1ab83b51ce2212215bc5e30bc231842dc82b7059134060038009094e286260dc45319b507fe00a89cb002a07fc60d80fd198f114c4fc4c1b802a2e3e74e89ea8a2f11345074403817e36b20ffc1ff002a005c2d185730b2e26dc0ab89a283ff005400b80111d3a0004201883f133611340ff89e8896b11647aa44b388b23ba2201ce9d171d032e1c281f90566168c6618eb70b2e170c6e68547019602a215bce29056d085e6638e490bc634bc67e83851f3e07e411984b50966029c20182170a2d230e4618b210b42306a190c3210a0e11c423a8cf3836e120a253c42519e5038e0718d531a0200542534d019aa635dc00a8d53002e269c68085a30ae6165c0ab89bc9a033a746808d5381c63a7400a8d531db6270422880fc9aa7038c00b80151aa63b546dbc451047635fa6a9c015002e3a7422880fd171f266c7bd89ac82af07d46db41198232) (q (ReplayFast.packedGroup 6 0x14e65668ad3077a2b7a0f2c11d03ca0f8c1f6808707e209b4256811d0a1a142429c81e08d2b05940b3886c8a73000c028841d06060b04210800706c20a6c111824901b614e437d86950efa1dac35d808b0086210442386b7861620f229cc2c10a72168a2d9c6f900861d9a29cc11d002e167a293c03b007a1bda256c11d096612b41f683f10a1a16ca256c269010e108408e8cf888c7107408e84ad0305021e20e811d07ce0fa4043803908c6060c13484ad88e206dc0bf4087943a0f7c52483eb07d20f9c20e80031d1a047451384b308ea11c424984a11cce09a40db829b040e088c10c817f009a021c35d86c10d021afc3538a8b076613fc32485330a9e393425584ad0a721ada043c4930c8229a43cb80870a4d29a6249808703fd190600380030d2a1a6412f85050c9a159c07480c30192091c3204a1d87d60f9c08e845d143a16ce53481828b571e3c3cb85b30ace19342db84dd09ca09243a84527822e10840038003083a149c1d98a9d0ee21e4454f84dd09f2091c06180d90b562a343bc4a9f84921d4c1298d30953b097c6984a8d80ce0cf22d5c3f7068216aa545c4dd09ca09243544a2787d60f9c5138a69800604740268eaf00a1289e51387949493001c08e854d03c9289e08e837903c9118e1f384630dee0fac02086a0943b118c1f4870107ce1bdc20e847513df117c37e854b8a961202231c11d08c607924acc11d02ca21a6587830d16511e5608e88b5002e2202231c4630942256420e83e907ce11d400183eb0d1f014478244638a9612844ac8493083a0fa41f3847500060fac028811d12ba096c34787710f2e010c2318795090a10ac434826103c20a6c1038223048e1a6406183b301d23464267486987be0fa43c883e70ee20dd41f5841d00063a34003863b01b61d4c2d180c9061621a2347c3e707d20fac4ae825b0a960dd42508493083a11d4001805107be3a34003811d08ca11843b5876f0eda1214215868f04c218ec06d87410b3e1394064816d10e51a3e08e81e10536081c111868f0766314426e84e504921d022a5c11d0a95257636084650d612566210837905820fb4251426581b2099412445e38b22178c66549518a1a12a24a6c48b06ee12d2493c2ad092233c2022c2a9023a371c0a780ad008a24961758024922f0ef462c48cb95aa08ec55648c3831e14f242bc33310ad154610480a1017615440a24441825e04c415e8d0708de110422284250942089426b42cf81020ba41c982d505b2104c12682ce918310a425f42cf859e0af244dc49106b50bee22682fa8ab3156406848918632115c23840cb8762032a42bc44f19c1206622b84748253050c09445758aea04ea40bc16518f9204622982f8900f0c6415e47ef9b2e31340fd47ed855637aa3f2c2c105dd1f8e21a84828e6308fc11d8a848da3115424046cd85320782343c2ab1a4116ae17983c78ada16ac1e346418d0e1a24005463d84de05fa317c1b502fd18ae36786d10015183e68e84ce819f0efc06746078c0e20443f7836f1031181e30387ed06da205a303c36906d61fc22fdc147025d17d613581e08a9b0dd42a6447b8c4611ea2f5c2191d51081611c82051db117661ef8e628b83109c21145a38b4616f62de83bf07822fba2decbf907862f9a2d1cac7157a0ef455d459f8b3a2a5454683bd1515167659883c307822c922cacb9715460f0c5be458d8b1a2e2454f83c316f516362c683c1077a2a722c6cfc3154d15f62bb8b6316d20db44d545778aee370c4d8457786de0dac5c2410f821e01a22aec1bd00f91536245836089ef0dac37c44e983ce092414380d8898f09840f044b585820f841b044b3823a0792218c31b0579055e2b9859702ad103600b824086ff00bc01a886286cf12447b141a98a5206a217dc45318550b861558d82815b109c05642df9e76289a159c3e1058107fe29285d883e711442a641ed889a2baa0edc44d185d072e0088d32838f114470941a1806a12d20c8c0350965055621384f6819b01dc01240cb82361032052c1cb070a076c08f80a505c23cb400a8cc11986215c2de85c10b860d9c065856f0aae316c2a38c7f002216340f681f503e608e40e281c90b3e04c4066813d01f204cc217843102be13340aa862f03420642052c1cb014a071c00a89b283b7072c1c281db05c23cb400a8cc30b86151c63f80171e5e16320edc1db0397072c07c81ff05f60dfc7ce41cb83960dfc17d80e30566047416f84031ade249a201c2a918cd0dfe16f82b3023a072c15480e301f60bec11c8f4b1ad2319c4a842fb85be0acc08e81cb0552038c70342df80220b7c17d8d6f11210bee00882391ad2114c46442df802222640e582a901c60acc08e800b006600447a5882c8567005c0e580111106038c1598d6f16550ace154802f001610743208aed03ea2a92117c0151071085e0998c95025d07fe11c83bf045d072e0e5801703fe085c5b783bf08a618947ba8c7506ae0ad47494217802e072c0ff821701f63dec119c453089a3042117c55d056a33ea10bc0111ade22fa0ffcb1915ca08e42298d688397072c5b941ef85563e620e5c011002e07bc01981ca83df038c00b81ee83973d2c0e58239129a11346b441ef85562c7408e800a8397209448b80fb1249066e28384f081fb07444f740fb83ea3d32052c42b014a071c07d80fd029e) (ReplayFast.packedGroup 6 0x5d40bf438b818608e43a98263048e33ac142873b026a1c3a13bc01103fd044608e86ed0d3e04440ff80c3047200e40b286e30dba098c123829d02fd09760b2889684b700fc38d872b04be13741218e310b6e1bcc32684630ace00e40744087802600fc043825b04ee09744d44277884212a44dc425d84b626d4001841d06ca3a341f3847502be26e44d7837508a626c476c83bf196d096e4da841d04ee11d44d481e582be00fc11c81d303ca1c5c01c8040810f00fc21080070006107408e808704b609740c1827708c6098c1c583df09f2036c5538a970476074c38b438b892600fc16083f312fa26a44d583cd03a615dc38f4277892600fc210800707ce0934191857d1352074c38f425d807e107441c81650de61c040e9849b16aa1be41f3847484b726d401c8003065201440af89a903cb00fc0e9872b0d4a097c07585670c9a16dc11d84510b06056a043c003136a021c194805102be00fc2108007000610744dc897d09523a341ef89af01b6114c2964087807e10840038003083a26e44be84a907ce0f7c23a80db0083098c231403f8842107408e808703ca12cc2518225007e131c02041118dda175434f404184ee097411f803f07c2021c12d827704ba13943be85f50d76044400180070a02036c0208421049a12cc249811d11960c1422e83230baa0dac0b28a86860b00e41fd425d84ee17d401f83e100821404088825b0716097401c8003000e036c210824d0e9a1aa401d866b060a0ee418e83fb82d629221dcc11d02ca167a182c74d000e000c20e83c307820384063862b1c8e019c18289f284bb000c00380db0d8a1e4c3ab80c909ca09721c5c25b0bea00fc1f0850104ee138426f874c84ef01040888003000e17d401f83e10a02036c210824d023a097413b874d02d605942cf831d168109de08e816504722c1212ec11d04b9096e0888003000e17d401f83e10a02036c02081e5023a1b043a987910192096c3cc84e704bb059454a425b83ca021c3c1803f07c21e4400180070bea140406d8421049a1d4c36080c911960d4c3c484b30946089408e84b70d9a1472088c003000e17d401f83e10a02036c0208421049a079404384b30946044436087830ea61e4412d80c901d2232c12e855f07720d4c27385690f121e6425b839d0a3a3a1c04d827302021b6a088c5f5007e0f84280808704ee04443a3877d0192139412e42778006001c2fa803f07c2140406d80410842093408e86a90d76139412e84ed06520c7c2cf823902ce2f5212ec003000e17d401f83e10a02036c0208a1d065221ca088c04104ba00fc1f0842103ca021c25984a3044a047434a811103c20a641c584e509c21b643c98277018a147407484b70972157c3c387390ad2100405181008717047421081e5010e12cc25182250d2a04440f08299008209742fa803f07c214043a686cf09be0fec063875701d214742af84ab096e12e42f787490e5e0d4c05183a30715044600180070bea00fc1f0850101b6047421081e5010e12cc251822503c20a6408884ad0ce2047421081e5010e12cc251822503c20a6434a8003000e17d401f83e10a02036c032874d09be147c3ab46958082097425984931ca219342b3809501d519c60018df6808300fc1f085f50966124c0f284ad0e021a8437d825f0ce2010428086f50192139407487c51ca1140600380030a0119c60f2803f0842021c25984a3044a107408e84c7898e1ffa020c0070006010437a850184c213a2020c6fb0d42001c001811d045a032427280db001e2a5201fc5f5095a00fc35080410a01144e5d1830d1771140625681e5007e1c042fa86a104be2a7437a80870dee107423a800300a20fcc16084b30926140426e8e510c9a159c07489ef0a25140612f8a6909da030c1e880e90ace1934280823b1c7513b603288af047221ca032c23f0476219a01fca9d083a12b40f28475000617d4028808707e60b0401f86c10ee21d4c02180650a960f441e784ed047e22222a5c11d02ce21e4185887c89db047434a886280cb29a428983d3149100fe54e841d095a079423a80030bea014427686b10e8201942a5803f14d1152e0328a9d09da17d400184ad00a205ac3a0811d151e2222032ca9d09da1d042fa86b10392021c0f284b30926000c2568051083a11d41f983b50d3a0f4c03284610a961db2032ca49018a1b4c72385130a4e19c403281530e11144e11c88a889db107425681e508ea000c2fa8051010e0fcc160846509da0f3c4ac879489db12cc24984650392021c0f285f5000612b4028841d08ea0fcc1da8a9d0d3a144c16087bf0eea1aa402188a9038a1144276477594d225641e8823f14911a7612e8421083a13cc34e80f70eea1194282864d0ace1efc54f86c50eae010c5344a9f88ca097427086a9008603a44548ef503891efe3df88db00861aa23bac7410eea13843df816b11111efe08e8a6902ca2d0234ec0070006035c34e86b10e821dd436984e1018a287234ec25d08ca1414321864d19fe159c54f86c50d3a1aa427087be953f010c53480eb012a1d1a54ec26103ca021c08e842119f212ca2fac42103ca021c25984a3044a04742fa4a8f82ce08ec43b4889823a059c444404180821bda534c8db047622a2524c11d0d2a2a3a513c0c910da0da44654a1d823a2b640b38a9490db032456f823b1565))) (q (ReplayFast.packedGroup 6 0x834350827107f6036c354858d04a204fc0a1807104621af429481a9010e197431181b507f206042868606846309c408e846d02eb06dc0c04087868e11fa038c2310469019e1f483ed058200fc003842107c60d84001841702ea1c7c3928067053a0a8415180870a12142c038824709de0364396826701161a0c06080af01621c4c39084c5095e0d4c61f426793b63c04501407187c600fc39283e90e3e0fb416080070006036c38b80c900e1021e1f1803f0e4a0fa438f83ed0582001c20e8003060610841b083fb01b61c5c2d180c9010d05d61f184b902ea099c1fd4175800e12e41f1800301b605d225cc5090a1612ce25981d11e1512ce4e481d3142105d61f483ed0582107400183e306061084003836102ea14340c684ad0496096c3a3874d0a7226041b48986895b27440e98a1e84b7092c3a683c3078227ca0c6c1d103ae025c5de8bd915660f0c3be417581ca074404b8bd5155e050611f874681cb262c4fb8a150786092c3a6406787d20fb4160803f000e107400183e3060610841b0871f0e4a019c06d8717019201c42d180879196289c1b5850d131501c6284850b15ae2afc1b7898a80cf00fc1f4871f000e10841f1836107da000c08e826707f61424285818100a21bcc0b2884711b20db44684041807e001c001841d010e05d474683e707be039411680410e561a94370871b0e4a097c08b813f0282096c0c681e707f6030c06c826301ee11d402886f303da059446380e905e61594461871d0a6a01c441580670ccd063601f872b0a4a108420e84dd09e2140c144864f1b1a06340ca870484b700fc352829d05420fec088c2470186096a020c0e502ea0f7c1f3841d010e010409f81410286048408884750e021a8437b852504b2045c2598289095a0a841fd824709ba030c281864d0c9e159c6c680e9031a00f437881af0cc912ce37d87010842107438184f109be079c5ea80c303a2074c2ea44ad84b20a2424081950dfa1bc41a38cd6822310840038003083a0474131846307f600e402684dd09e206d41448181054a091c23880c301b204440e881d3039a12b407481ff0ac614cc2418ca3095613542658796895b107423886c10a0619242998483194612ac26a84cb0d7d044608886c10a4a09642818645032a1a8c0c688090b59044608b825701d2159c66c864d0b6e0654387818d101616b2020c421083a1bb434f82590222010411b826307f613742788503051219341238567018603a21fdc007000613a211bc003083a11d402888a8808300e40b280410db903960ba83df010e00fc21080070006107427c80db01ca1b84376869f0dc61bac06484e5156e04460e881d302210396001800707be036c20e842109f20f9c01f813f0282039423a8051046e048438086a10dea1bec25680c909ca074455b42378e2e1bcc0b28a6881cb050409f83df007e0394092872b0d4a1c5c12f83fb046208da256c003000e0f7c06d841d084213e41288237047208ec4c942378006001c06d841d084213e411a82370a4a0fec35d84e50a06203c6ef43fb8a4a045c2d6864519b216dc11f80e6846f1b043c881170192352c3fc8cec81cb0f9c1ef813f02820394001800701b6107421084f91d1a00fc11b872b0d821d4c3c881d103ae03245558ab710da0ef41ba8aac846f050409f8003000e0f7c06d803f0a4a06c408b825f046e1c5c39280c909ca16dc55b864f0462363211bc525028204fc0e881d70a0a193c6c6818d046a09dc3834235846a08dc55b41b18006001c1ef80db083a3a3401f86a50d521aec0e881d709ca2f0455b8bd9077e0dd45e540e5883a108427c803f04e60a64231803901ca06c429283fb0d4a1aa435d825903a2075c272880f1bbe14121fdc525007e045c12f85ad0c8a336428285b701d2075c11f87168363000c00380db007e1cac36087530f22095c0e8811701921fe467680e881cb000c00380db083a108427c803f03621cac36087530f22095c06480e50ffa08ec3fc41b18006001c06d803f0a4a172c35286a90d76096427285030c9e363440782390ff505d601f8175002606c438f83b983a6272a09acceb048e1cd414281350e1506c60098175007e001c21081b113920e2c4df8369138a0d841e683cb03ce2744125875309361c5a1c5c323058106c60098175007e10842548087000610740e9872b0d4a1b84292825f092a04fc0a0872903621c4c25d859b09721c8439683a30716030c11c871719d6079c27883e11a16098c23a868e8717045c01f80e70a62159c3418297015e0a0436441b1828204fc0f8800f0b9505d6043803f02ea06c4370869f012e1b9a0d8c03f027e05041c581b10e56025c3c141b1822e00fc292825f0a0a193c6c68273031a0ee40d881d103e208c464c41b1884212a420e8bd3032a09dc0d843b98e0a025c385438b828204fc01f842109521a9436086b5024209640e88525085a1a84406864f1b1a09cc0c686a304ef06ac0ca4175807e10842548087000604743f88a11139a1fcc088813f028205d435286c10d6a04840e6842d0d42193c6c68273031a08c435186a91cf206ac131817f0652385a0bac03f084212a40a18a0d02c6277c0a0813f0fe6273450887f1023a09dc395878302420734380838b01ce158c2b3854f052e16fc13981f1031a08c434c873b0e1e1d4c10e81ab04c6) (q (ReplayFast.packedGroup 6 0x161401ec55b01a1007e00c842107d600fc1f884a9096600641f783e508420fac0038361058200fc1f884a90e3e007c1338f011d81007e5f88c0106da276a00cc03f00060474020807100ce00f400c80bf0e3e03940d9818303022e84131801f07c21c6c0268091003a1a0c38c808b0562276a072c03f007a02fc38f8007084201c403384a900321cac02086f302ca03941268111187a2364508836b17423002088c71f092a1ca467a8d0704ce0dbc1b68bf081cb000c1608051116a23641b78846817f00640388067007e00f4395825f07ce0f7c392801f01121bcc0b280bf0ace19342db84dd09be0fec39682990a3d02fe00980ea803f1c943958421000e000c20e871709f2036c06484e515b1006601e807100ce010401f8421083a047400c83e707be11c423a81bb0112007c2528229086e0542044c421083a098c1fd84f10512044200fc03f007a01c4033841d00320f9c020847502be0f7c39280031d1a1cac09e8421000e1c5c27c80db019213944368acf156e114c28a8d7a803301c4033803f007a1cac0208421083a0474254838b0e3e00640d9808902fe007c14f8151017e11c438d837108721ca438c84950562301205fc03f0842001c12683e1063a021a044c03f0e3e1084254872b083a00e4194847101220dc40444019807e00f438f842100e2019c254872b0082107423986f300320dc40b280898d061ca4045849503fd007e08e81b30111006601f803d0082007c38c80190cce0d3438f842100e2019c254872b04be107423986f306e205940b0872900ea1254453853e8113098c0bf40878e4a10840038003083a1c5c27c80db144e168a01ec07100ce010401f8421000e000c20e811d007a021c238847307ce0f84194831d036605fc2548263011213e406d818c810f001c01f807100ce0104001841d023a04842598e8d07ce0f7c1bc808700a206cc0c082630c76036c00980e4810f021c0e889db13ee211c0b2830d1cc1024600180190099022621080070006107408e847108e60f9c12683e106520c740d9817f04c613e406d84ad0496096c3a987470e9a126c29c4087915205942898e60807b01c40338041007e1084001811d0376021c0448227003e05443b18019085610dc33e8797094a0ebc04881d103ae025c3c183e70ee2013401e88ac8123084433e8257023a0244267863119b203ac6a48d4700721dc4380846f0305024633e800303a612643c183e70ee2013401e883a811301c40338087008206ec12b803f0842047434c820f011202440a8842b086e1e5c25283b3096614c405f8d310aa6059431b8701099e11bc0f289ca812301c404380670d320224107803f0082108410d82290e761e5c25283b3012227344dc81f503ee15ec69a84cc812302241dc4087808206ec0388067007e108420e811d010e10ac0a8848505360a7c1148227094a05f40c9849709361e041f383df08ea02442d54193823a07fc2ea89cd00720594061823902fe091c37a417d883a075c04480970d220f9c1ef84750c82024601c8462810f01040dd807100ce00fc210811d010e054411484a5012207440eb8bce812328340e989c6810f1494020807104ae019c01f8421086e10e425280870ec202440be86490c9619342a785b10ace064c3b783e702421e0423780970dfe059407541938ace095c08b83450a6e064c18980e91a9a0eec3c083df0f1d064e01e867b00321a5c107846882fb095c001841d085a16dc282878109ba074c74683e707be0af43b7878f09ca1d441fd826308ea144c11b409180e2095c033804108120ea41d887810d2e0f7c1f3878f0ede006433d803d012216dc28284dd09ca074c3a8823704c60fea048c64b0b6239aa043c2570006150424b81a90c9a0ebc1d983ab0ace1a2c3ad83e70eb20064026866d007a35240e888ac80e3010401f86a5010e01c43608091085610dc21c86bf0d5a0ebc0d440918082021c038809107be1aec1f3803f0d4a1b0412c81b103761084001841d023a0544242829b040e086c114822708ea2a2c35386bf094a1a042318503092e0ecc02680770c92064c0be85330a9e1a8c71680bd031e07e45ac40918d8206ec01f86a50842047425486b506e210b435f864904220eac2a781a9085605441138681012202fa0d8c1bb007e1a9408e829f02a210ac21b84390d7e1ab41d781a90d82144428784b2835308442a084970c1d021e01f86a5008210840038003083a047403886c1010e11c423983e7049a0f8418e8329036612a435a86bb02fe126c13184f901b61aa429c84e504722f62043c03f0d4a01c436082590d7a0104001841d023a048474683e707be1ac404386bb068e0a64150829f02a20e0421581a90c421914281850509ca074c354851304c608da0d4c5b5032a1a8a090c421095212ca043c6bd0d620d1c01f86a500e21b0412c80410842107425984930952129428283df0452192c04384f909e20a2415281ad08f61a8a043c3df083a000c746800707f6036c0d880e480e300fc3528421000e000c20e83e307d20fb41b083030d761ad416084b900e212cc28783fb01b6168c07281d106d62f0a038c3e907da0b0400383e30d761074001830308420d8428883fb01b6005c2d14041807e10840038003083a047402083e307d20fb41b083030582019c35286b50d3e1ac435d84b90242) (ReplayFast.packedGroup 6 0x1c5c352872b003210840038003083a047439280db09f203242728a94810f006401f8421000e000c20e811d07be0fac0438717027e036c27c823904762a52043c03f07d61a941f383df0e561074043845d011211d2043c03f07d61a941f3871b0032000c08e80670de6014423280431101019e001811d0306098c03340718842001c001841d023a036c27c859e803300fc21080070006107408e801908ba02fc038809102ce1bcc0c1808707be0f9c1f5804d036a0604131871701b613e411c823b0026264a043c11d00321174038803f0122059c379818300721cac210800709521c7c5d080df0e360f8412683ef00920c7c2be86a50cce097c043826303020a740d581b7048e1c1439380c3031e01ca06fc11d00321174038803f0122059c37981830e3e00e439580bf08be1c9c0db8485030210ac127826f04c61a9438b8239047603a42b185670b5e193472884950e5210d438c82b107520d14172409180e2006422e803f0006107408e83ed07c60fa4023871b06060b040c186f302da152a038c0bf084201c41f6803f07ce12a41f783e1003211340b381d3000e000c770809101b6314c1168ce280e300640b380bf03a2074c22e803f0842037c023807101d60b0425489df061604841da8c77047208ec04883d30959048600c80bf03a6108422e8047007e12a416081d113be0c2c00383f306c21dac0778a07077e0242075c0710032117406f80470842000c20e811d07be0fac028804d036a060413184f9002e000c00383eb07be036c17880bf03a203ac1bc837513c2096c4c040eb8006001c1f583df01b60bc405f81d103a603ac1b98a1f04b60242075cc0b02822b0a038c01908ba037c02380bf03a2074c2108003083a047407583df07d63a34028804d036a060413184f900e2000c00383eb07be036c20e8e8d06ea261412d89fe81d7006422e80df008e02fc0e881d3007e108420e84a913f639d41e88ee10121037e00c8167017e07440e9845d007e108408e81831cc20484380845f0dfa03ac06f82c10952212c18889de81bf047422e818307d61a8420e80031d1a398442085270cca06f4242838101bd03ae08e801908ba060c0b38e61017e07440908701039a074c01f8151061605941ef83eb0df61a8407585670c9a394426e823b09be1bd438182890a3d059621082c1095222e2090c019000610741f183e906060b0406f81510d6d037e420831113a902fe00c845d0006107408e80bf0242037c1f683e307d20fc402383030306270c0b380e4824302fc00c845d007e108408e812107da0f9c254871f02ce1bcc0c1831f064a2e744e1836f1779048600c845d007e047409080470306059c3794121807e1c6c05f801908ba108408e872b08be119439386f3036e060c0c0826f04c604fc1ef8d0b09521c7c00989c3137e273409083c909fa0da45e540bf817e006422e803f0842001c08e81670de6060c0b2830707c209341f683ef07ce0124192813f09521c7c11682630afa33940c0832b035631ec6ec870482cb047422e8183007e108438d804706161cac22f8727036e06041378263027e0f7c68584a90e3e26fc5d3836d09fa2e7c1e58baa827f1c5c352872b0842001c001841d0e4a036c27c80c909ca2ada05fc01908ba04fc05f815102ce39846e282c106f222b40b0c1d71075054622e816d061e398205fc13f0032117402380be82830f0c0a04047800604741f88051009a09c4023413f87da02fe00980be81cb1be404b86a081bf02fc0eb801908ba00fc2108007023a037c1f3824d09522f1c5de8167062e0c7c5d3818309ed037e05f81d70032117401f8421000e000c20e811d01be03940268051036a0604131813f09520dd449983df176e13e406d8bc115560f040a0c23f0e9904fe0eb8003083a2ef47468cb902420c0c5d38bd907920f445e3809106d60502072c03f084210741f583e5095239d45de40df817e075c00c845d007e1084001841d01be12a41bc8933173a228c0b383111cc1037e00c845d000610745de88ad02ce3a3473082c106222e9a05fc03f084202fc254801908ba04744e6816701be126c37c818317420392090c003083a35d2088c3cf0605037e01f84210952273422e8007023a1e0c3808183174226fc1b489c5049a0d843b883c90616270a05fc0190006107474683df017e270c00b89bf06e6037c4e284fd077a1e4205fc0bf01be039600b89be81bf0de44e640bf87be107400c84210926059c22684ad0a5a13e2033c04d008f06d40c0401f807e10844a84019807e10840038003083a047400c80df07d60fbc1f283f109520b041b08303003e11c423a81b702be18f401c804701de019c38f8725017e0394088836b13f60efc4c7411197da0efc56140e5978e309c5698453040902fe00c83ef007e037c1f583e507e21084254841d003e11d40af811d08e206dc31e8039008e03bc033871b0cce0d24160800706c21c7c2be872b092a1ca41b886e1027e050c03a853f0b4e353418a871906d20dbc21a8a0080cf107400183030842001c1b082c100ce075c0e989c5137e270c4bf83bf06d21df2033c41d00060c0c210800706c201c40488067178e07445034067877e019a048c98f03a22aca038c9fb03a22ef2033c7910efa1dac33c82590a0a0d2432585b106260c54229836b139a263c76c82390083))))) (q (q (q (ReplayFast.packedGroup 6 0xd7201dc1f91a09007e526838314a1006651d801714c1001e2ad840e800700fc20e801f07d20f9c003804308ea000c1f580511d1a00ec00c811d0d621a844ae8afd110221a41bc8064807f011c01f841d003e0fa41f38007008611d401d8019023a012c57e8065967e07544d0404b800e010c20e8003003e3a341f3803b003204740b586f7061e02ba023c01f023a00fc1bc81ca807f007c1f380070086000c1f580510076006408e8093106d001e00f83df007e011c0258141000e007c1ef854d083a000c74680c88097001c00f83df007e1534210841d07d213e401d8019023a2c144d381d51691011e003801f07be00fc2a6800307d6036c01d8019023a2a1454981d512f5010e20e8003003e3a341f583e907ce0f7c01d8421000e019c13183fb08ba118c26e84f1007201341448247018603640218a8d008e1acc36086b105e60fdc12c85a4808f010c00f83e907ce00ec12b80e90aca159c2d8864d0b6e1dc43bc82f306820c4a021c01f07d60fa41ef803b0f221aec12c8e2e807f1074001801f1d1a0fac1f483df0032108400380db09f201c4048874c803f006421080070006107408e803f07da0f8c1f882c106060d8400f80bf0efa010c37c82710096142c02381828097001c001811d010d010e01f83ed023a0064160800707e210841f18361003e02fc3b386b50006057c021805101e5007e2108007007e0f8c1b0841d00060fb418182c107e2006408e8509003e143c02383fb0306036c2cf86bb0ed61bec3a680430a9601943df403f8076006401f8421023a12a4044804b134a01cc05880e5012e02fc5d0838b0305025e01d811d007e001c04484210952006402589a500e6025c1b083cd0796079c04886a8816301cc025803f000e10842548019083a04740af80b1167e11d41c5824d017d02c601d811d007e001c04484210952006402589a500e6025c0b5895d110a09345d080be80e700ec08e803f0112108425480190096269404986b4809700fc0448421095200ec00c811d01d602c401c8ba1017e1e0c35a8259026a0fcc06f831f00e204fc06180e90aca162402583fb04c61be4039877f08c206940b74073884200fc254811d003203ac04480b1174202fc01d8783092e1e0409a80df07e60c7c038804b07f60a7c26d842b04c61be412c86b5007204fc06180e90ac60d2c1b886e7041a068c0a2404b8076047400c80eb007e022421084a901622e8405f878304b21ad401c813f018603a42b3864d026a037c1f9831f00e20ca4090800309ba090c28180730efe054402581bd0901054608e817480e700e408e84610df201240c08673035601cc0c7870a827f00640758089007604d406f80b107e60c7c0388329007e047421084a9174202fc3c1841d0b3e13c414482470542098c37c84810efe118459e4135807e047400c80eb084212a40588ba1017e00ec1da81350e8e04fc04883cf02a22bec57c8af508a632ea0a8c1d5047225ea09fc11d003203ac01f8421095202c45d080bf026a1d1c1f0876700760f4c1e8813f02a2075411d89a682a3047457c8afd06162bd209fc03b023a0064075803f0112108425480b1174202fc3c182590d6a00e406180e90ace193409a8747076a11742db84e304762bec70f8996826b000c07580b101120f84028803f0242047400c842109522e8405f803b0f06125c3c086b5022e09642928039083a098c033847106e21b9c106813501860f4c07482490ace09cc142829703161c2a090c03b0032047457081d5132903ae01d80190842001c1b083cd0796079c048875309361d1a048c11d012102c601f808901d61084254803b0032107408e812107c2342c05f87830d6a16cc058852504b2125c08b846308e21e0414c829f04c60dc426d87470dce10ac10682770e1609d40ce8d1a824300fc04480eb084212a408e83f3024202c419181ca816303ac01d8019023a060c37c80b102d6075457e41218076006408e849b017e1b041918097030602c438040df8f22126c3be4089884200fc254803b003204741f782c101122bd458981d513310226210800707ca0d841f782c1007e12a400c811d01be02fc3b3877d061a0224079c0eb1109022620e800307ca0fbc18180190842047407980ef011103ae01d8019023a20dc0ea887681bf107400183e507de0c0c210803f0952032601d8019023a02be57c8b2d03aa267201dc03b003200fc21080070006107408e83ed07c60fa41f882c106061c941b0871f017e142428780878b3e0fec06d403b803200fc2108007023a021c254871f00760fbc1f282c106c202fa044ca130b3d00ee01f80870e3e10842548019023a0224064803b1a160f2c05f403b810e022406484dd007e001c352871f084212a4395801900060474392836107e602fc19183251a0e060c37980b101161a0c01d80d90d92031c18288628077006401f811d015e00ec389820704561ca424a83ab0bb62bbc0fb8b00816326840b588368077006401f811d018202c400d87210cce0d4c01d887e819300fc003871f084212a43958019023a079c064872506c20fec14c80df134e2d241b68b3881bf00fc26f851f0e59032600c811d1a160f3405f4089807e021c38f84210952006408e87170112342c05f83cb079a02463988090817f1fac5858b3506de267a048c11d160a08e454a4089807e) (q (ReplayFast.packedGroup 6 0x109c17381c085230c5c6ce41c7847e071c6748c44850f000c2138926850b0e447c0428386ee012a140c3230c3109fe706839308260b6a13ece85023509ee13a8aa884f3005c7b540c78fb21f0c06387e884ef3b7c11f823b155109d611d8d1084e73c5c4594271801a224a0efc1df054909be019804684cf049c641425f802620fa12dc3eb01b50396247842501c90666199819884b311442fc425788a207dc70741d3806a020c72d40a981f20e14054416f83a605ba024c0491aa909561558e06849309244cd4253932e003443b425180023912127c0e3162109362f180a684972c4465e8b3a8493003443d4247802626a211ac0131371089e17d8610844b004c4b7416f82ce05ba109c13d0199083e006888c8413004c583412b83ea04aa0ecc3071029073600989e083833eac21e41bd9baa251a072c4d11e8e03920d7c2a10fc506ae0d581af009d06de11d84fd044d06ce1748daa807f020401f41a78bb2012a0d2c0830399014e05f805281930db4064419d88aa06720cfc44f18dd05662268158823b0aac08e40e5890e0392048c49101210676244865880cf0c9c0bd806682e708e40e04161831e0ccc09b8cdf1d11019e09782c1057a0fa40338476825707e45b5411b8736131208ac4511c01044e07189dc8223004c78840bb83aa02ea081c1f703f2291a07ac017169903ce7818b10819712dc1cf407180e22ecc6a18af6818b2c0c00b8ba8817b080426140bb83a22d0a05ac20f034a058443b40a3976a0e145e440a19636005c5ef409d836a2c82045cb370113005c5fb401f83ee07f400f408794ee07dc528407180e207440e989ec80e32b444cd406f9462004c4b24059802626ea02bc38d0a89012e04384890a0e128c02b81b7009611542448483086608c202bc50708aa08d4283819d0912128c11284d90a0e1154238819d010e09a424484a3044a015c152851b048d015e04381730912141c251819d04d208940f0404b810e122428382a9054e012c177805708aa13e41f081bc80af012c2448507033a128c0438455037a089402b812b04d20f840cd828902f218bc012405784d205ec0f0404b833a021c244850709460894733819d010e09a424485070946089412581b7054a09cc21a843708de334c215800503b20ab400482a908aa117424984dd023e168407a804b09e617f472782490732328c03780b50aba3a0c02b80a100b21a243aa87450e7e1aac3a183b10a4a0d04038405980b219fc33a86690cb61984331866f0cbe09541d482090146022c044405980b2149414a840b0f0a1bbc39e86c30d36022c2a840598236016432284ff0eca1c44377873d0d861dcc34d83a5033e082412980cb0221016604e805904aa1d92050c27d08021b5204ec0590dca069c346405982360e940d940578dae1da43c5877b0eee19dc3af874b0d72045420280c5075203ca025c0870496141c0ec819d04d2122425184370b4203d411281b7054a10d4669845d09261374144828702260a14156800905520aac112833b0732012c05a855d1d06093427f86430c9215a42a780570dae1c3439b86770f1a1a4c203809d0205015e02b875d0d5e1ccc34683a30175015e1d280a1120a016402b8213017909363cd87110dde1cf43c583a70d35092e2838455046b11c4244823484930a446e541d98912141c251819d044a021c22a81d908e2091c7338009000a05e41f782890526035a0ecc4550a0e12240db8c9d07a613e2043c45503b2021c3ff424787c2066a025c00500de01ac0d7804a846f0ab4154839a846b334c1f0865880b301643d0879d00ba1e7a0dac01717c5021e0ce84890a0e128c1308225010e0782050c1b5014602843d687ab0f4608d43d741b58f4a08dc200809f036a1edc3dc87bb0a460d0c03842378fa21f3c3e9823587fa0d0c2928070810f122428384a308aa11cc043812e8463000c2114227893e0712108c4291ec1083e0d281d503a620da106c3c11322392a020c1f3047e0102029ce2b064e05ec2d087e5003a0fac029402987020bb46e38db9029e0124014820b8446030208ec02f023a09ec00542079bc629020ffcdb303cb13d457141d7829e0bb422041cd87ae00d43ea841906c20fac03241bd99e611c2036c06b1d7601b20ddc001129906d63de80a30f6106c64b481b112ed06ce1a6856c83630e0c4b641a98ac209e4140827f0f95015e363866300ae1b7a05dc08b017506964428ef91159067624489888337122422a819a83270a8c26b8411008606ec221418d8066396a0c1ce030939045e75b82dd1b3e3922067c117022a033a0c0c44f122d05fe2278333122d05f62288e2682eb0a0c14580d682df114411d82d082db114c640416591d600344124151802220b20a2c3331ab60b020a0c5c518ea0ae209fc0331c4104d61c8893882030f7c1af407580ea15ac08040bb8416028405d4121805e3dda089c2610bd504461a485ec81e714941a08db481d7109c21f40e985521702073c02f1cb503962128f9081bf0c6c3ed40c983aa163c68b40bf864e0e02058cd0b1ce102be2648580812f0bbc013406581b2019406d40938666313a048c3d506c102264b2823901163494073408783763352039c459022101c608b8df50b6d019e0dd84390905019614381128097098414282a4808f342c73440438822369a01fc3931d1a) (ReplayFast.packedGroup 6 0xf2c706415382a60ac421c815903ea19440a1838a844b0d9472a415382a60d4c094843882a70d4c21c815302b210fc11243538872054c1a980131db60f1e2298c92837f10a41184153837e10f42098153087e0f1a21ec41302b2063421986470253050c094441382a63b9c15383bb1e250f3e03b8ebe878f07bc1d4c03108e10e6660983e311910dbe4f281cf13ad05661b78013001e0ac421c815902a6114c21f81ef073207d430643998012000477d807705da0f3a1b7c013002e0ac421c8159087e07bc03f896706c707d4229860c86a7038c772404385d6010a0acc15302b200c42388416866b0a9c1d741d9975a0f8c45241598026003c00b8159031a07bc0a98335055a12441a984b506ee07641dd884b1d4e20ea1a9c153002e003c0098159066a0ab41dd883c866b004c0078331054e0eec4214193827a0dba021c491072218241e5854d07d20adc0c98042856f13c47c084f882b307bc0df843f02b106fe009800f002e06340ec815282b306340f78153002e003c0ac8453037e3b9a0ecc9d5074e21020dfc16303b20e020accb9d074e228a0a9c18d08d207bc0a98159037e117c03f84530026329423041bf82b2063423481ef02a601fc0418017001e004c40d88ef11be23b4474844302c60e1422083651e8505660c6846903de054c0418413056e005c009815913ae10f44e2415980fe056423a8013002e00e40df846508c50ade209818d08d207bc0a98083002e004c15b89d71e6632f41c080bf13ca0c1c0498a02856f01fc0ac8cbd08ea06fe00989e306860d4a0acc013002e0cd20a9c01302b223d2094c45302b6333c6938d6b037e054c647812882b305640c6846903de0d8c1cc83c7056e0ea421ec2a7002611d41dc89f313ea25ac6f48377192e27ea1d4c013001e0ea442043c78732063423481ef056e1044229844d078e0a9c00983b906a727dc1a9896a878f003c46442b78026063423481ef078e11d415b43c78026003c23a8840856f00b415b4363802606341b1839913f20ea60c78453028210f21ccc013002e063419ac41108a62752197c32f066a0ea41e34363801e005c0c6846b0822114c226839906c511ae0078017031a11a40f7846b08eb114c208c18f082111ae5ee846d1161110e65e88ea856f0adc4f141598026239c0c6846903de3b9c009800f138620ec229802d056e27040ac846b0885056622980bf028205644e44437854e10da238c2a7001511be2298f5688db00b415b446b828215ca234c18d086a004c21f89ca88cb210473989d488c70d0c4fb446191be239c76888f088bf004c476445d91ee23c464b88de88873d6c4e3444191e60d4c46f443f88a608e40ad443d8ae61614684812319cd10462088cce8873063421ac01313f110ce0098ec2885b114c20cc2eb084e194a1ccccbd017e22fa1bfc4290f8d0d8e6088cbd17d10d1e3ed81d9057d0ade154800a83b30d940ec4241891a10a41cc40579d42015a0c6c433031a0f5422c8e75063610645888419048106362198419056e0d8c0c642b78866106415b834706c6396a1a3c035068e0dfa15bc43308320adc1b1c31701e50ade216843309220f5420c836306c20dcc11c82b70c2a3d2421a81f5072a214c0088a32862f000418b8e3481d3124422c80e8886710642198b32886f01fc00540a5960e029451a4433886601cc20c841c8867106421b8433162110de20c80f2856f0adc48a4435962a0044443441d883a220a219c0e304a910b620c825288470d940b14421903e0034471441d801a268a20cc413082e01ce18d802f00e5105e00b801313b905660c7858502b1104e0078013109110460918d5c8817005c786434382ce0d0a12fc00f04bd0a160488d7109220f5422c82848813003c78d428587d213e414284f0880f08ec0ad440599ba103a201c1f91f69064e0c986d08803057c0c48ce684cf09dc0adc6110a5e099c0ad43f987f221ba1fdc13d1db909861de8e9b06ca31e4160421584c208521fcc3bb121d07be54880131319000e00181ee87ef000c6c243f3800634da1f8c0030d0d0f8e001840287a3000c25342e180060b821e7c0031cfd0eee0018c668773000c69c43b3800635021d8c0030f4d0ebe0018d228757000c30143a78006150a005c00300150e9672b8da519510e6600182a719e10e36227838319550dc600183708717114c6b543719216319c433436f85ba03321afc3931c1a0204080435d8b8a045e657811686a70e141938d3a80c711ac27e83071ba501160a78d1f008a184c49280630ab903a600180e8869b000c69e434b86ee0afa14ac29507c236721a4c0030fd909560018254868f00344bd4343889a3572011ce7d00450ca600b81bc863b11f458e431583ee07d453940b381660c4e74284be8623147c2604105820a01a2132c26501b90c360098a1e84b308ec12c430b9ea23172182cd7314710c0e00b8276860307dc7ab42f384723e1a172c80117490ae62288d608563004c4e542a1854208ec11c8ad885432f5411f8aae853b038c76681cf1785082610489d2843f12fc10f84c4851b08f40e241ef851a07bc28f41a5806a0f5c3ea82ff076e069214cc081199106de0ea81b684d309a418042978796226a09fc13f04d310442dd41859b9e09a40c2429586ee122c1ad41ef83de1482149c3170c31069619c81a48383))) (q (ReplayFast.packedGroup 6 0x130c1c785f30aaa02e474187b281f304345ab818f0572043411380f901e601f40408255002222ba086c0f9072603cc11380c303ce065c0018351058608e40868b95031e3d243ef81e903e20a6474387e107fe0e3c2d486570a31043603e808104aa185405a40f9844e000c07c8a3f14ae063c7a88d6081f329fc30a820681e7030c0018227037a09dc079848f06be0c2a079cba5180e18545b340c780ca28a2001c22700fa026c03280f30006031c247842906a20aa407c8ecd0462115c00a8f2a81f30694063ca9904f62b1a001c09b00ca03cc2148391091e042c113819701f20434001813480770a6c28f4003813601942148391091e042c25581e700fa00ec1a882a91d9a25d416d82311d06115c17e82a10fae0d6c3d483eb07d2000c2b081a9078a031a086c19703ce06f413b87ca8217391c085828b098903ce11380f3021a273c00a89bb04ea2882086cb6b175209d460640f3813601f40328227082e0d44079810d1d9a0a14169801512fd0b4e00a8d9b04ae3eca142c01500220a144e4811d10750a160fc8285023a13b47a48838850b18544da41a580220954142410d844e01f404d8065021a03cc1018255034a0044142c86510ce09d443941a581f200440f384ed1a1a1f32032c07d006a020c0d283d707de0192079c09b04060434079422780fa070e1ea845905c20a140008fa705a63a3444d40f3832e06f42558ba5067a2b0203ec03b12a600ec23482cf00fa293c03e8469059e00ec0e180f314e5070e03e841708d20b3c01d8a4303ee085c0af8fbb0fdd01f6079803b00fa30ca0dfc00d13f103061548447037e30ca03ec41708d200ec236822700ce2eec0fe846903f615c463f81c30392105c1678e3f00fa03042ff446d80762df2235c1311c7a13540f1422783fa07ec666822688d311a401d8f9288d300ec5f5446598723d9c4ff446388a230d220bc1ed082d11760078898880f1144203444388da102a20bc41708cd10860e889ae88173c9c458800f1611100e5f58ecd18550eae4a0801712310d8e480801511bd09fe60380151431083e4db801516cd00ee13f803a8373272c0098afe807700ec10782cf05d2008c03ec2cf00fa0a8c0dc80c10f81083e2e6803b8076375c5d2803b8076083c180c01500222122107c03b025722dc00689dc80df083c4d5403b80de0ecc095803b002a23d400a8a19002a0d4c103861512bd00ee09583b3002a23d401d8a19060211bc4be43018c2a26da095c06f076604ac1a9890108a62984180820682570bc404d8203032e06f4086812b175e0d8a1d2ceb91e8228ca1b1c949121a06f46b38922825704ac19e84531eae2a6219ec12b01f21f2219bcae3001e2232037c06f04ff0bc407941c7839a2c5a079c39108520cf416d406f85e201bc07982cf04fe054430e81c7129224c413b892312aa07dc172c33702be085a0e3c06f04fe03cc00a81c711ce23ec6f788f884ff01bc1678e9101e701bc07982cf1d16071c0568b6d089e26ac006888d0c3a336c54c41c7802a02d430e83471f4a25f20aecd6b1b7e37c2079c06f059e03cc08883ab03de114c172818f047214ac0ae81e90b0a0a642ad80f701a614f41da832b04fd04460888f1f039620f2079c2cf03fd01be03780f311fe24244838def11f903ce0f680f300de239422981c707660d8c49d8931127a242c0fe83c3190e35ac755893486c7114c0e383b303ea03ec1b1894b121a34b44a24363802a238447d8d2d11e5071e7bd8821002224c20a8c1511046003447440f380de03cc1a58cbd038e0d8c1d981ef08a60e94489891f123a35f447143a5802611744734363997a0d2c210801308ba3c4a0e3c92f125a2444490892b089e100a096c44f1ee503ce0378e7b1d6a01be03780f3025a3a2c51f412d81e604b452383b3038e2a0c515844f047a17e20e3c2570c2a28b2096c06f01e604b441940f381e60d8c5ab81c717b607f45eb8f56838f0ecc1d28ab50786063c0e343a583fa113c7ab436381e601bc15f812d86960ba43ed802300fa01240a3812c857f379c78a88a081e701bc2f080f303db0dcc15f40f381e62db400a89bc81e73dc45b58015137502d6008822e80df02d403780f303da28f412b8a3a83db0bc47de80131b1e25da079cd73145d02d605a80f315fe03cc5eb841081e70d8c13a8b46816b2d5c05a8af3083a102c57840b581e6004c05a8a2105e2003c009884f05d238ac0f683a4816b004c00780b5172a102e0fc8443076607ba05ac44f109a0d2c65e82bf06ca212c05a8183108903ce20580f3162e118600a89a681e703cc1d981ef088607e45a2440b802e004c4f0801708160ecc0f7812b088703e411e844288bf003c45d444387863d72220c23b193510f629785868873113c5a344278b2e161411d8628815b0b3c5a64045815a0aa4022800a882710a47b44135891e04d2200c31910310fde15683f6879b113c7c6410f823e043a1d2c1f91be207444de41c1884e0e940e084810546135a1a3c44f172d0c260e889aa82df05bc4da424d81060f342a6408d8c0234ac1aa808d197d05660878b3282a7114c1a341298b8631842a3824c821f043c0a981590612004c007801713b21734422410f831a054c0878017001e004c4f989d50b9a2102087c1290561013e03b8ebf0536043c200804e87170aa41d743538922) (q (ReplayFast.packedGroup 6 0x10c15e83071ab23102021c003011d001e021800700ae016c07183e31bcd016e021800300b6015c00380cf053a359400888a4819f000c0218057000e0b0c00881d880b7015c021880080af2e94021c45319b6010a01dc03b0a0e072470c4043808635bc021842d08a61f1c21481e5077e0b0c6568c57081e31646388557195e0cac1a080cf06b20df41d183fd05aa0b7402b8c9118fe204c5868bfd00263a8402d405796220e8c62f8c4b1a4e15bc6488c7f0026050c768842f0a52015c02d40439836010a047c1591705010e00380030086073c1f1800304f1001e0478d6f000e2e92047c00700062e7c0018eea80fb003444f403b809608940d340338b320c82003cc1b000e20040038033007601f42148ca1002e118203ec007007619540038033002e2bcc5a58615123d01767dc80871489001e00180330b7a2e945888043000e0dfc22781cc800f001c4918949025a252a003c04308a61064604823d000e034c0c0861117f601746668dff16cd010e001832c806700cc6b78b11021e2d9a019c003006605645744033802e000c019403d80063bca01dc003096100ce5b1810f1615000e01e800300660aa41d780f3159600ec01e80f300862eec2318cda8087000c0198081026a00ec047803d01e60f8c03e82e301e2010c21a80b8808707dc0218c9a811f00cc1c9808101d501f65c08b51011e08f403e8c8281e700cc1c98003027e0f84134403d800600cc04080f307c6379c01e40f3800600cc04082a9075e0f8c01e88351836000c019808107c63c7c01e40eb8916040462a403d80660b3c5d282a9000600cc0408135007a0ebc167803b01d6114c13b8cdb19362b12075c0030066020409a803d00760b3c1f1845304ee2c4464d845e807b00cc040800307c602d401e40bd84763c72056c1e91ad900f6019808100060f8c167803b082e114c1d88b6d015a22344d582771532189407083c3007901e600b801110e900ee1a98033806610a41c8848f05b201e47a2803b01d6000c0198429072216ec03c848f055208c422d803b076203e456584470696359466d8f23173900ee001803308520e4424780791e8a0b6415485bb0462116c07b8155007501e6019848f08520aa40018231026a00041c8845506ce03cc05e829702160fac1f3807881d700ec67a846a80f304c403c8185025d01e6098804d00a201e40bb8eef01d5042e21482d90826053421d82010a36230207cc03307220554019848f08520aa40018231088e084419583910b760b640f680bd1e8a116c01d83750a1a03dc1ad84a91aca0ed40e480f910660be42e98c7f1c220afa07cc003076207b46cd848f08520aa40018231088e0e442dd845b04220b647a2803b01ee0cac1ba835b076a0be463a862516ad00ee10f803b09b503de24784d306ea14341ad84a907c2078473381af08ed02f60198003091e10a41548231026a00041c88455052e0d9c1f583e7043e385c28d80f301ee06147568e41017903de71f81310402104a079c003006604d40008391052e0fac1f38e1701e503c64fe800d1199036e07880da81e707b408840e9938600545ce40b988722caa047c34716f901f62108ae6808708f4232403381d2023c5298033011e01f45dd8033011e010c07980b9174a01f408181fd0006347c175832b1bf235ac10988aa81e700cc65e808f1bc9010e079810f197a03dc1438155008a010c7668afc81ef011457a40f3997a0a1c2488b55021a2d32047c08f01d300cc05c8c07002e01145a2408f81d200cc03e81f7011e03cc1268fbb14fa3d9c4b940f381d203e4047c003076203a4019807d011e031c7bd80c701e6326a047c0e9006601f400182c3050e32f417d808f17d600442018398811f0a1c7bd810f011e2cf2079c23903dd03a601980e901722dac008889d00060bac70d40b9869602e2074ca4700060ec401980e900fa03cc5be40b985ce0dcc05c82ba81e7114c1798dcd0b2e31d417885950b7103a60fc800301d20a1c17d810b006237446f480f306fa0fac1168e1d1b9a03dc6d8410b8922042c0748cbd050e06940b68b60834b3b345f08aa082db2d94022808e821b3b34085c0431271040e2298451178103fe0fa8df2806707b40198dd7174903ee0d581948067000c0198a4714fe0ec407cc1f7145237cc11c8a811936070c7dd40f381060f6412d8de88067000c1d8803315b62e5411c81f5190237cc2298c49038630ca019c033020603e46f980ff188e05b40798c43192e076c0088b4701f6237207fc00300aa0d4415481c3021e03fc00a8011021608e464d845305f62cac07d88c881f303e40e18df3172d00ce00183b104fe00cc00180550552040c07c810d018e05b66f98c9b04722b72086c10f06a203fc00a8011021608e46638c9a82173ec41fc40ff97d62c4460d8ac081f32a8c5be823902d900ce245800300660ce41e4837505fe0fb47bc40f39be63022063c45308c502e619181c080fb285c001c07d052636440f6800280cb0044432403f8022222a001c003017200fc247835f018d00fe05c8003044e01f4032803f156201f401f8aa315b6095c56e406580ca28ac5168a2504ae288a01fc3d7006a0edc01f40b98006089c06181e701e603e4247835f14a610a4247835f01860e4408584ab032e0d441618239148e063c29587df0f9607a40f5801501fe) (ReplayFast.packedGroup 6 0x114422681a9001a285204cc035008e03c417882a702ca0264118828514121fd43fb8979015223ea04cc23b0262034c124800d1bb625c202dc12b035e016c04c88dd001a286a04cc12b035e0264145ccdb1319026611d827b195e156c09882af001a026412d826799b62144040894d190a21c204cc23b023e0264565818b83160f0479e425b99b621aa0d7ceff001a06ba02dc2a702ca096c118805b001a099a02dc05b119d08c606182a707620ebc1d4828512f208c47d94285801a2354046886084b7047c11d827b0262034c657828b050a08ec157800d104e207403f80991052253412d4099801a0262145c27b195e04c406182af054e047c1d883af07520a2c78c82611e510a2e006885b10ba026608a83bd01320d5a0b2c16513e200344624165847604c40698287075e0592143c969001a2162142c25f11d902360fa808c82570c04095427f86920fc4487427b88a2109a13cce8b126d09ce18b83730121085e10b8ac884d33a2c475426791f63a2c4ff425f9d1623d2079c4491c0603ca12dcc85105d02f660080bd1805095e5fc8bf5017a275a126c07f07e104a60fa838502520b32124c85f075e20b2118c35d02ad045e0fa83850252045c0ab40e5872a03920d7c451035d04be4808cdb07722432010c12f1c7a35440104227855a123c1a640dd81ba0f9406b422599b63e3a021c4530085087e1b2818a839f0ef411d81c51966165c63a82b5039d062e2288f94822b0ef411d81c505a2165c2c98c7518b633440e78811022a13ac1a0818b0b15085e4a783af14d5084e5d28cdb158108460b8812e83e7177466d890e83db06f466741eb9ef6296a0f2c4591c89076611c80d2839f0ef420d41318476033a054c1f50152055a031c13d026204bc0e4815f00c5036e14f80da80f301e419b41c784be0922064c2f10191030606081531665030605d8b1d01822cac23380df083903060608466821b113c08640a9870a17142a48caf059a3adc0548355065e0d620e1c33318b105460018150838328dc0018a34835f114c467410d866604320d5c451089a300a0d4c451089a236a0d3c44d11ad069622889d0830b114c0c241a188a611345f44093861e024a0a8c807063205441f487e4833f142c0a84185866610147408c5883030dbc07189d282ef0c640d0416d992208e430f415980062c720aac32b1ac5054e001812c81b70f4c64e80da829b0e142078d450b8a05320a8c40119e62242022c1c51966165c1b28c75008905361b28ea31a0d02361c2808c81a3000411f81f31d1e03420a2c00f0026213a09fc013143504d605d8b1a809b0f84026412d81762c7208cc013001e213204ac5d3012a1562086c19f06ca0512085c2ad075d02ee05d846682030aac1d740bb8176173420e40bb966602ec51c83851a760c9420e40bb966602ec59584530202026c6498ec682032ccc05d8b2b08a604046498a9082030ea448d80ff88a636ea07cce231cb902ee05d8aed15fe063402b818d168e08ec64886111ad2179c29785871236268c0068883063632e41d38d9d06ca3b1c7258b3281772bb457f89a30176063402b8e27168d03ce1b68e4281e300d421b40eb8002011a02bc451168d01165f982f6807b0bc402b4007808a2eec01e80c1000d00f602280031789001e0228003000e00c65d280e31dd5001e01e80c9008a001c154800b01d603c41f9803100223a2c41040f18552032402280071d1600441b840eb8552002c55480311d1624c201ec04501d603c4022803c81d7011400380eb156100f6001803d173d03260228003019203045a940c9808a032407980f781c62d32079c045000e0aa45a68a9707e600fa078c0e31de103ae15483f31e1e004415483f31e0d0326022800316a501160d980c9000e015c5658003008a03ac0e7807f13aa296c0fa8217001a22c40bd840281d7015c0038acb05520fcc7918bea819306cc00380571596000c0648b09039e110a064c43300af06cc02b40c188a60ba415e8d0706ca0c1c653405b9d1620c202bc057008a0aa400181cf00b6002c74580c107e600c40a840c180ae011402d8007106a3a2c00181cf07c6023e00a88e080b7001c02b8f1f0006073c15483f303dd015e022805700b6114c15480c10192023c45e80f1075e03aa078c0ff14bd03ae11d84530302326c745832b072e2522069c18f0231023e22982a90772023c11d80cf14bd03260018bf9047609cc00182a90772033c52e40c18552044422983b9038e08ec0ad80ff1465023e7bd8a6280b7015c022805b08a63a2c7bd8a5f0716251a02dc10f1621015e0038ac0808b2d9c02280110552000c0e783f3045d01160038d9a808708ec63e403b86d63a6a003c1b30076001c074403b800e015c02d8beb011e00ec06980430182118a021c0450086001c6148c33019227e2069c007011e2caa01dc00716561144021800701a600ec27d40d3800e3c8201dc04500750306255848d018100ee22382a90c0a122421482fb0076141c1da82b6811f001c02b805b021e118a02dc00716f9015e00380030552023c02d81cf0c2214bc2cc861b00ad016e02d800719b62c22067c1f505c9023e02d800719b62b9a02dc0170186016c087826680b7005c0038b6080af102c11c858707760eaa021c00700063092003c04302a6001a021c003178a306c00382e90006)))) (q (q (ReplayFast.packedGroup 6 0x1ae19d806a813300545f5408f811e05c47be810280c320140b88211026605240ef405f8132017c030808508a63dec0d485dd19b63664116820b02aa08c204cc08500c2017c03382330b9a305431682a71ef6177410b405f80c2021404c80ad002a00e402f40d588aa141c2d0817b08e6051c241405f80be251a056c01508a63dec0d4821314be08b40aa409980c202142e680991d160a9c2298957022e18b40954099809e023c015807701560624056832b00d60a3c0b885fb03290186042806101aa013c0338dc7029e36e40b182ed1b820262030cbb100c20352056c453026e15fc2e78ce71c2a0bd2030c085015a019c764893717a22f340c78060815b02140338ec9005611c42e68bc51926053476540ab867631a2030c0ad0155008e030807705de008a069c3330b8e175c2f88e81102102ae19980aa815b05040ec40ab82c2355c1d6409989421112047c14b03b9021601a8084809312f47c0402585da053c6e3838100920092027c04f0132023c08e803503660afa04cc04f011e047401a80ab0132034c15f40ab809e023c08e8035057e04740238150811f013c04780ab006a039c05680ab006a023c02785171ef6336c080818a815b013c0558035011e02b4073c51704aa02f60718224815b02ac01a808f009e145c1558f7b18be336c2ee8c6101ce06fa055c9cb011f00540478035009e02ac0398bff01d2013c055808f006a01cc7bd85dd19b602b449f89010c3a2432056c0ab01f2023a055c04f011e00d407480ab020a06ac64880ad18fe02f2082c1db0203342c72e810500aa3dec66d8100820b38dc19f410185560ce410b40e9809e023c01a80e900e62ffc2ee894701f3013c01a807317fe03ce66d8f7b14be040456040ad8bba02b40b240e983b602ac0478035009e317c6488c6118fe039c12b80bd817a30140798c0881cf10c416e8d0b01f102ae027808f006a0d4405580e700e62ffc056cf7b19b60b7a055c08f009e076c1a88f7b0bba336c53a827e811f00545d28085011e38dc5d8408f810a013c6858e5d065610c416e8ec918c5021600688aa80c30ab4047404f834e013c0428061030e16840bd8dcf0442078c13680ab029e02b42238e388157061c2d0822103c609ac0bd80aa80c302140d0804f010a0184056c157002a17744a04061810a013c0d380e900c206847bd8cdb159604144f989fb12d627546fd837d015a0572082ccdb1596317c03b80070056068c0828d8703120cac09b801517b904de6258c610592064c09b41a3802a07aa074c085009e0ec456580e919b6068666380150341023e04083ba810b069c033804f034e018417d80750056336c7bd8acb086e29c203accdb1ef617745658903005a10da030c04f1775017e2298c570ba2316c62f8c4b0a7631840c78d5d03f6161c0e18405066636546778d0903ea07c411c83f500be01841a281a300e9013e02781a7030e168411081e300ce09ac09e817b0156114c7458d8b03d9013e047804f034e021400384531d163dec66d81f3035208b46cc820b02aa35e2118c015127d055603b81548417260c00a8ab883e707cc7458d9083e701dc0f9845319b606a411681550416261c4c582c51301082e2298155002a084a0aacd1502aa361a0f9c4531ef6297c00a896d058a25c2042c007034e013c04784531d163dec66d8085054e085a042c2a71d16114c66d8f7b010a04ae48283b9121d021615383bb025602120c5c98112ce18744e9408f834e023c0c385a102f608840f1826b00ce02ac745820a815700ac6fb408f809e114c04780070156035600a8ba4815727144e489c1058a26fa047c279054e013c0d38007077636ac16e8bb1010b114c62b8c5b18be318403b802b05920cac634806b011e06240428ccf01560fea047c077005631a4035818901aa339c0af8d02809f114c0d3804f011e0ecc6b281f2811f013c15681a70b9a062c11883b91d16114c66d808f1219062e0d385cd031508c62298e8b1ef60d8a0c5c003055a069c1dd80811c360bbc6dc814f0316088c76e404f834e173400182ad08a63a2c62b8c5b041600ac1dd83b10102386c737804e841724c400a88e683b3161430b8d4f1b2d06fe4b38981075e23a20d7c23b0353114c6bf41a7806a22ac00689ca834b00545ff418b829e0f3c02d4179877623ba0b2c3491285055e2ee88ec826335b4476412b85ba36aa094c2a502f217ea081c2a502e217ea04cc035057e0264455800d138206944e881030bba239a081c9c5069209bc4e48ddb029a08fc76d4099806a0afc0818099115e229413088a2813300344e889c304c22712023c1d7008d016e0a78db90416008201ac12b0366016c0958035013204a400680d30a2d04a60d380d383ae067a02dc12b006a026402d8165025600d404c813100b709cc0c880f10656016c46980d312e63b140ab40d3801a04a442f409981a602640988165801a0a2a098ccdb10dd026604c80d388a606fc46440999ef604ac04c800d01530a9c4b989f9075e097a04cc2a711923a2c124405b9ef60a1a023c14f1b8e0bb471e8d51004900d601a8fbf08a2003446e4035806a016c0958047015200344c9823903b2026447d40a9825600d446e8047808e0a2a04cc26f1bb6283a023c23b04f6156c098800d04ce003411d825b031621ba01ac05b025600d402382930132) (q (ReplayFast.packedGroup 6 0x333a004c009054e0e92004c00900320134090829b083e105418880190012007c10e821b004e0b740f4803b01820a9c027837d065215d2027c009043a086c00c801f009a014410c803b009e030415682a700ba0e14198405d824a1ba2028c41f082a02ca01dc0090032013400f841f082a08dc189803b043a086c0138219054e0aa41778237069e01c4027c7230d96027c342403b8076013615382a9045208ac26a809680770ab420f82a9082a00ea00fc2ad083e0aa420a801f02aa00ee1cd84c2803f08a41158edc80330ab415483a1040600640268019055a080c00f8a37021e034c53c401f80ae0ab415483a1003e293451a81f70e6e37c40e881b0803f0e0c02e8737021e182a00cc0191476043c01d4019855a080c15483a1001200640348bb5164207d40878737003e054407e871480330ab4153808a8013015c15682a900120e8410180e90032014401d807b182e2f240fa804e80f70a9c154809d00d30a9c1c2873703ea031201dc2ad054e0aac5418a6114ee29cc01d897680a30ab400480e904060aa41d082a705560134028805d149a29bc52c8a6503ee00ec0d8873680bb0aac1c1873703ee293c1c68a5680a3015c00c82ad00120aa45338087009d013615682a7055207f439b8389070e028200cc2ad001203a410182a90742030400c873700ba01340288389070e2eb2028c2ad05520aac47f8a4f00a2294202ec0571b1e007e15682a7003e022415382a9070a06d200fc2ad05520aac5368907150629dc0bf8a7280330ab415482ab0032007c0fb831503ea0174536890710ae2a0a00fc2ad05520aac00f81fd08f2021c5278051949a066452b401f855a0aa41558bc9176a2f6c49d817f177d006615682a70552007c02681f50031013615682a901462952004c0c1018e0294156841f0552001420a810f001201dc03481070402147c08d4009818e0024002804d040203bc0ba404d821e031c1568009083e0aa4002841504fa037402882a500f6099400280ef00990146004800501da035c06c826307c2014206ec2ad083e0aa420a827d018e002400280dd0512046a063c0c102420aac15683dd03de079c0ab80c70e9d055e1538302818f0ab415382ab02ad02960cb82a9000a0aac03b80a5018e041c03540c7818e0652074c10f01760aa415387dc814b0ab415382a903de010c11c815d021e03a40528b1a82bb0aac0f782ad054e0f740f3874f0b3a055e00b85bc82ab087410d8edc82a3088c1108edc82970a9c0ff40cb896e032c001839c8293015c6f0414780ae317a09dc0571c0904de02b8d268267015c207413180ae0812097c0571a5104ae49481218046043c060411786ca012c2be41159b5212d2082c0230319040e5c180f381c62d9a05cc00d111d02c624883e906c1015e07980570046063408784531655015e0798057004602e4229843480af076c07980230182114402b810301620512081c4510399015e011801700ad04060e9817716c501f603e89bc81f30c641c0815081e703e40798b6681f311345c6845316fa11445cb83190702067a079c44d171a114c5be80170022030408e889881d3043c05d4075821e01d2073c7b5075103560118b07021e2f92069c4510882010a067c4070085033600989b51dc225f2063c2a3035a0f3a05ec8951bfa2232021c0ad002e2e9402f8e37008502b601180c08153008c5a3409980462d0a047c3bb11d5021600b8075804602ea039c4111d21017e1588032809f317c6b58c61189604f409d80cd03120b7479240439e26008c1294039821e04b201ac10f006704b4011c0350072017c02180330046069c15583bb02262812019c023034e00cc027405f806a272a01cc035139600e4021c023034e047401a8517008500e601180351396069c1a8811d0a2e0aac11283ba806b00e401a8023034e017c0398075002a069c01182ab0bba3dec09740758046069c08e81a480bf00e401a8023034e04740ed8043804617747bd8cdb1f3609fa01cc1a700460484011804f034e04740ed8033006a00540798022806b00540278023034e2e94019c379197100be017831f1c69008e02f8023138600cc01c8f7f006900e602f8023138600cc02781a7030e03540e489ff1dfe389a011c007006602140bd8dc700be013c042803301aa01d401181870392019c01c80c71436010c0e78a048087010c4eb402380be008c03a804f010a00cc06a8067018e09a404c8a0b00c337f419988f4804702140198067004500ce056805f011e270c02780a9198e0184308803302ba27f40f4848709a21094260851b13fe0d3c0e48e26815b001c02f808f138627d44fb89e3198e02b44ea815d03d23dec4b58d2906fa3e8c2ee8131159502b6054805f011e27dc4e1844d1ef63e8c2ee8f29074e23b2054c05f011e00d44e1408f80be283c003805f13d6023c02f80a9089627741628a048153023c042807500be0ab422589dd017a3dec7458fa30776237c1dc88e08133013c24582ad06a2278411d80cf1e720eec474843d01a5023e02f808f141d010e08f81150c4e010a047c08500ea023c02f82a70132112c02f8f7b192602a44c6409988963a2c1128178811f1734042c03500eb272c02fc007010a01d4033805e80eb01d402fc05f013101d602f8bbb05f6023c02f80750109023e042804f011e00ac03b80ab051e) (ReplayFast.packedGroup 6 0x292c79c8f3f021e074402b8bf8801b00e40118001002a3cc2003c00700020124040800d0072008c09a4039800201240408b82801b004c0008f6c800f001c02480010102003401180df08122cca006c0490002020479b80c916fa037c1384001801a06cc000400d8002003402180070092038c006807f020a09dc0118b11009a16640e281d113b90036071800d15c60124040803d00fe028454c400d8092020401e80e3135601fc0778a98800301d40308fb70002047c03a8061001a2df401c806b0b0a0112035cc75195e364c0ff404584720efc08f8061013a07fc0938044807301d4030824700010036000807500c200341638251197211641b280391352021c5ae4039809201d40308001058e03ac03f80cc801b000408f807500c207fc03080eb00d600345aa89b503a204c2006c0611dc200344d4400180ea01f405d807500c23edc0508061009201fc040803d152e26a40758b5500022d741e0808706ca32e401c888a810f08fc1e08357041a1794445855718b60c6c068400180c20124040803d135200040f2800d801a222a03ec075017601d4030807d16fa012403f8061152e02041e3803c80fb01d40308b7d1f6e01840718239077e02ac07680a30ab626ac79e835680c3008c03080bb008608e406b40618046012403f80611da6043c067899280eb038c04380230412021c03e8075021202241e389e2811303bc019408780fa0424071807504722dbc5af89ad077e03b402281d115c901f603a807d004626b405c80e300462d7c084800103ca32e410f8b7880fb01d40848049010201f40c0899b01d63b844f4407d81de04b203ac04900fe2a6c68980231511019e00a898680c3008c02cc0130175015e027828c80a3008c523404b83a2025a024ca4700460c12020c017017500e6070816b008100d60068864805b020c247837309690026090802d08aa012401a803905560f440258b9300a200245b5838306a2045c043405186d2005409d89ba8097115401c8121005a0aac1e883db033900fe01f8b4c8093048401681d31ebe3e140804035824200d201cc12100720b0c01a40398072074c016800909ba008c08780bb0046103406a40398092048401c4049801201d40168191065601245b1824d018a2902024c075005a3d7c00481910656004402b403d81ee2d4a016cb7d007a012400480350096372401681fe8097038c00a81ff1efe009c03089b2809300240258009007a00d422a80491cc601446f4811716c600140488a468093002401e8243048a07fc0bd8e41025100f60048049007901461bd8491010602c427c404b87b2045c1da808916c50126006807c807b0024117888c806b00d405a8035001201ba01ac0391ebe001a016cdd107b2020c016817b030e00d47208dcf01b6078a01cc009100500d622a83f71cc601240cd4009807205dc01a8b7d009600f400485f6809705dc01a8009000e2d3a01cc03500ce2bb201ac06702ee043c003812c8013019c1618039006a00240288b9300960d9404a813b00b1025605282d700110146004817716fa00d4052805116a62e1c03b8c7f0bbe291419a80bc80a300d40288b5b026632bc31989a880a305dc5be80bd001200d404a8b9503f2014204ac0c3012a0db409d80e68013019c1618008812b030c77e83a8806b09040338095006a04b204ac09506f2012a04ac0670176043c123845500ce123405d810f046a022c1168095064e1172052c177014a0ec409080bd16f90296001806702b200d601a85f680cf019c0118638813f07e404f409585820f7c6d04091870a021a03ec011135501ee07f8b7c80db26dc0018013025a00760118b570046028407f8aa3076224a200dc377003613741488d9d060e00740368023129a0acc04181e716fa26a454b823f079a0f0c04a87e680db06e400ecd9d060e0a4414a837d0036122c1bb800302c62534683808101060b7403681ef003a2df41be800300f616446308c4b059629946078ed1163101ee245828d0392041a036cd0705ba0c1c0118b7d003a2a6c16585c504f500761e183cd003a174a010c01312d1006e010801b0b9a01f200dc02100da2df4010801b0256000c03d89ad0b9a02e200dc377052e2534040800300360e7a03dc3771a0e0b746ce830700f501b61bb83170121008601080030069008609f80a8803b08f4052401b929a341c14881bb1b3a38cc24783b100060a5c14183cb06763af403683ed020e006c00e8e5f09460084065821503c104260218b4e820f0f9c1f684a881fb291c02e8b8281f7020c1d480bd81fe24a202bc057017903be02b816c80c3015c03040ed80ae18b2074c057102d011602b804481bb015c6c440d980ae104206bc05702b5034e02b8182818f015c6fe40c580ae3192059c057028102be02b80ae8157015c31240a580ae18fa051c0571ee9028602b8cda813f015c7b3409d80ae3b6204bc0571be1022e02b8c8c8113015c656408780ae351203dc05718d901de02b8c9080e7015c30d407180ae3212035c16704b901a60a7814880bb015c0a6405180ae3ed2002c0050771013e02b8c8a809b015c3084027877600160028023054e083a002c0050295002605d8ae4800b009c00482a9055602ac03b82a9000a0aac026810900d5013600280fa8077015c6c7402780ae03041538072803f015c6b5401980ae))) (q (ReplayFast.packedGroup 6 0x600181b30016030400180230002004400680c1000a001c0118b8d01262262000c00d000203040018005000e008c00c8055021a2e5c0048037009d00660608003004600464948053000203040018005000e008c55180ed00290036001800d0366002a006c00301820014003802301fe0114494400180020122002c0030366012c00280c1004618d2002c0010182000c00580231126017400280f110a9000e001846700462d9a002c02300a2222a001c00d08cd00060018005002200045ab400380060014008800100bd0046001800a800b000c002800b96e6008c18e4005800a006c0058b930132033c02c400b8016001409b85790022006405d8023171626dc010801f172a123c01e83651cee2e5c139801c803f01e400f402183aa005200fc0231a0e00f416e8491015e018c5cb40198016004409b8c8f02ce004c4db8a0b1b02010a008cb8d004602ec0098a0e800b00445fd8b670046001405d401580862d5a008c041001b008c7d0400b8016000c00680710022008c6db8b78802300341408003081a0822006c019002a0a0400680bb000e008c0058034801b0304011811d00de04740068077009a31fc297801100e6093443240198006017c5ab4015802a010c00a8281003e001600281430652006200fc00b000a00044ad80291885005614080f500162e5c00b830902f9002e140800b0922008c0048015023a009c5be812b0046000c02b8a9b01422d3a00ac00b002a002400f80230142019200fc00b004600fa00ac00b0046002403a8a988017072c060810f081a22340178b7d00062d7c248806700ae04aa002c005055a002c0158638800b008c05d810f001e033c01388dc800300040428fa10003005405d801f000224a4002807b00961172002c001002a07fa000c01f001a005405d810f000206f400282770042123c1ca8032804314ac0fb8c06800b005400f8001001a0014088400181760bb401d80210232123c00040218076043c02580bf08b6089c0098133186602cc47c401f802a02ec013801f00360ec40f7823901d2022c77b401f802a02ec00f810f004e00340108277007603a404588bb01ca22e2010c10b0019007e013801508ba02ea00ac00d055a008c6e38db902be072400a805b075e011c0988a98802b008c0128b66801b008400a801f005a0034035402d8046054a00fc021003e005600a802d0072226407c801100dd01460508864807300540168293007208ec44c80111bb62d9201ccb9704e602d45b34015805a00bc5cb80150182004c0ff801b01f205bc5c94015805a00bc5cb8051023a00e411d8069055e00544d989b5025e031c7d1837d065617246cd4039805a00bc5cb823b136e00e45b3405180062dca016c06d00a2000c0308021135a00545af801b172600b404f8b7680db01440018061153608e44d6801500722d7a030c051004201b4056800d821e000c156801300c200344f8406d80d601460108051003f008c00f80ba80b3043c186405196fa014403681af172e124402b8b6712520044013889880a32df405d843f154603ec0ff4035835e2e5a010c02100b229c401a80f9120a29ec0288a390686291a02cc051040e01640608121002e298c014890080b3008401380350815008602c80231bc601640118a41004203fc050807d125101e61b280d280b3008402c807880fb014c511407992c62584087840712f100860018351148e008c01081c080eb02845a640718006042200fc1f5012e049400f406b8046000c0e34067804e01e2000c00102290186000808e80b700041dd405780020612029c0010751013e00084708097000412a404580020e9a01ec001096900d600083488067000449c400b8002002a013c001004d00c609088fa80530964021400d84ea010a003c02316f90006000803d036600a45b980018002004c003803280030034018800103ea007a003c1b3000d00360038029001a00d40a181b313cd00d601189a2800f001c018800103ea003401a80e3008a03744ec4045800e008c01a80e31331001e0188023000e07440224007800e00c2022c24f006900a60228001006a0d4404d80fd02050036025803500020174014804b197a00346d140298096000404d802903ae016a025c00d007b03cc01a400d801a00f40898034808b00c400081f5008a04e4099813d000200d41c2803103ea17142a482cb016e029a022cc4b028d00f601e800d006200040fa80230856012c01a80e304962c1a006c0ad006200040068423197a013c0008053008a00c40fa8c9e80a700040488034808b008c4cd810f13e100f60188035011a0002018c03d006a0d44018403d806a00f402181b3169d00f602e8000806b00d4021803d006a008c0a98035000207d4022805302e616442c98c4b18b604e4091809c80a707d40938125013a313409c40459f62004c056803596ae17a401a8c890142265201acb57007a17a40018035025900e600d8038806b011405080831b36020c01a80830006014c5508057003b00745be405780362e4c0418cb904e60d940db8aa6808b000c5a7808300062b940508a9a807b00f40b48a05000201140fa804b009300f45994045807a0b5c574403d80462e0a01cc071172500360fa804a800f00040fa80968003001c000804900fe020400680671579003601c8023000e00040248081001a) (q (ReplayFast.packedGroup 1 0xc0028031008a2782003c015000e05f400080050289001e0008015000a001c0e880090476213a004c01501ae0002003c00f0001001609080038bd2) (ReplayFast.packedGroup 0 0xe00540018001002e035c009823b01b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22791 : (runProg 6 (evenMask 217) (s22791,get4 s22791 0) p22791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22791 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6359 u89 89),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7272 u74 74),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2408 48),Z7760,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3762⟩,⟨⟨(R u65 Z447 65),Z6954,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1582 32),(R (R Z7394 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4050⟩,⟨⟨Z747,Z7058,Z747,Z747⟩,⟨Z1920,(R Z7519 u89 89),Z1920,Z1920⟩,(R Z3181 u46 46),Z4362⟩,⟨⟨(R Z1143 u85 85),(R Z7192 u74 74),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2201,(R Z7611 u83 83),Z2201,Z2201⟩,Z3521,Z4662⟩⟩,⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z6890 u89 89),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1450 96),(R Z7292 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2519 113),Z7794,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3827⟩,⟨⟨Z522,(R Z6982 u89 89),Z522,Z522⟩,⟨(R u96 Z1649 96),(R Z7418 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2988,Z4130⟩,⟨⟨Z894,(R (R Z7096 u83 83) u89 89),Z894,Z894⟩,⟨Z1960,Z7537,Z1960,Z1960⟩,(R (R (R Z3262 u111 111) u119 119) u128 128),Z4446⟩,⟨⟨(R u32 Z1210 32),(R Z7210 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2241 u111 111),(R Z7691 u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3572,Z4743⟩⟩,⟨⟨⟨(R u2 Z265 2),(R Z6909 u74 74),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1489,(R Z7322 u83 83),Z1489,Z1489⟩,⟨(R Z2677 u114 114),(R (R Z7829 u55 55) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3872⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z7006,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7449 u55 55) u119 119),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3047,Z4182⟩,⟨⟨Z991,Z7129,Z991,Z991⟩,⟨(R u48 Z2032 48),Z7560,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3395,Z4518⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7239 u74 74) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2314,(R Z7711 u89 89),Z2314,Z2314⟩,Z3645,Z5072⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6931,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1546 96),Z7360,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2749,Z3984⟩,⟨⟨Z676,(R Z7038 u74 74),Z676,Z676⟩,⟨Z1821,(R (R Z7490 u83 83) u89 89),Z1821,Z1821⟩,Z3109,Z4262⟩,⟨⟨(R u21 Z1096 21),(R Z7174 u74 74),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2134,(R Z7589 u83 83),Z2134,Z2134⟩,Z3452,Z4578⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7256 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2376 110) 112),(R (R Z7737 u55 55) u119 119),(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3697,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z6517 u55 55) u89 89) u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1418 32),(R Z7277 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2465 48),(R (R Z7765 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3767⟩,⟨⟨Z471,Z6958,Z471,Z471⟩,⟨(R u96 Z1602 96),Z7402,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2924 113),Z4080⟩,⟨⟨Z767,Z7067,Z767,Z767⟩,⟨Z1927,Z7523,Z1927,Z1927⟩,(R u110 Z3190 110),Z4386⟩,⟨⟨Z1148,(R Z7196 u74 74),Z1148,Z1148⟩,⟨Z2209,(R Z7617 u83 83),Z2209,Z2209⟩,Z3531,Z4686⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z6894,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1457 96),(R (R Z7303 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2615 113),(R (R Z7804 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3852⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6987 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7434 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2997 u114 114),Z4146⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7103 u55 55) u83 83) u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u110 Z1970 110),Z7541,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u48 (R u32 Z3284 32) 48),Z4458⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2253 48),(R Z7695 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3613,Z4926⟩⟩,⟨⟨⟨Z289,(R (R (R Z6913 u55 55) u74 74) u119 119),Z289,Z289⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7330 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u49 Z2686 49),(R (R Z7851 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3876⟩,⟨⟨Z628,(R (R Z7012 u55 55) u119 119),Z628,Z628⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7457 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3054,Z4202⟩,⟨⟨Z1028,Z7135,Z1028,Z1028⟩,⟨(R u48 Z2045 48),Z7565,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3428,Z4530⟩,⟨⟨Z1307,(R (R Z7243 u74 74) u89 89),Z1307,Z1307⟩,⟨(R u110 Z2326 110),(R Z7716 u89 89),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3652,Z5223⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6938,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1556 96),Z7365,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2757 u50 50),Z4004⟩,⟨⟨(R Z695 u46 46),(R Z7043 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u68 Z1848 68),(R Z7494 u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z3128 u57 57),Z4292⟩,⟨⟨(R u21 Z1104 21),(R Z7179 u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2144,(R Z7594 u83 83),Z2144,Z2144⟩,Z3460,Z4600⟩,⟨⟨Z1360,(R Z7260 u74 74),Z1360,Z1360⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7743,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3704,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6541,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1426 32),(R Z7284 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2511 113),Z7771,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3774⟩,⟨⟨Z475,(R Z6963 u83 83),Z475,Z475⟩,⟨(R u96 Z1607 96),(R (R Z7407 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2936 113),Z4094⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7082 u83 83),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1943,(R (R Z7527 u55 55) u119 119),Z1943,Z1943⟩,(R u110 Z3204 110),Z4416⟩,⟨⟨(R Z1173 u55 55),(R Z7200 u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2229,(R Z7626 u83 83),Z2229,Z2229⟩,Z3555,Z4702⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6900,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1477 21),(R Z7309 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7812 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3859⟩,⟨⟨Z545,Z6993,Z545,Z545⟩,⟨Z1723,(R (R (R Z7440 u55 55) u89 89) u119 119),Z1723,Z1723⟩,(R (R Z3020 u51 51) u57 57),Z4154⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7118 u89 89),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1988,Z7545,Z1988,Z1988⟩,Z3331,Z4474⟩,⟨⟨(R u96 Z1236 96),(R (R Z7220 u74 74) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3617,Z4936⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6917,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1520 32),(R Z7346 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 (R u21 Z2699 21) 49),Z3880⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7017,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1799,(R (R Z7470 u55 55) u119 119),Z1799,Z1799⟩,Z3080,Z4212⟩,⟨⟨(R Z1037 u83 83),Z7147,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2083,(R (R Z7580 u83 83) u89 89),Z2083,Z2083⟩,Z3436,Z4542⟩,⟨⟨Z1315,(R (R Z7247 u74 74) u89 89),Z1315,Z1315⟩,⟨(R u110 Z2330 110),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3665,Z5250⟩⟩,⟨⟨⟨(R Z374 u4 4),Z6943,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1560 96),(R (R Z7373 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2781 u114 114),Z4014⟩,⟨⟨(R u110 Z707 110),(R Z7047 u74 74),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1871,(R Z7499 u83 83),Z1871,Z1871⟩,Z3152,Z4314⟩,⟨⟨Z1133,(R Z7183 u74 74),Z1133,Z1133⟩,⟨(R Z2162 u46 46),(R Z7600 u83 83),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3503,Z4614⟩,⟨⟨Z1371,(R Z7264 u74 74),Z1371,Z1371⟩,⟨(R u112 (R u110 Z2390 110) 112),Z7749,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3722,(R Z6221 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z6641,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1440 96),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2515 113),Z7788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩,⟨⟨(R u2 Z479 2),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1643 96),(R Z7413 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2962,Z4114⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7087,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1956,Z7531,Z1956,Z1956⟩,(R Z3236 u55 55),Z4430⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R Z7205 u74 74),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7630 u83 83),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3561,Z4730⟩⟩,⟨⟨⟨Z247,(R (R Z6904 u74 74) u83 83),Z247,Z247⟩,⟨(R u21 Z1483 21),(R (R Z7316 u55 55) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2673,Z7816,Z2673,Z2673⟩,Z3866⟩,⟨⟨(R Z586 u4 4),Z6998,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1749,Z7444,Z1749,Z1749⟩,Z3032,Z4168⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7125 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2016,Z7551,Z2016,Z2016⟩,Z3339,Z4494⟩,⟨⟨(R u96 Z1244 96),(R (R Z7224 u74 74) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2307,(R Z7707 u89 89),Z2307,Z2307⟩,Z3632,Z4994⟩⟩,⟨⟨⟨Z309,Z6923,Z309,Z309⟩,⟨(R u32 Z1532 32),Z7353,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2724 113),Z3886⟩,⟨⟨Z666,Z7028,Z666,Z666⟩,⟨(R Z1815 u67 67),Z7482,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R (R Z3103 u108 108) u128 128),Z4234⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z7155,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7585 u83 83) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3446,Z4554⟩,⟨⟨Z1330,(R Z7251 u74 74),Z1330,Z1330⟩,⟨Z2340,(R Z7731 u89 89),Z2340,Z2340⟩,Z3672,Z5266⟩⟩,⟨⟨⟨Z382,Z6949,Z382,Z382⟩,⟨(R u32 Z1576 32),Z7382,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2840,Z4030⟩,⟨⟨Z735,(R Z7051 u74 74),Z735,Z735⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7514 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3156,Z4342⟩,⟨⟨Z1139,(R Z7187 u74 74),Z1139,Z1139⟩,⟨(R u110 Z2179 110),(R Z7604 u83 83),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3510,Z4642⟩,⟨⟨Z1376,(R (R (R Z7268 u55 55) u74 74) u119 119),Z1376,Z1376⟩,⟨(R u48 Z2404 48),Z7753,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3739,(R Z6307 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6385 u55 55) u119 119),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7273 u74 74),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2409 48),Z7762,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3763⟩,⟨⟨(R u65 Z450 65),(R (R Z6955 u55 55) u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1599 96),Z7397,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4070⟩,⟨⟨Z749,Z7060,Z749,Z749⟩,⟨Z1922,(R Z7520 u89 89),Z1922,Z1922⟩,(R Z3182 u46 46),Z4366⟩,⟨⟨(R Z1144 u85 85),(R Z7193 u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2203,(R (R (R Z7614 u55 55) u83 83) u119 119),Z2203,Z2203⟩,Z3522,Z4666⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z6891,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1451 96),(R Z7294 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R u113 Z2521 113) u114 114),Z7795,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3829⟩,⟨⟨Z531,(R Z6984 u89 89),Z531,Z531⟩,⟨(R u96 Z1652 96),(R (R (R Z7419 u55 55) u83 83) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2993 u114 114),Z4134⟩,⟨⟨(R u2 Z895 2),(R Z7097 u83 83),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u110 Z1967 110),Z7538,(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4448⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7211 u55 55) u74 74) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2243 48),(R Z7692 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3578,Z4904⟩⟩,⟨⟨⟨Z267,(R Z6910 u74 74),Z267,Z267⟩,⟨Z1502,(R Z7324 u83 83),Z1502,Z1502⟩,⟨(R Z2678 u114 114),(R (R Z7839 u55 55) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3873⟩,⟨⟨Z618,Z7007,Z618,Z618⟩,⟨Z1765,Z7450,Z1765,Z1765⟩,Z3049,Z4184⟩,⟨⟨Z993,Z7130,Z993,Z993⟩,⟨(R u48 Z2035 48),(R (R Z7561 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3399,Z4520⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7240 u74 74) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2315,(R Z7713 u89 89),Z2315,Z2315⟩,Z3647,Z5146⟩⟩,⟨⟨⟨Z330,Z6932,Z330,Z330⟩,⟨(R u96 Z1547 96),Z7361,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2750,Z3988⟩,⟨⟨Z677,(R Z7039 u74 74),Z677,Z677⟩,⟨(R Z1840 u4 4),(R Z7491 u83 83),(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z3114,Z4270⟩,⟨⟨(R u21 Z1099 21),(R (R Z7175 u74 74) u83 83),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2135,(R Z7590 u83 83),Z2135,Z2135⟩,Z3454,Z4582⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7257 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7739,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3699,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R Z6519 u55 55) u89 89) u119 119),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2466 48),Z7767,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3769⟩,⟨⟨Z472,(R (R Z6960 u83 83) u89 89),Z472,Z472⟩,⟨(R u96 Z1604 96),Z7403,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2927 113),Z4082⟩,⟨⟨(R Z771 u80 80),(R Z7071 u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1930,Z7524,Z1930,Z1930⟩,(R u110 Z3192 110),Z4394⟩,⟨⟨(R u21 Z1149 21),(R Z7197 u74 74),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2212,(R (R (R Z7619 u55 55) u83 83) u119 119),Z2212,Z2212⟩,Z3533,Z4688⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6896,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1458 96),Z7305,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2628,(R (R Z7808 u55 55) u119 119),Z2628,Z2628⟩,Z3854⟩,⟨⟨Z539,(R (R (R Z6988 u55 55) u89 89) u119 119),Z539,Z539⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7436 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2999,Z4148⟩,⟨⟨Z920,(R Z7104 u83 83),Z920,Z920⟩,⟨Z1977,(R (R Z7542 u55 55) u119 119),Z1977,Z1977⟩,Z3320,Z4462⟩,⟨⟨(R u96 Z1229 96),(R (R Z7217 u74 74) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2254 48),(R Z7696 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3614,Z4927⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6914 u74 74),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7343 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u49 Z2687 49),Z3877⟩,⟨⟨Z634,Z7013,Z634,Z634⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7464 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3074,Z4204⟩,⟨⟨(R u68 Z1029 68),Z7136,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u48 Z2047 48),Z7566,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3432,Z4532⟩,⟨⟨Z1311,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),Z1311,Z1311⟩,⟨(R u110 Z2327 110),(R Z7717 u89 89),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3654,Z5224⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6939,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z7366 u55 55) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2759 u50 50),Z4006⟩,⟨⟨(R Z697 u46 46),(R Z7044 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u68 Z1854 68),(R Z7495 u83 83),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z3130 u57 57),Z4294⟩,⟨⟨(R u21 Z1105 21),(R Z7180 u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2145,(R Z7595 u83 83),Z2145,Z2145⟩,Z3464,Z4602⟩,⟨⟨Z1362,(R (R (R Z7261 u55 55) u74 74) u119 119),Z1362,Z1362⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R Z7744 u55 55) u119 119),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3706,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z6547,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1430 32),(R Z7285 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2512 113),(R (R Z7772 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3793⟩,⟨⟨(R u2 Z476 2),(R Z6964 u83 83),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1608 96),Z7408,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2946,Z4100⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7084 u89 89),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1948 u46 46),Z7528,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3211,Z4422⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7201 u74 74),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2230,(R (R (R Z7627 u55 55) u83 83) u119 119),Z2230,Z2230⟩,Z3557,Z4706⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6901 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1478,Z7310,Z1478,Z1478⟩,⟨Z2659,(R (R Z7813 u55 55) u119 119),Z2659,Z2659⟩,Z3860⟩,⟨⟨Z557,Z6994,Z557,Z557⟩,⟨(R u2 Z1727 2),(R Z7441 u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,(R (R Z3023 u51 51) u57 57),Z4158⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7122 u89 89),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1990,(R (R Z7548 u55 55) u119 119),Z1990,Z1990⟩,Z3333,Z4476⟩,⟨⟨(R u96 Z1238 96),(R (R Z7221 u74 74) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2261 48),(R Z7702 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3618,Z4968⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6918,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1522 32),(R (R (R Z7349 u55 55) u89 89) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 (R u21 Z2700 21) 49),Z3881⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7018 u55 55) u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1808,Z7471,Z1808,Z1808⟩,Z3082,Z4218⟩,⟨⟨(R u21 Z1044 21),(R (R Z7148 u55 55) u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2084,(R (R Z7581 u83 83) u89 89),Z2084,Z2084⟩,Z3437,Z4546⟩,⟨⟨Z1316,(R Z7248 u74 74),Z1316,Z1316⟩,⟨(R u110 Z2331 110),(R Z7724 u89 89),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3666,Z5256⟩⟩,⟨⟨⟨Z377,Z6945,Z377,Z377⟩,⟨Z1572,Z7375,Z1572,Z1572⟩,(R Z2782 u114 114),Z4022⟩,⟨⟨(R u110 Z717 110),(R Z7048 u74 74),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1873,(R Z7500 u83 83),Z1873,Z1873⟩,Z3153,Z4318⟩,⟨⟨Z1134,(R (R (R Z7184 u55 55) u74 74) u119 119),Z1134,Z1134⟩,⟨(R u110 Z2167 110),(R (R (R Z7601 u55 55) u83 83) u119 119),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3505,Z4616⟩,⟨⟨Z1372,(R Z7265 u74 74),Z1372,Z1372⟩,⟨(R u110 Z2399 110),(R (R Z7750 u55 55) u119 119),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3724,(R Z6223 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z6884 u74 74),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1444 96),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2516 113),Z7789,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3813⟩,⟨⟨Z512,(R Z6968 u83 83),Z512,Z512⟩,⟨(R u96 Z1644 96),(R Z7414 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2965,Z4116⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7091 u55 55) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1957,Z7532,Z1957,Z1957⟩,Z3250,Z4434⟩,⟨⟨(R u32 Z1203 32),(R Z7206 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7631 u83 83),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3563,Z4732⟩⟩,⟨⟨⟨Z261,(R (R Z6906 u74 74) u89 89),Z261,Z261⟩,⟨(R u21 Z1484 21),Z7318,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2674,Z7817,Z2674,Z2674⟩,Z3868⟩,⟨⟨Z588,Z6999,Z588,Z588⟩,⟨(R Z1759 u114 114),Z7445,(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3035,Z4170⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7126 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R Z7553 u55 55) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,Z3384,Z4506⟩,⟨⟨(R u96 Z1245 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2310,(R (R (R Z7708 u55 55) u89 89) u119 119),Z2310,Z2310⟩,Z3639,Z5000⟩⟩,⟨⟨⟨Z310,Z6924,Z310,Z310⟩,⟨(R u32 Z1533 32),Z7354,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2731 u85 85) u119 119),Z3976⟩,⟨⟨Z669,Z7030,Z669,Z669⟩,⟨(R Z1817 u67 67),(R (R Z7484 u55 55) u119 119),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R (R Z3104 u108 108) u128 128),Z4246⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z7159 u55 55) u119 119),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z2130,(R (R Z7586 u83 83) u89 89),Z2130,Z2130⟩,Z3447,Z4562⟩,⟨⟨Z1333,(R Z7252 u74 74),Z1333,Z1333⟩,⟨Z2341,(R Z7732 u89 89),Z2341,Z2341⟩,Z3675,Z5267⟩⟩,⟨⟨⟨(R u68 Z391 68),Z6950,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1578 32),(R (R Z7388 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2864 u55 55),Z4038⟩,⟨⟨Z736,(R Z7052 u74 74),Z736,Z736⟩,⟨Z1901,(R Z7515 u89 89),Z1901,Z1901⟩,Z3158,Z4350⟩,⟨⟨Z1140,(R Z7188 u74 74),Z1140,Z1140⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7605 u83 83),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3512,Z4652⟩,⟨⟨Z1378,(R Z7269 u74 74),Z1378,Z1378⟩,⟨(R u48 Z2405 48),(R (R Z7755 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3756,Z6345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6387 u55 55) u119 119),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R (R Z7274 u55 55) u74 74) u119 119),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7763 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3764⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6956,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1600 96),(R Z7400 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2892 u104 104) u128 128),Z4072⟩,⟨⟨Z761,(R (R Z7064 u55 55) u119 119),Z761,Z761⟩,⟨Z1923,(R Z7521 u89 89),Z1923,Z1923⟩,(R Z3184 u46 46),Z4370⟩,⟨⟨(R Z1145 u85 85),(R Z7194 u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2204,(R Z7615 u83 83),Z2204,Z2204⟩,Z3524,Z4668⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z6892,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),(R Z7296 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2603 113),(R (R Z7799 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6985 u89 89),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7421 u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z2994 u114 114),Z4138⟩,⟨⟨(R u2 Z897 2),(R Z7098 u83 83),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u110 Z1968 110),Z7539,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4450⟩,⟨⟨(R u32 Z1216 32),(R Z7212 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3589,Z4909⟩⟩,⟨⟨⟨Z276,(R Z6911 u74 74),Z276,Z276⟩,⟨Z1508,(R Z7325 u83 83),Z1508,Z1508⟩,⟨(R Z2680 u114 114),(R (R Z7845 u55 55) u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3874⟩,⟨⟨Z621,Z7008,Z621,Z621⟩,⟨Z1770,Z7451,Z1770,Z1770⟩,Z3051,Z4186⟩,⟨⟨(R Z1015 u4 4),Z7132,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u48 Z2041 48),(R (R Z7562 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3424,Z4524⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7241 u74 74) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2316 u46 46),(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3649,Z5147⟩⟩,⟨⟨⟨Z334,(R Z6933 u83 83),Z334,Z334⟩,⟨(R u96 Z1548 96),Z7362,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2754,Z3990⟩,⟨⟨Z692,(R (R Z7040 u74 74) u83 83),Z692,Z692⟩,⟨(R Z1844 u4 4),(R Z7492 u83 83),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z3115,Z4276⟩,⟨⟨(R u21 Z1101 21),(R (R Z7177 u74 74) u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2136,(R Z7592 u83 83),Z2136,Z2136⟩,Z3455,Z4584⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7258 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7740,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3701,Z5663⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6521 u89 89),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1424 32),(R Z7280 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 (R Z2471 u46 46) 48),Z7768,(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3771⟩,⟨⟨(R u2 Z473 2),(R Z6961 u83 83),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1605 96),Z7404,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2930 113),Z4084⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7072,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1931,Z7525,Z1931,Z1931⟩,(R u110 Z3201 110),Z4400⟩,⟨⟨(R u21 Z1159 21),(R (R (R Z7198 u55 55) u74 74) u119 119),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2214,(R (R (R Z7623 u55 55) u83 83) u119 119),Z2214,Z2214⟩,Z3536,Z4692⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6897 u55 55) u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1466,Z7306,Z1466,Z1466⟩,⟨(R (R Z2650 u50 50) u51 51),Z7809,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3856⟩,⟨⟨Z542,(R Z6989 u89 89),Z542,Z542⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7437 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3009,Z4150⟩,⟨⟨(R Z931 u114 114),(R Z7105 u83 83),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1978,Z7543,Z1978,Z1978⟩,Z3322,Z4466⟩,⟨⟨(R u96 Z1232 96),(R (R Z7218 u74 74) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2255 48),(R Z7698 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3615,Z4929⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6915 u74 74),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7344 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u49 (R u21 Z2688 21) 49),Z3878⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7014,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7465,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3075,Z4206⟩,⟨⟨Z1030,Z7140,Z1030,Z1030⟩,⟨(R u48 Z2048 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3433,Z4534⟩,⟨⟨Z1312,(R (R Z7245 u74 74) u89 89),Z1312,Z1312⟩,⟨(R u110 Z2328 110),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3661,Z5247⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6941,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1558 96),Z7368,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2775,Z4010⟩,⟨⟨Z705,(R Z7045 u74 74),Z705,Z705⟩,⟨(R u68 Z1860 68),(R (R (R Z7497 u55 55) u83 83) u119 119),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z3131 u57 57),Z4306⟩,⟨⟨Z1114,(R Z7181 u74 74),Z1114,Z1114⟩,⟨Z2146,(R Z7596 u83 83),Z2146,Z2146⟩,Z3488,Z4606⟩,⟨⟨Z1363,(R Z7262 u74 74),Z1363,Z1363⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7745,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3708,(R Z6193 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z6553 u55 55) u119 119),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1431 32),(R Z7286 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2513 113),(R (R Z7778 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3794⟩,⟨⟨(R u2 Z477 2),(R Z6965 u83 83),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1640 32),Z7410,(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2958,Z4102⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7085,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u46 46),Z7529,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3234,Z4424⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7202 u74 74) u83 83),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2231,(R (R (R Z7628 u55 55) u83 83) u119 119),Z2231,Z2231⟩,Z3559,Z4714⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6902 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1480 21),Z7311,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2671,(R (R Z7814 u55 55) u119 119),Z2671,Z2671⟩,Z3861⟩,⟨⟨(R Z564 u67 67),Z6996,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u2 Z1730 2),(R Z7442 u89 89),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R (R Z3025 u51 51) u57 57),Z4162⟩,⟨⟨Z941,(R Z7123 u89 89),Z941,Z941⟩,⟨Z1995,Z7549,Z1995,Z1995⟩,Z3335,Z4486⟩,⟨⟨(R u96 Z1241 96),(R (R Z7222 u74 74) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2295,(R Z7703 u89 89),Z2295,Z2295⟩,Z3619,Z4971⟩⟩,⟨⟨⟨Z300,(R Z6919 u83 83),Z300,Z300⟩,⟨(R u32 Z1523 32),(R Z7351 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2712 113),Z3882⟩,⟨⟨Z645,Z7021,Z645,Z645⟩,⟨(R Z1813 u67 67),Z7473,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3087,Z4224⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z7151,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7583 u83 83) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3439,Z4548⟩,⟨⟨Z1317,(R Z7249 u74 74),Z1317,Z1317⟩,⟨Z2338,(R Z7726 u89 89),Z2338,Z2338⟩,Z3668,Z5262⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z6946 u83 83),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1574 32),(R (R Z7379 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2785 u114 114),Z4024⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R (R Z7049 u55 55) u74 74) u119 119),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7512 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3154,Z4326⟩,⟨⟨Z1137,(R Z7185 u74 74),Z1137,Z1137⟩,⟨(R u110 Z2168 110),(R Z7602 u83 83),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3506,Z4618⟩,⟨⟨Z1374,(R Z7266 u74 74),Z1374,Z1374⟩,⟨(R u48 Z2402 48),Z7751,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3733,(R Z6229 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6885,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1445 96),(R Z7290 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2517 113),Z7790,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3823⟩,⟨⟨Z518,(R Z6969 u83 83),Z518,Z518⟩,⟨(R u96 Z1645 96),(R Z7415 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2970 u50 50) u57 57),Z4122⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7092,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u110 Z1958 110),(R (R Z7535 u55 55) u119 119),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R (R Z3260 u111 111) u128 128),Z4438⟩,⟨⟨(R u32 Z1206 32),(R Z7207 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7689 u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3564,Z4734⟩⟩,⟨⟨⟨Z262,(R Z6907 u74 74),Z262,Z262⟩,⟨Z1485,Z7319,Z1485,Z1485⟩,⟨(R Z2675 u114 114),Z7824,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3869⟩,⟨⟨(R Z590 u4 4),Z7000,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7446,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3042,Z4174⟩,⟨⟨Z989,(R Z7127 u89 89),Z989,Z989⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R Z7557 u55 55) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,Z3388,Z4508⟩,⟨⟨(R u96 Z1247 96),(R (R Z7226 u74 74) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2312,(R Z7709 u89 89),Z2312,Z2312⟩,Z3642,Z5001⟩⟩,⟨⟨⟨Z320,Z6925,Z320,Z320⟩,⟨(R u32 Z1534 32),Z7355,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2734,Z3978⟩,⟨⟨Z670,(R (R Z7033 u55 55) u119 119),Z670,Z670⟩,⟨Z1818,(R (R Z7485 u55 55) u119 119),Z1818,Z1818⟩,Z3105,Z4254⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z7167 u55 55) u119 119),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2131,(R (R Z7587 u83 83) u89 89),Z2131,Z2131⟩,Z3449,Z4564⟩,⟨⟨Z1348,(R (R (R Z7253 u55 55) u74 74) u119 119),Z1348,Z1348⟩,⟨(R Z2347 u111 111),Z7733,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3677,Z5306⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z6951,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1580 32),(R (R Z7392 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2865 u55 55),Z4042⟩,⟨⟨Z737,(R Z7055 u83 83),Z737,Z737⟩,⟨Z1911,(R Z7517 u89 89),Z1911,Z1911⟩,Z3163,Z4354⟩,⟨⟨Z1141,(R (R Z7189 u74 74) u83 83),Z1141,Z1141⟩,⟨Z2189,(R (R (R Z7608 u55 55) u83 83) u119 119),Z2189,Z2189⟩,Z3514,Z4654⟩,⟨⟨Z1380,(R Z7270 u74 74),Z1380,Z1380⟩,⟨(R u48 Z2406 48),Z7757,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3758,Z6347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z6399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1413,(R Z7275 u74 74),Z1413,Z1413⟩,⟨(R u48 Z2411 48),(R (R Z7764 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3765⟩,⟨⟨(R u2 Z470 2),Z6957,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1601 96),Z7401,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2921 113),Z4078⟩,⟨⟨Z764,Z7066,Z764,Z764⟩,⟨Z1924,Z7522,Z1924,Z1924⟩,Z3189,Z4378⟩,⟨⟨(R Z1146 u85 85),(R Z7195 u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2205,(R Z7616 u83 83),Z2205,Z2205⟩,Z3525,Z4674⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z6893,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1456 96),Z7297,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2604 113),Z7800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3842⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6986 u89 89),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7422 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2996 u114 114),Z4142⟩,⟨⟨(R u2 Z900 2),(R Z7099 u83 83),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1969,Z7540,Z1969,Z1969⟩,(R u48 (R u32 Z3283 32) 48),Z4454⟩,⟨⟨(R u32 Z1218 32),(R Z7214 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2249 48),(R Z7694 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3596,Z4923⟩⟩,⟨⟨⟨Z287,(R Z6912 u74 74),Z287,Z287⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7328 u55 55) u83 83) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2681,(R (R Z7850 u55 55) u119 119),Z2681,Z2681⟩,Z3875⟩,⟨⟨Z622,Z7011,Z622,Z622⟩,⟨(R (R Z1787 u3 3) u33 33),Z7452,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3052,Z4192⟩,⟨⟨(R u68 Z1027 68),(R (R Z7133 u55 55) u119 119),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u48 Z2044 48),(R (R Z7563 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3427,Z4526⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7242 u74 74) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2319 u46 46),(R Z7715 u89 89),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3651,Z5186⟩⟩,⟨⟨⟨Z335,(R Z6935 u89 89),Z335,Z335⟩,⟨(R u96 Z1549 96),Z7363,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2756 u50 50),Z3998⟩,⟨⟨(R Z694 u46 46),(R (R Z7042 u74 74) u89 89),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1847,(R Z7493 u83 83),Z1847,Z1847⟩,Z3121,Z4286⟩,⟨⟨(R u21 Z1102 21),(R Z7178 u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2138,(R (R (R Z7593 u55 55) u83 83) u119 119),Z2138,Z2138⟩,Z3456,Z4594⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7259 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 (R u110 Z2385 110) 112),Z7741,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3703,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6529 u89 89),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1425 32),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7770,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3773⟩,⟨⟨(R u2 Z474 2),(R Z6962 u83 83),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1606 96),Z7406,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2933 113),Z4086⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7078 u55 55) u119 119),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1934,Z7526,Z1934,Z1934⟩,(R u110 Z3203 110),Z4414⟩,⟨⟨(R u21 Z1160 21),(R Z7199 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2215,(R Z7624 u83 83),Z2215,Z2215⟩,Z3553,Z4698⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6898,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1472,(R Z7307 u83 83),Z1472,Z1472⟩,⟨(R (R Z2651 u50 50) u51 51),Z7811,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3858⟩,⟨⟨Z544,(R Z6991 u89 89),Z544,Z544⟩,⟨Z1712,(R Z7439 u89 89),Z1712,Z1712⟩,Z3018,Z4152⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7106 u83 83),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1984,Z7544,Z1984,Z1984⟩,Z3328,Z4470⟩,⟨⟨(R u96 Z1235 96),(R (R Z7219 u74 74) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2259 48),(R Z7699 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3616,Z4935⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6916 u74 74),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1519,(R Z7345 u89 89),Z1519,Z1519⟩,(R u49 Z2698 49),Z3879⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7015,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1797,Z7467,Z1797,Z1797⟩,Z3078,Z4210⟩,⟨⟨(R u68 Z1031 68),(R (R Z7141 u55 55) u119 119),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u48 Z2050 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3434,Z4536⟩,⟨⟨Z1314,(R (R Z7246 u74 74) u89 89),Z1314,Z1314⟩,⟨(R u110 Z2329 110),(R Z7720 u89 89),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3663,Z5248⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6942 u55 55) u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1559 96),Z7369,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2776,Z4012⟩,⟨⟨(R u110 Z706 110),(R Z7046 u74 74),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7498 u83 83),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3135,Z4308⟩,⟨⟨Z1121,(R Z7182 u74 74),Z1121,Z1121⟩,⟨Z2156,(R Z7597 u83 83),Z2156,Z2156⟩,Z3500,Z4610⟩,⟨⟨Z1369,(R Z7263 u74 74),Z1369,Z1369⟩,⟨(R u112 (R u110 Z2389 110) 112),Z7747,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3716,(R Z6205 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6557,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1432 32),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2514 113),Z7780,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3799⟩,⟨⟨Z478,(R Z6966 u83 83),Z478,Z478⟩,⟨(R u32 Z1642 32),(R (R Z7412 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2959,Z4110⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7086,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u110 Z1955 110),Z7530,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R Z3235 u55 55),Z4426⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R Z7204 u74 74) u89 89),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2235,(R (R (R Z7629 u55 55) u83 83) u119 119),Z2235,Z2235⟩,Z3560,Z4722⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z6903 u74 74),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u21 Z1481 21),Z7313,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2672,Z7815,Z2672,Z2672⟩,Z3863⟩,⟨⟨Z565,(R (R Z6997 u55 55) u119 119),Z565,Z565⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7443 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3031,Z4166⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7124 u55 55) u89 89) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2002 u55 55),Z7550,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3337,Z4492⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2306,(R Z7705 u89 89),Z2306,Z2306⟩,Z3620,Z4992⟩⟩,⟨⟨⟨Z308,Z6922,Z308,Z308⟩,⟨(R u32 Z1531 32),(R Z7352 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2713 113),Z3885⟩,⟨⟨Z665,(R (R Z7027 u55 55) u119 119),Z665,Z665⟩,⟨(R Z1814 u67 67),Z7480,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R Z3101 u108 108) u128 128),Z4232⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R Z7154 u55 55) u119 119),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3445,Z4550⟩,⟨⟨Z1327,(R Z7250 u74 74),Z1327,Z1327⟩,⟨Z2339,(R (R (R Z7729 u55 55) u89 89) u119 119),Z2339,Z2339⟩,Z3670,Z5263⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z6948 u89 89),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1575 32),Z7381,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2786 u114 114),Z4028⟩,⟨⟨Z724,(R Z7050 u74 74),Z724,Z724⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7513 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3155,Z4334⟩,⟨⟨Z1138,(R Z7186 u74 74),Z1138,Z1138⟩,⟨Z2170,(R Z7603 u83 83),Z2170,Z2170⟩,Z3509,Z4628⟩,⟨⟨Z1375,(R Z7267 u74 74),Z1375,Z1375⟩,⟨(R u48 Z2403 48),Z7752,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3735,(R Z6231 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z6887,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1446 96),(R Z7291 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2518 113),(R (R Z7791 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3826⟩,⟨⟨Z519,(R Z6970 u83 83),Z519,Z519⟩,⟨(R u96 Z1648 96),(R Z7416 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2971 u50 50) u57 57),Z4126⟩,⟨⟨Z883,Z7094,Z883,Z883⟩,⟨(R u110 Z1959 110),Z7536,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4442⟩,⟨⟨(R u32 Z1209 32),(R Z7208 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7690 u89 89),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3566,Z4737⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z6908 u74 74),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u21 Z1486 21),(R (R Z7321 u83 83) u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2676 u114 114),Z7825,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3870⟩,⟨⟨(R Z591 u4 4),Z7001,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7448,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3046,Z4178⟩,⟨⟨Z990,Z7128,Z990,Z990⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z7558,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,Z3393,Z4516⟩,⟨⟨Z1255,(R (R Z7238 u74 74) u89 89),Z1255,Z1255⟩,⟨Z2313,(R Z7710 u89 89),Z2313,Z2313⟩,Z3644,Z5061⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6928 u55 55) u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z7358 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2748,Z3980⟩,⟨⟨Z671,(R Z7037 u74 74),Z671,Z671⟩,⟨Z1820,Z7487,Z1820,Z1820⟩,Z3108,Z4260⟩,⟨⟨Z1095,(R Z7173 u74 74),Z1095,Z1095⟩,⟨Z2133,(R Z7588 u83 83),Z2133,Z2133⟩,Z3451,Z4568⟩,⟨⟨Z1351,(R Z7254 u74 74),Z1351,Z1351⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7734,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3680,Z5536⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6952,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1581 32),(R (R Z7393 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2866,Z4044⟩,⟨⟨Z739,(R Z7057 u89 89),Z739,Z739⟩,⟨Z1919,(R (R (R Z7518 u55 55) u89 89) u119 119),Z1919,Z1919⟩,(R Z3179 u46 46),Z4358⟩,⟨⟨(R Z1142 u85 85),(R (R Z7191 u74 74) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2192,(R Z7609 u83 83),Z2192,Z2192⟩,Z3519,Z4658⟩,⟨⟨Z1385,(R Z7271 u74 74),Z1385,Z1385⟩,⟨(R u48 Z2407 48),(R (R Z7759 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3759,(R Z6357 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22791 ok22791)
