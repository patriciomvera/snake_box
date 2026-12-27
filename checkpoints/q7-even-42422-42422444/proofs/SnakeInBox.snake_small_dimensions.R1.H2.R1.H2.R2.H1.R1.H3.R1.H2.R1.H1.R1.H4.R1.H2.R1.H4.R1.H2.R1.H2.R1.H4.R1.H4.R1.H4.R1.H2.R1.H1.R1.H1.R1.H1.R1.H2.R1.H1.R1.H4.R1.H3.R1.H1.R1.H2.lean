import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s37692 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3309861) (lf 7305649325995941199894) (lf 2113570)) (node (lf 57727112241161) (lf 7822176171160722800656) (lf 57727112241161) (lf 57727112241161)) (node (lf 179225630408775) (lf 9371864823832450269238) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445732885817342951584) (lf 1157562556342026308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95118293082253) (lf 3195219) (lf 9076743930354720194596) (lf 95118293082253)) (node (lf 97318524477583) (lf 9150539907251877609496) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9372062995410194464846) (lf 1695823) (lf 1695823)) (node (lf 17114734823) (lf 738665112927502344) (lf 17114734823) (lf 17114734823))) (node (node (lf 30238650343447) (lf 3473789) (lf 9003056051943247773766) (lf 30238650343447)) (node (lf 16577454263) (lf 8043708243428550230044) (lf 16577454263) (lf 16577454263)) (node (lf 1098997070630109380) (lf 1157532865769537548) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943288) (lf 882782500026875916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6375596047) (lf 1135006070465789987) (lf 6375596047) (lf 6375596047)) (node (lf 4228309023) (lf 9150404808059149271080) (lf 4228309023) (lf 4228309023)) (node (lf 137453853442267) (lf 747680004065992726) (lf 137453853442267) (lf 137453853442267)) (node (lf 1056881) (lf 9076743918260092289038) (lf 1056881) (lf 1056881)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 7748515298953851863062) (lf 10134560903)) (node (lf 97318121808009) (lf 8043681215233716191248) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 8043681238323460374586) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1157562557281550418) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3514795) (lf 9224254833649393369126) (lf 43433863553039)) (node (lf 3288702993) (lf 8043492070646436053020) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 9372063002007264231514) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 9076689871766028861448) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 118209782145159) (lf 918813493921341456) (lf 9224480037820018114642) (lf 118209782145159)) (node (lf 8120639513) (lf 7895963155152276619294) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 141296773791758) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 1107962482066817036) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 1135019264605519907) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 9150512894450206359592) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 1125988427595989014) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1098960780235292692) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989886728962057) (lf 3440961) (lf 1044917584170647574) (lf 1188989886728962057)) (node (lf 1425580) (lf 9150287705672744402968) (lf 1425580) (lf 1425580)) (node (lf 128107132035269) (lf 9298276008120105762874) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 1157562559697469558) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837190414786694) (lf 3375473) (lf 1098969576329019430) (lf 927837190414786694)) (node (lf 12282405011) (lf 6862972507520915324956) (lf 12282405011) (lf 12282405011)) (node (lf 185823237144659) (lf 88519813005320) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664461493) (lf 8559928838321111941132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280507017) (lf 918841536836894748) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548475) (lf 8043600158137004769310) (lf 1548475) (lf 1548475)) (node (lf 5973401625) (lf 78072573599758) (lf 5973401625) (lf 5973401625)) (node (lf 139654822838458) (lf 675618016679084046) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 99517413499013) (lf 1135043453861691427) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 7527172396562072010796) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1107975679092113444) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 1098969576328445972) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7305793448880598712356) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 9297969744653746339864) (lf 12684992653) (lf 12684992653)) (node (lf 181426532859980) (lf 9298239987019668127816) (lf 181426532859980) (lf 181426532859980)) (node (lf 9150666052578913616040) (lf 945830694041583624) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114910844559497) (lf 3375481) (lf 9224317900536851087428) (lf 114910844559497)) (node (lf 16443187381) (lf 7822257242551085383708) (lf 16443187381) (lf 16443187381)) (node (lf 46734814781461) (lf 1157559253780561928) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684412239320891446) (lf 7305649320498383061004) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 4093878293) (lf 1144001175226703902) (lf 4093878293) (lf 4093878293)) (node (lf 12685107381) (lf 8043708244528061857822) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 141300398063636) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 9002758783581515202574) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 127005875314855) (lf 6641530507245635469328) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056857) (lf 1107976776456257574) (lf 1056857) (lf 1056857)) (node (lf 3195163) (lf 1044950569250865172) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9002749780780306956310) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 7379481334988652527632) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 113812943986823) (lf 8043744286519220420662) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 108862456561734) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3342675) (lf 9076843009546522525732) (lf 112710479093893)) (node (lf 1433767) (lf 9372080980121890029592) (lf 1433767) (lf 1433767)) (node (lf 12322848423588720590862) (lf 8855419057754612645974) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114652879) (lf 7305658325498614562824) (lf 17114652879) (lf 17114652879))) (node (node (lf 1252047977422454807) (lf 3383707) (lf 1107994367904022598) (lf 1252047977422454807)) (node (lf 105015642742935) (lf 8043744272225569259548) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1157540562351046668) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 8560181039900245147660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52231030431767) (lf 1135007169977434147) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 8855274917277769089064) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 882794047717539862) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 1098956382189486094) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 9076680872263355498518) (lf 11208351879)) (node (lf 128104447385737) (lf 8043744265628499492880) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 8043708259921224646714) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892519) (lf 1157559260223012968) (lf 1892519) (lf 1892519))) (node (node (lf 1216014783430770703) (lf 3228003) (lf 9002902911963730853926) (lf 1216014783430770703)) (node (lf 7583703057) (lf 9371657643955939688476) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9372081028500401651824) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 9002956938666584981512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 702645107102547992) (lf 9224471042715391262824) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 7527046288075924013086) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 1157515273717448718) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243630683) (lf 738668406630416398) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 303139) (lf 963886874261880867) (lf 303139) (lf 303139)) (node (lf 466993) (lf 9371909852132142661672) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 747687706754334756) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 882795691481792532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 1107967979624955926) (lf 92919001325703)) (node (lf 59926672416805) (lf 7895918115857467949080) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 9371864833728054919240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 9224002615577585745928) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 3482023) (lf 9224471006431507546150) (lf 9346855575561)) (node (lf 12483739828) (lf 7379508363183486566428) (lf 12483739828) (lf 12483739828)) (node (lf 118211795902611) (lf 738678858701897736) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748852) (lf 891789696731086860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7969822190145161576584) (lf 1116978477548199964) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845889723) (lf 7600896314765679738910) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 1157559254183215118) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084797) (lf 6125057700878335901710) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1026919682631073957) (lf 5756068777307456864272) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9372080991117006307372) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 882796797234806822) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 945863679390810132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454317793767399556) (lf 3162443) (lf 9002893903664964468772) (lf 7379454317793767399556)) (node (lf 1433647) (lf 8043618169236979400728) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 9371900864724097204300) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930667) (lf 7231799291609604079624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 9224416979728653418564) (lf 7674638256168252833928)) (node (lf 134702591025317) (lf 9150422815860589019164) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 725157614727577612) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775308983) (lf 9002749775282748817420) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51131384569877) (lf 918828887084204067) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 6376087635) (lf 141301337702420) (lf 6376087635) (lf 6376087635)) (node (lf 14093889002893577470014) (lf 8560172033800502018062) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1035927981531660455) (lf 7822122127965194256400) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 9150539922645040398388) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 891820489163980868) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 1126015363751493652) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 9463472261) (lf 3424553) (lf 7305658333195195957270) (lf 9463472261)) (node (lf 97318121824421) (lf 7379517363785671557136) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 9371909859828724056118) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241477) (lf 1157560357452955718) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095555379332) (lf 3424599) (lf 1125990074984267812) (lf 918820095555379332)) (node (lf 12819226791) (lf 6641539521041959993372) (lf 12819226791) (lf 12819226791)) (node (lf 14966972559) (lf 9150666042126304673878) (lf 14966972559) (lf 14966972559)) (node (lf 139654084739278) (lf 9076545756577952743432) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 100615582834835) (lf 3506559) (lf 1044950569519480914) (lf 100615582834835)) (node (lf 3825655849) (lf 9371927859933582409756) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 76974471872524) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 9224263826554996965388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999903581619609750) (lf 954873077803057187) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325179) (lf 7600959370658021179432) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 945844442500841494) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9224470993237368012814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 891795196839772182) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614661) (lf 9371909862027747311674) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 134151224066156) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3178857) (lf 945847188461338662) (lf 113810124972175)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 10805583892) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 9224416946743304585224) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 13745439023113) (lf 963853888912646168) (lf 9224480056511715786868) (lf 13745439023113)) (node (lf 12416524441) (lf 7895990176750040891422) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 882794047180668942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946297033705294348346) (lf 945833992576466958) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1315075283132653602) (lf 1117010363385823267) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1564849) (lf 9371927866530652176424) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 945846092506480676) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 90167201529876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325701) (lf 3260741) (lf 7231871364596804927524) (lf 92919001325701)) (node (lf 11068532865974057410596) (lf 6862945483724127797272) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560262142083443753096) (lf 9150539933640156676168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 639585921125171208) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398537) (lf 3277173) (lf 891820485607211076) (lf 44533509398537)) (node (lf 1482805) (lf 6863008536317934354460) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 1157532865501102088) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9298276040562678857908) (lf 1125976880844013580) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6107389981) (lf 878304192522305566) (lf 6107389981) (lf 6107389981)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1157562552718147598) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 738668411462385678) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9371783754641110941742) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 1157540564095877158) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 1107993268392067092) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42334217707533) (lf 3293515) (lf 8560181053094384680996) (lf 42334217707533)) (node (lf 1360121175547961382) (lf 8043681219631762702360) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 59928551661581) (lf 9372026965513663807564) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 9002686722688942260232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 3187075) (lf 9224471022924181962820) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 7822320292945868685340) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400518164) (lf 725162012774154252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371723958) (lf 8560036924712169029644) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120958896832669) (lf 1135001672419213347) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091053) (lf 9372026940224896368670) (lf 16980091053) (lf 16980091053)) (node (lf 745555) (lf 8657928212) (lf 745555) (lf 745555)) (node (lf 17114816759) (lf 7748524301755060109326) (lf 17114816759) (lf 17114816759))) (node (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 8855419039062914973748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 1157540566109143108) (lf 1810641) (lf 1810641)) (node (lf 3359007) (lf 1126027458379579412) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 13221601413) (lf 3391789) (lf 9002758787979561713686) (lf 13221601413)) (node (lf 97318121824393) (lf 7527172381168909221904) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 141301337915474) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582788) (lf 3408225) (lf 8560172046994641551398) (lf 7527046286980976582788)) (node (lf 3288719401) (lf 7526983236581629083676) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9150666044325327929434) (lf 7583965263) (lf 7583965263)) (node (lf 139653413453998) (lf 7748524298456525225992) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 118207768879239) (lf 119859854393379) (lf 1108000964973789266) (lf 118207768879239)) (node (lf 3825639449) (lf 9372080982320913285148) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1107974028415385612) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 1044912086612508684) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270367) (lf 963882476215304227) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 9150485872852442087464) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 88520753250326) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 891795194289242132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 8560235088593331830806) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 7379400274593406222360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 9371927876426256826426) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 137449758998636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697607) (lf 3178861) (lf 1044926380263669798) (lf 113811198697607)) (node (lf 11879653521) (lf 7527046286976412385308) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 725156514947497992) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 6051171644292049518604) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 878288799225069596) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 7822230222052832739358) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 945844441963970574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139654890217690) (lf 1107963581577723918) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 99517413531813) (lf 1135026961187029027) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 9372080988917983051816) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 90170758889508) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 891803990382395412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 747687705345048612) (lf 110511187435657)) (node (lf 11879686309) (lf 7379481339386699038744) (lf 11879686309) (lf 11879686309)) (node (lf 7181393999) (lf 9298122893429356281928) (lf 7181393999) (lf 7181393999)) (node (lf 9150666052579048063144) (lf 738665108095533064) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 8560235113882099269700) (lf 82209907429036952849072136)) (node (lf 11363716799950966136852) (lf 8043600157037493141532) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48933972369429) (lf 1044923633363648520) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440148023) (lf 8559964867118130970636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 155037179789340) (lf 963857187447529502) (lf 155037179789340) (lf 155037179789340)) (node (lf 8389107765) (lf 7600959365160463040542) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 141298250317844) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 7231871352502177021966) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1324087980348203042) (lf 9371630615761105649680) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 178125984563269) (lf 9372080992216517935150) (lf 178125984563269) (lf 178125984563269)) (node (lf 778321) (lf 141298385125414) (lf 778321) (lf 778321)) (node (lf 3473689) (lf 108858899480596) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1207006484530069517) (lf 3490125) (lf 9224263839749136498724) (lf 1207006484530069517)) (node (lf 1360121175480778766) (lf 8043699234030272217112) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 114362968211596) (lf 9298122896727891165262) (lf 114362968211596) (lf 114362968211596)) (node (lf 13429788193594314408012) (lf 7231862342004387381256) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1243039678521868309) (lf 3309947) (lf 9002956972751445442630) (lf 1243039678521868309)) (node (lf 12416639127) (lf 7896125283639350624284) (lf 12416639127) (lf 12416639127)) (node (lf 134704470319301) (lf 747674506507853836) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 9224119711366920847372) (lf 2039929) (lf 2039929))) (node (node (lf 2080563215) (lf 1135002771930857507) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 7379517376979811090472) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 141303753916436) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105473) (lf 9224263827654508593166) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241189) (lf 8043492064049366286352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9297996782744185028662) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 1157559257807093828) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 1126034055449444372) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1106053) (lf 3326245) (lf 7748371183765775745046) (lf 1106053)) (node (lf 26940786647049) (lf 8043537100045640073232) (lf 26940786647049) (lf 26940786647049)) (node (lf 179226167279687) (lf 9371873831031705026614) (lf 179226167279687) (lf 179226167279687)) (node (lf 876579) (lf 945864784204152902) (lf 876579) (lf 876579))) (node (node (lf 112710479126669) (lf 3227987) (lf 9224317882944665042980) (lf 112710479126669)) (node (lf 11879702695) (lf 9298113859841822457880) (lf 11879702695) (lf 11879702695)) (node (lf 44535523106831) (lf 9372081009808703979598) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734799) (lf 9002749773083725561864) (lf 17114734799) (lf 17114734799))) (node (node (lf 47830836387863) (lf 3506557) (lf 9076843028238220197958) (lf 47830836387863)) (node (lf 12282290327) (lf 8043735265026314502172) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269653364932) (lf 891801246301208588) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950812216) (lf 9002893890470824935436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6375858207) (lf 963870381587218467) (lf 6375858207) (lf 6375858207)) (node (lf 8523341879) (lf 9371765736944066543656) (lf 8523341879) (lf 8523341879)) (node (lf 137453719216338) (lf 747686058896179222) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105599) (lf 9224317870850037137422) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8560172038198548529174) (lf 11208302727)) (node (lf 128104984289445) (lf 8043699229632225706000) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874311) (lf 8855337977568157040698) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 127554154233960) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3539297) (lf 7748524314949199642662) (lf 43433863667727)) (node (lf 7583703085) (lf 8855148809891132719132) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 9372081016405773746266) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 9224263824355973709832) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6715326495144419672198) (lf 927820693310300176) (lf 1099005860212736104) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 8043537107742221467678) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 725162012908371982) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732002907) (lf 1125976880844734476) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319069) (lf 1144026463994478627) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 8043744278822639026216) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1157562553255018518) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1107967979624251412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 9003056025554968707094) (lf 84122371432583)) (node (lf 1523884) (lf 6198817661073102192664) (lf 1523884) (lf 1523884)) (node (lf 128106595131529) (lf 9372062984415078187066) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 7231754255613330292744) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927837191354318991) (lf 3408241) (lf 1107976775717978150) (lf 927837191354318991)) (node (lf 12550840467) (lf 7379481341585722294300) (lf 12550840467) (lf 12550840467)) (node (lf 185823505580115) (lf 141296371138568) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 639588120148426764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 828750302635278472) (lf 963856087935901724) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845873339) (lf 9371765731446508404766) (lf 16845873339) (lf 16845873339)) (node (lf 5973385289) (lf 88520216379406) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 9002686725987477143566) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 1144050653250650147) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 8043699245025388494892) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 1157560355171254308) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 1107976775717404692) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7748515306650433257508) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 7379517368183718068248) (lf 97318390243469) (lf 97318390243469)) (node (lf 181426532859982) (lf 9372026963314640552008) (lf 181426532859982) (lf 181426532859982)) (node (lf 8255283307) (lf 1044909887320129544) (lf 8255283307) (lf 8255283307))) (node (node (lf 6493974569610265067656) (lf 3408249) (lf 1044942872938086468) (lf 6493974569610265067656)) (node (lf 12685058213) (lf 7896044218846057807900) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158293) (lf 1107974028146950152) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 7748371178268217606156) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6241361941) (lf 918826688060915747) (lf 6241361941) (lf 6241361941)) (node (lf 12685107373) (lf 7896161313535881281566) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 108862456250388) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 9076545759876487626766) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 6862891436130552741904) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377215173) (lf 7822338320538517733428) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 1157560355305472038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 115455969345556) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 9076536757075279380502) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 8043564121643404345360) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 118210990497927) (lf 8855401025763917086774) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 141300532609094) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3391829) (lf 9224416962136467374116) (lf 112711552835717)) (node (lf 12819226767) (lf 6198817663272125448220) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 9150566962934502342742) (lf 14027448519) (lf 14027448519)) (node (lf 17114652847) (lf 7748380183268449107976) (lf 17114652847) (lf 17114652847))) (node (node (lf 1252047979033067543) (lf 3408255) (lf 1126008766681940038) (lf 1252047979033067543)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1044923633632083980) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 891789699281633292) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86441664369572614550765582) (lf 1144021519950659638) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 9150422822457658785832) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1157532866440626198) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 1107963581578444814) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 9224254824853300346902) (lf 13355835527)) (node (lf 128104984289417) (lf 9298140877041540218896) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 8043735281518988918842) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1157560359734657128) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3260771) (lf 9076689888258703278118) (lf 96216999387271)) (node (lf 11879702701) (lf 6641584557038233780252) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 9372081032898448162936) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 9224317867551502254088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026205551489900678) (lf 711652306357305368) (lf 9224480049914646020200) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 8043555122140730982430) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 747686058359308302) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243630651) (lf 747675606019375118) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 319523) (lf 981901273039798307) (lf 319523) (lf 319523)) (node (lf 96718788214909369626001440) (lf 8855419032465845207080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 882795697723179044) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 891802890870751252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 1125982378402873366) (lf 110512261111943)) (node (lf 33538124849165) (lf 8043492068447412797464) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 7896134315027861192776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 639585915219591176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854093) (lf 3506545) (lf 9224480013630762303526) (lf 26939175854093)) (node (lf 12215287954) (lf 8043591149838238384156) (lf 12215287954) (lf 12215287954)) (node (lf 120410819158163) (lf 747686057956655112) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982617780) (lf 1044912086343385100) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454280) (lf 1134992876326117404) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2056379) (lf 7822257243650597011486) (lf 2056379) (lf 2056379)) (node (lf 5973286937) (lf 1107974028549603342) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019293) (lf 7231862345302922264590) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1026915284316102788) (lf 5829855753602429288464) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 7379508373079091216430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 891803996489564198) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 1044942872669356052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3195211) (lf 9076680879959936892964) (lf 1155085)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 9371909871923351961676) (lf 5167947789) (lf 5167947789)) (node (lf 68726792478797) (lf 7305586267904576503816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237139) (lf 3506553) (lf 1098986069003436100) (lf 1237139)) (node (lf 1098981675520925860) (lf 9297996768450533867548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327672045589) (lf 1157503178955145228) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204310192311) (lf 9224110704167666089996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736230924) (lf 981879282806915107) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9150566932148176764958) (lf 12685058205) (lf 12685058205)) (node (lf 778331) (lf 127554154201108) (lf 778331) (lf 778331)) (node (lf 115457138711704186634616894) (lf 882783599538503694) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1035923583082487942) (lf 8043483056850111528976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311429) (lf 9298113875234985246772) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 1157533969039278148) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 127550597431316) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074084997) (lf 3457321) (lf 7748380190965030502422) (lf 11074084997)) (node (lf 101716168335525) (lf 9371765723749927010320) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 8855419040162426601526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1126008769299300422) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401540) (lf 3539287) (lf 9224480012531250675748) (lf 918828891648401540)) (node (lf 11745419407) (lf 6715326497336932417564) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378695822) (lf 9372026971011221946454) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139654084739246) (lf 7305793433487435923464) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 118207768879251) (lf 3539327) (lf 9003056058540317540434) (lf 118207768879251)) (node (lf 3825655833) (lf 9372026939125384740892) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 141296640294924) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360888) (lf 8560235083095773691916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581619609742) (lf 963880277192015907) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1157540563022135318) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 738672804676943892) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3424567) (lf 9002902903167637831702) (lf 1122313)) (node (lf 8560081976655523119240) (lf 6198808653873847435288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125765) (lf 8855419042361449857082) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 141303619682412) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 3211625) (lf 9002956955159259398182) (lf 113811198713999)) (node (lf 11879686313) (lf 9297915703657241051164) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 141302814277665) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 1098953083654602760) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 31337759301641) (lf 981868287690563608) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622825) (lf 8043564129339985739806) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 1157532865903755278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946306040904549089338) (lf 1044913185855012878) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1315079681179164706) (lf 1135024762163740707) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1564833) (lf 9298239969427482083368) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 945846090358997028) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1098968476816801812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370117) (lf 3293509) (lf 7305658340891777351716) (lf 110511187370117)) (node (lf 11068532865974057410572) (lf 7379454317788934766616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6107553869) (lf 8043744296414825070664) (lf 6107553869) (lf 6107553869)) (node (lf 132506789159081) (lf 9002650693891923230728) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 9002902928456405270596) (lf 82208726765350394861289480)) (node (lf 64324987297813) (lf 7379517370382741323804) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 891801246032773128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543))) (node (node (lf 6107389983) (lf 918821190502735902) (lf 6107389983) (lf 6107389983)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 88520752545812) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 9002749776382260445198) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10846928735012546469922) (lf 7822104113566684741648) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1613893) (lf 7600959373956556062766) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1044926383820439590) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 1126007667169984532) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 891802893421166628) (lf 42334217805837)) (node (lf 1360113478899384334) (lf 8855337958876459368472) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 100344827939109294114897932) (lf 9372062994310682837068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 9076473698983914684424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3219847) (lf 9224480030123436720196) (lf 46731190542357)) (node (lf 11437512784544570728486) (lf 8043681221830785957916) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 1157507577001721868) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371592886) (lf 747674511205515276) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 990895282853224588) (lf 918829986595848227) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 9372080983420424912926) (lf 16980091037) (lf 16980091037)) (node (lf 8255135827) (lf 17247862804) (lf 8255135827) (lf 8255135827)) (node (lf 17114816735) (lf 891790798793261070) (lf 17114816735) (lf 17114816735))) (node (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 9372026952319524274228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 1044942876494856260) (lf 2105565) (lf 2105565)) (node (lf 3408159) (lf 134148204101652) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221798021) (lf 3457325) (lf 9076545764274534137878) (lf 13221798021)) (node (lf 101716168335497) (lf 7600959357463881646096) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867796758692) (lf 1108000967859552338) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1171471) (lf 3440993) (lf 882796793678037030) (lf 1171471)) (node (lf 3288719377) (lf 7600770212876601507868) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9298239996915272777818) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 702640709056036880) (lf 1126015363751706706) (lf 118209782161559)) (node (lf 8120639541) (lf 6715371534432717832222) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 1125988426924900364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 9003056020057410568204) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 981896874993221667) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 141297311383574) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 945838390622994452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 945838392368316438) (lf 40134926082057)) (node (lf 12550791341) (lf 7526974227183351070744) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614601) (lf 9150666026733141884986) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098120) (lf 141304022384748) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198828687) (lf 3244397) (lf 9003056034351061729318) (lf 113811198828687)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1157502079175065608) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 6124958620587021942796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 878304192388087836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8254890043) (lf 8043591150937750011934) (lf 8254890043) (lf 8254890043)) (node (lf 9076798001593970114710) (lf 1157540562485264398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654890217658) (lf 1125977980355641358) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 95119098552453) (lf 1144034160575987747) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 7896026213243641315372) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 141298250907684) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 945847186716147732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 9002758795676143108132) (lf 110512261177481)) (node (lf 11879686285) (lf 7379508360984463310872) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188972620) (lf 9371909869724328706120) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 8855486620552901755048) (lf 747672307484491784) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 945863681135755332) (lf 82209907429036952849055752)) (node (lf 11363716797751741415444) (lf 9371765730346996776988) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 51132995625029) (lf 1157552656710696968) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 675616917167456268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 155037179789342) (lf 981871586225446942) (lf 155037179789342) (lf 155037179789342)) (node (lf 4094009373) (lf 8043681222930297585694) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 91270269943828) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975676) (lf 7748380186566983991310) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100617059377319) (lf 5829873768000938803216) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 7822239241346715402292) (lf 178126521434181) (lf 178126521434181)) (node (lf 761945) (lf 1098969579348983846) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 1098987168514752532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1207006484530167821) (lf 3359055) (lf 8560235096289913225252) (lf 1207006484530167821)) (node (lf 11879702695) (lf 9371864807339775852568) (lf 11879702695) (lf 11879702695)) (node (lf 120960239378572) (lf 9371909873022863589454) (lf 120960239378572) (lf 120960239378572)) (node (lf 13429788193594314407980) (lf 7305649318299359805448) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1243039680132481045) (lf 3391869) (lf 9076743949046417866822) (lf 1243039680132481045)) (node (lf 16577405111) (lf 8043699236229295472668) (lf 16577405111) (lf 16577405111)) (node (lf 9003002018649834406084) (lf 747686058225090572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440393833) (lf 7305793435686459179020) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 4228112407) (lf 918833285130780707) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 7896026211044618059816) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 137449758998548) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056895) (lf 8560235084195285319694) (lf 1056895) (lf 1056895))) (node (node (lf 26940786663433) (lf 9371657637358869921808) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 8855337975369133785142) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 1107993271278157892) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 1126035154961088532) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1204357) (lf 3162407) (lf 8560027923010472411158) (lf 1204357)) (node (lf 57727112224777) (lf 7379472327789397770256) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167328839) (lf 7896161326730020814902) (lf 179226167328839) (lf 179226167328839)) (node (lf 23757406242) (lf 1157540566243360838) (lf 23757406242) (lf 23757406242))) (node (node (lf 112711552868493) (lf 3277139) (lf 1044925280752042020) (lf 112711552868493)) (node (lf 12819226791) (lf 8043744270026546003992) (lf 12819226791) (lf 12819226791)) (node (lf 5302181903) (lf 9372026969911710318676) (lf 5302181903) (lf 5302181903)) (node (lf 17114734767) (lf 9076536749378697986056) (lf 17114734767) (lf 17114734767))) (node (node (lf 47832447000599) (lf 3539325) (lf 9224416980828165046342) (lf 47832447000599)) (node (lf 16577388711) (lf 9150539909450900865052) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716100) (lf 1157533965281181708) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445145505848) (lf 9224254819355742208012) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696838159) (lf 981884780365135907) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 7379535391378320605224) (lf 4228243487) (lf 4228243487)) (node (lf 137453853434066) (lf 747680010172940310) (lf 137453853434066) (lf 137453853434066)) (node (lf 2105597) (lf 1044913186124136462) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 882787997585014806) (lf 13355786375)) (node (lf 101716168319113) (lf 9371864802941729341456) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 8043699252721969889338) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023655) (lf 141302814310504) (lf 2023655) (lf 2023655))) (node (node (lf 1216014782356914191) (lf 3162467) (lf 8560181054193896308774) (lf 1216014782356914191)) (node (lf 3288670225) (lf 9150296715071022415900) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 9298276037806919712880) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 8560235080896750436360) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7895918115861830975622) (lf 981863889644052496) (lf 1108013059601694824) (lf 7895918115861830975622)) (node (lf 12416639145) (lf 9297915704756752678942) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 1157507577135939598) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732002875) (lf 9224470992137856385036) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319065) (lf 1144026468625399884) (lf 1319065) (lf 1319065)) (node (lf 1056831) (lf 8855401018067335692328) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 747687700647411745) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1125982378402168852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 9076843001849941131286) (lf 92918464454791)) (node (lf 1523886) (lf 6862900447727854010392) (lf 1523886) (lf 1523886)) (node (lf 128107132035209) (lf 9372080998813587701818) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 7305541231908302716936) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837191354310790) (lf 3441009) (lf 1125991174495895590) (lf 927837191354310790)) (node (lf 12550856851) (lf 8043564128240474112028) (lf 12550856851) (lf 12550856851)) (node (lf 185823505596499) (lf 725162012505718792) (lf 185823505596499) (lf 185823505596499)) (node (lf 134705544077493) (lf 738667307118788620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972865490711134344) (lf 981870486713819164) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16845873339) (lf 7379535385880762466334) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 141296774512654) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 9076473702282449567758) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 125905692565637) (lf 1144052852273938467) (lf 125905692565637) (lf 125905692565637)) (node (lf 1450145) (lf 9371864818334892130348) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1125990077601628196) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 1125991174495322132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793297612932) (lf 3490121) (lf 8560172045895129923620) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 9371765728147973521432) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 1125974681820758024) (lf 893035) (lf 893035))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 9003056050843736145988) (lf 7674638256168252850316)) (node (lf 16443220149) (lf 8043618171436002656284) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 1157560353292206088) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672215) (lf 8560027917512914272268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 4093878285) (lf 981877083783626787) (lf 4093878285) (lf 4093878285)) (node (lf 12685107357) (lf 8043735266125826129950) (lf 12685107357) (lf 12685107357)) (node (lf 6241869907) (lf 141300532297748) (lf 6241869907) (lf 6241869907)) (node (lf 69827243728991) (lf 9224119712466432475150) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 127005875364007) (lf 7379400270195359711248) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 9371864822732938641460) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 1125991177113255974) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 1098993765584617492) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 9224110709665224228886) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 7379508356586416799760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023109831) (lf 9150548930943806783542) (lf 127008023109831) (lf 127008023109831)) (node (lf 15436906690) (lf 1157559257941311558) (lf 15436906690) (lf 15436906690))) (node (node (lf 112711552966797) (lf 3424597) (lf 1098968476817391652) (lf 112711552966797)) (node (lf 1564847) (lf 6346391615862070296604) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 9298140915524447191126) (lf 14966972615) (lf 14966972615)) (node (lf 15503843503) (lf 747672312182259720) (lf 15503843503) (lf 15503843503))) (node (node (lf 1252047979033116695) (lf 3441023) (lf 9224471024023693590598) (lf 1252047979033116695)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 1157552656979132428) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456441) (lf 9002902897670079692812) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 855771900802154638) (lf 981886979388424227) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325103) (lf 9297996775047603634216) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 891801246972297238) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 1125977980356362254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 7748524306153106620438) (lf 11208417415)) (node (lf 128105521160329) (lf 9372026932528314974224) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 8043744288718243676218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 1126027460996972648) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3309923) (lf 9224263840848648126502) (lf 113809185431687)) (node (lf 11879702697) (lf 6862945485923151052828) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 141296371245064) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 1044909887589253128) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7896026205551422750854) (lf 900803493189935128) (lf 1126034055449444460) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 6862972508620426952734) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 747675612126429198) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 882783596853755918) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 1135023662652096547) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 9150566937645734903848) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 891802896977936420) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 945846087204503572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454789) (lf 3195205) (lf 9224470997635414523926) (lf 92918464454789)) (node (lf 59926403915789) (lf 6641584554839210524696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 8855365006862502707272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 6051171642093026263048) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 3539313) (lf 7748524331441874059332) (lf 44531361898509)) (node (lf 12483723410) (lf 9150395794262824747036) (lf 12483723410) (lf 12483723410)) (node (lf 981902380739748034) (lf 1157516372826439688) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1117027413064843444) (lf 76973061865484) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 3959676957) (lf 783713199668355102) (lf 3959676957) (lf 3959676957)) (node (lf 4094124085) (lf 7896044219945569435678) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 1157560353694859278) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 7305649321597894688782) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1026919682362613892) (lf 6198790635077291409424) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1614019) (lf 8043618181331607306286) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1157533967026012198) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 107759387836436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 9224254832549881741348) (lf 24740957921293)) (node (lf 34637770711055) (lf 7822320290746845429784) (lf 34637770711055) (lf 34637770711055)) (node (lf 7315628109) (lf 8855419052257054507084) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478765) (lf 7748308125674411048968) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3539321) (lf 1126007667170312260) (lf 14161207443)) (node (lf 1499191) (lf 9371783744745506291740) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 88520081440780) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 7231871351402665394188) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 103364831715468) (lf 1080958476085461027) (lf 103364831715468) (lf 103364831715468)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 8255168603) (lf 141302814277652) (lf 8255168603) (lf 8255168603)) (node (lf 14093889002893577273406) (lf 9002893891570336563214) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1035927981128999046) (lf 9371648630159615164432) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377182341) (lf 9371900851529957670964) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826977) (lf 945863684692525124) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 1099005860212703252) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221568645) (lf 3506473) (lf 8560036930209727168534) (lf 13221568645)) (node (lf 92919941079177) (lf 7379535378184181071888) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 9150566945342316298294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 1157562556476244038) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453732493) (lf 3318163) (lf 7305793449980110340134) (lf 918828892453732493)) (node (lf 1450033) (lf 6862900449926877265948) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 131956832059566) (lf 7748515291257270468616) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 118208171548823) (lf 107212852977692) (lf 9224416987425234813010) (lf 118208171548823)) (node (lf 8120639543) (lf 9298275991627431346204) (lf 8120639543) (lf 8120639543)) (node (lf 52232641372183) (lf 1098966829160628236) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 945832894810177548) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843072142) (lf 981894675969933347) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1044923634303172630) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 747680004065902612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 9076689879462610255894) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 6641530511643681980440) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 9150566947541339553850) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 135250735710316) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 3309929) (lf 9076743931454231822374) (lf 96217938911367)) (node (lf 11879686289) (lf 9371702679952213475356) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 17247862817) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 1125974681821478920) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 31337759285257) (lf 1134990677302861848) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 891801246435426318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067032763) (lf 78072573493262) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447600162) (lf 1080983764853276707) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105535) (lf 9372026945722454507560) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 1044925284308811812) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 1107975676205760532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111941) (lf 3342661) (lf 7748380198661611896868) (lf 110512261111941)) (node (lf 11068532865973856010252) (lf 7895963151853741735960) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7181295693) (lf 8855401035659521736776) (lf 7181295693) (lf 7181295693)) (node (lf 136904835670185) (lf 9076437670186895654920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 9076689904751377694788) (lf 82209907356971112272592904)) (node (lf 11363464596172608667668) (lf 7527091322972686172188) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 1157533965012746248) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 7231799293808627335180) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 155035032076316) (lf 927828389891694622) (lf 155035032076316) (lf 155035032076316)) (node (lf 4094074925) (lf 9297996769550045495326) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 141297310679060) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 9076536752677232869390) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324083581899038754) (lf 7895891089861657165840) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412161093) (lf 8043708253324154880046) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1157552658723962918) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 945864778902454292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1206988891270283277) (lf 3391821) (lf 9002902910864219226148) (lf 1206988891270283277)) (node (lf 1360121175547961358) (lf 9150485864056349065240) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120960239378628) (lf 9372081008709192351820) (lf 120960239378628) (lf 120960239378628)) (node (lf 62129722466349) (lf 9224047651573859532808) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 3244411) (lf 8560235114981610897478) (lf 46732801155093)) (node (lf 11437512784544570728470) (lf 9371846795140289593372) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510330785989) (lf 738678858970333196) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028512710705334) (lf 9002758782482003574796) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990895282853224588) (lf 927837185984806947) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 7379508369780556333096) (lf 1564735) (lf 1564735)) (node (lf 1007707) (lf 141303619682324) (lf 1007707) (lf 1007707)) (node (lf 17114783967) (lf 9002902898769591320590) (lf 17114783967) (lf 17114783967))) (node (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 9372080995515052818484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 1157552660737228868) (lf 1810593) (lf 1810593)) (node (lf 3440927) (lf 137447141638164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 882795696314450053) (lf 3506477) (lf 9224119716864478986262) (lf 882795696314450053)) (node (lf 128105521160359) (lf 7822320286348798918672) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 9372062982216054931510) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908967) (lf 1157560358258262098) (lf 1908967) (lf 1908967))) (node (node (lf 25840603766799) (lf 3473761) (lf 9002893904764476096550) (lf 25840603766799)) (node (lf 7583703087) (lf 7822131141761518780444) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 9372026973210245202010) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188991536) (lf 891787500258377736) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 118208171532435) (lf 711647908310794256) (lf 9076897078030818508882) (lf 118208171532435)) (node (lf 3825541145) (lf 6862945487022662680606) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 1157562552583929868) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979499) (lf 9224416948942327840780) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270361) (lf 1080976068271767587) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1098966829831716886) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 1044917583901540372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972293469110281) (lf 3375425) (lf 9002956946363166375958) (lf 1188972293469110281)) (node (lf 12483674284) (lf 7895909108658213191704) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906183) (lf 9298239979323086733370) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098088) (lf 1157560360539963508) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 783713206245908614) (lf 3309933) (lf 9076843010646034153510) (lf 783713206245908614)) (node (lf 16174686353) (lf 9371720694350722990108) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 725157614459142152) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 7231763265011608305676) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 900805692213190684) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8254906427) (lf 6863008537417445982238) (lf 8254906427) (lf 8254906427)) (node (lf 5973401685) (lf 1044923633766301710) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 6051207674188580175886) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 125905692598437) (lf 1135039055815114787) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 9371765739143089799212) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1098968479837356068) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 1044926379994693652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 9076545771971115532324) (lf 110512261243017)) (node (lf 12684992677) (lf 7822230218754297856024) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019852) (lf 8855419050058031251528) (lf 181425459019852) (lf 181425459019852)) (node (lf 9150634525732254580904) (lf 882780298318872584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3309943) (lf 9002956971651933814852) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 7379535384781250838556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995624981) (lf 88519813726216) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537923154006) (lf 6125057699778824273932) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1286173) (lf 981891931754414110) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 8043699237328807100446) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 141298384551956) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 8560036925811680657422) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96218610196615) (lf 6198808649475800924176) (lf 96218610196615) (lf 96218610196615)) (node (lf 178126521466949) (lf 9371765743541136310324) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 1157559255793827878) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 1107994367903711252) (lf 3522841) (lf 3522841)))) (node (node (node (lf 86321394720901) (lf 3490127) (lf 945846088949710884) (lf 86321394720901)) (node (lf 11879702671) (lf 7822347312344609701912) (lf 11879702671) (lf 11879702671)) (node (lf 120960037978252) (lf 9150666037728258162766) (lf 120960037978252) (lf 120960037978252)) (node (lf 13429734148749316948012) (lf 7748371176069194350600) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1243039680132513813) (lf 3416479) (lf 9224317901636362715206) (lf 1243039680132513813)) (node (lf 101717107859607) (lf 9371864809538799108124) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 747674512614801420) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393817) (lf 7748515293456293724172) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6375596055) (lf 981883680853491747) (lf 6375596055) (lf 6375596055)) (node (lf 8523341883) (lf 8043600163634562908200) (lf 8523341883) (lf 8523341883)) (node (lf 122060556427474) (lf 738678859641421846) (lf 122060556427474) (lf 122060556427474)) (node (lf 1056893) (lf 945833994321805326) (lf 1056893) (lf 1056893))) (node (node (lf 57727649128487) (lf 6862945479326081286160) (lf 57727649128487) (lf 57727649128487)) (node (lf 1468220762757857351) (lf 9150485880549023481910) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 1157560357318737988) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 6125057705276382412822) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1597573) (lf 3211559) (lf 738672809508896790) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 8043555114444149587984) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118211393167559) (lf 9371900852629469298742) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 1157552660871446598) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3293523) (lf 9003056033251550101540) (lf 95118293049477)) (node (lf 11745419407) (lf 9372026936926361485336) (lf 11745419407) (lf 11745419407)) (node (lf 52232104501263) (lf 9372081013107238862932) (lf 52232104501263) (lf 52232104501263)) (node (lf 16174932143) (lf 7231871349203642138632) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447049751) (lf 3359103) (lf 1098987168515063878) (lf 47832447049751)) (node (lf 16577388695) (lf 9298113862040845713436) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 945844441829752844) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 7748524300655548481548) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882882575) (lf 1116992771199516707) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 8043618178033072422952) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 1157516373765963798) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 9003056021156922195982) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 9002893895968383074326) (lf 10134610055)) (node (lf 128105521160357) (lf 8043708236831480463376) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 9298077849736501100602) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892551) (lf 1099005863232700520) (lf 1892551) (lf 1892551))) (node (node (lf 1216014783430656015) (lf 3195235) (lf 891803992932794406) (lf 1216014783430656015)) (node (lf 7583703081) (lf 9297870667660967264284) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9372063014101892137072) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 945830695786921992) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 1134986279256350736) (lf 1126027458379612264) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 6862963501421172195358) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 738678859104550926) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 675618010907705358) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 981897974504865827) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 9150548923247225389096) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 747687708901818404) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 747687700647411732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 1098960780235997206) (lf 110510650499207)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8043699260418551283784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 630578721870413832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3457393) (lf 9076897053841562697766) (lf 1187857)) (node (lf 102266796671122) (lf 6862999529118679597084) (lf 102266796671122) (lf 102266796671122)) (node (lf 120410953392339) (lf 1157507576733286408) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982748884) (lf 747674506507747340) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 972878685320454294) (lf 981891931620196380) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564859) (lf 7527109338470707314718) (lf 1564859) (lf 1564859)) (node (lf 5973385241) (lf 1098966829294845966) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084829) (lf 9224047654872394416142) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 810742502202318980) (lf 1144052856904466556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 9372026947921477763116) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 1157562554194542628) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 891820483057057812) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793767399558) (lf 3539273) (lf 882795694166409252) (lf 7379454317793767399558)) (node (lf 846773498580074636) (lf 7379535382582227583000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448837) (lf 9372081006510169096264) (lf 5436448837) (lf 5436448837)) (node (lf 1007723) (lf 6051207670890045292552) (lf 1007723) (lf 1007723))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 9076843027138708570180) (lf 7674638256168252850312)) (node (lf 16443154597) (lf 8855274910680699322396) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 1125988426656464904) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204444672183) (lf 738667311950757900) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6241361933) (lf 810742494416699427) (lf 6241361933) (lf 6241361933)) (node (lf 16980091067) (lf 8043744273325080887326) (lf 16980091067) (lf 16980091067)) (node (lf 8255152219) (lf 115459526115348) (lf 8255152219) (lf 8255152219)) (node (lf 14093889002893577470046) (lf 7748515294555805351950) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 819750800968704134) (lf 7600761199080276983824) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 7822347327737772490804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 1157562554328760358) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 1108000964973576212) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 106662426886276) (lf 3375401) (lf 7231871356900223533078) (lf 106662426886276)) (node (lf 89464347826477860678565896) (lf 7822230214356251344912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393151111) (lf 9298122883533751631926) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 1107994370789785670) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907479523460) (lf 3359063) (lf 1107975676206350372) (lf 774704907479523460)) (node (lf 1433743) (lf 6420178592157042720796) (lf 1433743) (lf 1433743)) (node (lf 13893165199) (lf 9371927891819419615318) (lf 13893165199) (lf 13893165199)) (node (lf 17114456239) (lf 9002758780282980319240) (lf 17114456239) (lf 17114456239))) (node (node (lf 87421443301523) (lf 3473791) (lf 9224480031222948347974) (lf 87421443301523)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 76973061971980) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238745) (lf 9076689873965052117004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 999887088878010510) (lf 981891933633462330) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819325087) (lf 9371783751342576058408) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1157533965952270358) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9076897040647423164430) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8560181045397803286550) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 9372080975723843518480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 9298122885732774887482) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1157562558757945448) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3342691) (lf 8560235097389424853030) (lf 96217938927759)) (node (lf 11879702673) (lf 7379454319987958022172) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 88520216551438) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 954846689523687448) (lf 1126035154961088620) (lf 1253401)) (node (lf 16711622837) (lf 7379481342685233922078) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1157516373229092878) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946306041455445885018) (lf 891790796242714638) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10773132750418941878306) (lf 981902372551442467) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564857) (lf 9298140890235679752232) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 1157533966891794468) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 1044925280483049492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110510650499205) (lf 3227973) (lf 9224480004834669281302) (lf 110510650499205)) (node (lf 11068316686594672459788) (lf 6715371531134182948888) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262142083443769480) (lf 9150512912042392404040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 7748272096877392019464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3178869) (lf 8560181070686570725444) (lf 26939175854089)) (node (lf 12483739794) (lf 9297969746852769595420) (lf 12483739794) (lf 12483739794)) (node (lf 963886882651390098) (lf 882794046778015752) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1135041811574325428) (lf 1098955282677137420) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6107160605) (lf 819741997224189982) (lf 6107160605) (lf 6107160605)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 1125988427059118094) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366109) (lf 7748371179367729233934) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1026919682631049348) (lf 6862873421732043227152) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630403) (lf 9297996778346138517550) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 945847192018108454) (lf 14967038111) (lf 14967038111)) (node (lf 3326229) (lf 1098986069003108372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 7748524313849688014884) (lf 42333143965709)) (node (lf 11142112670088899641358) (lf 7896107267041817853976) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7315496973) (lf 9298140910026889052236) (lf 7315496973) (lf 7315496973)) (node (lf 59930564993069) (lf 675614718144200712) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1728659) (lf 3162491) (lf 9076897070334237114436) (lf 1728659)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 141296639574028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371723990) (lf 7305658327697637818380) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 120957017759884) (lf 1116987273641295907) (lf 120957017759884) (lf 120957017759884)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 8255135827) (lf 10805411860) (lf 8255135827) (lf 8255135827)) (node (lf 14093889002893308837950) (lf 9224254820455253835790) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1035927981531652230) (lf 6198817656675055681552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167502018) (lf 8043744285419708792884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 945863682545041476) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 1108013059601661972) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3522857) (lf 747680008763654166) (lf 11074117765)) (node (lf 128104447402149) (lf 8043618164838932889616) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9298140897932261146678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 1157552661676752978) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 3375457) (lf 7748515307749944885286) (lf 918828892453707908)) (node (lf 3288719405) (lf 7379409283991684235292) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 9372081014206750490710) (lf 5436465229) (lf 5436465229)) (node (lf 139654084542638) (lf 9224254817156718952456) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 100615582834823) (lf 107212987195422) (lf 1098993765584830546) (lf 100615582834823)) (node (lf 3825639465) (lf 9372062967922403770396) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 1157559254048997388) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 9224317869750525509644) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1318945) (lf 954875276826345507) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 8043681228427855724584) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1157552657650221078) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 882787994900283412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3522871) (lf 9224263832052555104278) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 6862891440528599253016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 110514274869385) (lf 9298140900131284402234) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 141303753916524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 3342697) (lf 9224317884044176670758) (lf 113810124955783)) (node (lf 16174686381) (lf 7379472334386467536924) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 141303619682337) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 9224479997138087886856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 48929945329673) (lf 711654505380560924) (lf 48929945329673) (lf 48929945329673)) (node (lf 9150418326558640242840) (lf 7379508364282998194206) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076770979996205891734) (lf 1157533965415399438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578660539) (lf 1098956382188765198) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315079681447624741) (lf 1117012562409111587) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 9372062974519473537064) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 1157552658589745188) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 882796790993436692) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 8560036937906308562980) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 8043537104443686584344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7181393997) (lf 9150548940839411433544) (lf 7181393997) (lf 7181393997)) (node (lf 9150666052579048063176) (lf 675614712372822024) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 9224263857341322543172) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 7896026204447548293148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 945844441561317384) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 7305586270103599759372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 155037179559964) (lf 954849988058570782) (lf 155037179559964) (lf 155037179559964)) (node (lf 4094074909) (lf 9371783745845017919518) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 90170758299668) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 9224110705267177717774) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1324087979945549858) (lf 8043465042451602014224) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459212463857270853) (lf 9372026949020989390894) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 91270270517286) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 1044943972181000212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1207006483456327693) (lf 3457357) (lf 9076689887159191650340) (lf 1207006483456327693)) (node (lf 11142112670088899641358) (lf 7822338305145354944536) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989720716) (lf 8043744299713359953998) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792233005) (lf 6125057697579801018376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3277179) (lf 945864780647383110) (lf 46732801187861)) (node (lf 12416639143) (lf 7822338307344378200092) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 1157515273583230988) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050110474928310) (lf 9076545758776975998988) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1302559) (lf 981880382318559267) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 7822230227550390878248) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 135250735710228) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 9076689875064563744782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 22542605918217) (lf 7895918111459421437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8043618185729653817398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 141300398391364) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 1108019656671526932) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 9597689991) (lf 3522861) (lf 7305793441184017317910) (lf 9597689991)) (node (lf 128104447402121) (lf 7896107262643771342864) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9372080996614564446262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1126015366369067090) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3490145) (lf 9076680881059448520742) (lf 43432789811215)) (node (lf 3288703017) (lf 7895918118056491204636) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 9298276025712291807322) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 9002902895471056437256) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782210711) (lf 783705503086960656) (lf 9224471030620763357266) (lf 118209782210711)) (node (lf 8120639529) (lf 7379454321087469649950) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 88520215658510) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 1098955282677858316) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 1117004865827602467) (lf 270353) (lf 270353)) (node (lf 516157) (lf 8855364989270316662824) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157560354231730198) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 82470620020756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728896521) (lf 3408193) (lf 9224317875248083648534) (lf 1188989886728896521)) (node (lf 12483674284) (lf 8043483061248158040088) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147913) (lf 9372026955618059157562) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551554600) (lf 1157562559563251828) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927828394321764486) (lf 3285391) (lf 9224416963235979001894) (lf 927828394321764486)) (node (lf 12550856885) (lf 6715398554930970476572) (lf 12550856885) (lf 12550856885)) (node (lf 1522266157846528083) (lf 1157503178686709768) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461525) (lf 7748272099076415275020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462601) (lf 918820090991108124) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414197357364871227) (lf 7896026205547059920926) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901719) (lf 1157552657113350158) (lf 8120901719) (lf 8120901719)) (node (lf 138555311210682) (lf 7305586271203111387150) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 99517145063557) (lf 1144046259834699888) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 8043618180232095678508) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 1157559255659610148) (lf 6375989279) (lf 6375989279)) (node (lf 3326223) (lf 91266713174036) (lf 3326223) (lf 3326223)))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 9224119724561060380708) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 9150395792063801491480) (lf 11611185293) (lf 11611185293)) (node (lf 181426532761676) (lf 9150566955237920948296) (lf 181426532761676) (lf 181426532761676)) (node (lf 9150666052579047833768) (lf 891787497707831304) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015049) (lf 3342711) (lf 9076743947946906239044) (lf 97316511015049)) (node (lf 12416622757) (lf 7600896313666168111132) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 141296371859464) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 7231862344203410636812) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1946329101) (lf 1116979577059827742) (lf 1946329101) (lf 1946329101)) (node (lf 8389107741) (lf 9371864810638310735902) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 107762944606228) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 747675610717143054) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 127005338443943) (lf 6420169578360718196752) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 8043618184630142189620) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 1107976778603741222) (lf 729169) (lf 729169)) (node (lf 3162395) (lf 1126008766681628692) (lf 3162395) (lf 3162395)))) (node (node (node (lf 95117487743109) (lf 3162451) (lf 9002956954059747770404) (lf 95117487743109)) (node (lf 1450159) (lf 7896161310237346398232) (lf 1450159) (lf 1450159)) (node (lf 990906280989720716) (lf 9372026966613175435342) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788191944845393964) (lf 8560027915313891016712) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3441021) (lf 1044943972449714246) (lf 1237015)) (node (lf 12819292327) (lf 7822347314543632957468) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269854716114) (lf 882794047046451212) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393785) (lf 8560172032700990390284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 4228112399) (lf 1116991671687872547) (lf 4228112399) (lf 4228112399)) (node (lf 4228309039) (lf 8855256902879259574312) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967399051474) (lf 1157515274254319638) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 9002956941965119864846) (lf 1056889) (lf 1056889))) (node (node (lf 31338833174537) (lf 7379454313390888255504) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762757857351) (lf 9371846809433940754486) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1126007669787672644) (lf 1712289) (lf 1712289)) (node (lf 3260709) (lf 7231862349700968775702) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p37692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c1de928324f211fc13383e1088606b4714820f0da206e45c1527980d60214509819f24f11a763c18787183a1e2460d8785183e1de466f92830d3a23143d188e525124a1c60386a90a8a1c1a943c7830f0e307466f92891c4a10fc2218df71c16106426a92870a7e4a3e201928d87b64a2e8ab8856a5130c7c1908b8300ba2992943ccdf1c4a110c3c1878918364a0c34e88c50f4623943c38c1d0ef217e42f98707250b1a9c282469d8f061e2460d87790d394a0e15382a91706016c50952818bf20f241e1814aa4ff1e0c3c48c1b0f0a307c1ef8c010ce2337c2218e24a4fb1e0c3c38c1d0f12306c3c28c1f0ef217f42fc85f307920ef428281710d4e2b6c383927102be239433986710f462ef460087c308fe0214509927b855249e625280daa4ef0f7c27e527586b21d62939cadb011a05d2938c35f0b2e1c1c3ac926f91c649b647e88faa4d7499c509803524d3052c53252678bfa0f241e3808501d1498e4008853912a214a401d26317b91e7e401879f07b949963c28783183e1e1c60e8c070d52494a931c1b905d549863d487dca4bf0f7c363525d9af21bec6b64c03980616fc5a1525b87b24966302884b11e2229292bc5f907920f0c0a380210295494e68b878324aa494c56d52558be60f241de8174a4a7057c6ba525183f22ed2442c61722cd1e5e0008885117e1e5a927c6250d2149363c287830e75492e3138416a49317f42fc801900221142923c8050f5b23c43d651b1901a46c420152458a52105a921c2d30369489e15981b9244d490615981b9045d48fe3bf853f0b5e178a91ec53f0efe0c541bf86d907561c1490e8840882f0f3c20b522d895e48b290dd21b02d548ee3c18692a4730ed42f58192a46f178c3b58907112d48d61b59233834605c2918c1a306ca0e2c1e5522f899e15f2916c3df08911a963c484b50d4948ae0ee822e9a0333fc68083caa45317ac2f683ca9ab31e243524bd39ab2355c1e54b59907e0eaa597cb590142027c5974b5996b202745e95227845e08e431181eea44b0f341fa5213a4260eaa911c1b9047148861e78409001d487e3d488a2a43b1e8c472521b8bc61fac47e8898a43323f440c42d586ee0b5290bc8fd1115227e3d3889f0bc521e62f38492903b164c33b825708e620744508878a42b206c4648900a42720f4483c909120d1f863f087d191e61f42906c57121050b561a6830f0756483416a521191fa20b2907c2370062113a906c82d11fa20fa2aec55d0e2d482e0ad88830fc723643f152098c220fd2903c34905fe0b3a902c6550e31371e1598369037233de67b8cf5079537166e28dc70795480e0d291f10bf20f2a3f6c16b05ba1fb4417c8e7105d4806311860ca3ff0da415983caa3fb186423a4143834a050a0c6c1a1031947ee6ad8d5d079547e62d38760a3ef06840d28a42a3eb18a430651f3834a157c0a451f1834a05228f7c1a1071e06323ddc45f0f7623cc4355197a32e201a8f6c86d110547ae313860ca3d3189430651e784d24782284c50d0a12178a8f2c7710c4a1bda41cc9091071478e0778faca3c30d2c1224411879e10423b7c77b0b7a1dba8efc77b0edd47763be8597075605ac41f91db91fa1faa8ecc7810d420eac46388c91085475e47e88c2a3ab220c47ac8d911e9474e12f808ea3a3185c306488f9212223a43dc90910f522e647888b8a39f45f40ea51cd914e18128e5c6250de9472640487d3917e1f4a8e3c5f30bd603bc2bf51c58bfa17cc010800f002a470e008847ea38315cc8cf4b8b878e0ef400d801904cd2e263c4878717162e143198b88a31b1e143c1918ca37f225442e51bd8ff220128ddc7930fc546e62409164a36f05dc0ad51a38f121e1c8d1479f8f3e21528dac79f101946ce406840523631e7c42f51af8f22216420251ad82f2056c05487e11b8723cc3dd4ce583e208040fc8ce51b86004c0e55195890a46528d5c1ab228946a60d587890f0e195c32c841903e210040ea885d112a202a8d3c7970001469600a800e98331e243c386370c7230628d1c6370c7232428d0c0ed001d467e287919d880a466e262919990b2465e4798880a32b19948b2486d91b221b28c9c3dd2323212c3c6878b8f1600028c7c79f100546361a5873aa317455c43f514d800245340da47cb91e21f2a8c4c15f02b1461e010800ea30b008411b4887912a221a455c8ab0c09460e30284c3115722ac8c0c8bf110945fe21a8656a2fb181440388f3114d45ee0fc81d6a2f303d46ba51778c0e1e243c385fd0bf218842248660a2eb17e42f9801b0a0945ce0af80fca2e313e4363516f915618123fcc8f10ff145b60d587948f6723c43d9513da27a21b23c9c8d90f2545ae02380e6a2d3037400f80c099031b6c36c8c80a2cf1e1c3c282e70d914596454846290e32254438516388d211823cac46110da1e548b0c793000122a6454886ca2bf118c8aec40522b744fc435515990d2455e478884aa2ab1e1c3c185270ddd454e07782cea287450c403479b8c0a22b43ccc79b0f3200028a8c0eb004e003a8a7c001229b1fe4478878aa2970934237815f00f5452600f800ea28f10148a2c85922871e443c7c78f00014506453913f91e62162454c7951152181289ec8d9115144ee4798806a2731e243c182890d2544de0d581d8a26b0c1431686f0a267128415386370d41) (ReplayFast.packedGroup 6 0x1e944318b8b085e494c1e9847e97171e0c4c58a65074e2ffc019803724ce284a4c5c78310ea48d434e898b0bf217cc1e483c30a0a13fc0a392571716468291ac8750d3a1e0c3c48c1b0f0e30741d38bff0c661e1460f85f90be60f241e183bd177a19cc7128e330d562f7428282eb0296184400a8229039521d63c1878918361e1c60e83a717fe18cc2508785183e1de42f986a710ea183c3649265177a0a8c339835d0d46230c3d088fb0eb2165c91a8adaa4cb21d430787870f0a1e241d386570d92188c33086a70f06262c1e383c3077a49040dc803304ce00449298c0714c9494e03587830f12306c3c38c1d074e2ffc319854909421de4190870711ca1e8c929819d0f862b6c0408a130552036a929c06b0f061e2460d8787183a0e9c5ff86330a921e1460f877924e249cc3388a13010a3002603c5f907920f0c0a39257180703ac00748758f061e2460d8785183e1e1c60e83a717fe18cc7128671180219cc5de86a70a92262c2fc83c9078621d40358085011a284c56d9273064229940a58b43828e21de07591c490eb1e0c3c48c1b0f0e30741d38bff0c6635b42f983c9077a34340ba815f15b51a763c1878918361e1c60e83a717fe18cc3c28c1f1316301c354869d100600645c59253177a4a143398e2490070fd490486151c511a763c28783183e1e1c60e8c070d521e2460d83a717fe18cc2fe85f307860ef434e8c0108fe01ac43a92851c6619cc5de8085011a284c56d927f063e0c6c4018b8290eb17cc2fe87830f0a307c3c48c1b074e2ffc34e8c0108fe01ac3c38c1d0c66262c2fc83c9078e0f0c7128673177a0214045808d14262b6c93f831f06420c6c5c18a6517ba06e411c8049001e03ac0a3469d8ce20f546fb43a78f061e1c60e878918361e1460f85fd0bf21a740199265180219c41d38c070d5238cc239929108a111ce3c387850c2a1b1a1d3c5fd0d3a00cc2fc8b43089e18c493583d30f061e2460d9265180212743c28c1f0ce2164c3c38c1d0ef20f0c1de927d00d611cc43a88770f421e9446189010d460e9c15182a70eb22ef45c186a70d56200a5a1d26b07ca0f4c3c1878918361e1460f9265180219c465a849d0b261a740198787183a1de41e383c3086a2d0c7128635170608e411b862f03de49f4035847324d221d43d088990bc6300c943c25f0125300e3c185fd07920f1c07380b3015e300a93ec78324ca300434e80330bfa0f241e380e924fa284a935c69d006617e42fe844916861e0c3c48c1b0f0a307c9328c010ce217cc1e483c31ae6052c27e8a650262366c0768c118a5204a25a1c7830f12306c3c28c1f24ca3004338869d006617ac1e483c707860ef41da802b005e102c0ca92031b3630445a1810314c9499634e80330f121e1c2fe85f90be6499493583df08a245dc32c860f0a0949ae3c18789183649945c1869d00661e1460f85f907920f0c943867324d62ef2943c7850f06307c3c38c1d180e1aa43c48c1b24ca2e0c31a8e251c664a163079286a4cb1a7401987830bfa17e42f983c907860ef493292850c6211441ef8c071ae6052c53280f302e22b6a943c7870f0a1b1a942d2651c4a1934322878313161832941c3df0a09499634e80330f061e2460d8785183e17f42fc85f30ce64a4c5de92671426499423f845100d602343188adb24fe301c934928524e549a634e80330f061e1c60e85f907920f0c2a69268a4e71e143c18c1f0b2e1e2460d84a50552067c3c38c1d0ef20f24939527f8f0a1e0c60f85970f12306c25282a9033e1e1c60e877907921aa42a292738e0e23943d187c31136035c2f18181013648e45a152658f061e2460d8785183e19cc5de92930d3a00cc3c38c1d0ef217e42f983c907860ef41e983df180e1aa42a2858f24ca18c438388e30f42222c278814b14ca03cc93952658d3a00cc2fe85f9078e0f0c2278237006218bc368c28903dd1a763c18787183a1e2460d8785183e17f42fc83c707861a7431886351706499466f8451047219cc3388619177a30040dc83df17ba1b443558ce0a4cb1e0c3c48c1b0f0e307434e863517061e1460f87792506017402d8a65142606742529265180219c493e806b01b61f1c3d388cb0d3d49f63c1878918361e1460f86711a2601bc94352658f061e2460d8787183a1a7431a8b8300b6284c02e8a6525124a0c2fe85f324fa11fc1ef83e124fe49945de806d250f495456d52658f061e2460d8787183a18d45c18785078e0ef4133926503721b4293fc7850f06307c3c38c1d180e1aa43c48c1b078e0ef46898d170ce61b445de81b904cd49f63c18789183612943c38c1d0a9a06743c28c1f00d6036c3e087c30f8a1e843d187a510321f5c421889d0276062456d808d177a19cc1ae8252831303fc3c28783183e1de42f583c9076a165c1af85e3075606240c88b428d3b1e0c3c38c1d0f12306c3c28c1f131617f42fc85f307920f0c34e86730ce22ef46009293250e49fc23f806b010a02345098adb033e0aa42cb835f24f21f043d087eb02d649f427e853f0a9a304453284c9250247140a352938f061e1c60e85f907920f0c190928924d14a1e3c18787183a301c3c28c1f0d524a1c66d8ce12523183c36352878f061e1c60e8c070a8a1e1460f86a90ef21c1c47487a5102623943d187c30f12306c34e8671180219cc5de85fd0be6)) (q (ReplayFast.packedGroup 6 0x300603e878d0c62095c3c3878318e61e1463a878918e21de42fc83c9078601ac0088c1b19be32b40a5867314f62f142a6832100fe1c1c51288ed0552129406d864d8f521f2203ec78d0c62095c3c3878318e61e1463a878918e21de42fc83c907860ef40198cb7029629ec2a683210c9a289403f807d178a2bf43398d7324e203c43538c008c9b1e0c1e483c3006617e40a58a7b0f1a0f1c12b8c1d173a08bc3118037189219343c189a50c1932de01983c704ae1e0c3c28c750f1231c42fe85f307920ef413380e9178a32dc5124c1d80661e0c2fe85f907920f1c1e1914101d230728a0c7870f0631cc18f81f100661e3431882570f0a31d43c48c710ef217e41e483c3077a00640a5917714f619642a680350c1e2894175807f00fa2f945e28afd0d5619cc938478d84ae1e1c3c18c730f1231c41e383bd0f1a099c8a08b9d0c6a4994924801100fe312466d8039144949963c19265134a003c12b87870f0631cc3c48c7122822e7431a8db70bd60f241da92731baa07dc66d8021003e49aa939c7870f0631cc3c48c7122822e7431a85eb07920ed4016802924d7365c0c88d3f24d305e45af5267806a336a932c0050f0e1e0c639878918e245045ce863504ae1e341de83c704ce26942f985eb07920ed40758c071ada05c46cb819114f602440988b5f24ca336a8a0c2570f1a0ef41e382670f0626943c38c730f1231c42f583c907860ed411c8231004600440079141189218cc0758c071b2e06440308b5f24cb0374908c1791a7d45061de83c704ae099c00885f30792016c43ac17101211e3612b87830f0e31cc3c28c750f1231c41e383c3178a19cc71286330c6a31245ce823900b60154512887515fa024c92a42578f061e1c639878518ea1e24638878d002e095c5ce863522822f140e586730c2638928a0c25f0f190ff61fe87eda282181212bc78d00d606b43c1878718e61e1463a878918e21de43f68c490a9212843198257178a06e45f286ab06b20c6c38388e305af1e8441682d6a3af1e1c3c286c884af0a8c339835d04ae1a8c8eb88188fdb1e0c3f6805b242228923f6c78d002e1e0c4d2878718e61e1463a878918e217f42fc85f307920f1c1e187ed0d4e1aac3548be518d206e45e2867319be052c27f8d7314f603bc0988093001e366c5dec02701cd1fb63c6801700d606b43c3878318e61e1463a85f907920f0c91e8afd012e165c1af81b917ca0c6c3f680f117791fb60cd87eca47b0f242f983bd02e14846063878d002e4a1a3c6c1ad0f0e1e0c639878518ea1e2463885fd0bf217cc1e483c707860ef43c686310c6618d46248b9d1bba289491e819f24ca06e45f2835902ea2bf4908844f046e18bc89c5211863600cc02e8a7b0a9a03c409e82dd24221f52907c5fd0bf20f1c1e1804b241d49963c1878718e61e24638878d0c66312431a8b9d1bba28943c28c750be60f241de8bc5196f19cc689806d196d48f63c1878718e61e24638878d0c66312431a8b9d1bba28943c28c750be60f241de86ab17ca06e40df8bc510ea32da6eec5fd07920f1c02d80e8996f05d457e48a58f0e22923c6d2650f06184c3c387890be60f241de817515fa1e34452c61d0cb11e4647487068f1b1e0c3c68be524ca1e1463a878918e217f41e483c7037206fc1148bc501d221d4512478d8f0e1e0c639878518ea1aac3c688851c651e3644287830f1231c43c28c750cd21e1c639831b06b21aac16892650c2606b44d1877905ae20b43d088e30e0e15142a48c69189245d430281cd0c8a229c3c88859100e22943c6884b0f0e1e0c639878518ea1aac65b835924ca184c4d1878918e217f41e483c70cb2195c0f88229042e10640748ddd144a07540eb82a907b248f46fc8403086a3832932c7830f0a31d471288851c521d148c68e2ea4a749641ee5235914a181289ec53f0e0d36fe302913d08bd307651280351779306e3c3878318e61e1463a83c3077a1a9c3558c0185d62f925ffc7eb11fa1f525eec7a5118d2ef60a58a7a97170f0c1de86a705d52e0e01480e694cb0f0c1de82ea94270f1c1de800f0382262e008826690eb0574123867300da026468946618f121e1c7148dbf0452197e33086070cbd1a7666a8cd1083e336a1d3c707085e23a4464886283130f1c1e18231046e004c8a4408d8f121e1c3c287830ef217e42f98c1f183630741d38bff09421524319869d10ea02345de82a30ce61a8c46287a310c2262c0c4842e93172e0c0358783131629941d38bff0bfa0f241e38033006e03a45094b838f061e2460d83a717fe12843c38c1d0c661e1460f808d177a19cc3bc82a30d46230c3d0881910ea38cc3558bdd06ba0f0c1de825715b706b4175408d8f0621d43c48c1b0f0e30741d38bff0c661e1460f83c3077a48d43558bdd011a30043388e2505d61e243c381c3037219820c4c3d30a0902363c18787183a262c5328321033a0e9c5ff85490f12306c2508b8b170602340428adb14260aa493c87c30f8a1e8c3d287d7108622740c4813a97072e2c3c18787183a1e1460f92350d562f744c58a6506421e2460d83a717fe18cc2a484a10bfa17cc1e383bd08fe099c1e981ad037210bc5c18867054e083c3d48816a46b1e0c3c38c1d1316299419088750f12306c1d38bff0c6615242508785183e1de42fe85f31c661c1c33888e91802) (q (ReplayFast.packedGroup 6 0x1e243c186908817002400187890f061e1c2f583c9078e0f0c1da802f005600c40ca8237045e2dc431086130816195c6499221020631fc04f8d24841b1e0c3c48a2d0012000c41b8a87033a01ac5da8035054a21d43a9820d0f461f0c06d80d30936026c63f922124f1083615280350f061e1c3c48ca7064215340ce87790bfa17e43eb881111ca04ec07f9275089e18c4106870503a21b4c94352758012000c3c487830bd60f241da9221005631fc65f8195013e2dc243ac7830f1228b45da82a5106e2a1c01a80030f0e329c190854d033a01ac3c28ca90ef217f42fc85f307920ef400f8021004a008c034927501b61f0c3d187d711ca04ec94386d30e0a1c0c31886a9088e32141ef8874a4eb1e0c3c485fd24e94a0e175850517e603d46424c1b8f061e245168009000620dc54385fd0bd6306c941849b094631fc6319221252e2ed401a8cc3003e124a94bc0030f121e0c00492210096483c93c864501721a4a60dc7830f0e1e246538837150e0c842a6819d0ef20f1c1e1829b054a0a845eb8bb5178e077460d813d19861f6c01080250f4e3554475825f250e08c436986310e094a0e3c18789145a000c3c38ca7106e2a1c190854d00d61e1465485f90be60f1c1e19293006600dc01a8c63176a483c3189299045e306c5e38093252e1a9c354928319094a5e3c287830f1232a41ae81ad0f0e329c41b8a870642153403587790e0e238c3d08819049d306e01983c3078e1e0c3c48035176a4a6411781ad006e318c90786310f0e329c190854d0f0a32a43bc929724822fcc3558c1b05b94a663c487830bd60f241da8029005a0774690819517ae02745b852978f0a1e0c3c48ca90be60f241de835f252b05c45895293833a04f406d92918fae239c3e152898bfa17e41e383c3046e113c3a952878f121e0c2fc85eb07860ed429c830b19260414046527f8aea3272205c7890f0617f41e483c7081e00942058c7f01ce318c5168037013e32fa93ec6130cad49e63c187890bfa0f1c1e480e7145a49d62f5849b092631fa41bd25724d203ac93a47a98f5220da93ad26b24e71e243c189bf001d49c64848830a4d717e41e483c30022052a934c3c9078617e40a3526791d6499645087daa44f33842108df897cb18dc5f24deb86be05aa635c6ab24e91e3618d87068d3b1e3434e8deb085237d25cdc7890f062e6c3198c6a97371e243c18b9b18c5480e1e383c3244545e631a9266a2ef382c44b4e378fae239c44d4e198f4a1f12705c9090fe131ce09e8bff02d5235e47988d698e3185c364478d8d3a10ac3c64b5f9c1638642878e3684af1e243c2878304ae2d7c6544c6b8c722ed2634c61703990b665dc863305b12e6e31a8b9a97cb00e466d4bc58f0a1e0c3c38cab0f1232a42fe85f908a2319c319803719b52e7636c8c9297071e1c3c2878319561b6464b441d8f0a1e0c2f583b5079206545b9878719561de42fe85f9088e34fc6fa8e071b2e319c0c3841d0bc61c1c90e889a96bf19d45e44a7b8f061e242fe83c9078e039c512c0ab015a1a5a12bc7890f06095a3c6c4211c0d1d4e3c487870cbe1e0c6538a87176a318c31c82d98076336a12bc6710cee2f1a08bc7890f0e17f42fc83c7078608bc22486230cad01f608b82d90d4e1e3431882570f0e1e0c639878918e21de403e925714f6153438388e50f4623143a98b83144a269615488a5894a1a823a9c78d05b2183c3c488a480fb1e3416c860f0f061e243c2807d134a1e1c63985f90bd60f241da800f0ea61964310861f0d920b0460380eb01de023453d81910a662d7c63581010db2367a3a9c07d04ae1e0c3c48c710f0a31d43a98673178a2694007878d05b2183c1de83c7183a1e1c2fe85f90be60f241e180ef0d921b1c0b882c109fa02441f9844301ce08bc1439226822f1e0c03e89a50f0e31cc18f831b062a2e745f2808d022e3126160800e85b30b6412b87830f0a31d403e89a50f0e31cc2fc85f307860ef41758c0709fe2f9453d8c6915fb1aac8bc42d984ae1e0c3c28c75077a01f43c68631134a1e1c63987790be60f241e180ef001e495c1758a7b17ca153419082d902e203c457e4b838bfa0f241e383c3008a2e0c11742d98d560d6416c8c1b8e0e20b447e88e2822f1e1c3c18c730bf20f0c190831514f60234024811723e11d4e12b8dbb00fa1e343c189a3134a1e1c3c28c49183638cc30786c90d8e0b4426a875303e2337c6fb914188860fca66fc3dd24c606ca3a9c78d1892095c60d8e330c1e1e1c3c286c70ea601f43c189a50f1217e42f9865f088632de27e8cb581de003a656c7890f0e188c10f865898931d4c03e8783134a300c66f8783078e0f0c1de83b51b36480c53d81311ae51d4e6568c49005a00a43a94c4999be095c6dd8783078e0f0c62447538f1a18c43c4878318e217f41e383c901ce28941548779094a1a8c46387a5113a210c46287a311ca351465a878718e61e1463a85eb07860ef41da8d9b2406065453d8b5f0a9a0c840c381850e0e178c3a983aa995b1e0c2f583c9076a008400f8d9b1a8a06549344c49845e37640fb8b9c983b1e0c92a8afd0f1231c43c28c75077a0f1c12b8267178a19cc600cd1302be35ca03ec78d04ae1e0c3c28c750f1231c43c385f307920f1c1de807d1802099c5e286731a26337c0ba8afd00da2894026804f0cbd) (ReplayFast.packedGroup 6 0x1e0c2fc83c307460a940658bb5031601745b8811523e1033e3c187890f0e329c088854918c614fc64985d70faa045c543831b107e1fcc3c28ca906be066c05a877919e6045408d8b71011a0e041d5818b054a033c5da805d1975077602b8059173504463c187870f12329c18d878519521aac3bc88e30e061c1c3ea8117150e17e41e483c30296051c0fe81dd0226044464986d9011907f602980511735077692b9272822f0c6c0cd854d01e204e205ac7850f061e246548787194e01ac41b8a87033a153419081fd17e602d491e825481a706742cb80f11bd502d63c48783106e2a1c08b8b710206324c07f81dd01a602d44df85f90bd6289465a853483fb1e0c3c481dd016a26fc41b8a8701a6289400780eb01de0b040fe883101192e7665a84fe95fb49746ba4a258f0e1e0c89a48139192204a47ec19d18e520c63c187870f12329c2fc85eb1b3e14d45ce47bb8f0e1e148b847ab91ce1f5a3d3c5fd07920f1c05980e683bb1e0c3c38789194e20dc54380170032077435383210a9a1de41e3801107861e9c11c86310e0e23943d1884111c21eac418860f23ae045c5b880d303a21eec046810107020bc20eec7850f061e246548787194e17e42f983c3077a077208bc0b50f061e244df87a5001e006400b8837150e1e146548787194e17e42f983c3077a045c0ee47a58bd60f241da80eb0321045e3d288850d4e02d43c187870f12329c41b8a87064215343c287790bf217cc2f583c9078e0f0c1da8005002200643d382390c62183c38386c7022e239427e87a310821eec60881908f77034c3c187870f12329c41b8a87064206743c28ca90ef20afc0ed8c3f17ae0d4c1bc83ab05360a5c516807f178d1e9e00c8011106e1e243c385fd0bf21d4c92484490c42183c32c47a5910a02d441b87890f0626fc3c387850bf217cc1e383c30d961b24307861509fa03bc0078011249208e43a9440ba44e383212acb130b2e03c46f58bff0271078e42083aa81a702d43c48783137e078c60187830f1220dc54380d3016a26fc0f1800f0f0a32a43c38ca70be60f241de81fd17e61aac12a87a51ae9095641b80d30f061e2454380b5137e078c00781fd0f0e1e142fc85f30d961b2430a80ef09f907f63c487830bd60f241da82c1011a06440808b7083c71e0c3c48837150e1e146548787194e17f42fc85f3078e0f0c1de80170022006411787532492112431086590c1e077628282eb190a2bf45f940d38f061e244df81e30c4e034c0ee87c10815034e3d383c7076a034c0f180b50f121e0c31386910902361c69285eb079206545b882690f0e329c41b8a87064215340ce89bf0ef20f0c01980110276003c3ea87d70f421e8c40c884104aa35fc0bf87bb075607cc5da823103fa10fc3f8c6110cad1eee3c287830f1232a41ac835317e60b0c61f425580d61e243c18785195206b412f8bc706ba093c12a82a10cda095c3dd80a68817331c6c387890f060f1c1e18d97046e102a3e0c6130c191e9e0f187890f06189c349440b84022ed20fecd9b0bfa17cc6c5847508d201f20f1c0b50f061e1c3c48ca7106e2a1c190854d033a1e1465489bf0ef217e42f981e30066004409d800f0fb61e9c47581fd0c621c1c35386a9190a083607784fe83fb1e0c3c38789194e20dc54383210a9a06740f1803302761f5c3d1889b0faa1e8440c85eb076a0f24069819516e234946c78d87078e0f0c6cb81fd046249446bf41fd8f061e1c3c48ca7106e2a1c2a6819d00d61e146548779035a097c5e3835d049e095415081fd04ae28b45da807d00b6020c6318b130846165c0c085e283c71e0c3c485eb076a0f24069819516e234946c78d87106e17f41e380e7251207740f18a2d0c2609a404f861d2351034e14787830f122f5c0f1809b0f061e1c3c48ca7106e2a1c190854d033a01ac01980dd027628b43eb829b0f461f0c06941e383ba097c12041dd998e361c3c48783078e0f0c1178d7f03ee2ed205ac7830f1202d451287830f0e1e2465385fd0bd60f241e383b501ce00840238045032a2e6c32f8b71017348446cb40b58f061e2441b8a870f0e17e42f983c3077a306c10680b5009602e4114861d0cae183c308928281731e0c3c48a2d041a02d40258c630946008c01983c7078608c40d687830f1220dc543819d00d61e14654825f178e0d74150824f01b6206447e87c0816b08343c483c7078602d405b823703ba078c91d40b78f121e1c3c183c70786187432b861324561a4a05ac20d18361e0c3c48a2d106e2a1c2f983c907860ef490786312442026c0138029016e31fc24d840b17ae02d45b880b905422f1c9208bf30f4b03c494a40b98f061e1c3c48ca7106e2a1c190854d033a01ac3bc83c3076a035c3e187a50f460e0405c440b8f061e1c3c48ca7106e2a1c190854d033a01ac3bc83c3076a0a6c06b87c30f4a1e8c1bf80b991ca023438286d3061502de91080290136083490786310f061e2441b8a87145a102c60d8787194e0c842a6819d00d61e1465487790bf202dc05c8b7117ae0e1414d87a501ae034c2ec849f026201f40c5922d0fe232143d586a911c21c1a3d2c7830f0e1e2465383210a9a06743c28ca90ef20f0c3e187c50f461e9447288430e0e0eac355835d17e649045e352218f061e2441b8a87145a083420585fd241e19142f5849310eb)))) (q (q (ReplayFast.packedGroup 6 0x10dc1f947bb9a2611ac6fb47a18bfa17cc23f47598c2a1eea125c7850f062e0c1258c968ea70674190854d0272499c383459391421fba1f4c7890f0e188432c43d5886e0192125c1051b3d05ce1e791ea819f0f3c3c38785078e0f0c3f98885019e181c31786210d921b1c11882c3001e0f542fe85f302e6095c60e83e908fd05ce2f983bd079205cc05a87870f0630043a98e24819f17cc1de83c902e61a9c05a87870f0a1e0c3bc8819105a01f424e82571802344c6dd8b1716322af4067824b0b260a8c4f6875911f61e8446186a30c6a18cc55a8ddd15e920b62fe85f308fe207630a860c90331fac306449f893e2c4457681531551127e24f8b57029e30e23f9c3cf048647ac3f5c3c7077a185c13347a387be11fa3a9cb170c6a2ad229fc43700c513be05a87870f06310c31a8b8e893f05440a68b6e87ab0f1c1de82668233189c34840cf80de01c455e40b58f121e0c2f983c9077a02d406781751625045612b8d12819f1e0c3c48119190a033c07f87890f0617e42f583c907860ed40c88b71029a053c61f81151939046606780ff0f0a1e0c3c48ca906be165c3c38ca70ef217e42f985eb07920f0c1da86a90a8a06445b8814f193a16042be871b09761d5447f87a3111a13bc079811883fb17e42f983e509f9045608a8119828e2a1a08ac7830f120ed42f580cf01fe0f240c88b710f0a32a43c38ca70ef217e42f9854d0642040c0808c93011a131c29a857f0da61c6c08a86ab057e2fca08ac35f0b2e1d54937870282230d2c2bf410f898e13f2067c119019e1e8405a87890f0626fc2fe85f308fe043c67981fd238a044408a8c8507be318a0fec0b501d633ca087c1fd0f061e2405a83bd078e043c1338bc70bfa04644df83c900da09345168d7f10ee03a20fec7830f12043c06787a111f61e14654835f0b2e1e1c653877918d61d645c58bf28233043c05a87890f060f1c1de807d04ce2f1c12b80731a25043e08c810f019e1e8444587850f061e246548597016a26fc3c38ca70bfa17e42f983c9078607f423f83d307be3214354854509e203cc5a18a8684ab468427e41fd819e1e84087811903fa01f400980b50f121e0c4df85f90be6095435384ff01de0f548c38cf287ab1e243c189bf00de28b4023800e84ab033c3d0807d11f61e143c1878919520d7c2cb87790eb211bc05a88851a2d07f603e801311f61e143c1878919520d7c2cb8787194e1de464286a90a8a1d640fe888b0fd6165c0cd8deb08e213c20fec7890f0626fc07982548233043c00980cf0f4223ec44587850f061e24654835f0b2e02d44df8787194e1de42fe85f318c6152408c8c850d521d640ee847f00fa0f5412b8df909e21b2c0dc81fc83bb18641fa4119821e004c3c18789137e04640fe81dd17e603c412acc07150d07f605a87890f061e1c6538b9b0cbe1fca0eec10f035a033c3d088190f061e240dc821504522f1c0ee88850f121e0c4df85f90be613fc077818883bb1e143c1878919520d7c05a85fd07920f1c0728a2d00da0a841274119821e17f41e383c9016a1e0c3c487851952165c0cd80cf0f421fac6f58787194e0d7c41681ad03ba2fcc08c8a2d01ca1e0c3c4810f003e004c4df800f01d6355208cc7890f06031c0368119178d0776355831b05b9046600981b900c6495c034410f8f121e0c06787a1022232143f58119021e1e0c3c483c9078617e40a58a8701e22fcc2fe83c7016a03a45168c630ea604540dc806d178d04663c187890bfa0f1c1e480b501d228b43c28ca90b2e066c2f98deb00de307423f83df18c61e0c3c485fd078e0f2405a80e9145a17e41e1814b198600dc54341118f061e242fe83c7079202d40748a2d11161fac3c28ca90b2e066c3c38ca70be61aa42a281111bd613c403783d308fe3072088c7890f0617e41e483c301e6044208ac7830f1217f41e383c9016a03a451685f9078632ec01b811182962a1a087c7830f1217f41e383c9016a03a451685f30bd6043c1ef807d00de463468e858124fd043e2fc85f3110a1412067c7850f061e24654835f033602d43c38ca70ef217f42fc85f307920f1c3ea88e3019e2fcc0878a870a9a0c8409d8139006603cc0748c85145a00d401b8bb518c604540d681b9178e01b408c84510222141208cc2a107a60f7c03e849f103904563bc83c707860ef4175823902231a9c3188706821f17e41e483c3028e02d43c187870f12329c2fe83c9078e043c51680e903ba015c02c8836821f1e0c3c38789194e04446498115063e043c5da41158f061e240678bf30222324c3c187890ef2238c3c38ca70a7e17e41e483c3077a052c08a801303fa0bac3538706822b1e0c3c489bf180d043e1e483c30bf2052c92b87830f0e1e24653853f11321e146548597033626fc3bc805d00a2318c25185e30b762dc4087800e82231e0c3c4883f0f0a32a41af819b0f0e329c3bc81150226046c08c8b71011a0c541c083ab0f061e2405a8787194e17e41e483c30296044412a8a2d00ae077441bc65f106335b43f9c15f1a1909563c48783137e0a945da811780a2003a088c7890f06016402e8a2d054a2ed2067c83f0fe61f543c287830f1232a41af819b016a1e1c65387790bfa0f241e3831b022e2a1c08885d70a7e15246498c6324d2045408d8b71011a0e041d5818b0136039451680cf0f12) (ReplayFast.packedGroup 6 0x1e1c65580b50ef20f1c029804f151228bc190854d0552129438388e511ce1f0c044c0db00da099c5e44087817218c416c86a70f0a1e0c3c38cab0ef20f242fe85f90be60f1c1e1814b1512045c04380ff0ea6022422480cf07d207f40028017045e0c0c36381290a5213f20fec7830f0a2a244e383c90bf217cc1de8171163203cc12a8c8681131e143c1878719560f241e185f902962a242a683210d4e02e431887790e0e067408b88e511ce226c3ac808907be31d405a849d0f0a1e0c3bc83c90be617ac1de8171163216542f1857d0ad6328a044c7850f061de435380b90c620f241e185f902962a243c38cab010e03fc3a985f3077a23fc6434087822e17f42fc8569010e11241f28472810f15a408b87850f061e1c65586a707920f0c2fc814b15120c8405c86310ef2153438388e511ce210444d819d05b202d41e380cf07d2005c8eb822f144a1b1c0fe80890496307c15f81db188a2f6414e837907560d441a78b19010e2f22044c0b50f0a1e0c3bc8407098e320c65184990b62178c2c685891632022463a4569817215a431087830f0a0b644e3860c8ad3045c3c287830f0e0f241e185f902962a2405c82d9138e17f42f584490eb214cc364841d0496312460f441d8f0e1e0c30f86ee822f1e1c1e180b905b21e241e3865f0cae188c8b3822e81730f242f983bd02e21e143c18787195602d41e485fd078e045c92b8a89017215a420e8c6701d2483c5178509a2f22ee205cc7850f061e1c6558117163202d41e485eb076a0094010801f032a2dcc2848c670c6602e2284c5fd0bf21424223441d8f061e1408b92571512000c1e485fd0bf20f1c20e856918ce113c380802b01ce02422b4c7830f0a495c544841d07a61e1c65583210d4e02d43bc83c90bfa0f1c31983a71ada00dc0988a2f177a365a20ec7850f060f242fe85f9078e11445e28c67145e1a7401580e6822f1e0c3c2841d17ea1e1c65589c7016a0f242fe85f9078e0f0c2b48117029611445448c670c6635b43d08cdb007604c45dc8d97047203b40df800e822f15a43c1878516321e1c65589c7016a17f42fc85f30066045c190854d0d4618cc31a8c671772111c02a805b019e28bc03582a9094a4a4c0798cb7190d1a8e3c287830f0e32ac08b854d064200cc2b48b1903361a9c4e38779079217ac1da8d6d0f421c1c07988eb190e22843ed813b01fe1a8c008800f09960644651814f16e51a8e3c2878310622c6212bc011001d045e01985690f0a1e0c58c819b0d4e1e1c65580b50ef20f242fe85f907862a240a38117088e016402e80cf145e2ee403582a9094a18d418f80db0f421f1c29488a1192e23ac89e411787920f0c2fc87830f0a2a240a38569083a2fd435387871956271c05a877918ce128431985490f4203b408b8bb9054e0c7c38388e511ce23143518a1304ae471463a41178f061e1454489c7022d1e863c287830bf217cc27e888d190d15a63c187850eb215a463380b50f0a1e0c3c38cab0c66385c2f985eb0afa15c465145698eb21e0c3c2841d17ea2c640cd86a70f0e32ac05a8779079217f42fc85f30bd60f0c284814b089e2a2406783210a9a00643808c75012e12742ca9203177218d470b870711ca239c44d85e30ad215f4651470185b21e1c3c2925e8a131e143c187871956142428bc31f06422ee402e8a888a1310dc01987590d4e1e143c18787195602d43bc85f90bd61c04544854d0a1218d45dc805b145e0aa4252882d0e061b4c2988c970a2e31d41ef8c8701e635a43d08d648a2f066c2ca806f01b61f243e288491192228c3ec85e30a2e04ea416c0b5094a0aa43c287830f0e32ac2a6819b11ca23ac47388a10f861f6c06d813d00de03cc63a83df190d14263c287830f0e32ac3808a890a9a10dc019875903361a9c05a87790bf217ac6b68e170e0e03cc47288eb190e239c45083df11361f6c63a813b093a165407f85090a66325a380c43700661d640cd82d90d4e1e143c18787195602d43bc805900ba28bc5dc82a9094a18d470b8e070f421c0447286c711ce0f7c3e18c7500de036a3d0c7850f0617e42f586d30a1e14c464b43a7894218cc2a483a6883b0b643c3878505a21b2216cc7850f06271c30a86170c1e26fc3d082d9083a1b145fa923d163232d43c287830f0e32ac05a85fd0bf2495c54480f11ada18cc31a8c671772012c228441d8c2e183c3d082d90f0a1e0c643841d150d1fae12380968f4318543c28783079217cc1de87eb0f4205d45e48c75022a01cc58c42d98f0a1e0c3c38cab016a0f1c1e1924924d600446338a8904720b6220ec60f0c2e1e143c1841d004a20b453d8a2e883b1e143c187871956495c5448321033a183c30a86a7016a17f42fc844718ce1a7425086330042007c6b68df509d21072543c9bf0f0a03bc3c18a2d938e003a4dfc60f0c2a1e143c18787195602d42fe85f90be613f4643888d0c6618d46338bb9088e114402e805b00662a24517804b055202d425287850f061e1c65583210a8a0f242f983bd019e01ac94988ff81e623ee0b88b18911b35b46fa84e11c2d222e379824a910b092c60f48778c1e20fe30f860c906f2f94633482d8f0a1e0c3c38cab016a0f242fc83c7078600c40178025046205245dc9179151120662948124822b045403e47f3816a1e143c1867300da2c623f7c3cf002a)) (q (ReplayFast.packedGroup 6 0x3cc1d3813d06ae1f6c5fa88a114ca20540d6820e88e71e0c3c28c75008e02d433a8e331bee09546b9424b808e17e42f9850481071e143c187871956153403580470bf217cc042808317922c641ad824b074f03cc2c888fc822f00cc02387850f061e1c65580b5079217f42fc85f3078e177c2ee84a5093a28bc63a80e500b60164042808300d62ee45448bc916320c7c1ad88fd01e6092a028c045009202d43c287830ef217f42f581170d4212640284117808a011c714804900661e143c1878719560f0c1de88c7119a23244248817022e2a2402e8bb9063e083c0d682d99ada0bac1698bf4822f1f644748cb31c0e1e143c1878719561de42fc85eb06421534382813b0da6146407f8116809302d43c28783054e0aa45dc805b145d011601980470f0a1e0c3c38cab016a1de463384a10a92011454480491c5235b412a842f10ca228446586a122660aa45dc8057145d095602387850f0617e42f983d309da092a024c7830f0a011454487871956319c2a480b50942011c3c4877907860ef432f822900ae0bac5178bf505520c6c30e86a10cae231c30888c901721e42022c04501fe1e143c187871956319c2a480b5094200cc3c48779033a0c8409d87db0fba228442488eb10ce1c1c21783d30092197c11480b9808e1e143c18787195617e42f983c3077a0bac28280b797ea1ab464340498f0a1e0c3c38cab0ef20c8463385490066011407f819d027602d425087dd1092219c21688a30bfa17ac69f80490bc6121c028c4931905012605a87850f06319c25080330f0e32ac2a480ff033a0c8409d87dd1092219c21783d30ef21f6c45088eb0e0e011c2fc85f309ce092a022c7850f06319c0198047079217ac1da819516e649a454480491c5234fc0228d9680931e0c3c292691512319c01987890f0e197c11480510f0a1e0c3c38cab0642011c05a87790bf217cc1e183bd05d62fd402483a71aea0f4c07a824a80a31e0c3c29269151217ac1da83c9032a2dcc6338033008e19846bf80451a5101263c287830bd60ed41e4819516e60b4c6aa8d21008b061c12a4043808e1e143c18787195602d43bc83c90bf217ac1da805118ce12843198549016e00cc0128021032a2dcc0228e291a7e381c6cb818704aa2a240218049145e2ee4154831f0d42231c46488e901721c1212ac1990f0a1e0c3c38cab0a9202d431984a1008e1de42fc85f30bd60c840818c970a721b4c38288e511d223ac47388c91142226c43187db0bc610bc09e84eb07a6092e2828c86808b1e143c185eb076a0f2405b8021032a2dcc0cc8025006602d43c38cab00a2319c31984a10f121de4022865f145e01241548a890d421e143c1878719560c842a480b50c6612843bc85f90bd6231c46588c9114223a43ec88650e0a04ec21680b98da6146408b40b7816a1e143c18787195601446338633079217f42fc83c70786039c51780b9005e05245448037016e336a05cc0b50f0a1e0c3c38cab00a2319c31985fd0bd602e469f8e070926121464140b980a202de3c48787016e197a028c5fd0bd601442048492815b33540648d0480a31e0c3c287890bfa17e464180ad00a200bc227861d0d2101463c28783190602b40288a2f079217e42f583c3076a05240ca8a8916e6027c65f80351772483c3228874815b02d424c87830f0a014451782a9033e1e1c6558779079217ac1da80330042012c0ca8bb916e618d404f86a101b202ae465805391421f1a028c3c90bfa0f1c8b540478f0a1e0c3c38cab016a1de435380b90c62014492b8a890642153438388e511ce23140298045134a28ba022c7890f0e0f242fe83c701ce011c022865e80a7014c03587850f061e1c65586a700a2495c5448321017218c43bc854d0e0e239447388c50f86067405a809b010e28bc05580ad17b2320c14e84990d41021e15484a501ad014e05a87830f0a01440298a2f05521de43c38cab0d4e021a044c195030e2dca043d25715120c8405c86310a9a1c1c47288e7118a2292029c3c90bfa0f1c074801f01c9014605c863105b21a9c3c287830f0e32ac3c48779079217e42f985eb07860ef41da8087006632b40288053087e092c0ba8b190336095454483210a9a1c1c47288eb11ce22843e187db027603fc0448ddd0cb2187c29c830b110902260cd8033016a1e143c183c7077a28bc02f82a9094a08a404442558f0a1e0c2f983c90172021c029844300a20b643c389c70bf20f0c12a424b8172021c029844300a20b643c287830f0e271c1e485f90be60f0c1258a8904ab051c12a86c6849701ac0438033017218c435387850f061e1c65580b50ef20674190854d0e0e239447387c3049649ec517424b8f0a1e0c3c38cab0a9a0c840438033033a1a9c05c86310ef21c1c47588a10fb604ec07f8053087e0b643c483c90bf217ac1da80dd00b6065432c8b730c3e040c08bc539192d014e3c280510f06271c02980cf980e2a22029c0b9010e1e1c3c292850f06319c02880330d4e32ac4e380b50ef217e42f98321074e0f4c65b4051810e00cc05c863105b21a9c3c287830f0e32ac4e380b50f121de41e485f3077a001400891d702ea2c640cd805318ce197c250854900a201345448a2f06420aa438388e511ce1f0c06d806d14262f22029c7850f060ef42f983c9002205d458c819b002600cc05c86310d4e) (q (ReplayFast.packedGroup 6 0x20e143824480b31e0c3c28787195602d402c8635177210dc022801b008e271c1e485f90be60ef404180ef180e13fc08a817115120b6664380f31631020e21b87830f0a010c0158045003628b202cc043005610dc022801b19b61e143c189c7079217e41e18d6d02962a240988c031b2d01163c287830f0e32ac05a83c7078608e45dc8635030d010e3c287830f0e32ac05a83c70786011402180590106092c69f86330c6a319c5dc84370471092e3c487870c4207f621a87f08107011c02c8d49008602e202cc043008a020c02c843f086a05a602387850f060f242fc85f307860ef4175814b017214145fa8a8902d235d202cc0830086011402387850f061e1c65580b50bf217cc1e383c3077a0bac0c38bf50c6a2ee411c8231086e017402c8505151205a607a8c868107010c3c287830f0e32ac05a8c670c66020c0b48187808e38a46db87850f060f0c1de82d882d302d43c2878318ce12843c38cab0a9201141fc8633085a219445088eb0086011c3c4877907860ef431086570c220bac05c878d17e9020e3c2878318ce0f242fe83c70066039c51780c9010502666a48d3f0df63532044c06b0f0a1e0c2fe85f324aa11fc58c806f18e9015618f820e808706b40228043008e1e143c187871956271c05a8789079217f42fc85f3078e015451780e70026022463386330cc202640b4862124f902665ce81dc8113011c3c287830f0e32ac05a8437087e016c0b48bb90c6a38a202ac045008e1e143c18787195602d41e485f90be60ef402a8013011205d458c8099086e10fc2828169190e38a46ba8d1701ee18d40368bf5177206e45e440998f0a1e0c1de85f307920154009808902ea2c6405a80c700861e1c6558c6700c618cc1148830811300cc05a84a50552067c02283f90f0a1e0c3c38cab00d6036c3e487c51092232445188670fb2022463386330a9210b2044c033008a010c02387850f061e1c65580b50ef20f242fc85f30bd60ed421b843f0a0a321c2a2809902d235247148df90c6a13a45dc85e300ba2a240fe8321011204ea0b4c7850f061e1c65580470bf217cc2828c870132138c12a8df11bea1bec6fe81178c56455204ccd751ac22bf426f862b22aa35a202ac0450086011c3c28783138e0f242fc85f30786052c544805500d6005c0418c670132330c6ba80351772045421a85051ac2321c26f8cb51ad1045602387850f061e1c65583c707862bf4512823681331e143c1806b0106319c1e483c30bf2052c54480c7008a011c3c38cab016a17cc91e8b1901e6321c282843501321422041c7830f0a0f241e185f902962a240238787195602d401b811719c2095466140558f061e141e483c30bf2052c54481ad008a011c05a85f3077a05d40b48b1901e603c46438bf50a0a186402a806d00de2f2463a81b907be2ee41f4883680ab0f4c3c287830f0e32ac05a83c3076a32ec08b803518ce2ee41ef8dc70229011602180470f0a1e0c4e383c90bfa17e42f983c707860ef402280e7145e0154041814b02ea2a2458c816901e62e74643408380aa1e0c3c285fd078e0f2402280e7145e17e42f983c3077a052c0ba8a891632020c00d805102d333bc66180c91a4101563c28783079217ac1da805503262dca02ac7850f0648f458c806b0bfa0f1c1e4804501ce28bc3c38cab016a17e41e1814b1512015404183d3022e319c227861102d200d45dc8645013234846b2809d013e46a489c8d5c82d301143c187850bfa0f1c1e480e7145e48f458c80830bf202d43c38cab00d60f0c0a58a8907a6045c633844f0c2201543c48cbf1986027404f809917b2320c3468658822f153425282a9033e18cc01b80db085e1f24424886681071e0c3c283c9078617e40a58a89008e17f42f984490a0a319c643803701e6330a02ac0470f0a1e0c2fe85f90032005c22480b90816319a022c7850f061e1c65580b5079217f42fc85f3077a00cc02286310c6618d46338bb90092111c02e805b00aa2a24517819d06421534252808301b64a4c3e387c90f8a228442488c9108a228c3ec813b022e05c404cc0470f0a1e0c1e183bd163203cc0788c8717ea0f7c17581b90131045e3c287830bd60ed41e480ff032a2dcc3bc85f3077a33ac0ba8185030e2c641d581690bc5020e3c18785016a1e1c65580450c66319c31a8bb900b628bc02e8a890bfa17e43188447009200cc1e485f3077a01ac041811702ea2c6403680f1179206e45fa411780d602d425287850f061e1c6558a890a9a0c840ce80470ef204f43ed88a111961a7c92a8b190fe601bc5e48c7503720f7c5fa8c870d5a35d2041c06b016a1e0c3c28787195601143198c670c6a2ee402e8a890c620f1c1e1823100a2016602387850f061e1c6558a2515f9014602387850f060f242f983c3077a05d41758b1901e22fd2022c7850f061e1c65580450a2e011402480510886045c3c1878500b228bc0cf8033010622843e380db074e23344248817118e2324474878719561de41258bb900ba08a4544854d01721c1a1d3c0b50ef21a82125c06b0f0a1e0c2fe85f3078e0ef410781ad08fe099c63a80711791020e02280510886045c02480b50ef2232c3504059808a014422180490066011c3c287830f0e32ac1e485fd078e039402d805900d62ee4544831f033a1534041824b190e11cc5e480811632) (ReplayFast.packedGroup 6 0x1c042b586d517311f6e6a68d371a5e17e42f585070a6214e407781ab0f0e18743a98d3f0cc21c0402e82ed05961b0c3c886d717311c06305841f085234cc3808cbe8eb303bc0d58245059e09a4176875903b11f5e3c4878718ba326431c8baa836f07e40db47a18f7a1e823acc80d1076237c405889510ba34fc6a684030dc2107c3ac80988f931e243c38c910dae302a3e3c5f90be613fc1e483c3028e17ac2988e111c3a35e46cf8e3d09c614445b18c05020229fa3e2c7bd1c0a144c6c747bd8a1e14646c947938f121e4a284c7910f121e1c2848721171230ec31c8c228a131e243c387850a111e8670e85111b3d1e4e5d291a318a91e463c38783016a2e6c2b5863718c91cae39991d509891c963c38783016a325431a8ba880871c9439580428f1b22ac26247798f121e1c3bc8c1917f618d45fe47598eb234ca3bcc7890f0e2dfc5c0863316f11d4e313861d0c1617f42fc8447089e1c0600a80448d8718a430e860b078e0f0c1188237037e011235fcd371a9a1e243c385f90bd6349429c82ef0a32303460586a38c6a18cc02e46a1a2fa075a330c60b03f208046948cbf0cb3004c02245df96f618d460645dd973e2e843198b908ad71e1c3c18b9b176d15a63198ba68a9332343908c8e8a2f22bc3024509994a2ecc31c8c6089d7182c2fe85f9088e113c274c01f2349132e3c2808d17ee1c7c5fc44c98e5a1c9c02144998f0a01f4613871f1849121e2ba84739a3a11bc71d444d8356473a225c42d13f2028c505442d813e0284599441d98de31b43398bc288172cbc50d406982f202a400087930f79019e034800300cd0fd60cd80f3063a04f21f4c6bf0c190f9625c82bd01cd0e9e22585f708990b661b9875e8583129c2494255895e166c300424b8f021a82106c6c30b461d720c3c785065e1ae438a4175834605d20b8c12d024e0084196814a82d303bc269414986be1d5a067c0150c22450205cc5e50bd211ea05bc027017902262f191770315016e0cf806f0b2a05aa028c00123760552024c3210a9a178c71b8138808f15540a340458042300a021c3bd078617cc2fc83c90f061e144e38047008a01440248a890a0a016c0218c8702ea2c6407b8bf505d6004c60340498112010e0218051003e011402387850f06271c0248d75001e004c05c4089808a011c3c28783079217e42f983bd0a0a016c05b4051808a011c3c287830f0e32ac1e485fd0bf217cc1e383bd00b603a4517819f00a203fc9408a890642153404488e70fae04e428280b782ea0b62028c7830f0a17f41e383c900b603a4517819f008a1e1c65587790bf20f0c0a48a89064215345e286310112239c47287d70e0e0144633803719a2095409e40518f061e141e483c30bf20524544808911ce1f5c2fe83c700b603a45178045178a1e1c655854d0642067c3c484490c4202dc5dc8659006a184c028813c816f1e0c3c285fd078e0f2402d80e9145e01141e185f902922a245e28449008600ac3c38cab0ef2153419086310112239c4728707138e05a405b80ce82d300ac2fe83c7079203a42f583c3076a08bc143819101790456133823c816f011c3c287830f0e32ac0df9175016d02263c187850bfa0f1c1e4805b01d228bc02280b5033e010c04d87c30112021a02dc11500861e143c189c7079217cc1de8169003e003c02d88fa82d31e143c180470bf201142f98505190e045402189c7079217f41e1814b151248f458c805b01e6003c6b08cc3005611246b2842118cd04560228011002e05a2067c00f24aa2c6402dc045008e1e143c189c70bf217cc2828c87009203cc06740498f0a1e0c02385f9008a17cc2828c871aea358426f80ef1ad1011602280470f0a1e0c3c38cab079217f42fc85f3078e0f0c1de80150032006c0ba80e905d6052c58c8a2f17ea2a240788d7519861ab401b8c8707ca319a022c7850f06271c024800f0f061e141e483c30086009c2fc801f02922a240148045049618444e287890f0e0ed402d82ed0616187c32c8657083a07c420c8507022a05c402e8d87026233320b8cd8f0262335208acd5d1aca01768d881d680b71e0c3c283c90786010c01385f9003e0524544804504961e1c60f888b0f0e1e0c2fc85eb0a72187c378404980b6011402387850f061e1c65583c90bf20f0c0248d750886052c5448171190e1ab45fa82c101d61e9460f8d5502022dca02dc0450f0a1e0c1e485f907860124221814b151205c464380f3247a2c62024c0450c22011c3c28783138e17e42f9820d07e90116021809b0f0a1e0c3c38cab016a0f242fe85f90be60ef40228115190e15140c386330c6a319c5dc844f00b601740198049145e2a240cf84a501b20c843e288c90fb223fc09e41879ada1e0c3c28115190e011c71480450086271c2fe85f909c6061c70b801b03ba03bc007801f089d045602187850f06271c08a8171030e35b400d800f003e009c92b8cdb1b2e04c45444171808e17e42f9820c822b0114021809b008e1e143c187871956271c05a85fd0bf217cc319863518ce2ee422783df07ca012c02d8033009231d40078a2f093a067c06c87c91092228c27f84c90996325c6518589247d016623d83f0808b010c3c28783138e00ac022800f008a02d43c287830f0e32ac02c8c670c66011c4e385f90be603bc0c384ff03b9011600a801b0089))))) (q (q (q (ReplayFast.packedGroup 6 0x1e143af475d8f0a1d723adc7850eb50f960d383e4819f0f3406747bf8c5244e23dec3ab10821e9647388108f431d0c39f47938756178c90f88468f2320f41d547798756212442347538c4e123c01584168e4b037404946a3835645ea34ec90910411a3689f87fa8bbf06ac02e45dd848e090a2b4c28700520312045c08b001d1526143802903dd132e1e8860c8793010c3c487830bfa17ac3488693051e124a0ecd145080102b641d87be81331464202408d815a1e42021c04301de026430585f90be617ac30e86290c4a189c046853909a646342c04189879217f41e380e70022039204cc629013105c601191a4813302642a4861d031237543138dcd0d1a46340b84189a31a02642a486250312189c708861d1c561a340b8c569090a05c20c4c5490c4e187434681891c0e46347178099035609a426588a711e6216440381d9090a1e1c3c18c81080906262a4868d231a15a40b8862704d206222b5c6fb0dc106268c680990356062417681d9101a20ec45784850d4638520c4c5f3231a17ac2c0879101321e1c3bc86d7090a38542ba87f282e31e240b881890c7218d462641898f121e1c63e8637189d02b60c480ac8ad3010c07786270c4a182c2fc85f30bd61d4c29c858109a51526313884a8a1322fc46d41b5835206d2275c8bf11ed132e3e38e2483131b6c3bc40438c4e18a402141718f121e1c2ee408d8c160f1c1e18231046e004c8c340438c4a02348c68e411bc606ac70885f90bd614c43c387850c3a38ac26587a10ea606243c8884b04d205c41769137101a20ec45784eb0a121814021871d171218d462044eb9c5646347208e1d0c0e1e1c3c285f30bd608ec15f857f19ca1b242b987a5175a18cc5cb44cb811a18747158e110bf217ac29884cb09d61d4c0c480ac89d74634720809909d61a3424285f30bd615fc2b544eb9b3e026404d85eb07920ed40ca81791661132e2f5809901361e243c185fd04d220da0c4c60b078e0f0c1188659046d02b63c385690fe102368c686070996459c2fc85eb0a62026404d860b0f0a0f242fe85f3078e1874425808d01d61d4c0b884eb04860b3412f81c10372039402284ff03ba15fc34e81890f7a2d7c70a8e0d015a15d43a28a2a89d7181c1e383c304760afc0e781c9002608da0b8c0eb0132026c1e485f9059648e40b8408d909618748c684cb0bf217ac29883c3076a0c2c3e284eb04860b240dc808c89d71e243c285f30bd608ec2bf84eb1776302c6078c090ce615d471d44eb8bd617cc2bf87830f2613ac2ba8c8e899717e42f585310c0e1e1c3c285f3078e0f0c1da884b04d2187411884cb04860d2c2bf85df05da0c2c15f87530d9215243de8dcd1c0e38546d78e0d0aea07e437d8bac8a9302640c485691c0e1c946ea41898bd617cc2bf85490312314a2efc3c90132026c91c85eb078e0f0c30e82310bf214c42ef80eb024e495c09645df8f8a02642ef8dd51b2e0bbc7038725890a1afa2efc7870e4a1f242ef84eb8bd617cc2bf87870f261b5c2ba8c8a89970f1c1e183b510961874118868d0bf217ac29885f304764934046830b0ea615ec1e383c304621e1c26584eb0f7a37347038e151b5e1e442ba81f90daa2eb2275c4eb0ad238ba265c3c7078608c404c84cb0f7a37347038e151b5e15d441847bd902e143c71044cb89d6312c2428e14811b0b3c8e380eb0f7a02347178e210ae2132a3dec7930aea13ac3de86db016a381a3c9cde705de368a2b4c7870f26468c2b4484b8bd6026404d87890f0617f441bc4930d2d02663148098905b23cc42c84008fe31e4c62b863517291f7e0d48cde8133189c04c44cb8f121e1c60a8c130c6a2df205ac7870f0602d465086351761023626584c90f0a02342658721182d1f763c48785016a326c3908c32831315c47104099a31a026431281888fb738942348df48faf006c0e547c78cc618123d2c7890f0e1e1464d87d717e232643558e288d7f46cc89b456b8f0a1e0c63c8c7b0e3e31da2a4c7850f06316c629871f18b113ae3c287830a921324618871f185d06261e183b5031203ac18587a5238e17e42f5856b0a62181c3c487870f0a1e0c1478697048a120416186c90f8e13ac70a8dcd1c0a363c2b782ef0a263022275c7db0fba1e8435f4189851e15ac2f585f90a621e243c1861d0d2e13ac24081891c2a37343ef8e048313182c0c485eb0be615fc3ed882d102e1fc2418c1f9172d20b630581890f0e1afc6ea8dd10f2615cc64586351745205e3c3850f1c2e1e442ba86d50fe71f5c62f863717591fc66f18e1d0fbf06ac333856f22c91f768e08dd08fb7390471086c38ae2467a2b5c60b01de15ac36184d28eb3212c47887de8e0344ec42646c38be617ac2c0456b8a0e1e243c1828f0d2e12042b58e151b9a06ac333857522c915ae2b586670aea457a35fc40510b223cc45381ab0d47199c30246618cce15d4231456b9bce06ac8a340998c4a34dc3ed80991a9a34ec2878d2f035635443c487870f0617cc2f5861d1a7e15fc2b98c8f1912322c36b86a28a931e143c18549185902663ed8d2f035634dc30387870f0a0f241e183b50c3a34fc2b592390d7e0bb418582bf0cc21c0436481d70132203441d88b70c811afe07781ab079217e435f8171059515ae30e8d3f01de3534697878707860ed416782cd0eb20c2c36187530cc2) (ReplayFast.packedGroup 6 0x1832641c1a919051b7637d86dc991305e40544c87804a1052642c3c3001e01940898046990749641ed4c81804a003a63fd26d102d31f62b784c498f706ac3024c79806208ba63bc1b118eb1fec89d81d698e7450c0eb482d905a21aa636c4010f62217a635c02303d52e5620f8b9498cf4a2c2004b9588022e5442b4c65883e496a631cc6319b607e46664c6383ee08146ea4c6186521c5a1d4c19f1062208470c87ab01b20ea409e4c5f8b32160262ec01b07e5316e01881ee98b30e640c94c578aae153c2084c559a6234cc3004c53825e0192627cd971b2a0f2a625c51309812e8e2348ba2989313542b184d0988b057c03d87b522c1310e17781d6987f141c61dc4d5099d30e63098c318c3a1832617c4810d31309e0c880c498470da415583ca983f189c2094c1d8e821cec2ce8bb29837342468383ca983311a445f4c178df619025f2c4df0d6912c600d861917ca0aec1f984b11ab130562fa85ff0346069c23a80909827137c7e04c1188de11a47764c0f85c6284a606c55b028d202628488089803188c6004c0b88521002603c2ed03ad2dbe2898b6e980b143c2014c038956104a600c21703d52ff6909876c97f710ac4454bf990da11825fac32b046d2fce17382ca97e3236c43a4be58036186435282bb056e072a5ecc8bf1f712f5e8c888f085d30ba46344bc989da228a5e3c4c10832141c20a4bc5806200ac7a44bbd8c0e104a598c443166115e62948807082a12a420a84d3087a15e2450d161171e21b44504bbb89a2133c28e85789773122c5af4bb7a29e06c25dac1db0cbd2ece1b6876097631a1c32f4bad86521c525d5c48b0872104a5d4c0ef05992e9e20f83d8974711842b18ba2974b141c2014ba389a213541ee48fd85de44dc371826911f92e8610081d6914310644504b9f86661c525cbcb9709a12e76362861a8af315dc2bc8600973722e491a4b9989f2133c5cbc00507ed2e568ab83d8918f1304441887f10da455c22f88c707ad2e3e8c883d8971715c48b24b89a3da130a5c1d1bf08052e0627184c096ff183c3064b7d8ae223425b9c3f709aa130a5b8c03116212dbe177810c8f731ee442a4b63802a10dc9124b5f8862104a5abc621086a104a5a1c1f703612cc600a87c6962318845884b1985de44da58bc7f707552c4e8ad8462962310d420a47ed8fda100a57ec46509aa0fda57ac4691b7d2bb62a98714957b0f3455ac6110c192aa68ac845e9513106426a9224950f107c2014a7f8852100a53dc4190c7d299637d86b2945f22743024a2da3321302515c13102161f4c8d34a258e8619fa509c3430599282e174821318d1226e30c889a86e716ac1b981748ee71dcc34849c78d5e19fa471c8e324da1d524e2c629050626fe10881ea934b12148a349098842100a47fc50f0a264002479c4ab11e523f63b186989143228420948fb89be138c7d448f7a0d213847d948f385763562478c46909c20f72473c205036123960f881b091b7141c240841691b315c420984150902141c468c46323da21d2467c8871001232614981ea918f10642408412918b1a6c34a48bf89c2225203cc0c922c21ed403c48bba2b20f62459c3cd103922c646b86e0915f0f3c31391d0915b137c26048a7913e2442452c61900360fda451c46907b92286240845e913b221c260489b8036073a44cc78f227e100a44bd1ed08c12256260918b07b9224621b802500c1223622f915907ad222e23483d8910b03ac167487d8902118a43ac5710989219e242840490cb2f7441848638336486a02cc3cd00b101260ce804890c3066c8ee4803879a200a1fac54707e90f5600a83d48a7f005429f41498efa052242ec19b1bd5216619591fe90931e1c90247078efe1c1a382c77f0e0905ae0cd816a8ed71dec3b5476d8ef61db23b3c77b0ecd1da63bd876881ab067c06a47038efe1c0a0d8c1a9036106ce0d481b2835f06a40d740db833e036a06bc19f01ad04f60ce813c8273067409c413b833a04ea3aac77d0ea91d5e3be87568d3f1e0434f482b909220aa40fc849103d20ee450887c8fef22843fb4001907600023f4c83b0fd11f3e41d87ce8f7320ec3dc47b190761ec23f3c8950fcd1ede44a87b6904f2324413481b9192206a425c8e71121211e47388609067239c4194845917e23423f2c8bf0fc91f3645f87cc9087236445d47b591b21ed2420c8f311651ebe47987ae907b23c4467483791e222c2302c8ad0c09178e45185e2906322742f148219136178a40bc8990bc5204644b85e2875721141d5479d90860eaa000c79d000103660cf80d883af06ac0eb41d38356074a0eac1ab03a9062e0cc818a85831714160420d8f0a08322aec7870ab90b663c282d882d30f440b44047834a011a0eec01b03b9021e0cf8086901b06a49214807805e49123f9c55724591fc619592408f93005c8e947c7879a48223e2c78523f103a60d380e881c7069c07140e7834e039a1f9c3cd07e503960d380e482df068c0b7416d834605b20cac1a1032906460d0819087e30f341f843f7879a0fda267c3d1099d13361e884cc87df0f341f74415879e1052209c3cf082513461e884d089a70f44269414b834a052a0a2c1a50289051e0d281468ec31e143b047198f0e1c6238bc7870e2d1c563c387148e271e1c389418f8342063a0c9c1a103251dde3c187768ebf)) (q (ReplayFast.packedGroup 6 0x44392809106de48ca57dc0e9055e0902567c6e91759293e3398a4e9573154c38b4ab78a9e131c29a4aab8c3a2dfa546c36906c62ea429a4a6181da14ac26748498666212218dc31b0d561c0a527c2a30d3d28f62e683970dd61dda2b0c561066a052a502ca3d00de01cc5024a3d956e01c44f24a23857a03a24e3c5510abe04a2454c561028d190e6ac8643112b2dfc3b0485997fe04e2401ca4d16ee03cc555412b8c260722093c127001204aa3edc241071a090a3dfc59b0b4213423d3cdc30fa202a446d810c8087010c6114579808615e23c4c0431775095602182548f0f010c42c4785808648c2300c0430c010f2e02183ca8f0746441ed46a1867209122fec08d16d917e65f58a6101e62b3a2f9c14f15d517ae5e78bd10e3e2f322bdc017012d14fe35a84c30933221c469448787b6498c0d9447388f6006423a441d8b820e2491b440f89be2252204c5c107121e4a0c4c18907b90f2654f810114790f1e57d8b5d029a30921e1ca8d1656054459343bd81ba01821dac1a90f3506260d49258822f06ac35040b584020752056c4691176118202ec1ab0a320bbc02e40a796362dec0818a4e8087010c645408d986e0534587407d8a52134a021c043083a0f243df807d011a46340538de71c76000c00c81ab0cca121c4508e00811b023403e87890f06010c34884810f0a0f1c1e183bd076a1cec1218e3b1b8a091c33280ad194a38bc30884871c02117c43487f922ae22e40da89c707b902b603e8e3b0cca1e243c180430d261efc6f3808d078e0f0c1de83b51b8a09a466a40a7811a01f43c4878300861a4c3df82690bfa17cc1e383c3077a0ed420784750c2246346f38e3b1c5e37140fc86650899023620e85fd0be6023203ec41d0bfa17cc03e808da3fa005c12f840f048501f633387890f06010c3df83c90d2212043c3808d015a01f4001840918f2103c32f84991baa38946fa81ab15e901f63c4878300861a4c14780a703121074002808d016a0b3c03e82cc816b17cc1de823b198d01f61e4807d078e1efc1e1841d014e004411780ad0cce1c6c02185f30bd60ef417582bf0c1e492420a85290af602d47128df508d21e9a03ec3c70f7e0f0c20e80a7002208bc00280ad011a1c6c3c4878300860f2434887870f0a17e42f9853f080e197c30d87db0de2045c61e84fd0d9615d415f847300f91f6e3df85f90be617ac1e183b5061614d416586c50f771604268453f883a029c00287bf0792010c3c3878307860ef41da86ef082a0c2c924860f05d60b2a239c0b50fb5029e20e878300861e2438d8473011a103c05686670d260a3c2f983bd0aea01f49198091018e029c2fe85f90be617ac6a2846918a9029e3c4878300861a4c13486910902118c4358dc3014d02b6046841d0032103c3df83c70786184411886670f121e0c0218693051e0f241348691090212646ea8d3f1b6e06ac28b844d015a318c0538025018e14fa24cc71b0be617ac2c080b4881f10743c4878300861a4c11d923d012d023633387890f06010c349828f0f7e0f24134869109021e1c2fe85f3078e0f0c1da846508ea32ec308823109320024017840f0dde0c2c16783390f4e02346cf8d4d0aea46b23d3c7890f06010c3df8691090233446ea44998f7e0f1c1e185fd0be611d4308823119760f9c1f5871b083a0f243c4878300861a4c3c28473093208ec04280b50a7e200c7128db718c615d43a28bae8933182420e8043079210543c487830d261a4491e8c850f4e023a243cc931c7511ce30491c7001d01f63c2807d18de1c8424c441da31a17f42f9847b0bd61604239841d1c76199c2ba899b0f29107623985f30bd616042fe847b0cca121c3dd857508391eee23987ba890f121c30986170c3211cc2f985eb0b0217f423d87890f06010c34981bd04761eec05a8ccc8f771efc3c180430f121a442408cd11bcd121e23985f30bd616041de81750bfa11ec3c4878300861a4c1e383c3076a099c243841d0aea371468e824d051e2ae40c9814f165110763c487850839121e1de83c704ce11cc2f985eb0b0205d42fe847b0f121e0c02186931a2638ec2ba8bc315f601b414780e5144511ce3c180430f121a442408473090e1eec33384630c321844454846f1b7638943c4878300861a4c13487bf1bb233560fc844c91530ed41de83c3078e33dc0d488a899a306ac6df47bb878e0f0c1de83b50f7611bc68084690f7533363c28e251c5237d43a284690aea31ba663d2330129330e18181228e4b00443924cbf8ae2130a65dc5fd0be60f861f08474996f18240074cb5a43a2082659c4df07b532b601881ec9957214c1ed4c79878e0f0c0128c788c6f18dc0d84ca984d20902653c17704d20312652ce2f0c1e38fa3f0c17902b61f840864ca38a261e32650c023001d327e5a68b3d020a291264ec7510f2520b6242882d08bd326e26a83da87fb1b541fe4c998062105264bc25f002e072a64ac3fb0981324e2348e009923141c2624c8b99160f225cdcb9b0cfd323e012853e991b07e40ea4c4185a606ca61ec3c9022e17cc2f5857c8d7f120435f47dd83f206c48de81d489df0bb4264c2d1059502d63ee84ef099202d25c6c02504ad1f763c487870f0a1f74264871f187a310431a8b8c8fbb1e143ee8c8d0c6a2ebc3908b86991b1e1c3c28c9f0e4230d2645c3cf0086) (q (ReplayFast.packedGroup 6 0x38a40988e2a9c5f02746744e2b800600140d281a1003233c409182ed122a31cc6524e29802a006465c891500821ebc3c74e2580320ecc1e283c10776006c67b81d1000e00140018e25040a342c3118ab49c4300140018e209c4b33b40d28a531c4304c4652434386861cea6cdc4ad1b35387674a8ea5083e3a6270bc32b064607b270ac4ed1c2310ac37d83db18061902706c43f004a104a703c1791e5127564fb810113a9381615484a5049514ee190854d02764a4406c45378a76179c29b4e01813a0e140c54dfd864a0ab40ed82369bf306a46fbd14f036537d68e688d70dc504b6010812c9be303bc6fa82cf23de0e3c0c985251be137d60778395199a064c6f8c5c909a537ae2b984c29bcf07bc0f682cb059e0e34156832b0aaf0b941e542658aae153c20a426384c609941e54de3898237768c583da841b0db41064c0390a622d2352c6a5180635626ecc2ab07953756316860c9ba311bc2304309805a0c240f74dcd8a2213026e3c7cf10a936fe31181ec9b7716ac9194db78646010a6d7c619039925d612f824292470e742ea8192923f16743af48f38c5223ca48ec91f12aa253448e491f92ea247c051892292eb02744a68974842f096410b4da38486091412e825918030a141e5421784ba188c10b8613047630040f480030716073419183ca9a8b097c6a244ab89561a1c12082591ab1367e309883e9a8b35141204d9b855e02cc0724d978e421cb44dc43fb87f613126cac7450df627026c9c5c70e6e1dda4d9c39b072209124c4c9b30db226226c7c5d1072e1dda6c5c6911b0f1a646bfc2b11ab109562e182549af311ac1ec4d618b9e31624a6c0a1013e25326a2c28d0486325e00b825f192e35146b081ce9aeb180c2b88b8908c531fe63f87549acb000c12182410396073c6a883611ac935ce34382409ac30d846b04d6d8c4e1a52554c60308d62aa41ee4d69848609046b2c38d1ac30ab41e54d5d8b5205d26aac84d07b535460e7832b0395353600982250399352621583d89a8b097c00b8c970656073a69fc54f0a711fa63f48872975f00c45d74293805218a414981ee9a7725c44a5806d124d34de2d086009a6714bc0944d2f8062105a4dec25d04852676144836288fb0d84121447988fa17c423c496d92da26744b48673134125b64b686750ce225c24b6c96d0cee26f24e1c5530e3126c63d88854930f261c4d886db138534a6198812298b718bc62d4d2582620102690c6fb17761902468c56f11a1347632a82389a2f107c1ed4cdf850e00a43148cdf0105344e3118b7e86c709141b182409a1b09ec15b82409a130a241204d0586de090a680c3e5057a35643148d008f7b06a40d58035063a1ef41034d01843e31aa679c6290d3133be39b8a3c84ab154412a4ceba3da1312672c28903d533862468416868b0d141214cd18c5e00c46684cdf83d6336e120838b19ab0c946494cd183d60c94122838b197732ec1224ccd872a047c2e78194998f0a243148cc716f60e3c0ca8241005a07bc0f582fd1925331e2e985d50d31330e142823c99770904649c2b306c60f2a642c287005231e631481ea98c70a1c3148083048215241b1838f05660c941e54c3d89da0f6a5f5c6230cb924f63e7888892570964120492980522f4248ac5fb0bda069c0d081a3034a06a40d58915000a002407780eb1256356c6d38d830f9233ec0af8929126e04c408181791996250c69580610a66101c05f492b8bf60f040d381a103460eec2fa83c5076606940d48bff127a308c5f58d571a4e33240bc8061126e24ac0af80f319ee255c93b8090984735f448d8cc4927b2ffc0d381a3035224f46be8d531a461f2463c8cf0927b2ffc0d081a503522fac6ab8c631a4d246e0d381a50046308a48ac1a7034606ac61e87c9190a324c49e8ca5123632ec6658c8b002624540074cbb834e06946128c231989329667d8c2519e1246e0d381a30356032448d8c8b184a057c6a94c8b82be356a49ecc3d0346069c3e48c85192617ec0d085ff034a06ac6528d5b19f6360c6958c8b02be049405f80331252246c48a8037001e24f400d8407089132965ff8c251a45324e0d181a70f9206840d281ab17d6356c67d815f125224dc098817919152fae0d181a70f9206945ff8beb1847004c6114c8b834606ac6ad8d2b1996057c0098915229132160d381a1034606940d58c851ab633ec0af8929123624dc6458d83026205e4665801f1a55322e0058003004e011469580c9199532160d381a3005200b40118beb1a46354c6788cc518f3057c064891a97d7068c0d28beb19d232f468f8c6f82be04c44944beb8342068c0bc893717d632e40af8cc097d706840d2817912562fac0988cec987b06840d281a90356369c6ab8c3d005200b40118d271afa3324631c179026224aa61ecc3d035206ac6d381a1001e2ffc61289171a4e05e46be4c3d8352355c0d58da7078206840d183bb078a0ecc0d2800317fe349c6128d7d02f224dc495815f026233dc0088cc8984b06840d28cc29847085402f4bff834e06845e84beb834e06840bc80c912392f4614380bc924301b44904bcfa316130a5e1c51123392eee8df88b4975f18bc2094b7b851209125bbc5cf031d2cae31287710ddd23ce349869911e607aa594c38f0b920642593d13b227e100c36c81d696370b9c164472581ba) (ReplayFast.packedGroup 6 0x27440d189e507820eec1e283b3024a287c0818d7d198a362471781f1040a07dc6278beb1b0504ce0d381bf034a27440d189e5003a004400b8e25000a000c1e083bb078a0ecc6608cb11abe2f4c50a8593021e04cc50e85910a8e05ac0d381a513a2068c4f28197148e2dd418e820306ae04e442cc7ab03c505ae1cf83a110b205aa2c9c1a7034227cc0d189e5030b053c510413380060f0400e83bb07660f1400b8bd3002233040df8e251abe294c0fb91fb0406069c0d089f3034a27440998005142a32c40d189e5032e043c50e859116ea0d5c0b585930756061452c4a15834e06844f981a513a2049450f81031aa506fe00e8011037e330450a803507760f0400b83c507662f4c7128a471abd29665e88d1e94a70eec1e083c507662f4c523c915034e068c3c58b8f0ff2119459b81b0942b00740df8e251abe06940d18a390342291c0a68a670006285448a81a7047602542328b8e942b06940d08a47034e02f452c809d1a3d177e1af8754837f007471281bf034a068452381a314722adc0018005002e00440d281a1148e068c51c800714e2177c0d281a3147224545648a1501ee1e0a50ac3c107760f140d28a5b05d60afc50a8d7d198a294c1178d130471294e1e083bb078a0ecc0d28a53040a07dc6278dbf1b0528560d28a630342291c48a810714de1e2c3d687f915a607c45ba8cc916f2369c10082ef1b6a28546e04b79958607b25bac9150f161fe40d381a3171e06d42328b37848e0252569c04103663322561c5fb0bda18b431785388bbf24546678dab0bbe2b0c5648d890f161eb402081f103ee08146e48df30c4607b41768a2b0a0e10546f48519060a37ea564c1a5034628e40d081250246043c53680f7057e296a561c1a50342291c0d18a39156f053453345df834a068452381a314e228e20dfc01d0022005c7128005000606840d281bf199e04c401a8d89024a048c1768c250a0e333c0988d890bf60f040d185f5078a372411785df155e37a4079852909fa2e4a50ac3c10776187c16582eb0c1e1c2432e41bf8006001400e8017002206fc48a81a7034600043c58b8f10aa1fe423283db012a03d412381b4942332943c541bf8782069c0d081a3078a06946648131006a35f409181bf152e2abc11781db017a275456141bf834a068466481311afa048c01a83c1034e0f1407881bf16ea2cdc11781db017a2f2c4eac09d1a4d06fe0d281a102460f041e28c25057e08bc5c2814d163d007671283c1034e06840d183bb078a0ecc67f801d13aa27cc54b8ab7163e33b40788e2f166e06fc67b49d5803a389467f89150782069c0d183bb078a0ecc67689d5029a27945648ab71972004c6fb878a93ab33b400e81a703462b4c4f28a1513aa03c450882bf14192b4e676801d1c4a33fc1e083bb078a0ecc6558ab71aaa33ec5bc8ad315920bb465c81d3002620146fbcca519ed355600e8ab719da389467f83c1034e0eec1e283b3034a355465c891b00ce33dc7178e2903b62b4a6aac1d119da388400e4ca5a2ae1fe41ed80f503652ade0d381a503e200d40338cb8803b06940d18a3916f227540d28a63034e27440d08a47195629640f28e3b03a2001400185ed184a32941828d191aaa2adc00e4d55834a29bc20a85191a0500760d381a516f2275453189d10342291c6558a5903b6019c7128cff14da33b427680f71c7a00724eacb79000a000c2fd85ed034e06840d282ed024633c46aa81f100ce07b465c862d0c5e346429c8d030a32275401a8a6e9aab000c00281a503420bb40918cf11c562de47128cff1bee08540df8cb919da04c40208a5b0f5e03dc6aa4df7800600140d281a105da048c6788e2519fe24541e083bb078a0ecc67b8ced1c5e291c71d810714de043c53680f71bed38be07980f1090d38ae0d081a5163e04045294b7996f233b2655c003034e06847174b79834e06946558067197233ec7128cff0bf60f042fa83b3003a38cc5bc8e3714a6080468586131c7e0c2c30f865d0e1238aa71fce371c7632ac0d381a500ce389400e8cff000a000c0d08125021e29b427680f71c7b34541738a5a821f17ec2fa810e9c7706940d08a4714e3053c5384e379956069c0d28067197233ec712801d1c66001400185fb034217d407980f1026233c409285071c6e00d45c985df09fa14a46814e378bf6069c2fa8a1d141a0b9c2824b79834e06945bc8a63006a2842719ce2519fe001400185fb034217d40d282ed024633c409882cb05ce38ae2828d1509da29b2655ccfb000e001400183c103420eec1e281a519da32ac176812319e20bbc68c82cb037e08c443b82ea995707c400181a70342069465589d1148e38ac717c269013a02f46744e2b9c4a33fc1e083bb078a0ecc7158cb9002633dc0e9880b100a214c3fc83db01ee06ca715c041248e074a655c1f11c4a33fc00280030bf60f040d083bb0bea0f141d981a501e603c42438cf7002606fc65c8be1026213f467881250a0e14a42ef8d02959300cc7128cff0782069c0d183c5034a279451c8035155e38a41348ad305da076c1178cfb037e074c6768ac9101603d46554ad3834a068c51c81a1152e0014001812315a604046784e298346068454b81a713ca000c05e8e2f1585389600a801919720ecc1e283c10776006c67b8e2903e207dc7128cfa9c53005400c8cb919da)))) (q (q (ReplayFast.packedGroup 6 0x35417ac73f0eed03563a181a103462a8429e80d1034a1b9c3728ad9024e040439f8da081a317b40d081a3077617d41d981a50e361d7c06a87770c4a0bd437386e5024e034419d853d07fa0534046894716122b6408383a887fb06840d281270bea0eec38d875f12ba2db45a08b67020a0ea66cc87450592367435d860c867706840d281270bea0eec38d875f034e065c0d185ff078a2d3c50b8c3715ca29a46168bf70efa165c1af81070a8216ec18983811b321d146ce87091ab230cc15484a50f25034638d85ed07661ddc36985f507761d7c0d08197034a159c2b9856d06760e942f9877d01a2053c1d48c9f169a1504410884b0a3503463be81a1034a049c0d3819703462a544f18ad115c6040418983810a82146c6cc8893111e1d3493087911022034409d433b8342068c1fe42f581aa17d41dd871b0ebe06840d182f506760ff60a981510e4e2a9a19dc71b0bda0ecc3bb86d3034e068c328833b07fa0ea40a789e3094a126c573868315bd0ff61d2854d064217d41dd871b0ebe17cc3be856d0ace069c0cb81a30bfe0f141fe889f0c6223ac6ac87030e921e4c2fe814f13c60aa457345fd834e06844f882a916a10cee2fa83bb0e361d7c2f983a50bda0ecc3bb86d30bfa0cea328c1a103462d4c0a78ae88be706840d185f28bfb069c0d183a9029e0e144f18ac1094a1a1457343a9834e06844f884a509362d443418b48874b06840d181a5146e053c522433b87460e841d2856d0ace06840cb81a30bfe0f142a683fd113e18c447588cb1ab21c0c3a2869f16a2053c57342f58e3617b41d980d50eee1b4c2fa83bb0ebe069c0d081970bfe0f140d282f51ab2194419d8b4f142e30dc5348c3518661df41af83210a9a0aa425283a90c9a49843bc817f02f60cf6043815f02710cee0d381a1032e0cec19e853d029a2dac5b689f90bfa2da2328c1a7032e068c0d28ae5161e2c344f58a3f16160cec19e85fd8efa0c842a682a9094a1de41d4c8ed119a1c0c3a2869e85eb1c6c2f683b301aa1ddc36985f507761d7c0d081a30c620ea419d833d0bfa0bd4586814d16d50bd629e86d3034e065c0d1877f0642153438288e111d223b49388bdd0ef219441fe871f029a16fc2dd817d13d62c0458482f505361a3c3758abe8e3f069c0d089f91c0a0a6c5b48685166519460d381a10ca205344fc8e0509362da43418b608ca3069c0d189eb1c0a126c5858683160117f62fa83bb0e361d7c0d081a30bd6251c58787470e9621dc71845eb829a165c5b6453d8342068c0d28a4b029a28fa1fec77f0642153465a87048753069c0d08197034606945a78a17186e2b945348c350efa165c190854d0e0a23a44758bdd1c0a30cc3418c290b7e126c44f40d58bea0eec38d875f034e06840cb81a30bfe0f140d2849f0ef617f438f8b4f142e30dc5728a690b82165c1fe82a9054a0a6c6198b870bd6356432886530d0e30d46108c290a9a00dc251809f10620ea470c815f01a90ff60d18ae50bea0eec38d875f186e165c1af81a1169e17041c481a514d2069c50b877b032e17fc1e2853d07561de448988ed23be1b4c71d8c331ab218c41fe8c350c9e3084251854b0f250ff60d18ae50bea0eec38d875f186e165c38e81a1169e17040d28a69034e285c3bd8915032e1b542a68c2d113e1c1c251849b0e8a30841fe8c29080e382271dc1970ef223340d28a69034e285c2fd83c1094a38143c986310a9a1c5c61a453d83422d3c2e08389034a29a40d38a170ef617ec1e08197063a0c4c1908319170e2fdc61a8bdf162e30cc2528e3b0e2e321c36986e91856477c616853d114d38ee318865504963084465854b113d2c5e2ff83c50ca23562396c0d91c321e72390c10106262c5c0c545fd8342068c39687210bf91c7e0d081a30e3e17ce2f98b549c6f069c0d183bb078a099c00c80909c670a0c1e54e2f86460c2a715c50f170138a662a885f0801167e2cf92329c0f002420984170832141c6f148fb9c0e3e4a47bc8fb11ed389607585d303220eb41d78395071e0bac1644e219bee3ecc84690691bf713846ba8bd69bef15c447d8d751be71e5c2614dc18682090a6dfc7e302ad1fb620f87ec82970cb42ad814a8a8b151435487029aab167c0ba4cd5823e32ae2e78190990f0cbc35e871898d30ad40744c55835600025f5c4150952105a5e9c1a9101a0b4c302866d8cda1ad25e8cc7d0ae6482a5e5c75d06ce0b8c5d44b9b90821fea5c9c437190d2e162ea877685170b9c367427d851609f41e54b798716073c66a8c6896eb0f6422a8400966f138426141dd879a0772569c01122912b2630f8abc956f1cec345860c94e30bec17082c894df00ac05f4a678c4210d4308865a94c700140484a5ba35e220252cc1b514a746f489b4a478a0e4672510c1a7034224a250fc771249d28761738c688d4309a43504a1580ce01840098230941b17d42ff85ed0bf63154035801108a232f4215801c93a3141c09248198246049c01785308d8b009c05f45938bf6069c2ff81a500be019c00a844684071d1416985f8837f0a3c05e418583420694076881882d70a3c12241338e8a2e6a087c3c1078a08e40118230803b17ec0d381a1034617d40d28003000a389400e8017002206fc4f289d113e604cc07980f1143a283428286bd0d8a05ac087818482d7069c0d089f3034a) (ReplayFast.packedGroup 6 0x2e1a09cc17d094a0aa43c983ab02c6059c0299265010e05e409c417d855205f2024c2a90a9a0c841af804902fb060c0c0817d0756014c932833c80930d7c2cb84a50552153419087930bc605fc0bd864d010e057c024418783be03544c781a514d2068c57281a7142e06845a780d10bf60f040cb83bb0bea13c40c3831d06260c645c38bf717be2c5c27d8c33093e12942e081e30ec21c54424808d0da630842cb854b0839078e0d28a6903462b940d08b4f032e1a9c35e86b9185602342c8854718fd077e06a898f03422d3c0d183bb0bfe17d41e287810ef61df4619849f011a35643408894830f035429e84f1030e069453481a315ca069c50b81a1169e03442fd83c1032e0eec2fa83c507562d640f1805324ca0e8493687a5184210b45c3803507ea30ac0ef87610e320234318864f0b2e05241078c33035a129433980db177e01ac133442d81aa14f42788187034e285c0688b17085a1294619453d931e06845a781a307120e0424f84fb17ed13c60d180d515ca06845a783bb0bea0d5c1af8bdf0a8a0232216c1a514d2068c57281a7142e06845a785fb032e0eac5ac926524da0e84610884903be30ac2c8854701e61e4c0be813887434994029854b078d077e35386b7011a165c3aa4187834e285c15282a9170e2c5c61940d581a2069c0d08197034614f406a814d06a225744fc81870bae17842ed85470a82152c2a68b6516ce2d6c5b581df067e127c1d0842d0ef20a941548b2308862da2216c5fb03420c7418c8b2316761af442443a18bf60f040d08913120a1dac36987150d4e1adc278433f8bf60f0437282dd8e2e09d6555871483bf06844ae81a306ee0df45a084fb093d061e0d080d5029a069c4fc895d06a214f406883c1032e068c1dd8187164600d4152831d03be127c19f8b690f02129413a8377168213ec5b5863505ba4a4c06d80f10f862cec90e87a50e0e01543538ada85bb0c7415280350342068c1dd83c500d601b40af83c3027a099c3ec81ad1026015213ac31d054a00d41d5827500a60b7219fc1a7034227e40cb86830d0a2d840618b33093610b41bc8caf0e59077e29e831d034e06840a689f9054a00d41a881970ef60df413a87790756057c489805301b617643b64187834203540a681a713f2257429e80d1032e068c1dd85f503be0cfc1d0831306420c645a08b6b16762c5c5b484a509f6127c0c386d30dd22d9c2dc876b1222227c2f585458d721d820c3c1a1029a069c4fc83510bf60f040c38717175a17ac5b686310d4e1d544808bdd1c0913ee2fd83c10dce1c5c5558bac867f03540a681a112ba03440d1833f06f20ddc1be8b331682127c3428b6907fa2db427d82f58bda0ecc17a44fb922a1dc471c86690ce21e521fec3bb0bea1d8455583fc867f03540a681df034e06844fc80d1032e068c1dd85f5067e0a6c1548b3316d2110c343868516b62d8424f8741094616f43af876d0bd6229a278c75516d90cfe06a814d032e077c1a8879110720cfa02dc0f300b62e3c278433f81aa0d44068833e888717fc1e286531ab10f1e01b84a3075304f416ec15f01b5077e0d087810efe2da458b8b6a81ab14f41e081a70342065c0d183bb0bea0f1455089eb06f6035458787610d4e077c35c86b715962c0c1a6831901ea151c658827515622c5c58582a903c61eac417813d05ba00cc01b81ad1a3a2bca13ac035054a216409e41df8bea0eec0d180d5161e1d8435381a115420dec0d389eb128e14f42ff83c5161a0c842a683a91ab22c2c15484a5078e09d41a7834d15762b2c360860d03be2ac401a86350e0e23a41738e1904ce01ac06d41df87820f140dc823103be091213ac1a3034e27ac25282a90a9a0c843bf86a703422a840cb87790f220eac476869d00a61c1c319863515e62ac42218275013a027c562868f160109d60d081a31542251c0cb872104ea2b641fe8ac48887068c0d389eb03422a842fd85ff0b7e16ec0c08b01161203642038033089d0ff61e083c50d16076c8e88230878f068c06a8b0f0bea0eec3a0875e8753068c2fa83bb0ec2251c55540d58342068c550837b0a7a0d4c06a8b0d064215343d0877d0346069c4f581a1154203442f681970bfe0f141d98e3907521ddc24f85c1078e18c46ac8b0b05522ff21e3c1a103462a842e0877d034e27ac0cb83c716160aa425287790f2623b43a78706878f06840d18aa10b821df40d389eb032e1db44868911122648743bc870705361d3c562889f0d0e126c58043a98efa068c0d389eb01a206840cb86d3075218c438288e111da241c3bc829b05522b1458586850ed2127a1d4c6d301a238e43be81a3034e27ac2fd81a1032e17fc2fa83c51ab238b458582a90c6619c43bc8af3078e244c47687690e06151424f86a716060f7c27d80ef059e1bac0b440d586a61df43a181a103462a841bd81a713d614f406885fb0782065c2ff83c501aa1cf424f83a91ab21c5c38c8b0b0da61a9c15487691216244c93687790eaa0c642c78acb0d7a2c0a1d4c0d11c72068c0d389eb03422a841d48b0b0ce219cc1e38abb07fa339c01b803515e6195455843fd834e17fc2fa81a507fa146c32a84432386017a28dc1a707760f140d2806700c208a44c543fd803e00846a781791b410ea60d181a713d6069458b864f15620cee033803519cd03563a185ed0766)) (q (ReplayFast.packedGroup 6 0x684024815302a2068c49c85ff078a35640b28aa706a61df40d389db034a28c406881970bb2126c2518a9b152e1a0c343808d093e2a3c552837d05360c845fe405b809203440d381a1032e068c1dd85ff0bea0f141d2808912a22a544f8813900b6194419080d30bb2129424d84a316a22d245a286830d0e190c24f8b2d0be60e1c14d835f17f9034e02483a500b619442a68321027206840d18089152a16340d389f101a2065c069849f0b66227c2f189110c9a49840b3876d07460f1c0c08b45006a110c58e416780920e9402d86510a9a065c0d081a301122a542c6813901a6127c2d9889f1196240c48881a713e203441dd85f516a238143a0876d0ece1d7c1cf86fb0eaa17ca069c13900920e9402d86510a9a06840d18089152a16340cb81670bc64984326889f11d60c840d389f112a217fc1e280d31692077c6ac86850c62059459687070be60a6c05086a9078e035c5a5817d1689077e0d08089027201241d2805b0ca215340d18a950b1a065c0b3889f119624545a885fd0d3e061e332879a81a704e402483a500b619442a681a10346022454a858d032e059c2f192610c9a227c4658321034e27c44a885fb078217fc1e286830d122d442fe80d304960f1c31a8b45163a0604019823908a2060e30c860c8303498432683a882cf01240d080890b622d24347824481ab1dc42fd85ed077617d4298853901da1cfc0bd84d081a718c404485fd03422d4402483a500b619442a6832103462a542c681a713e22544068861d02ca38142f988cb11860d7c029926d02ce052435386a90d5619c43398b4b166a2d1c06a83c280b704e40d0808912a201240d180d30302016c2d785b3169a0cfc24f4139834202244a883bb0bfe17d41e287810efa2d445aa81391ab106060d0808903462a544a88049074a17ec1e085470a82152c5a58b4d168a0cfc24f808d0bfa05f40c087170e32321c37486b7166a2cf42f9835901e20c641c18860830302342fe81a116a2034c0d389f10c62195458e803501b6014c465824a82fb06840d389f103462a542ff85f500d601bc3d18b46811b17fc1e2808c81a706840d389f10bfe0f1425284a316a22d14046c64f1ab1016e02481a10346022454a858d034e27c41d281970bfe0f1444f88170bc6240c40a91db242e1934930805b16a2356458b864f163a2d14152831d078d016e02481a10346022454a858d034e27c41d280d10bf60f041dd85ff0bea1a6c154805b0d4e1d8438c87150be618c430f81490ce219cc5a383c3011a2d2c06a8b350632034c1e3806b0f462d1206ac1a1034e27c41e083bb01aa01ac06d803505d606e458e40d5877617fc2fa83c504ce11fc30981b907be196a046c1a1034e27c40d18a9507760f1407986af10ba2cd40358267035a06e458e8035063a083a02dc1a1034e27c40d18a95122a0eec2fa85df16aa1d8435b86b916962cd418c8357078e016a044c1a7034601240a789e301aa2b9c25282a90342022424f877b011a16d41d280d10bf60f040cb83bb0bea1db4487891117ba092c31887410ebe17cc2c5889f0a9a194438c86a7121649b448881970346162c3aa889f06b2151c56386bd15c103560d081a30112127c3bd808d034e01240a789e3127616d41d280d10bfe0f140d28d590c6205943b685f30e7a243448889130b1638e490e80d50ca22c5c327833b155903560d381a313c6065c190854d0e0e227c3a8849b0ef22b7c14d86871581022604681a7034601240a789e3127616d406885fb078206840cb85ff078a02245738d590d0a1a04341816515822b7c061817d0be60a6c04e849b1a86353c3be87711556352c38a8d470ca21bf437f8c9c811302340d18049029e24ec1d280d10bf60f040d081a50112035432884fb067e2b4409381011b421dc416e40d5834e068c0a789e31582027425282a90f0216d41d28915032e153406a889f102220a44658e0b04ee092c7008635020231ca06ac1a3127617ec0d381a1077617fc2fa858b0b0e15945758ae10ec205940be86270d12030c69e8d390c6613e42238adc8113023402481a70346053c4f184a50f0224ec2da83a5032e1a2c3478adf013e05f406a865109f60cfc5688ae30202150404440d58a9a03520bec1a312760eec2fa858b0b0e2bac570817b87d21d8206ac1a70346278c25282a90f0217ec0cb85ff113e20442f188cb10f61934125848901b218c431983f90066113c56e408d834e068c024814f13c624ec1d280d1122a06841d1838902fe05ec1c28381093e2b04568868509f62b9c32884a50a7600d43cc8aad10160ff40ed81d31bca1dc417a40498342068c06a8b4f009230cc0468389070a127c3428bcc811b068c06a8ae503422d3c4c785ff078a01246198d5902ca02341af8597034a29a40c38c350a9a0c840ef81a7142e03440cb817d093e17043b689111226227c3bc849b053630a43438bcc82fb069c50b81a1169e065c3428683179a30a414d85bf09361e4a0b3c8e30e0d05961dd85f502732aac3b04049834a03545348187186a153419081df131e068c57281a7142e06845a783c1032e0eec2fa83c505521294024808d0ec2059c09c835706b605840b28bdf177e4a4c3608033006a2e1c0dc87f1240208e20b3c98f034a29a40d38a1703422d3c0bf817b070a0e0429d8bcd17ee2aac01980351bfa) (q (ReplayFast.packedGroup 6 0x162c2fe86330b5e19ac23488a30e8a213c42188f50cfe091c12183390aea1cc2327c1a90bfa464445185eb1f19140e297802f0829140628185ef0a01164616987f9107a203433b8be487f73d243278f5283030fec0c08f7f1a8e162c2c8418187f60604328466f985e10122c7c66508d206220c0c58b030213b468f858e8cdb199479a458f8b6a0b2c2c782cc8303162c33681810c6519b60c484690cd73df46a185908cb719542c683dd10aa21448c788450cda06d22c6c66f0cd606d42c686b48cab06a48b78517031221148c786b50cee06d20c0c345030119467a4864f9ea206ac332860510a6177c451464598aa145a321cf491ea206ac22d43fb87f617f61a2858b030117ce22b8df28b1b21143ff41818ee20d2c2c681810e7516368f0834b051a1634164445b8cca11a492943fb8be63d847c881ab0ade199c1fd84691f110fee302887110a645bc8c0845b07f60f622f9c5f309be18cc0f081a90c0a214c1ed916f230232542fe46338cce19947c645fd835218140c491bf080a14442348f408be7137c7a48f57035617ae2b78667230517860fc841f090d177e2768f288bb713b479545d9884207dc243434584c20d122ebc48104d21a6224cc4990d6516fe2768f308b6b03bc79884ed1efd16ce27682d322de145c0c487cd231e11942d8c0fd101a05743f545af9f06353c2c8459789be138479b459181de2ea4165858f868e0d042c6c2fb0795162e12d858784fe0902204c77b08110cf6016833c8b0b067c3de408981122eca2c1c66515e915e631085788adb006450645678c2e2de22b2c38d192d151e0d487988677129c19d40ab855202aa2a2cc63190914f66348afa8a77334462d44fb84f624aa278c4b91a010ef600883bc895b18545cc428b8052232211ac617051508ce11a83bf046501f6076807c8953337c149449f81d6309223fc1a1198d110e1448cf2885f189c5d543d5804a0f520a4c5970291078607581e0872b0e5466a442d8ab2321a0c2c02f030910763178d2e87ff1884706439d873a2e121fec62f19310fd62a98ace87d312e451143df81de133a1e3c33511510f0e1c88d928757186462e42d98b560b621d4cb270c810e9626f8c050a1e28b21d1c5630a0e134a1d0c42b07b50e7e0d5841f03ae202c89d91bf10a64734200845507ad08460f681ef04260844600438186820b8c164437d8662051a1bcc4ad01c90d7e1b8834d8b461d7a19fc3cf0c5e183219ec303067a385c06a433d860603ac06a82cf06c20baa19dc5f10bee12a41f983f10c2a13fa18dc34104f9035607582ca8157129406b80ab01a90bd62c285e50b050b76271918284ef18a4016820f850607ba0f1c5190805078618382ca83bf16743ae4181877617d43b0417d87820f1432281e1046d05ee14780c282cf45cc0b2c7cb0f15054e0d081a500060014092406f834e068c503806f157505463b88740827b187455e4139834e06845b08a27013a2f52099c52709a50356154869e81a717fc2fa83cd08e90346224801c80b70a24635405599d61182025c663026501262fd83c1034e06840cb81a3077617d40d280d10092016c0a981511462276c02a8aa30f020aa4252804b01a6127c3a0837d0ebe1db4553890b121e241c2c5835324da2f7440887550496153435386310e322a92069c04b0346012402d8153034e06840a889db00aa2a8c25287811272065c1dd85f501a6035409c8e051196059444f41398092016c0a9815101a6012c0d181a70342276c02a8aa3094a0aa43c081a5146203442fd83c1032e0eec2fa83c50c6204e436987710ebe38e4553858b06a619cc40b8821113e0f0c936921d0eaa1a9c38c8aa5064218d418d83ab15162a441bb81b915260c1411841398c62035406981a3034224e40d28a310bf60f041dd85f50e2e2a941908633152e04e409e81658b16161c553817b153904f606a80d30346069c0d089db094a0aa43c08939034a28c448a8197077617d441088310f5638645ee813d01b61a7c8b087b502ca2a9c3b0808907d22a4407a8a9c82cb293c338807a8273068c0d381a113b612943c089150bf6065c1dd85ff0bea00cc228879911661d84553858b06a6181440b866924da1d5a06ac1a3034e06844ed89150bf60f0430e86270c52189434586890e2e2a3c0618a9b154a02846a58d351a7a34ac3198635164e1e3a069c1a3034224e40d28a310a82153454f833f1549012e0d1804900b605440a981a10b622a6c2d9849f12720eec2fa868900960d4c1a68aa715221d84044c6c10c19012e02d804902a605440d081a30b66127c2d88a9b0d1e2a3c1bc8689034a28c449c85af153e0cfc5528321034e276c02a8aa3094a0aa406885fb032e17fc8ec86310c6618d454b8a8b080e113c06a804b147a384c0f783ff2356379202ac04900b605440a981a1034601542d985b1093e1a0c54d40558092016c0a9815101a602240d081a3127217fc1e28d5902ca2a9c1a9858b0efa18c40d389db034a28c40688197113e20844818815108e1d5402a8a97006e10bc1e98139154a2c5c033873f19cd04e635381a1034617ec2fa86a90a0a2a7202ac6a70342068c49c85ff078a35640b28aa70c62069c4ed81a514620f041dd808d08862a9454586ab006a0a9402a8adb1521034e0d081a5034628c42a5854d152e0234552408980b6) (ReplayFast.packedGroup 6 0x12fa0c0c1810c1e06a4396866d1ee62f5c797472d90221384793466d8352224c288872d0fda138433648939e662f5c7c2477981de03ac6938f4f1e9a3ca479e85710ef23d2c30a8f531ea2138c3329183035616d47a4488f89c221ee20f887787b6218694587a090bb107c3fc9157106e06c45d388478cea18fa3d0c511080516d60048607051216d43a4c2f703dd1d1e14683ca8e630b4c4014727868e0f2a346c2611b811a262f285ef0a65193e04780930b5248ca322c3cb245217ec29946438b8a317a2efc03107fe087c63581ed07ea211a2edc3db0982106428383fc815702ac31f45d78c122e3223ec4691ef906d61a382cf072609120c0c18108fa06d22cbc469171d121e2158205090d13960d181a7011d11f61e9861b0c0e267414482eb043a0bdc0f4445b89a2134c2a7850488370c140f444098d0a197a12dc36908f906d60c0825b08b6175c07785db035606d432292350c0a3e248ab8871174506d60da85da868b1a3420141b581de177c1a281b483e7066420441b589ce139427681ab09aa13442b184cf0a0e0b44319923522de145c30287f909d646d48df81b50366100c12381f303ea106c20286330b2d17663a287308b7b06d433f88430ff9165e1218241067209a489b8f3b0e661cc43a2877b0b7a0e0c3a48d410f25116e22d87271e99116e12d81810c860b4422d86890bb2196c72885970c660d161a282eb069616ce19191528b2f196c0d480110b663cd212dc5bf04b5163e1c9804284b70604321874705a21c9c34485d90b1e18247288011076a01143d0864e830306042cb825a8e3f11a42108b8e8c97199423485ae867b090c325833d08ea025a325c243067a025c259808e8b6b0024303899d0512162c0f7824507160f2a2cbc5bf0b2e1c7c2da864a87f70e2c1fd47a38c0e21721fdc38d18b50cf61b2923284b70cf41fd818101de2ea416582f70f460bfc48a825a90bb147413284ce90b314642b542fd805a0bf469481ec909717942f38504909317c42fb85048e731dc439c4839804607b2418c5c9031d0cf60c0833d07f51cf6267883109a50cf619e83d301de2ea416582f710720e2c2fd825a867b0cf42fd80ef0c972ea416582f70716096a19ec3d30c0e0cf42c6873d0c95211e2038bb08f470f4c30d8607067a0f4c3f587a310730f7c0b488318b3214123d1c0ef0c1200c4007801105960bb45d4838b05ee096c2fa85ff0f451fae28e843d07f91e8e28385210a3a18046918cbd1456347a325c0ef02d213442a785050bca14e212dc3411c66096a2c8c4930b8a172c0b4425b8682090412d83ca8b1b03bc3d143fb8302192c3f585911efe3cc42c683fa9043211435945918c96116c32583d30a0216423dec2890a7516461e9861b0c0e0cf4408860710420b4c2c8885510a21f3c8c080fb098204c428385130f7a10fc72a459185a600c41ee83db08320ff428384c110fe1f2c2c880fb0022087c62948219e6a204e4518851230232fa2c8c7cb05a603ec2c881311ca11fae0c0864b10261d1a2c6c2d31efa16341ee8855231e1faa40bcbcf07b5204e0c0864b0e4e181c396833d1023163c7a0472d8a221cb2404c28923c11fae40682471a111f662b884608f87181c37a86f10aaa173429947bd860a0b245ed91ef020e2ce23d0cf730a223d02325c7a11e9e181c3de833d0c951ef61e9861a8f470c14165464b9e7a3ca47a88469117e141c289864b1ea91e867a78f4d0c0e3ca43bc833d1e791de628888bf08d23d42325c60707fa192c18286f48edb06a428b918f0ed9177e2ef8f528edb07dc5a1869b08991dae07782ca8ed30ce45d4476788420f6a32ac50f145d0fee16986551ef906061fd81810352061c7c4418187f60604276866d07691d460fc87208e970004444887483030fec0c087270e9606a43a885170e0618ca3a8c1a900011d2e3a5868908b6141c2c787508eab15c459b475187a6181c30d843f1ca23cd43a7c1f70e9b0b4c6fc474b8e5a1d1e2c78f7c8e5b06a43278a2e8e4f163c7b9472185de075c404856a8313181c0c4471f9a8e13b468f45bf8b7e165c7bf45bf89be16fa2ebcf7509da3cba0c4c43d0c8e18042e3869083030fec0d48181031213542ed85970e3e175c7bf86450e5a1c9a322c6651f11175e26a84ed0e4213b40d48f310cda13b430285d7237e100c2108f270c8a392a39ec5c30a711cb62838519099e03b47a147278c0e45bc30285170a1246fc8da8405080612042108e530c8a23f47a147218a0e146479884cf01da3c9a38fcf8f09da3ce2383c41f07b64a2c602470598ce0f6a322c0ed0dd5062634481890c8a18cc2c78f7d0e070d2c5d446458352191237fd13b0dfb090413481d48dd71824373c011230d1aee008804483131aec28781890c9f06a432784c08dcb0d2c16641898a1e06a48b78605031246048df84bf08a6101235dc58f1f151ade0fb8b4303aa1a6e1238ca88d13163c7af43a5883e0e922ebc2ef0356181c30285171bea46fc8da8763080a175c58c45db8bb63d82335c5990c01194660382ca8c9f21fc8ab85f307b9116e2c78f88887f009421f84148303060430383fb0352116c26a85970ca23dd47c48f7f0cca11a4327465189aa13b479a8f2f08d219940d486071e62193e29384cf0bfb002445045af8ae21e5222dc1a90b5e116c7c445af8c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6486690f521ee06a40a2403d82ca06a42df803d1f8e3f5c7ec81458856165a01ec0eb0ae200f480f902f028a40c201ec1a9000a04c42a3878b10021eb438f820511ce00f412380c70d1a193a38fd0cf17ae43fa2dfce931cbe3a74149c5710cca11a439688f082cb3eac73d906120e241cc2b8814589c21d9c1d04093817603ac07781450c22024c8378fd51d3243e487a82d3040a37e2049c0ef01d602ec0a2861102ca06a41498093030e3f62049c093206640bc2b884e3040a130c1f0c8cf1881024e09881a9000a15c448380010a8e1e2c880910710e620043d682050cca1184473803d08ca024a149c1a91d3e397c2df8e9c82cb181c83a8fab09c6242c0d5889520a505163038501028a05940d482931fb6205c7e342938352241c8698bd7220d059647b8fab200239ec098890b035624bc829814306620a2a0a2d06f1faa40b474c90f9219a06a409882d309da059407d40bb81d602ec1f04109830203ac077829307c204240a2860f0c2a1e0c0d488110e3e08144238fc91fc621743c54847885208140d4878f0f5e23840208a11204120460d48e1d1d2a165c753478381de22a473e907b20c641f42148596828b03bc07587830352204481e8f9b1cda1e643c5880122ae31040a2820511f92046077878303522044423861110c2061c7f148618352151c3c588010f5a23844659112908f06a44238fc908422e3c2348fe2908f211c86e8547100231040f881f7190a425a423c1a900022154445481181de06a47308ea900021e6442a8801188207c46428e8b03f23a943088ea717923a523c1c0ef01d6478c80188a920fe39f409880010f1621543d6814520c6184483d8429008207c41008c8520a905162108c3c821303ac0c0829307c204243078615074e05140d488931022211c21087830b2e3e7a423c1a92046409410284290cca1e642d78801116a211c4734783835210842708782902306a472b8e6917ae39ba0a2c1451cce40147ff90070ae22fec3b3c665102105160a28e591f5e3ea47d8842910c22fea0a2c5110ece04c42a2906508522264496814513251d9e73c8c191d01042607581090352224c3b380011f3e199428b476781d61d9c47a8611120124168c78c40920306a448387992086411c40088b5040a10a447386650c7e19d42d748f583521e2c8ab8907204e108443bc4e107b51d9e0d489071ce11d2e288874a8cfb10842b4c4df10ed151621084e110ed042607580ef0a8a04248048d7d1f26138c48581ab09523ff2084c511021215c4262888110fe44fc8ab85690c2229fc7d7456991ee1d9c7d441098262144433e861111ea06ac43a8881227e1f442018109085205dc2b4905691eb144433684e3210e10a444c467d8a0223dc336892f135205162aa81448a8b39647418cc90ae23a0433282dd035639dc2a2856887c319f42f285e90bce1c941f0837d81ba0024002837c852703ac0778481052623d43078615017624040d489050e3e10a4200885712a2455c7e48bfb1fc525460d4898b2042160c81d471fa1b21c7c88849059d4a3a544a88ea691eb0a4c24080eb01de241448081a912ba23d481e8f9b0f324584400886d101a19841238939207d23d60d480ef11ea000442f89471f9218446058fe0928f108420048f5835203bc4c588f50c22444c000879910e62004330880d128e445247ac61b0c6206a407780010f3221cc42a88010cc2222c86e88f5128e2032445c42107b6222c2769116931710a463688e092bb06a40778e611d5200043cc8873100219844068eab128f091c49cc34b0485240607788a9120239f2482ce2512092406000885f0802108421490630c2241ea40bc4df12150a4e14981a9090203ac40b860f0c2a02ec49c89471202408c0ecc42903b125462348b949273251c7378e691bf6395a40bc2930352120407589471272205c7cf49398352241c40b9046921715c46f949078ae2138c6f94901884224043258f9e9203138438248178cca2e2a248c4e10cd90a4e24080eb0526183c30a80bb0922251c7ff8f9309c22402248ce791cb239fc270841f0ae2205a05dc9050ba606441c780bb04890a4e4838e25090203bc00289051216184419d80eb090224e4303828f0b1605ac24891e11ab20d1c34987770da6251c8028293085238a24a3c511080a24ee42d918110e924e67338e810a2224363328b7c921737dc834437d877a0df4031490787a612047104905801203740df49039b8e0f72480c4210e0923f681c8611204123d68708611222923b60fc82051d1523ae15783ca91d3138410288a7826210ac1d089b1008119f600488a68c6f18dc33e48e38c0e1dc46c38a1e91c310a41028d24880b14442024093848e031c04945b1800a0b4c2d848cb901a091c464c28f0481230e2888a5b1b9922a607786070356225482a48a781ba45a405f83990321225604182c50a911de6147916888fb0a3c8f042939ffa402c1828292830303bc3bc81a90302061c7be418183021de40d4847d0c2a061c7b5447d8ef206a444a8f751e5e138c2b8847d1ee51e5e3cb8dcc912b1de40d480eb11263d047a185bf1e4d224e28881a90e9516fe271857108fb19948c141818ef206a407781811ee2000442a88930b7e11f41ee48938c1e3dec23e8ba683031de40758180902311a4396cbf9109d19b62b880011112) (ReplayFast.packedGroup 6 0x3f3427185710f0a230c4418481090a1f8c5738f6a8517042425d80550c32185c280851101fe0fe4145840509c6199451789a90d1215c44d585c30af91016332810900aa186430b8571080a14445798f6d09021e1444187e315cd0a2e02a86190ae219943c68af30356262a084c0550c2e184c0d68109140e0a2c4478ad10a8a103a145cfeb142e3fca084c0550c2e184c0848511183104260848a37110621b4097c5710cca458a084cfed083e15c433284690bc502ee0778aa680ab02ec084805501d6401a05dc10900aa02ec063c0ef20f902ee084805507f2002400285110cfa02ec55d857117860a2c43a8485083210a4441887f007a3a043da87e30f962afc7d884e302be462407c8339025e018406385dd00e919f67d8888f09c22b4433e840f881e11ac3bc410980aa04243aa87b981de2a6a3d0c0ef0f711d5602a810901d61d54574846d0352241a3aac055021211b41e980eb03521d5443b8631120e2b2a3aac85123021d52236c0eb1f3d042602a8893021203bc7f18a950d4e06a4303800921b6184423680010f16237c3fc8c4103e207e485881ed05da0c1442c91188213224c0d4805501de1e8444b841f01de01541fc8001171e217c235840102123c5244bca4f097f13b40d48167234e1e2c8c984bf1e291e86077889300aa3f8a25fc7cd0ff216c21b2c4e102c901561fc818701de03ac02a8aa71f2615c4332816f08c61184242846908de00f449b416f90d221bc8ab918111e2250c054c4e30985015607781870cca01540548f4f11521e6a054c18701de01546d880a903562672054c0ef030e01546d980a5030e01548f1866501de41ec54e861120c611a427683dd2326213442781ab1b8621b482a80a915490156332818707f214442b88af3007a01540b784c505ba220c0d5886d1ba227c20b7c18701de03ac25f83f90cca15c42888af3007a05bc30a8ee906ca1d2a02ac5710cca3b14237805482df144433283f908f21e8460c8edf08de057c2d7899902de24fa3d0c57115b23ea225fc5710a2219940c383f9097e18442628b7d11061214436803d08c211bc77244bf8a22061c3268c190ae219941fc90650c1e23dc25f888316fa21b42428461007a11bc76f464d8cca3ebc30786111f6614547d445e388c2456c3d0451588d2225a285c48522c911b607781a907f229a488988fd1fc1036e1948718814b1e3c6e1800110e6217c332848502f22b844d2840108be029428a850b084610a4236846f033e0a6c06d864d0bc52a3e0fc8bb68213121408448fd951e0b4c084848511f9103e288840e880b2c4c2024af3890a2c4c43341878352061a575c50710cd26762da9054817702ec309899c95cf0a3c5734ae9a04a18548234ae7801209140628339236d218643086150c22448a572c33916f52b8e24080c48f0b144443a40a98c0e0024002848502f2117c05280a908ca031c1348241048a0d8c0f781eb0566099c192878501212b8624280688b6b16d44ae4adf883e1e8256ec57115b3107c14547799186120424287790c2621ec56c47799dce3a043bc8f5095b33ab478c87791f092b4656c8ad095972b2c8204adba172183c8604ad98c26185c8914ad1a11a183c8424a4f949e4442567d18b158d2b2e307904682cb05947f948978ae2225c563c4df197d240e4819172958b46fc42e4ac18cca11a46324abf9dce18647804abba0ce18548464ab1867205aa556c0eb20712a9e0759002954b41544658f4e9547445c30b907c9543400c30b903c953f2a7c83f861921b92a7e30b861520c52a7654e907f0c26444a54ec6170c1e41ea3dcc0eb1f3501ee3dc807a953703ac81d406583e204bc0324a978c2a3c0254ad0db0c2a445a548d0b111963df2534c0ef152218440d48a69222209347f082d322992a4607781a914d23f2486d82d315212a4e2e98190952309348a64a8f9e26184477e4a8b9196425a534ca6921ba18448894a698c1e185486c40658832019252dc60f224d293e307911694973cc44658fba93f33dfc46590b29287250c30c86152011250e7ff8617204d24de76986191da905be344816e86cb06ac07f8fb320b60d944fc815f119605e44a18b77126d29161268636947f138426f8782946f137c6e6416783520b4c0b34a318f9645ca516c1a90e3d289e0758f9c94471e848cc8dcc86cb05b41b28d04942f107c2b449938c0e00244c9495d8c0e00244ae4a119f4e232c7944a0d88e22e3a503c4e109be3fca3b3c4e10ecd27e67a988cb20b527c675c88cb1db9278e30b8ee6933b02ec30c90e293270a2412081bd03d521de8129041083e21da4c7c4df1a2d262e79688cb1f6d2576144899d048207ac159826692a3202c89b492f81d64082496c26923c2420a2d8c4650b61240663a81b291fb453434d806891eb07c462948e18df21902465c009010522563cc885c911707e40d94861a1d6183c87145bf8c2e409c27190251b1225d42da834b201e40ac0d585be90bb07e4400880b108f06c434d8c8c902f09a458c481181ba017a3c1c0eb1f411d9e26f8fec8e3f03ac7c945bf8ae6198c8c1459785a206ca2a4c6071b150a2e288919b0f41060609780fa81072ffc30382870a920a2c66d808282cb183c7f5414583d607bc19282388177419c308908481270dc43af403d81de060408480bb0126183c30a803d20de)) (q (ReplayFast.packedGroup 6 0x463c3ee4755902e4782396c1f90982465c0eb470f80120014408410d82f204348d3443d887a1c3c32b467d82f219f48d3468981d63e8a326c0eb1f2917f6075901a821b1f4c08645e381d63e922efc13105a203ea2a2c42b04020e844d88d248a1b144c44e44db84be073a233c57508c10d7e366835f0d9102ce6a2825f09c9029605980a4880b1b3c363832f15710e3e0d5879a867b189c01e828b801a1832084c62b0c1900f60758055007a04247cc8109007a0154075903100aa03ac084803d01de0a4c816415d907a2992084c109007a03ac0ae8f9e821303ac08481a9007a03bc0ae828b159613b43bc8a9a8517057408481a9007a225480b85450211057626d810981d600f408487a10e3e185c1454109821200f430387b909c20e3a084c0eb021104760778aac8213042401e811d09da00f433284691146055c42785630aea210c0778755207d04760778aa08167002405941098cca13842f140b3891e0a3c3a9811d018900f601e86170166042402a864d0bfa177c27684690a1a06ac8c9403d816600f4084805501de41ba059c0ef067a06ac08480b30d121012059c33d035600f408480b30d1241f2059c33d035600f4084800507a6184c3968aa309da119c8c9825f12ea1194059809706723df40ae817900a11cb619e81ab0d1119360778fd48bfb03bc87b45df81de43e22dac6070bbe186a2d8c42b171d152620c8c9a8a1b03bc19e44598a92238c2e68534867b042422c833d216211a43328fbb09da228c0ab884f0ac615d44218755216d12fe3a28b6c88cf1a248c9846b1e290cf619e8993007a04246d887bc88b300f408484591326042401e84591b6216d222cd0550c2e42ca19ec10900aa428c0848055007a264c837403d867a042422c803d01de06a434484bf08090cf60848459007a03bc0d480ff0c0e002419e879910ba1cb4527433d807a03bc0d6864c807b03bc0d68055007a3f54783833d05a60f66276886a867b11ac28690f70cca452c3da87b70ffa213c45e8a4507b102ce3038009000a090c120833d068217bc2f8864f01ba02cc228841288b306a43cc880108ce04242d884db08b2091c40684048b6306a43cc88010f1e05e423380ef0212181c26d8459149e091c42e81b103e217f4858446781de042402a8fd50b62015428681a90f3206b4233885d214516c60d4878b0f961e64400805509da059c8c985b11e0d21ae235890290c713b48b94847885634922eecf850c1e3e222a2c1ad0bb911660d491a70fca05e41218241067209a40ad806908a611642a245fd801207b40f582ed0bf920c687f860f220d1cb62348665114119360528f5b1a7216d2286d0f90c1e43d226dc1a90d11119e02a8e030b690d462ce857c82af1cb41ee410982120d44233410980aa04240ab8f7306a2232c85384d78356242a1a8c3510c2e211a1a8c64d06a2119e303838f9c0e12046ba890a86a319340ab810909c23cd407f80a482af042441881570c2e181c503835082af20c4303815706a3381c1c784811aea00020abc8310212181c00484e109ae136c7d88d710ae205e40d4800122c222243f1887502b6055c283850d06a2105420c8b8f08d6119c43148598a5a3382418c10900aa193430b910709be026c25d83d301fe3f6428089070ae205e44d5883112ad1936084805520e606a408480550c9a242a423c109140d1f760fc88468c9b13847ec41098cca04220b7c93923c2091c13487dc8213193427085e302de185c02a864d13262f5c0d58109215105be1e9816f0c9a01543c18bd6905b0bdc1e5407b88e2057c03d83dc8d831b0439d478d82f2255a3c1c1ab0352414a2f1c6070012178a326c6650c99178e23485e28c9b19343c189930212185c30380091f8211a40d588a08f070154326861702123f6a326c3d300aa1934318861b0cca11a43c18fab0fb221bc3f2887110d615c43c68c7b14211e366ab8607001205e40ad8339048a090c13487a705da0b2414682e1008518de8ab83d911721fe431b47838352192a326c66508d216bc0d4864c8ef300041c745df8bbe10fa3aac93906961cfc1238a248d1311a433285448cfb1f940ad45fd84d21e9a2f1c8c70a0e105420b8419090222322eec3d302dd151630385fc87af221c46e438f8c0e00244448855178e0f6a0b7c0050b6a30544ae40a58012123c0b58753051e03141c78caa80ab015430c80a507ae15140b785bf81de24ba2a2c0eb204905be05280550c320f5c2b88515035a1994075816f0fb211bc2df89368a2b03ac7cb43d7814a015430981ad01de03ac28a87a115362a8481c846909da107c1eb885518aa264c809451581d6029402a86190c2e184c1458515208e2b3c43b451580aa185c05280eb05260a2e7cf87830213199428a40a58212015430c828b01de436c33280a51ece1e6c0d58a8a814b042407780550c320a2c6f7861321b2436c05281ab1326425a207c0ef1f910a2e08480550c2606b4145840501de2a8c88884ed083e1c141ed848510aa3154548440581de3f8a145c10900aa186430b861307f21994234828b01de1404202841f158220b40d589f909da26444cb84af08ea17bc223440581de0a2c234810900aa184c0d68a9d09da464c0d58993215d0a2e23486650212015430980ef1fc2107c4168b8f0356292a084c0550c32185c084828b21d6) (q (ReplayFast.packedGroup 6 0x26121bac5e5077248ca06bc49b052a06a40d580a1070e09c4414882700a620ec48780d709121dbc036850f12d609647a74337866e41520cac3b1032502c62e980b1031d03364d78919035206ac39585d11ec6417477b80c901960334748801309b2174c0ca89771246064c4dd83750b72477c138882b122506561468045032913660d58169216a3784240819f135e256c04e85bb02fe25dc34789bb23be24447e18d7509ba136444f45d183560a2423f897712b60a6c1c2809d0b7609cc4138b7b121e477c4dd85d111791cae4d781690356269c2db87c3051211fc20e8977129a256c14d8f771f0209cc28888290fee38022eac9a70bce06ac2ea847f0b9e26ec4d7872b0f873d8c2428f6321563bdc064924b004a3a42395c9190da61b5436d89b7130a2eb45558c608d070af407242c386960ce40d481ab058605dc6f8892308fe415434c905f17a21894313905d066f143c3c142c3868e0d0448a81a90356230c39586250d061dd47a48ffd02f2247448b82bd07ca12e48f483cb01ca0bec008800f1ab203bc16183ff0e1a08b43e183368d070d1c48a800904821a0c18281e90f0e0b2a461c1a90356230c01680211e920f9448e48c381d60d1c1a08915035206ac3ba8f49123a0af41f283cb027e0be4091472b835206ac39587751e923ff40bc891d057a12e40728241112a3564042861d157a254c416c46920a11dd61a38341122a343441686d08e570d1c1a089150352090415b83cb0d0618a4278844300620bdc48e88bd1e9a07a479e8f550b9a14641988931130604044ac4683835206ac7a48ffd02f224744aa83e5004a12143c146818d061d8c1a58339035206ac30182410d0222f41e1839d0b9a0314061875302d2007c01383e904be417c82e905511fe15c43954681868e0d0448a8241056e0f2c341868106960ce40d481ab0eea0bec46182e105be0cb41978fa720be1bd428388c7018a05dc0c88bd10a564152463c1ab03520d2c82f905b0682007c0138e771ffa04c444a875b0e8a24d2461c347059603540048c26917b0d1c1a587769157002400182e70596159e2b382cc91531eb40fb8ca50081228e00484cf0006185412a47738c4e12343b94891965647a48f283290c221c6241fc4f9099d095612a9224907311ac230481786460ca4364425587ee09542684813a44a0fcc2a78d368f2f15cc33e4585854a16122bcc02f0af110f6310843c8adb18c42b646d18c521b421dec01f07791e1600a8890887f188421f45038c56140a254ca210951127e016849e80c7004406e801f00c51c7e3328ba28d13234c5e945fd851231e2255c4ab0d25178e13f83ca86a30d4439d44fd85761a9226bca3d11e512465d087010741087e0fc8c768167005c059405b8c46087c02d40838052020a236c623043e20e2114c229002607320f2c68903ca0a4c0f284910c9a15c4234866522d9114e0d581a901d63ff20f2c46d08a6135c248803d001a03ac1a591e10c1a36640f2446d892203ac23685fd202d135e01e85e309fa1384075849109ae405a27ec4910e3e28b4248803d09fa178c32644fd892200344858799147e21745558a2683cb368c0f282df05911246006803d09fa1e148fa849109c21d2c0d58add1f791e1601e800d186113f624884bb067a03fc006803d0f0a375429b851107a6242c45489a90b3213f42be47858922205c28880ff067a12ec1e987850a6e1e5c0d589a90a02114c002834b23c2224c40990588f0b12446e68881227e2b7c40b803d001a20fc3cb860303561e1482b481783521e5e3cb8491902e00f445184910bc60cf401e90ab1156429c289847117b112464518817007a06a42f1833d2156144c2488fb89157414c6e58d451ddd205e26b84e108a60cf401e81ab001a1e6440591e923c2205c7ee48a3807a00348f448a18df2197244ec54f0de921662b78858912f11c477a4859979e228a3ecc50f0981176633185d88f6f222463e44fd8bce13f2229c03d001a47a4229478590261f62229c4530d1300f42f1c00d23e9114e22984bb067a03ac29b87850356178c7ee86891ff614443db45e3835603ac19e88591f32178c28787b690b3144c17781ab09760bd419e803d112e216426a84df0f32202c46e8b190dc209a437c8245058a0b0c60486cd0ae63fe242cc1ab001200142608a2f1446220420c84210fa244ec42c810b11ea075a44bcfdf0f6f31f433388aa8f0b12ec17a80eb0a6e3ee432687b71f86143c2b88785135e22aa229c4e109ae114a2fec1ab09c2242a229c4bb05ea138419e80eb0a6e114c2fe90ab0a2222a2229c0eb112e12ec270833d0a6e114c25d82f501d64074808856f0cce143c4d7918288a7138419e851309822204441913f10da227427084c1230212ec17a845508a62282454c571135e242a450c9af22dd227604c86612159225e27088bf07ba21448c088970a2637ac80e48979bd6432a390c5130e411f6601e85710fb2460c23581ab122a35147794895835606a482c4893963628741c9832506150c061808b1a911f15c4444887317e2118a446c4ed14c91e9e0bc87a690ef04c408547fd8c0a221c43a85710ff921c6333908290d705e40ad47d98ae22e243ec48598cce3992421c62b10b1204616888e10d991ff628391b9082d1ee626f8ddd158d1ede3338fc48f4303ac8094779a36a) (ReplayFast.packedGroup 6 0x1864165875b007a26e4355909c81cf071c06bc0050595033e02b8093010e24540d5839301ca0f2c17b82df06520c9c192897d136e24cc4b280cf131a0d2c11d81c9038e185c00b80130eb6038c4dc89250d5600d474740cf810e024c1c9891500ae03941e58329136e1dfc17c80cf12b60dec06b40e5868226f206bc95b0332024c1c98057009a021c48a83cb061a0b7c194832512fa26dc04089b901ae0d2c11d81c90c2e1d6a06bc95b131a25d40a689450b5605d2067c3930319015e04981a90356015c1448f48810306a41ac86ab05ae2d6202bc0570512024a02bc0810126021c48a805712b6033c4c280d70796358462c8923135e174c4dd89a707061b6c0ca876f0f52244a06bc341019e34144a28243068226341db8985035206ac6d48da5010201340498915008609844be8edd02be0b52067c081010e24540d481ab199a05a44d7905501ae0f2c1a080cf0485035e0d481ab05f20bec7fe851320b9033e1308093010e063462c83070bd2174c2ea80e51249015e0408087122a06a40d5817902fe114c7fe805705f20f2c1a0898d029a25141b582cc80af06a40d58da91b4a02040268093010e24544c2805706820d2c11d83cb12d60c340cf92710f220d541ae835b12fa26e44a282e1019716ac3ae4057835206ac02b4081812606a40d5834707320e4c142895b1e9205e402bc8851ff90136049828d009a2494152896501260a844b5823b00ae02044c68087122a06a40d5878707960dbc1308945019e0b1c0ed8f4901963b72067c0eb031a03360a6895a810306a41d783b706620cac192893312fa0b1c075818d12b623ec07880f5128a26ac2d2923280af024c0268925054225ac11d82a9136a0a944b28087123206e40de825f1752015c1928333044e261416389b71ab21a148f480eb0bd217dc4dd85350dae033202bc04d124a0a844b5825d0126021c48a8746809b024c0438919122a06ac06789b505460a9c4b58965009a09740dc81bb04be25f407280e30be217a402b8045044a0854499818f079605d44ad8393128a261407881011f290136049823b122a01340ed82850f0e0b22026c087035206ac02680e3045e1fc4040833112fa251449980f11f4d01360d481ab1e92024c48c804d008a3ff40bc895b07320632067c093010e06a40d583e5097203940678d5905121a1c1ff8975134e1e0c2428f48819f0f9448c8087097203940088045012624540d481ab06820d1c11d91ef079625ac4ad829f12ca015c192821b044a24cc4c281011ff9024e4bb8093053a0a6c4da80cf1249024e4bb80d7010e24540d481ab01262494073895b013a09bc41287a51066046c1a0834707960c340cf8985064a0c9c4b28933006a081a0cfc30d03560bc4179810702021b4c4d78933066a26dc36b89bb0b9a22f208dc9770356035c049892501ce256c04e826f0d3a067c04391e1122a26340a6894504160b644dc877d06a61e44186811b0795082e1b7823e823725dc06b80e712b606ac0498925013a09bc4c6814d128a1a740cf91e102362614442898d05b226e43be83530f220c5418989b7078e24ca08dc98d12ee035c049892501ce256c04e91e103560e5c17f89bb1eca053408d8d9681cf25dc06b8093124a039c122419583560ebc186818d01fe0be424440e781ae021c48a81ab06820d1c8f783cb032603fc18682f90ba626144d382f1014220d4413826e81af0e1c1c289bb1246256a049c9770356024c13840cf810e478448c81a9035612e427880e51ab218741b1824116fe097c82d875b20be22543a289b88127478434e88c1010e2464120809301ce039400880850102097c13080451336251406780d71369033e07381a9035613c46ac8895019e20b206bc69d118224543c0849d0d3e19c44dc875b0ebe17940c7895b01ae1c9c0a6898c81af066c18682e10f220d5c4be40938be2125425984b9133626d434f8671012626e2043c295077209fc0438925057a0ad415c896501ae256c0ca89230ba61a5a06bc96b12ee06a40d58199070a09c441180d7243201ac127893906ba0d6c4dc811b85b2251206bc9b50f0225ac0d488230d3a486406b894506b61e441278251062e0c7c039867312fa26dc4cd89b90d721f1206bc96b035205d42d485ab137225b41ae8250810f09fc4bb83b9052a06ac08d896505660aec4b589b501ae256c04e838504de20a4029808700d601b403889451aba266a08dc3b1023606341df811b06ea07c413f8977052a06a40d5895b013a0e141378829104a014c3d2831d1e92393406c820b040e31ac2518631063e18b44ca855d136d0dd601a84d912650c7613f897703560a544ad809d070a09bc34e819f077209644b584fb1a5a0c744c2831109361e4218ec96b04fe25dc0d5829512b602741c2826f0d3a067c696831d057e25f41aa83170f210c7613f823c823707c413f897707720a540d481ab063a0dd47a4825912d6035c4ad8d2d02350dd613f8977013a035c4ad431d805a0c0c0f3411b8936046a06bc27f12ee0ec46f88923032626ec2d685d30b9e0dd44d389af01ae251208dc0ff033e06ac04e838504de0c74414869d12661fdc3c8818b062216ec4c2811b135d1366019803923e6265224dc35d06b60d3e4dc8dbb12890c760d481ab006a0c742c2820706aa0d3c407897d131a49c415f848985e2)))) (q (q (ReplayFast.packedGroup 6 0x18a434987751a1a00241e582f703d206f619582ca819b01342e285c70886082404983470682245412085e3012601342e285c70b92170c06681bd04120904103876b05da0ce40d481ab05f20bec1948ffd20ba082c1478f4884171f840bc89610daa257a104c093009a17142e385e904761a5c15b8086840f024c02685c50b8e170c06681bd06960d1c1a082bf041208ec22180ef099e083448a81a90356417c34b82b707960cbc17086f3040d082602685c30126079c06680ef0b8e133c1a5820d0b8a06f422182bf065e1bcc170834b035206ac82f8207a0b641744c389890e8a41620f3c093068e0d0448a8587079506f607785e7068e0d0448a81bd05be0b9c1e5873d04b2076e00d861903ce072a0dec0ef0bce0d1c1a089150ed606f40ed83250796079e15682bb0d2d076e0e486170c321cf20dec5e90476096404340cf868e0d0448a84fb07960bdc1a38341122a13ec1e5821305be033c30382cb000a0732067c91506820844004834705960b7c067419f8b8e110a066c09306960bd40264093809a0914049871b032a0a3406682428237454c7178ba8819b245408d82cc81270134122809302d603340d481ab16f6245482f819f01d622141668393064606ee0218938833f0134122809302d603340d481ab16f63d2448a819f20b609fc14681bb059e0b341918556837706a40d58ffd001a03bc82a817903ca414430a88b323d2189c82e85370a2625620cfcb7b009a0914049816b019a06a40d58f49035206ac7fe891504fe0a340cf82cf059a0c8c18583cb0ee20db41a1419f8d4e06a40d580ef1f4e4154271817912ae166427f85e70af906761b88dc083331abc354897e819b2454066828504f6064407283ca83230b7c17b82c8819b03340c8819581de0bd20c8c2cd122a0b7c121828d008505fe0bf9097213a138c7db417f82fe304c7dd417f89da138485940cd922a047c16682cf05be0e4c066411f922a26f449c8259023e0b7c1738c1d07360f2a08fc0eb01de001448a81ab05920e4c1e5811f064a073430c803d0a02425c7ac909d201e3edc271878c823f29c4449411b9b6e0b3a073c2f9065a048a049c16b0125036629b85350aa2104a049c245009a172462c40878d321a5c30e8d5880af17bc29c4053a1421d1484d404d809a05ac0298087009a024c02b40cf89f60f2a049c3470682245417d8092819702f454980c080af0d1c1a08053009a245402b809384fa24ac1e540578696024c4bb8057070e0e140bf4057810e0c944b2809312ee0a641938933033a0ca44db877f061a0afc4be834b009a026c0d5826f01021a744dc879105b20d5c4a24053809a0a3c0438057057e25f41a38341009a026c48a80cb060e0bec1e58241052a24540d481ab19260ad415b8965124a26d418b8375094a081c06c80531029032e4bb808700ae0afc4be83470682032c026809b122a06a40d5905d0482033c1e5830b056a02dc08f8169135e1d4c19b40cf835206ac18682f906520c9c1928ffd136e24cc4b2829904e620943d2882f040e082409886fb05b503360218242819712a40264087809a12a40d580cf0352021c3b59055009a024c8f0905f01aa0b247fe833901961b4c28989af013606a40d584bb17a214dc0bb8bc5091e0312065c985012625dc1bf808712fa0c3c0d5811b05e5024e147804c810f033c4c2804d035206ac07382871b4a36a4043898d22a60ddc82a80cb0656024c4b240cb81ce013448a825b04f9024e0d481ab009a0a1c6d482d1065a0b84499905b1f4e138c29f84c306a621fc2c287cb124a03f405780cc810f013448a83410696024c18d823b061a0cb4170832b12d624cc4b28087053e49c43c8835d06b626e4065894482eb0d1c12240e7819e0134073832b122a09141a38cba81cf26144bb837f013606a40d5896505320c4413788250f4a20cc10382f101ce06441968174832303fc01981a90356050c0bacfa7026224ca073c02903cd033e4c2804d013624540d481ab019e0b8c16f82e704fa25dc8f0837f01ce09bc41287a5106605d44b28311040e082417882f3006618c407f86d302861c4c49989b7020206420bfc17f12b505d6026891505c60b7c13e81b90481039e14c829712ca06e44b540cf930a024c0738825019d039e0ba8933130a015c049834b12fa0c3c0d5883305e61b4c0738335033e26dc0c8c95b0dae05fe1ce89ba81cf261402b8093035625f4187883305e203fc0ba8933068e0e0448a83cb04b2039c110814282eb261402b8093068e25f41878381009a026c48a81ab033a05d413e83cb12ee0a5412c826f12d6039c34e835505761e443c089b482eb261402b809312fa0c3c043811b906a209c067c04d013606ac147827912ed024e026837f051e25da043c3470356067c178895b01fe04140c885cf135d015e0b5804d80ae033c1c080cf130a015c0268093010e24540d5811b131a0ddc0ba82df07960e641cd895b137606643bd817f12660c4c080819505e105fe3bd8199130a26341bb81ab02fe26dc18a86d705e606569388791029a0d4c1a7417f910a0f1a0bac0cf0592046e06780570126021c48a834704760f2c16f80e704260cc44998087122a0d1c1e58057019e024c11d82df01ce0ccc4db822512fa25ac1a581ab02361594071892502da251403680f11d8d046e4be81ab0c2e) (ReplayFast.packedGroup 6 0x15a049c087076e1d6c04382df076e1d7c04b8a0b05ee035a043c915010e024c1a08347079613ec3af8097809a158c0d585a30189024e0438097012503160298056812726f43ad4087818a021c48a8da2810f01340d58057018a024c2f4804d0ac603bc26991530b96173406683b10726021a062c0c50126013448a81ab06820d1c1e584fb00ae03bc026856300a60d1c48a8341079609642f385e509a6172c2e681db0a09033626985250a460c2a062c915012e0d041a380c4812f091430b82e7122a025c06682cd137a00141e58259039d033604b8915068208ec1e582ad0295025e1a383931635024e48a809304b209741e5828d02e9024e0728093122a13ec1e583471985024e0268563122a06ac02b80ef09a6014c03d854f0c02024c25992330f9211e400d86190356013402b80ef07a224546b2800e812701ec919804d035615ec2ba90c51df225b423784b9025501ee02685630356015c02980ef0f7e169427a857b0aea3be48628fc5214211c40af893e80af15c42ba90b680a703bc268404d922a06ac026809306820d1c1a580cd00ae064c04b8d55037a014c0ca807b0796096407181991dea430484e847112da0af4095419980ae024c1a38341122a01ec062c3cb04b20312071c05701260d1c1a0891500f60f2c12c834b009a077c062cd69029501ee049834b0682013448f805705be0134049834b019a06540de80530682025c6aa8193035601ec062876b04760c940a580e3218106560c98c5f1149031616f830d035601ec0ca876b07860c9419482f91652020463890c1112e4272040c9a1127e25ec4b989a312c6267c4a9877d03360e2414c808080f706ac2bf8599046a3bd4860909d08e205fc4cb405381260d2c1a0804d0d4e077c04b8d55019a064c0d5807b018a014c0e2874508de06620e2c94b134201cc4b8405380f6031402b804d01260d2c066819306821a9c0ef80971aaa0d1c48a825907960b7c62f82f5114a1dac0298329130226b435689c080a706ac3a2805308e2066649f815f1f8901ee02b804d01260d2c03d83410d4e077c04b8d55068e0ce448a81ab0c0633e467e8ef91de617643a288f911de252c3f388b902b6038c123823b04b219ec4bc83cb070a0a7418682df13020d5c3ce882704de026c04e8379124d038e02680930696033403d81931ae625b204bc04d01260d2c066819300ae0d0412f80170b3e025a062c05701260d041a38915018a0f2c12c81e6818b0314049804d00ae0d2c16f8329042103160498341009a015c1a580cd00f6064c35381df0902038c062412b92d2248449f40e38356317c452909b155211ac35489a0818b024c1a0804d00d635544a481ab02be3efa03dc05701260d2c1a38341009a24540d582f50412081c1e582df0ed60bdc17c8327064a0ca403d823b0296071c09580170026355406290c3202e430485c8ef31d1a3efc37d813102be2902062c05701260d1c1a08915040e0f2c026834b05ea0b7c3b5832500f608ec0e380170296077c095832905ee08240d580c51dee3be47788d951de903160498341009a015c1a38915040e0f2c1a582f505be1dac192807b0476071c00b8d550026052c19382f905ee06ac06290191f8231bc74740c581260d040268057068e245410383cb06960bd416f876b064a01ec11d81c7002e355400981c90c32052c0ef832905ee0ce406280e3129634ec039853d09662682071c1ab0e8a014c0cc86771f8a0f743ac9188818b259c4b786ab12e101ee04983470682245410383cb009a0d2c17a805705be1dac1928209078601ec0e686070d3101ee0498341009a0d2c02b8347122a081c1e582df05ea1dac120891f04be091c17c8b2906520bdc0d580030036004c0e280c50d92038c48e8f611ebe3d6475d8f2b09da01ea103c20700ad082602b8093068e0d0448a804d06960bd40ca83cb040f09642c3419585be0bec3b541938b3616020a5c2e70c2e072202bc04d01260d2c066814b05ea03bc1e8834700ae064c0de81a903563d2482f83410672245430181950786081c104827f07960be416580e7065a00bc09387830a0e2bca104c2c30d2d081e0d581a920ba3ff40bc8961040e0bb418583290415081e165894f0db61b5c4ac895f065e154c13a8ab8832b03bc48a81a90356180c312812d1ffa05e40ad87e711f21ccc3b1924f0d320ac41e582fb041a0b2a096c0ef0259052e04980cd00ae06f41a58339032a0132096ca610a560c1c0f0812d0296049a0cac481035206ac7a4860318be0bd42c083df0be2118c249886f0a521f944358ffc80af0a3c10381bd019a024c1a5804d042a0654062802b05ea082434c8c5f0b02189402b83de84130134049834b019a06f40ca83c30d02189434a4195832a082210ac207037a0334049834b009a03ac01380c504131204301848f0f06317c17a84cf08c6141c8ae420781260d1c1a08339009a245430181771652056c01387e510de082417c83cb0636081c120420981260d2c026828f041208463b582f4841b0cbc3784209835606a4049834b037a417c19c817702b61f9c47c834706822454120820907960b8482d85d920b1082604983390c0605dc0ad87e510de01345948027040f0ad443e80c0837b081c0498347009a24541e182890c520c140f481ef001206f465d42078512024c1a38341122a)) (q (ReplayFast.packedGroup 6 0x9ae24185b7034a06842f681a7032e0ecc138880b226e075c134826b04da028c05081ff23c20f744e5877702c605842a089fb0ef61e4a129c52318aa217c200848100660fe42fd85ff089213ec129459f89aa0f7a2c3d1ab0805160e09e8d6a8a47148c2bd83f908360f442c185868b1f04f4224458781d6127c0d081a50b0e32f466580bf804e274405f458781d606840d28021024a1616283830e883703ac2fd85ed03420694298841b19ad160e07581a1034a0c3c2838153024a0f7c0108cc1093e332c2c18cb904e2057c4058e29226e028413483dc8b07127c66581a703461f2404884e5050a33241238ccf043e0f9c6188cd8817f03ac0d081a5004e02fc17681228a4706940d080eb0bf60fe42f6857b097614c40928027093e0c3c28785231bbe1214714457b870a068418381a5174a049a2b3c51703a915960d381a3002202422aec1a703420a3c05b455b8a2e074a2abc1f70099154e6b1815f1a0514f61e083c5005a461213cc53d04f2374a29fc85b0a1215aa24ecdcb093a332a29ec1f7040236d2292d1730f960b0a291cd4b0a1e34d228bc2711015142e8c082b089f709a41cac27112a102fe01381a7034202dc1ca80be89e344fc15244dd88b6131226cd1890fc60af2261c1a7034227fc04f8b1e8973069c0d28a1b14d600d45c84383834e06941c144a5803a128e0d381a3140a2bbc50c806d178112762148dd289370f040d383c5034a008450a44958c2a0f348f44489886a1f1a22dc0011111114e0d381a30192057c4f0444b879e003a222cacd01e6297a20dc0210249102e2f685f50afa01221f2c46b06e10e760d081a507390f760d381a10346277c05189da878f144428c8e1a81c332f40708d1e878712146a543b7890a34aa1cec307024506e60f881b90ca10e6e2fd83c1034e068c2ff83c5034a08dc2278cd313ca28e401a8aae873315ac1cbc50905610e5613486be870f10041c2c00110bd0e0e01080608703069c0d0848f14dd0dee2b88dce86f3069c0d18a628273069c0d0844b02710dde138880086eb0f041dd83c50766349c6be8d5719ee05e40af805086e313b4137436f9a3e351c40684ed0f3d0db60d381a504e60b0c20c87f911ca019a026c04d18e5038602680e083b301340ec436b809a19521aec04d14190d6602687fc86af01342f54353809a16c21a7c04d0c950d0e0268ca2821b01340864337809a142a19ac04d151d0c7e0268c64863b01348a6431b809a2b8218bc04d0b5d0c56026866c862701344854311809a1d2a187c04d11310c3602687ec85bb013416e404b809a012a184c04d0be50bce026879a85e301344d242e9809a459216dc04d145d0b66026879485af01342c142d5809a28aa163c04d0f1d0b0e026878a857b01348b042b7809a469a15ac04d0a2d0ac6026916e8553013491a42a7809a1812152c04d23990006026800080d30134034429d809a451a028c04d00a10a6e0269194853301346224297834e0684362429586962adc8f0428d809a069c0d081a5171e1e2c3fc8b43036234ac6c18039007605e44e54287809a19f2142c3d3050317fc2fa847484eb34ac6c18dcf04ea379213fc34b009109f61a58ce684f308141008da680f3013403c4275809a1e5a129c1a70342094a084c109023509ce0268b8e84e301343cc426f809a464a129cb2f04a6282405189f284a7069c0d0840a84a3158c19c8048849f00bc69942298c2608a2115c2b3046d084e198804681af084c16f80d7039a181c0f68009059508962e58534842b10a43208bbb0805084617386170d99076e20f928e828f076c0a3420d8c5a106a105c0ef0412163421682e713860f7a104c71715721564267420780620a0c0f582bb1ad9079e3ad891f03361d7a0efc693091a1dda0edc5550ab6133a074c2b901d107260108122838b15c42ba90fc837b0e4c47541bb89721a0a0d5c2590442072a0d4c2e70acd066e27b84d083330a8c40d8252832b207c12941938c1600340058de683230a044df4149864624e42c791e08257138c620880d22e603f435a829f06ba094c90a8148823f0a4418440a5814a003a071c6210c1903860778a2b234e0bb43e685df0595024e2cc85c70c01021e070822b088a019a040c28d0bc501ee2b8857521c1013603d834b02d6021c03d804d0ac60d2c3a089150102024c164839704863764122409380f64784040807b009a158c1a58741122a0e6c0dd4081810201ec026856306961d048f089230126038c08f82df0599038e0d481ab0ae24152049c07b069616cc381408185120202043c07b009a158c1a5819d0e7d02068f0807b809a24540d4807b0102033c071876b22a60d1c0958093010d04ae314808081c706a4026807b019e158c07784d3147a0204182830305fe0bdc029854f122a024c22180c50b960f2c1a08a8d047d031631480c4819f15d490640cd91fe144483b40c59a1a1a4a049c2890101021e0f487870481020603d804d035206ac2ba905e80f7021c16f809300f631c4199832901ae0ba203dc08701020b7c02681ab00f6025c192876b00ad01ee043808100f601342b181ab00ae03bc22d4097803636ba040c0cf032101ee049808705be0c341db804d0ac606ac03d825f012e03bc269805317521dac3df83f5147a05b427a823b064a0e540408c110aea431204bc04d0356) (q (ReplayFast.packedGroup 6 0x15cc242919c803b00ec03b834b0092221417680bf013e478400e826914a5027e2f685f507a215f200ec49f013e0d2c07582cd12721fc412382d1007600e41dd85f5003a33640db8cc9038628743b08294803b127c04f834b01d60b3449c87f123c2007420c85fb07822aac38a8409183902fe01d803900ee027c1a5888505da03ac16682d11272478412381c104d22964664409f803a106424f80210936146c49c40778072007420c807702a60e0c67380b7003a10640a98383007206940d080eb024a009c65e802f19a6338c0d38169083615cc8e0850f16ce027c51440b78bda17d42c04077807217ec2f681a7034601dc001802f004204842988ce70ed6454c1688339198202dc65c87c909ca3324123831c816f15d426c40778a0e00ec01c801d083203ac0d381a1034a048c1768077016e338a03bc1a1034a03ac09182ed007617b41d98777003a10640d38077016f0edc0334077807600e400e8ce704e20b1c000880b11ba44fc44481d7226e1b8463e82690c72335c66c81850c3a19bc669403b8072007420c849f034e0694665838300ce004400981f119f6369c1388801036209346eb4039803a17b40d381a1034617d40d28077007200ec4e489cb029e05344eb80bf139d01de00e83c5093e0f040198077045e034405b8da71ab6034c0788df881a7007406885ed034217d40d28a43029e053452b8a51017f0d2c2c04077893e02dc019801d0832069c0d187c919f6356c64580d1017e372c21082c31b921ecc3e583ab03ba119426a8077006e03e2068c1a7034606944ee8037146502fe1e7849f07820f1406840b7816e061405f81a1034a03ac017827d0245034611782370c421f0205fc01d0bda069c0d081a30bea069401c803b1392272c0a7814d13ae04444e740b7803a17b40d381a1034617d40d280b7017e00e40ff803b040207ec4e489cb029e05344eb89cf069615fc09688bd13b217041c480d11b5a1f242a940d18ef600740cb8421084e109406885831abd03460b181610f2502fe1e2849f078200cc05f822f0a2e03ac0dc86fc817f02dc00e80bf04e2202c0688dad085210846da813d1b5503462f685f5034e06844f781a313ba05344fe834b029e280c2bf81a5139a007420c87c90aa610840eb82ed024e131c50081dd01e6357a05fc01d034e06840d181a5006e28cc52180d10f92154c2b380bf013a33a40af8d1e81a336b42b380bf13a902de0fb8271016d02fe07581a1034a02fa05bc0eb0bf617b40d081a51002202c0eb81d505da09a41208247035e0b440f0876b10310076075849f0342069405b8185005e049428380d3003a34e46958c551112137463e856304fe353a00ec0b7005e0f3c06880eb003a003a069c1a5034203ac05b802f024a141c0c280d31ace13742b1857300920d2c6bd40d381a206840d280eb016e00bc09182ed024a141c0c2849f07820eec1e283b301a6306c67d827109ba202c89b857304d2478468d40d381a606840d280eb005e048c092839d030a17b40d381a30bea03240af89db139227941618135026e101c3d687b313ce00fc03a8077092e0a7c2be804913d622f415f858913da114c1aa81f2816f03441298d031ac6127c129815f1b9603ac0d381a1034a09ac69a8027016e048c13482ed072909ae24f80d30066094c1cd85fb034e068c2ff80c90b1e2792068c0d30066094c075849f034e068c3e4826b1b9636b40fb826d052e0f44068800f004e34d420582c081a301ac2fd85ff00320342205c3d1034e068c3e48dad01d6003c2728121048e1dac1f5c2d106390b0604d80d3034e068c3e482531b5a127c6e581f7078a0f04019822f02a605a41ef809105821fcc26184b8852f127c6e580eb0bf617b40d081a5103209f6176804c84db03ac0d081a5060e04b409382cf1c06141c1a583dd1c2509ae0d281a101d600bc092806b079e003c00c812305da141c0c281a703461f24069849f07820eec1e283b304da47ec2ab826a84db09b46e485571b5509b61368db109c20c52136c26d09c2373c45482c284db0f6c42a88512302130462a8dce81a7094c13680d302a6004400c850719a633046678185052e335a136c25301d6127c0d381a1034a09b46e58cd300420724176827d002a017c1dbc1f1009909f61298d0304fa094c1a58e1301d606940d081c9067237a42fd85ed00420e7409285311c1e141c1768d63076e134426a83db109a213c42988d70fc60a9c371872923110ede2b184d884fb17b468185f5009216046f4846b1272358c123829884db03ac0d381a107760f140d28185005e0494283826d04fa1e1400983b704ce090a1dbc34b076e37b4683846b04e50ede1db83dd8ae613721dbcd7b1bfe0a5e2708de284fb335c26e85630ae609f4024401d83420694075802f024a06141e781a70bfe17d414b80b7080e103400e840b0476128c30683eb08ed09b6075802f0895034e07581a703460244069800f008a00bc669426b834e068c67687c91aad094e0d081a504a60bb42c2812684a7127c129855d0002217c1db840084a7148c07581a1034a161c2838153024e04940138253058e44ec5d0913703ae34f413481f103ee349c30981cd057e0912129c1a5034203ac2c38507024a148c019857b07f217ec2ff8c5510be1004129826b04da14f422785830402130a136c6310b05) (ReplayFast.packedGroup 6 0x14614386a100d1001e0378033003a0f040d081a307660694003847d08d601b40288d1f02be0dc44a08a991476351c081810123a22be456a8ac30271014623580330002215443981a70342068c0d2817900a22a6403c815f1ade33041ae812f002610646b3806100121c7a038c17902aa0944064406d85861ecc0368d271a3e452c6a1406d806606840d1817900a22a6403c815f19820db46ab4051834e06840d18051153201b44fa4051834e06840d1807300e2276a003c09f006601bc0d381a308fa001c3e48050800f01bc23e809f0066001c028c0c319d1001e037847d013e069c0d1809500a2091c003808d022a349c6a1856d08d234f4689836e822b00cc03780c3850e158c13f408d834e068c04a8565048e11f4061834b0119030e00e8d271a8632f4234828c813f01bc0d381a306720b0c3fc847d15ca02346748d2b012a1f2412385650185023602482c30ff2000442a88730bda17d42be81a70346027c0468379012a091c2b2871f19ba36e45a18dd6811b027c02482c7227617b42fa857d07760f1467d808d04d20452046c03316320c6c0348d191a0612042938a1f0c4a1dc4208808d0ddd027e0198049058e44ec2f685f50afa027c2fd83c1034e068c3e48cfb048a09a458c831b1a32340c6cf85270c4a1dc445780f38e321bba069d18f0b2d01be2f681a70342068c2fa80f300de034c2c08049029a0254028823b000602f42f685f50b0205640b0813500a6135413784690aea38e20b0c5751a9d056601982871a8618cc23482d8829b00cc0d381a11a3615d41438ce9000221cc330848102f5034e03781a10bda17d42c08033034a11ac06981531c3e15c40a641538cce04b20a6c4dd16ba040c53c41398dda0c2a09bc56f05b104d60198135024e387a09ac0330ae20a1a096c57505b1049e2ba828681a7014c26a826e8187349c5a18cbc80df03cc0938cff1bfe17b40d381a10bea16042ba86670092034c00082bd10e61f8c231846102b2120403980c3047601ba093cdff01e617b40d381a1034617d404a8091000616042ba804901a608ec05e41118a261372079c5ed0bea0ce42c08048819305e46df82bc813b116c59b40758cce2342019c01d022203cc691809d08ca00cc6ce8615025a0fdc00c8cf1002a33140648d53024e091c03a412d824e007408880f31a4600cc6ce8615079a17b42ff85f509f236442be8571009208ec09c91eb0925049e00e809d034e068c232809519e211bc6cc4111803a02740888d8881e7007404e8465034e068c4648d991c6e11bc079412585a21b92090c41f1c5101460d381a300a1027604e801d0242348c0928d8d090a117c0008872824b007409285630aea01241a58da0824b0274230886902e600746cc809d006636741e081a703460eec2ff85f5078a0ecc30786170c2a313c6be8d8908ea18dc123824d012a33c2090c01d08fa36842ba81a7034224a46c1916d013b00743328d98806b0c2c01c4033803a0f040d381a307761a9c019803519e21f24175406ba31e0ad201ac01d1aa600cc168803507b2362201ac01d00660b4403585630ae2364402984d5006901ae00e8d530d4e0f0401983bb05d601ac16885ff0bea366423d846f0cca229423084d5146221a2047c46b04dd01d60af80750f6a0af201ac01d0a4a354a019c01d006636240478035013a33c201ac08f08ca00740d381a3012a354c01a82471afa0ddc406411188d23662047c08f003a00cc6c486a70bf617d46a98505050a068c0d28be315ee03c453b409d88e23662047c01d006636242768d5280a30a140484033803a069c0d18d5300a2348c0198cf1003200d404884e51afa119412382d31b3211f43328da10e8a16f2019c01d011e354c01984d50a49023e00e80511a4604446c88d5305a635f43b580ef012e006c1e6801d0782069c0d083c5076624a48a4830b159208da028c01d022236446a9808f05a635f45d4876b012e186400d81cf006a0ce417681f1048e33c40af801d04e20b0c028880b0f6601d4064809d1846074c6c1408f8066135400e8d53011e1494678408f803a00d46be8019063a091c27240358346069c3e44033803a04446c88d5300661a9c0d18ba90ed60f7c02983f5006a023c35680f70d5e2c52047c1a3034a17e43548444806b0eec2fa87350eb900ce00e8d53034604940d28a5d03422ce40478121022236441e686a717521dac1ef805319de0fd45f68be90b820e24190854d03161fd43d5813b006600d401b82c310062f843fc817d1882060c6be4125803a04446c88d530d4e068c2fa81a505a635f45d4876b07be014c1fa8125024e03c454086ab1505049e58286ab160d049639a8bca811f00746a981a5034e04840478cc50f0a00746c6809b0bda068c2ff81a50926121453e8aff01e22f9a047c01d034e068c0648cf100320b0c04787f9048e20343e48d7c8243069c0d181a5141e27a407889d2822300746a980f989c60c4a079c7c919e1034e00e8d31050e3622044c809079e00742f683c10bea0ecc1a580490c4e034c18587710afa1cec044870281a70d2c02485ed0bea00e42be40d1a2760a9205fc27110b901de2fd85ff089e2b24224403b86960b3a01cc34b22a5009e0d381a1037d007601c80eb0342069400e8307025a0e74127812703920b3c66b802719a6141c1a58cbd19ce))))) (q (q (q (ReplayFast.packedGroup 6 0x7e472d414fa022406c2879012829b122c036414989da3b32021c39300850516317841d17d61714036413980aa183203cc621100e14a403c810e826b086410d804a822b129c22083f2821f133c32184d2821315bc174410785ae41f2078c0f1099d041616782cb07f60d84025410384023842003c0070351040600388aa81e7001c0c940f1800e0952070c0070379020600380808193001c40940c3800e228a05bc0070291024e0038092814f001c3de409f800e062204ac00704c5024600382168117001c65d4089800e324a042c0070a75010e003804280f3001c2bc4073800e1e22038c0070f0d01b600386008097001c1e54049800e181c20b85c517d6133c3d1866a806f0bb4283856a806b2dbc6538b18806702146344027a2ae0aa200ec6190fad001e019801d0bf617b42fa804b00e614e4003858102d2009c70781c50222380a013c5ed0bea001c2c0804b0bf600740398539009205a401983c7067204d401a80730bda17d40038581009617ec00e8539076601240b48339026a00cc1e383c1034e06840d181a502c224a4185802707922b5a013c0730bda17d40038581009617ec00e8539076601240b48339026a0584013801f034e0684494837b07820c2c01983c7034a053c03c8b3f149227dc01b82ef19c500d61d980070bda17d42c08049009617ec00e80730a7200cc1e081a70342068c0d28a8516ce2c240808c0906160afc4948bef01e2347a003c007006a0064036846508fa01c46a180778cca0bca038c0730096000443980711c1e38d4242866508bd01c6039800110e617b402585fb003a14e40388e090cca0c5c2308e030ac605a2038c03300b314641784035803a022c02583c1076611f40388059006901c668c8d4b1aee057c038405988fa022c0198077058e44fc02c84d50a32022448d886701c10226003808b00b213e41e083bb011101de23e80768117016426a8073009600cc0458e0f1c06023628983148117012c01983c7058e0adc89f91810982219c23e8d3880b3016413f407980660f1c187405980e6012c2fd801d0bda14e400383cd006617fc2fa922f000a016420c847d00ee0b1c89f81e30786100203bc0730aa601c469a4073800e0f34039861923d501ce0d28007034e1e14025801d0bf617b41e083c5076601dc29a808b061608bc046807300f200ca045c5ed003a17ec02580770a6a069400381a70f0a0f14317803116e2022a046c5ed003a17ec29a81a5000e069c3c283c1078a0ecc185822f011a01ce04886110c4210d458880730cba000c00484890d7a0b2a048c27919b233240fc8cca811b00cc0d081a5014d01e603c8107020a47da03cc0330342069452a8101164101de03c80ef000e17b41e083bb0bea01dc17584f90f7501de0038077034a069c3c2804b003a0f041e283b30ed60c2c317803101170a240a2407984fe001c02583c1077601e4459808985d61c0a03cc5fb0782001c03b8717079a00741dd83b30c0e18bc084830b0e6a1dac8b882ea80ef188455e404b800e17ec1e083bb009601dc07780790c56149c0b4883f01120bac5d48737159203ca044c007079a18ac0c140798096001c564807700f2001c1e685ff11c647a203cc5ff08fa164203bc04b0bda17d42be827e8097001c1e691e90bda17d42c0804b000e1864308808b021e002400186150782069c0d183bb00a605a417583e707c6149c165858d012238dc03c82ed012a027c25180890939012e2f685f50b02012400386190c22022c0878009000617ec1e086150e32181c1e6801d034e06841dd83c507660234494802b2292191403b86f505da0afc14784ff04820fc41238465016e36e46e2804b1b7902de1dd85f50ec20f040d183c50766069405b821f1bae376c6f2820323f502de0d181a51c4e33646b582790e6102362f685f50b02012419c827111f2001c30a81351a9e350c6a381610bb1022e00386110bf60f0430a87190c32181c00e85ed034e069405b80490672022c00280ef058a1bd429983810da21e1413a808d09ca091c1388801018604d469340c3800e184430a83351c4e20346b5408d803a09d4003861906ea030c138885d013d022e045808c818704d4674408b800e0f3400c84e5011601b2046c0070c220f0430c83c50c2a0eec17582cb060a08c417683b30066069c0d181a5011a1e1404a809f0112369c6ed91fb1996322c1698131146902261dd80070c320f041e283b3011236e46e2866305e5027e0038611078218641e28231077617d430a87610346389c7118e2d19b235ac3a2827902be2aca044c0070c320f0430a83bb05d600cc0d2821f03f209340448d6f1c6204c41698a4c812b001c30883c10c320f14118861507760bac01981a5013d0236003861907760f1430883c10c2a0bac165830504620bb405b859300ee023404a409f99da342c67d8cf51a2a32e416981f90262293204ac5f5000e18542fd84ff0c220f0430c83c50462164c1dd82670bfe016423d84a5048213ec24e408d800e0f3402983ed001d022665c824d19b901e60d381a500ce043c03040738c4200742fd85ed07820f1438a85350cba10fc1fe822e80df0ce41688ba8800f0a0400340518cc60a9a003c00700de014423e8d3080a301bc1a580490ac600cc003806f011201442428de880e300cc15b87e500e101b60d381a30121) (ReplayFast.packedGroup 6 0x2fc1b890a8823b027c0a8815506e2015c02a80ef21461de408e8663056905560a8809f06e21d340fc82d300ae0154000888911aa0e0a0a8c09f00ae01541b8839b214d0476851816f21f9027e02a82430c2a015c308910101de43d427190ff04e2027a06cc2b9019501a60c886110c0e105c60f843308b1015e00482430322184430380eb01de015c8f0834b1afe05443b9818101b2105a02bc2430c2a0624308861906e201a411980090c0e001400680a501d6063c07781550756015c05f9111023a3dec88a8ea50e8a05e40fb8b2480af0bd48578f5b0f42015c476838c82ab0dc4002800d014a002403480eb0c0e063c07782430c220d441c4815501f23fc21e1c7790783199c15a415585ea090c3088619046602fc0008057111202a40aa8f2b071a19321a8c371048618541a8838980120e221dec66705e50e360bc8b228713181c1c44351a1920e348964181a3c20d2c34783510e8101a63038009048610dc2098481000a00340528371030203bc121861100d23eec05f8fe080d30eac16980ef077a3d6c03487a0877b03bc1218611077a0e3488843bd83f231043fc82a90777199c332816f22350eae07782430c2a184485980bf222506063038009048610dc20984811726141c1b883ab0302090c3088615077602fc48690c08303138c1698b81071621fc0f887cb03020f521ddc90d22450eae1d580bf121a3efa1d5c2430c2224347f5438b9882233c5c0437d8486181c0048005086e0c742098d9b001f003c647431d8486181c21b8b9306fa15541de406980d21a6c18e438389c602a42b18a650d6a42ac3a187450e7242b20c7cb7719c2063a121c0ef007a0eec1c5838300022224121860f007a015400485710152434c43086650c0e0d621c5c3c307060f041798665007a000444480bf07160eaa1e1c371007a0f0402a90950012181c000909b0cca223a1e0c03d07770dc484b838d21b50ece2b882dc87572aec30b90ea875319941bd439d87c202a21cdc1f90e990e563bc82b4871b19941c7438b8ae202a21c4c66706b10e0e01e80551f8e103c1bd86651f990e0633282b486f7181c004835884870dec19c803d00aa433c303800d00120014121824504d202947b480eb0702408a0a8c8430ee20d440a8438187020b2417687a7058d0e0612382d103860c74832437b807a0dec07790d886f715c401e8055219e03ac811800d000a02941438f6886f315bc14e43778d921b3c2ac8c6082c7058c16742af8852080442083a885570aac157864e828b1664132814486eb0cec5af42c5805e185c30383070a060b2c29786f5138e0b7c38c427b840a06ca0f9c3cd112102b633280ac81db09740f940a580560292066c0ff019901e60768078828b00c40a240e781d6039a105c0d70415081e314820682b30cac0ac4141804205020c2c4f9030904e600681388323189c5dc402980520642062c27b018906ae00981aa82f70c940bd428d891e0b12109c367051907ee2cd81fa834703b40d1411f8c52047a089c4a908fd027e400868880c310e404f400f8c12181c0128415001e01840898212822b188408a43718c52002436882891a1207ac3a4817b048909361268b42826f198c23781368567172c2e68698853b142c262414f829e0a74855851121690a7628985192145034606886a282b30acc911415582aa0a740ac436fa06a12147a2436d8c56149c208435d97060a9a131c58d060a18b413143218ed60f7c8e586f70c3e10b218dc5c30a7217bc2c0430b8102091201cc039016e1c0a16cc2e105ca012a110c32d1819025602580950442071a162c02b183d0b0600f80dd01950afe42a918f109a44ec15dc1d701d313bc0d94033806603a425b83f2853f00c431781ea82fb188421a86110cae10f4385855902f9045621a8114853b07dc1028fbc852f0a547d0902709c240f214ac2951f3613b4810429589c6137c7cb41559cc6055472c428d8e6a247a142c0ed005a0c0c140c263059509fe5d3928b150d09e61698a6503f2241446a42758f9e2352136c41f187909ae0fc890084c7058c8a9425597e631841084163841e07bc70b816284a70a74137845505e5094629084f500d906be0d78a64849f15d41744237a51a2a1a0eec03d0373107c0dc8a86822b184420a8413022a18440ee4225882a0894209414181da147c0a081288213199c084423181d604a42b086f4829b12340a6422f8cce1214084421b89be0d5a10cc41f1809001e077800681af0bdc06b42178bee21e2101c4cf03ff105c5f585c50b32099403641fb8b8a129c03641f384b226cc02541dd8b9603220e9c611002a10fc59887ef07fe153c2d085cb022a01b2071c3cf01c507261c581cf039a0c9404441c18ab222720dfc34b00870b341678323048a010c12141a5834a07520dec62f195906e62838c3b07b506de3328469063d068e29481a2835f20f415440498092134a0d4c28909ae1b420d3c66706190696050803e8347134c017804883430afc360419d8606316a0cbc2bb03270c94025418b804a1fbc21b8bbc831306743ad41858c2a2e5a0c1c5750cce0ba20bec611091245fc533800306662bb4588417b87160222003c00717e500ce259803282c70d841c6804a81e7188c181860f01e618320b0c4f11809042e17785190215030e27c80c282b33e9c1008fae82ab)) (q (ReplayFast.packedGroup 6 0x463c89b869b101903860208165001e07dc05584d5099e141c484820f10bd02ae210804102ca07dc1bc404181563c2c20f803f1e3e0104201885722ae09b4766404181c23c540558f0b083e18c40208e47001e141c2678125003e3b0c26a8147890a1c12092c03f07a6186c009800f196d03860558f0b083e00fc1e986310c36010472380131e3e003c3048569230e3b6a055c03f0c120f4c318861b0082391c009800f1901011e007816e808300fc78f800f040210ac020880b100a46fc4298837074232cc32084d51e2a1bec26781dd1e42149c78540418856080401f83d30c62186c78f800f1d9a13b470a8c3d114e3c844268edb058a44fc3d788411e1602ac4a3403f8d4e278c0418d0f1a22011c723827b01c23bcc092842b040a113415a82a50f62463c8da8841007e01045a18ba10c7e0a8418c835503320dfc3ce4125808e391c13d82d1001e199c3728f22815700fc0d280aa820b21743bc91bf10a60aea070c3630d4e020c0238e4713c6081407084d5114e3b32070c6a7008e391c13d82d10106278c0b18f1511d23b32023c1471e1600940238ef301c21354082837d1e29038676689e3028e3c2c01280471de603840828f150d4e020c0fc800f06ae3c8c09281b30fbe20043fc88870552115c59b41058d4e020c78589e3001e068c02481630a4e0b4418e8f2081c3003c30783d30c2e2e7416582ed0d4e020c0238ef313c6031e0fc804c808f062476d81471e16027c79080251d9a07ac0638213008e08dc400850d1e29031e0a38f0b03d6009426a84e1046e3c52023c6a70106278c0a38f0b03123b6c0f5809f1e42009408282f705fe0bb4307800f0c0e084c11b8f150a26312c6f188810832235c20a86e1008e2ae431c81b305a20b343658367018e04d40708066846f041417b82ff013e003c039816305ca065a109cedb1e42051c7858025001e181c132823708320f6c428918118963c541098048846f099420a82250427148427b806c83d710ec2458bae828f181c1b28f15028e0d447798023050a098c76d85191e41051e3538083083e051c26a8236828f0d9478a814705a2058e00784d10c1e0b341098162828f1a9c1b28f1506a23bcc011800f099e13442e183450106107c1fc89e30c1e181c0d981f103da07ac1768189150e09fc186885b0a12098c17b8f210a72051c37085f70aa218d46bf806708aa366c62643458d4e020c20f834486cb0d94779837b06fb1384766437b8d4e020c4f181f9083e0de600782bf857e0f6a1b2c6a701062b741b1c1891db50d464f186a7010607e4007820f057e217c0ee431d83f20bbc480405585b2015213dc9e30d4e09ec7664283952e3c7a13dc08304f61fec3d7913f040a003c243884709aa138478a84cf0a0e29fc0d1cedb03463c2a104c50f06f1002e182820d23d2002c36841df947a08220cbc6070096081c14181eb032e077a106c289001e0c1410682cb059e0cac1a3808a84e70a24303809f0062015c0d488f30413363c20b418f8a1e138c18a4181890a4702021c00f008505be293804882cb3c64074c6131dcd020e04185dd02ca20c4242800110e619841638dc301d22b2c644826923c2296c89640e982ca20c400080e9031e003c375831d04110596074818f15a2003c2eb82090a8e200440580a702dd03a6430846b02ca03a4012803104122b6c138880106a103a6430846b001e181c074883104e609bc000841909aa21cc209848108ba158c2688365149d03a6430846b01d1059641880e981061774430848505e209bc00080e910e6293c25e845c81d3003c1788c3f04dd020e074808315b503a6430800f0c1203a41048ad3031e11ac15b826f02ca1f9426a84e1149e13442b18ab1231103a60c08831005603a21a8cad103ee003c5a181b3048e0b44120826905960bb42ad40e982ca21840748a4f065b138418940e9801e01240d1850715962b440fb800f05860b543fc80e8864f13240d9418183020c76430842110be215415dcb7505690ae619c80428487200440586b6841f46d48c7800f05750826759860f1d59063e78f860f1e3106260168303020906068da918f15a2020c0b7c6b715b5058e07784cf0ed61b2c19486e9041105560078151857a0004436811d90aa1c7a082c00f0c0e037e0b182ca806f003c303803100ae00dc02440d987620362063c13518d502f60078327065a0b2a038c23f00e20b32058c6150c22238c2fb81f2813f181c182805680d31bec1cb86de80af00c4107800f020a385c165405594260b2c17b804a801f003c02b82430c320154034809b81d64002034c00f013e015c1218619075202ea007c0c7001d00f6219851d0829003e0a8809f00ae090c308861901de41ec01e8f4f010641540078e7d04e208044058051125a0752007c11d01fe090c30c8009063a0df400780bd06c6090406f8266801f047407f82430c0e00240028437082602c4007403d82a2047407782430c32015c0bc80090c0e03fc04d818f007a027c30a815500d212340c04155a106062406782f5097d00f602b803d01de2a7a0a8c37b023902a622d80a8823b015c12186150c32015483a8fab01de41bc1d980c78cca027e02b82430c323ec412180570c32031c121861900ae00f407c8aba80af015c02a809f048618447eb8371017e3ee204fc09f00ae090c30a8055023a) (q (ReplayFast.packedGroup 6 0xa2417e808a814300c40d48ce50da20a241fe80a103be1a4a01fc2810c1a0bfc17b80310512339401f8196840b05341034203890a251a0ffc33d02a107f645882a483f707940df40db807a149c09984cf09e6317c2e380da81cf141c07341f5836a012a012c52702d20f7c0878c5f03fe0db462b85e9004a1142036c3cf00d9045e0fc888b09de045a082c41f020902de05b803a83af07c4450417d94ce07f40be8b9e8253143c26e406d8c1a075c094403d80da00f20f5c6670411019e0fc806683c30f048da866705521fe435b41dd8a0e31f205bc28b016d075e00780b7869602dc16641d585e60c2413741298076003c30641238246358409441c1a3021f6204fc3cd013d03a600a850f01d101569038054813f027c6ea41ad860a037a0d2c2b50552320c8c7883709aa20440d941a385b20b32064c0150c5610dc01280c8833718541e691ea832b18ac0028009019310541ba852d0191062e28784291a4229fa0c4c4e305a631041c589010ffe1b6441041318a260bbc43b91c91885019e08b82b505da019a035c06b049904766598c03182d046e21691ca8187305c5cd81b2807b030c09884ad007a07ec20b406d8a4e148428e861509f2047408d806c830b303c025407d81de14a4017820300f905c64258c5e81c7184c071416f8ed607245d441658c1e038a0b1c5770335058633282b082b30d2c49c81590591052646d84dc828f10a42158efa828b135418940db8dde036c37b41439d163a940fc8e7c82830d9c1a64049801e0122041c0ef010504ee2f285e709fd04c627c84cc824b12bc223411d8c2a10142d3859d0309046e218922507de000c2538b5e81ef0014007922481eb135416880f701ea1b34367856106e628ca074c2db15120582070c8730239020e31784cf0106134a069c62d0266149c04184ce81473bb472182011dfd028632984fc81271c046a4408d88d219fa043c347009501c61a08369047d0106007810d07460a1a01fc00f068201c201bc4df093222b2014c03f02ca2afc77380411de6050401f8abf02ca391c215816300823bcc014809f1e421bec07489e31dce035c38981891db60f4c766814309da04c461e8a81109a140446b8036805300fc55f816500823bcc0c48edb1dce035c0b183d313c603a43038f0b083e15a478a820b0282391c1d38ecd028613b44538131028e29b453a8ec3109218d40148d5914e5020e018814480d30bbc28c853f150d019e06982ca80af46d40d981d705a20bb43b54047801e0b34167811b06460eb4175403f80ce011c76180570c6206b40b186a70c3600fc30380691e4609cc2ba8ef303f211340a982e904d2028c0508465090235b40c5869907d208cc49189ee80d3058c353800f06960b341678c1d05da1d8c3b880691e41019e0078667037e3c8a023c0470cce11f47914047807e181c015804706b23c52023c0570c6206b40b186a70c360f4c01f83f9001e068c02480470a0e3c843a8813b1de5015e0b780e100ce3b6c0b783d301061a9c0d6803f001e181c77985b50062027c02b8e471e420bb40438f150092141c16a8ecc810f137c046406782de03fc0c480671de5010e1a58042807f024c01f8f2080b70f6c283859e807f04940438f0b03123b6c28c803f1c8e0e14484403f87a600fc0d6805b0c3504960498087001e182414181891db63c2c7808f210c22146478c86fb017a05c472340bd840a0852049c20d010f3bcc7858093010e1a8c40591bf10a602f40ee8093010e1a8c40287f903f20a0c6208ecc817b021c04980bd1e2a024c043826b05a21a8c4058887024a373476d872d0a1e078479041258126021c351828304d6087c1aa8805106e07e435686410c7a108c151869f032a233205ec6a3236a02ae0d282b48127021c7798f190c223c0405e8f1501060494766408785da07547798f0b1e321844780806705de3c8478c86111e02020c0a48f190c223c0405e8f15010e141c30882531e01021e3088f0100ce03fc00782cb059e0d8430383df09a61bd419084d50442070438683910156024c02580871c8d075617681d5001e0b3c1a58ef90cce0ed20eac2ed001e07e40f581f503aa1fec19341f5801e0b3c165834b05a23c440d987f90cce0aa20ead13b03aa09a4420913f0c0e107c200863f090223120f5c28305da003c16582cf03f20d8435381ad05d606b41df82671d9a310437f87fa837722b41eb856a834b215442f841f16e90666242838682df3c643088f0082c70a0c01f8f1e8283003c3048013194104ee30382831e02184478c839905da015a070c0e101f7199c1c740e1817a3c5401c8f22817b00fc78f80af89be0c4a033c03f1e3e019c78a84df1db6010478c81650c0e02f40708e47087e3b3478582d3015e143c790827111a61acc37c80e7860e1bd2070c03f1e3e019c78a84df1db601040b2800f0c0e07dc0558f0b005e105420c82be817b00fc78f80671e2a01040b285071d9a02be26f82d3117e0e2c6f188ad03ea07dc43f87cb0ff220f407e80fb101a2f942ca835b0a9604ec3ea926d06ae1d5a033cedb008205940d68f19007e3c7c1e9800f0346038472380211d9a13b40b182ed0282454c165873d06c2141c17583bf017a08b4073832f251e099c20c80670cbe06ec057824082c700fc78f8ecd00820594092c0391e46199c15282b52276) (ReplayFast.packedGroup 6 0x43ca04cc1471dfd01c603880db10120264050c3bd1f0502660d488090016026481d903f0aea0a6a04cc00110be21cc24281b501324482038c0a10047008c36885fd06e20a2417f8135068201c416640a18016036c0d4811501420c447a240a18352202409e80011112217c07b80a114fe31f489541158352202408f82f30622076207bc22f1d6d02862888196813f027c31788090141036e06d80a700163dc44048f791eee06a408a8f3e81b7029c07b90cd027a05ec0118e9921ea342412380da81ef002c053880901ee435486b81150352407a08ac51307b903de09e81a9051205ec0118d09048a091c19c81c5050e40bc06d8e6a81e700c4314843516ae0454112819d01e61a1c07b4115822a10d421785ef04ca11cc11b41b990aa217c0dc4075a12601d480541d98cce3d1a03ac51100e90556242815483af3ac421090e8837b107c75741b5890a19820d6c5752311065e1fc90451ce60dbc0ec417b8512342436885fd02f609120cac88d04ea218a0c8c88910aa176a0c5c4211af10616214835c8087010c19f417d8ae213620b8c57510721fa48c441638aea0cda0aac2f107460ba2029c0531a7e05a20a8c57102510536100818a82931c1c7da40c985f60322099c429061d016e161830f22ae016a041c5130105049e0a482e881c713841ab40e1804a029c82a40df816a083483d40db84e2200447340c985c20b2a012c02b0049024e0498ba081070ad48da82ef1886075c0fe407d802e136a039c46b117620e2030c46b02a5012617387688083004c003403f82d205c41ef402580720094020403d839a08ac0e74025807203bc01e8627007e038c012403f879e189c01e803f05e61994333860d0c3243b201fc62700fa03bc01f82f300aa018400081e910aa141c0394027804e0f6a023c6650cce43b201ec03901de00f43158025007a149c07783cf23d2043c024403d807a010631982f2807b020c01f80470192189c01e862700fa03bc0b980db0082000483580e1211d036e81481ff2091020e02380c9007e189c01e862700fa05cc0418001078240ac0aa904a819305940234073821e0322023c047007e01cc069c07905e501ce039862700fa0f3c306804100ee4122039c62700fa0f3c306808300e50106077804105da0b2c16782d1067237e409381f92255020e177804181de0ae402040798cca199c8484047807e0f3c310807905e6074402a80610c1a0bbc0238339008101ce17980618cca199c82540558cca199c8974049801e04cc29384cf0b3207ca01fc073010614740778061007e012402a81630409012631780ef01a600c406f80830a3a318417b82ff03be01241dc82e50d4a2ea41b386cb09ee0542024c0d30062079c02581970d8e081c27b814c807f01cc018862f01de037c17b82ff00c20f3c01f860d0092186c4e28184807f00fc039c03900e503261ef85490821009606d802480e7055c1794049899606440078049019201ca0abc6650cce4312071c3cf1b3d01860718631007201820a8c14d0d210516007819481b30ab406c411987720aaa07bc62102f903262798250818318b40d640ad8cce119a052c00f0515023600781b480ff0c1c118406187a203bc030803f00fe4264313807d01b600f430680a50672011a03fc0ef02a242e201fc0ef07a218bc01880d3007d01863108abd00fe188407783d1019202b4046852709a60f7c08784110b3201848f440ad81de054482c408d819201fc077808d02a23d7a046c07901de0594046815101824312046cd85203a360480d90172032199c2ba84690e8a02b423081570a8621a443784e7117213ac04686790e5e0924250824b0eca2192064c07f00f203bc80790a11eb2030615c812680ff1884077803101a60a040ef862101de00c414087eb01a6020c0b2807f0182101c064868717690326317829f0d26192419f40c1806218bc20981190c8e0cfa052d0151eba049c85f407f8e2a2eb410e81bc809f11ac18f402b8c4e0f3c052848f051a0a3c01586950182090425a804f00fe31a205ac065037d02ae1a5822c813703ac8054065816a083403280ab03ca09bc00780c9013605145b140c98ae204a4075800f001a09ca055c06503ca003c006820d015615c4088821281570194007820d0ae203dc088820e80cb02d410680bb000209c415b885f10161f4c032906301560cf48374065801e0834032906f01921d548404065801e00340048005041a47a48408065188502d610680b504f5083e0b9800f001a083a13dce7d001e00340758e670ae204448f48e8484e747a4805426f81d63ffa05ac2711016479c05a41e3862e2bf4189410b8a1e0a72032c1e300ca042a01ac51310ea2df444084810fa244ec01a40f78a220c3c18a841901ed06260fb818884d70004439846b107231241374269879a13a2133c51105e103de26a80f6817b1bec05e42178a321d420f9c06106d902c61e691e9092a07cc10b80b084c712145e142538e7616743b0424d88ca2dca11bc61107dd08b660e82cc844307e4603421f8c2230c210ac081047d084e8f4906a841f47a483b420d84e2202c1a5893923c2091c134913705da0fac164420b85da2e820f4c2ef0219077611c81e8835300b418186d0823f143c17840ab800202aa084c66702120a9c240888703ba1072089c56f0685022e0898ce5023e)))) (q (q (ReplayFast.packedGroup 6 0xe402d80a701de0f44050806f00264524020807f006201fc07780990156000420f803f10be2bac7c3407f9eda43c4333816280df028402d80ef07a201bc03f808f17e6185c17380e503ce47a41bb408f81de00c60188fec80ff029c07780a302022fcc30b82e705da2ea40728339068e079c11a881718e20ddc26a804b00fe1ba412c81690296158c0f880d909b20e7c04740a3814602ac21081bc8147029c077809980623c6a037c0ef00de3f2c7e78e5d04022fcc173842905da03945d081e7014a2012037c099056e0b1c3e687e5227e01bc2838867016206b419c8ba902d60b9c7b64099814e03bc01281d11e06390c0518eff01320b9c054880501ca079c052c83711c231c202dc03900b5023e76082871db1016e06080a701de0f4402d8013229202bc353803f0a0e023c06280a508d612140a98b951fe1023e27680fb011e076c78e40c181de0f4402d801322921a9c01f850705e203ec7b740af81de184c11481ab05c60b7c0fa405b814e028406080ef037e1a9c077805b007e141c062846b02a602ba062cecb034e3b42060c0a101de06fc353803f0a0e03ec058ce97026643a204cc0991c8502861e88c3880b713b407d805b011e0282057c0311fe102ae15b830f0f9a141c03740a9814e03bc7818eff04162fca037c15f07be05a426a856301fa01bc26c407f8a56189403f40a7802e03bc042825f0482096c16f8080814b3cec0d38f3281431084724409f8cce40da03ac06d008e01d40cc409d826e3daa04dcf170cc63c5204acebf1c9e062c7b8408b84b2072c156823c810b01f412f868d0c26071c3ed824105960c9404a8dfc80eb107c33381d680e3094c3a0406d8cca199c88540598016050a029c0530ed5010e012814480774154005c4a9001500b6169812a8007000c0168f4f0072000c02c402d80063d44001802d00863d2a016c0030cca00ec7a6802d092a15c40858f54805b000c7a9802d015e3d2a021c2931e5100b6001803b1e9a3d440b09181005a3d542878874805b000c01d802d1ea205848c08571192202c201dc071005b000c794802d065a3d2a016c0031eae00ec333802d092a08247aa403b80063ca47ab803b1e96138442c8f508077000c7a6819b005b000c7ab8f291ea6008e27183568007008c01d800320de01c4001802310e20bca001c03b0016010c001807120a5000e00580430076414c7d3905f0ade000c04e90508007417c2b78fa7000602a482d4003a0be00b431386150005010e01d804300ee41ca001c56f0002049c44488730006093423040438c4e01b402140718c4e01b2021c079071d00ee011800b00764154021848501be04f408390628077002c01d807100ea414424282d720b101d624284950d86417201dc071004600ec03a84850ae2098c8cf809b037d01d60118071007612142b88a470c4a02943b891e5016e0d2c09a403b80ea121401d80cf233d01d6312848500ea1c2411780cf04c64674073900c80eb1254242822f20da04848454071804601c403a9063090a041a03ac0d303f6034c0388075023e41aa03ac6250ee204e4055407181a601c401183cd0016415410f80de80e301c41798665023e423a038c0d307f202c4283893b10cd010e4388485019e0ba201dc22f2125008e01c802500460ef483c40238072008a018c001037100b6333905e804701e4021400b805a01d40058022805b00c4016800b00e200ec7a7407180e200b401881d100ea03848374075801600ea038c00b005a00c4038803b20c501c6018800b005a01c401d81a9200501c6005803b0062002c01690810a320c3c0868421083e0bb473e846d20f500b60058031005a3d2c1a78f50805b00c4038802d20ee2024084909280e312ec404803100e206a41448085011501c60188809019e0442011c0310046202402cc3bd1ead008e0188071004641bc840880910e206a480180cf0a322bca011c03100e2008c83b802d890a20240d4807480470f343148ab5004600c40388059101218a404580eb005a0c0c13b81ed03de08e41988122811740040c0900c80b3008c404807101fe14dc01880cd0c52033c17a817916ce06341d783b105fe0162038c0f3013d00c600580310077202401d405985220772029c11b07bd00ee314828501de00941448053063600ec1ef4053804a05a415980528077043c01d404381de055201dc599033e1602018c03100762024050403b801600c4021880900760164242824f22410166333800b2241010e01d80310086202424281a9030640fa021c059007700c40538809077a43f2018c12f006200ec06d811503d603da01dc311006304bc018807100763de40718f2e806301c40f28031018218bc09781470086022c7a24043828e0314038403b828e04bc03881e5008600ec79f4147801604bc0a380a71eed04be005812f04ce05ec06d81a9045e413a097c17b00e2002c40482bd10da04bc8978109221105ee08f8071101206a40a380c5077a40da062c1a910120a2431486d303ca0f4c018829f18b6077c3a481f105fe03140258341047e068c12381b1231e0a5c0c841478ae2044209ac1a1059904560d4800b1e8903de0d48f4681b707ec038c0db00e203dc7b3800b022a06a4810411580b2437a01dc303007503de03880f710120ef47b740f78016036c038880900f600040948873036a) (ReplayFast.packedGroup 6 0x263c0e088508027181c314861d0c4a189c01d804b000a05fc00990bb218e42cc38390a88027181c314861d0c4a189c01d804b000a05fc00990a3216a42bc013c6fb083e09b4013884d10a22104422863b0d6219a485840138c0e18a430e86250c4e00ec025800502fe140400990a5215600dc0a78005214a42ac37d860b00621c4c32c90a5074e3a242158c50806f1bec0f281bb09de00da009c0050c4a187431480131de242f4287846b117d004e00286270c4a18743148607131e21448c087d90026086c8654013800a263c42891810fb23bdc42a87cf083e079443180051dee0b441658c0f059a07240b6801302be0e9c578404b800a05fc84e909f1f6e425484b90990df638ac287888110fe0b6c89f88d7107a29fc2b586dd14ca1ac474382ed05a21c740098d4d059242840e781cd0692022201dc6270c4a187401d8053009641848668071a19e3f1c02490d280a700ec029807100ea01f627681d480eb01c427686270c3a01d483d906f083e009c06f887080eb13b431386250c3a01cc0b38f1280e70b4c27682790bc243ea038c6270c4a1874196907f21f24474889841f03f2017481e806f81d600fa029c6270c4a187402980619fda3f6c7fb8fe51f662b1410c40538c4e189430e80531fc2016e7d68fe71faa07e437d841f042e19040618f9b116e0b448da822101a9014e31386250c3a137c0298fab02923eba029c61d041a014c02bc21b1fe1014e26f86270c4a07e40298fdd0bc221ec1cf82d11f460bb406a405383f20834313811d083e014c764404b80761874312804b1f523f2c7e88fcf041a085c7e9851500ce198c7e6404b8076189402590ef21ba41a410681eb21e1012e01d861d0096418c1cd90d880971894025818f20d5012e27186250c3a083402490e721d2199c1b5404985a6083427181f904f231041ce90f30ffe1fe442282a90e461ad201dc6270c4a1874314803b20a6425485290ab21523ee477782d3032900ee314817f0c3a189401d8eed20a2012484e403b80763f047dd8fbd074a3f0a01dc04b083e0f6c42a88510f9e4604422803b218e1f64859403b807622344318ef680770b4c3dc803a809742bc85d8ef120ae42f471582d3127a218a024c1671f6d01062c588c902d60984043403f809a13bc6fc401d81de07e40dc918f00ad001e333866522590016003834b01ca007430b82e7059a2c6c8f080050726022c0c98a1c803b001c072834b003a00cc00782cd05be070c10a40338c1a003405b401d86960394038868b23c1005e153888703c621d47e3850f1fa100261738617143a005c0e740078012001c020801d000a039450e804903e2012c1a3827d1635007602082e70c2e2fcc16683470682012c40b871102820842003c00905ce016c019800703ca2fcc16682ed068e0d0400e80c9009609641db814a803b0b9c1668bf30c2e01ba003c0090c2e05cc004805b0c2e0b9c03e81d1003a00cc003803f00c101be1bb81410ebe17bc12a4061857a0b0c000886d22ae217c04a807500c2118441c84691e2901860e2857504063aaa02dc2e70c2e004c0d58051039e09741af804b00b60d1c18087168067002430b817300120b9c0e8801d008e001c03d861700fa0bd4019803f057a21b4174846100c21214868846f1df501867b7809d1d7900fe1738617051e05ac0728241068e09641af804b06660ca450e800517e500ce1d3847921b23a5486690db1dfa10a42378c46803b185c00d889b012e005e01e833306bd00260038009002e00741798665140e0c4a018c2df05f2035200ec2f30cca026c030911a8013002430c8047071d00260048051003a0394040401d81ca023c1204017802e097c07280b3001e02341208085023200fa004c009008e0bca004c6190166006c30c8009003a226c6a882e30062088c0258081068e08fa018c009113600740e88bf5055a01ca004c25d00360024024808100360024024807e8013001c30c801b03a2024c04b803d006612c41d78325001208ec164400980620f348f4877705961a4c00480eb0c4e01ba03fc25904ba01fa049c25901ca0b7c0258347061501ce039823e811f096403fc175009501be34b80cb00dd01ce16f82e301020d1c495804a80df0cec249405b8bde15643af823480a30b7c6a640498c260b7c11381cc806304ec05c83f6800f00e4018801b0c3205bc16880ef01e2135400380a700a20124077866700b63b3c7f9846f0259016e07884d50a4a01dc78f40518062006c30c816f05a203bc07884d5014e0f441de80511fea199409e91e91fe206bc7fd40518c32006c07780f109aa05bc168852500ee3c8a024cff90a4a3c92020c2590446052a01fc2df009500c601c80a7004a00c40778049008200fc028910d1e1a199c1354051804a029c02883e500a701847ef4051877a3c42024c025006203bc02880530142016c0248e5f1fb63f5c5f982ed012611c47ec404980b60094235804900020d4c43980ad220901260128ea31d3e199c024405b814e03bc0128e451e1a3c245f982ed01ca12440f384d504690126024817080a7014405380251df63f1c86990d705ce0adc5d487e5067206b2028c0a7004a028401f80511d92397c7ef8fd70856199c2ba807280a3029c1f284ed004a39147848491020615141768f0f1dae14ac029403fa1ae09c402890d08063)) (q (ReplayFast.packedGroup 6 0x199400480bf224d00260b28009086a00540e98025002e3fa488d911f1d560e040fb8904802f10d400a81d3002e015433280071fea062475a4017886a005401281d30c42005c01788d8802f184400c80170cca001c88d80f91fe9005e00b876d1d5500667d2904d0e9e39d200bc0831ff603e48984015800a0a3400140099592001400480138056000a004c0250012004c010912d000e07e418b8271066a00fc45a867514f6010a009c01300ee3fd2009c02501f200260029083222a3fa41cd911e800300240028001000605ac00980270c4a0d2c0678129077a424a000c015004e004c312861d000215c409483812249005605f80088027004c00480190c4e009c3128607000a3eac1068fdf07a6199c3b68017002a397a00cc009004e004c31386250c0e006400a801b041a008c025910e80470834313861d004600c404f803503f201ba01ac667220900c6303801503c5008e313861d05de008c33380c70061008e177820d01a2044c882401b8026006400a80270012001431386250c3a182c001907720e2007c8a4806520f2199c022803520010066314861d0012001411980270026189c303801b041a00dc00c80231d4615bc33382dd07820d5c74f918f01ea06ca011c61d0c4e004c01380090036083400c80bf220a3c24333806b21fd006630e8627006e189410680230c0e006401e8049220a012e33381e2809304c410683c300de40da01ec20d077a3a8a01bc1f9006d008e1068ea103c2443a00dc0130012001401386270c4a1874305800320ee41c473d82010262400400d862700120014013861d20e239ec100862520ee04c48008ee1009a0bb407582cf067205f2004c0090c52009c3138625004601dc0a890c28047061c853401b80324542004c0090c52187401380130c4e1894303905320ae417482c850f0cca0a9c8df8a7f01d239da004c6290c4e004c013804b009218a431286270026009c30e80090c521874312801b00463a447478e5b09c60dac3328e8c8047189431484290046143c49d8c0480473f0c07c90c6803742ec07c8fbc80130024303801b05ce287401e832502b100260048023009e432485d90c700a23a3a027c04f1f863f147de8e5b00a3143c3338184809f138c1ab818f2195008e8568fb9004642a2004c01b0011012e853801b0c0e19940f140498c52181c179815700a2039404091e08077199486240278c52009c03b90b0804f0014013807720f9009e106861d00960eec1ca40138c4a009c00280130076012483190df041a438433383c101a2463c17785bf022d01260098027000a1894024906b041a0ef487940498026009c31383bd00920014830820d21ad01261de803b0026009c0028049016a41b2024c013004e0834287807b09b900ee0098027000a189c312861d21ce433c832820d21d207ac86c4013804e187401d8049041a004c025c3bd2229004e02480270c4e00ec009820d00960f0c87e404b83f2181c20f81a5083e1de442f885516e9012601d8027000a189c312861d0c1641bc001907b083e012c029804f1dc601245694053800a02d2027c027000a187401d907b0c4e41bc438804e8097189401d8027000a420430e907b0c4e41bc73e82af01be21c41524049800a420483d800320de012c0f8820100920162025c00500ba02ea024c70f00c6157c09284470be21c9201dc0490076009c00286250c3a012c84481b7211d012e01380490076189430e8105065a3fba024c03b004e189c312861d2206001483b820d0786443a01dc1e5037e189c01381510c3a079419680051fae3eac7ef866700cd00de0fb8e9a80630014838820d2209009e01386270c5200c484a86290c4e0d3c8534031804e189430e86290062427c84c850f0ae221d44408883227e1f8c4338a7f1eb23a1c147816b003e0ce41a5815b214205dc57191c08063009c0fd8629077a0d3c86240278c52425c31486272146187485781b7216100860029087041a44a2009c6270c4a1874314860b0026009c0028021006200dc01d8fe11f5e083402b403b800a016c00284df007605247d5403b89be07e401d8fdd02061c8472f86bb1f3100ee0fc84df03ca1784277839e806f00140304031800a18740188037065a41fc10683c3223d00de889876703a900c630e84ed006200dc169865b00fa444201bc4ed000a18740ea907a806313b400286270c4a182c018800300fa4204837810300d239f405d8ad2806313b4106807305a607e413c85e1073a15bc88740218c3a18a431286270026009c002860b0042433483190d921be3f2486e821703f209e414a8c410b7e1fec15786e71d29008630e86290c4a189c0138005004201c483040218c3a189431486270026009c01b80050c16143c01888f700763f2c7e7814d042e0a5472e80210a2a095a01dc20d0c3a138c87290f10ef21eda01bc0051fa241ac877804921cd00c6002850f00623ea47e58fcf017a1d4472e85150dce3e5a018c0050fb2220443f913b0ff200c483487dd21c900c61b5800500624194106866721d100c63ec887f107a220446b850f000a0124532856b05a20bb417780d51ffd009e303817f004e427484f8fb7212a425c84c804b1c56414443f82d302b9009e0ea90a3216a42bc7dd80272165004e31386250c3a18a4303803b000a05fc02580131f823eec7dc8fbd1f86) (q (ReplayFast.packedGroup 3 0x44b2003c667001201b4012800b0cca431488d8007008e0cb47fa400b8016342400780d701d9003e0058d090512091404886290956110a000c0010012003633286671fe9000633380090002199475a40018002002c0048269005605ac4648339048e003c00683d10076004c7758f051e22199400e802918623c72007c16b068e0a3c00f80410022037416082f9027e017c19580d4801b002400690e102fa3c12006c0090cca0cb488d400181de003c00680010c19004e26c84570531002601c81bf0002003c01940078c4e19947fa80090026005421b8017079e1d3440e8006802f07e40fb8eb0802700140094015802a) (ReplayFast.packedGroup 2 0x2f30012002c0ab8001000a01e413882428003002400586670cca431400280010c66000c003800d05e2141c007911b07a203bc2678169017e317c89385e70c3a2dfc09e873c801f001c00586670012199486280050002000c15b87cd04e2234c4008151065a00b402a8047092a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37692 : (runProg 6 (evenMask 217) (s37692,get4 s37692 0) p37692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h37 h50 h51 h57 h69 h74 h77 h85 h89 h117 h118 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s37692 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3495,Z7311,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z999,Z4792,Z999,Z999⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5679,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6568,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z287,Z3699,Z7550,Z287⟩,⟨Z1180,Z5039,Z1180,Z1180⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R u119 Z2818 119),(R Z6801 u118 118),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z518,Z3877,Z7784,Z518⟩,⟨(R u89 Z1399 89),Z5167,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2186 u74 74),Z6064,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3074,(R Z6996 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u13 Z739 13),Z4461,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1578 32),Z5360,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6241,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7156,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7355,(R u65 Z116 65)⟩,⟨Z1027,Z4863,Z1027,Z1027⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6652,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3763,Z7596,Z310⟩,⟨(R u32 Z1215 32),Z5068,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5867,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2865 u55 55),Z6854,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z558,Z4013,Z7832,Z558⟩,⟨(R u32 Z1432 32),Z5202,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R Z6104 u74 74),Z2226,Z2226⟩,⟨Z3109,(R Z7029 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4613,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5394,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6290,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7185 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3616,(R Z7383 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4918,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1856,Z5750,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),Z6712,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u69 69),Z3826,(R Z7624 u118 118),(R Z349 u69 69)⟩,⟨(R u89 Z1283 89),Z5104,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5962 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2990,Z6895,Z2990,Z2990⟩⟩,⟨⟨Z600,Z4156,Z600,Z600⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5253,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2249 48),(R Z6149 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7063 u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z926,Z4721,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5464,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6394,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z7224 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z189,Z3654,Z7522,Z189⟩,⟨(R u85 Z1129 85),Z4989,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5784,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2680,(R Z6757 u74 74),Z2680,Z2680⟩⟩,⟨⟨Z398,Z3858,Z7753,Z398⟩,⟨(R u89 Z1337 89),Z5141,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2145,Z6020,Z2145,Z2145⟩,⟨(R (R Z3023 u51 51) u57 57),Z6950,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z677 13),Z4249,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1546 96),Z5287,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),(R Z6196 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),Z7104,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z971,Z4755,Z971,Z971⟩,⟨Z1750,Z5610,Z1750,Z1750⟩,⟨(R u48 Z2466 48),Z6443,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3443,(R Z7272 u74 74),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7317,(R u65 Z25 65)⟩,⟨Z1011,Z4816,Z1011,Z1011⟩,⟨Z1798,Z5693,Z1798,Z1798⟩,⟨(R u113 Z2509 113),(R Z6582 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3706,Z7555,Z291⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5056,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z2002 u55 55),Z5853,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2830 119),Z6809,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3881,(R Z7789 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨Z2193,Z6076,Z2193,Z2193⟩,⟨Z3080,Z7003,Z3080,Z3080⟩⟩,⟨⟨Z743,Z4505,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5369,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6254,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7164 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7360,(R u65 Z126 65)⟩,⟨Z1031,Z4889,Z1031,Z1031⟩,⟨Z1828,Z5727,Z1828,Z1828⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6664,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3769,Z7602,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5072,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5871,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z6866,Z2958,Z2958⟩⟩,⟨⟨Z562,Z4049,Z7841,Z562⟩,⟨(R u96 Z1446 96),Z5213,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z6116,Z2230,Z2230⟩,⟨Z3119,(R Z7039 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4649,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1636 32),Z5407,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z6351,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3339,(R Z7205 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3620,(R Z7390 u118 118),Z175⟩,⟨Z1108,Z4931,Z1108,Z1108⟩,⟨Z1866,Z5760,Z1866,Z1866⟩,⟨Z2667,Z6730,Z2667,Z2667⟩⟩,⟨⟨Z354,Z3830,Z7631,Z354⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5117,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2113,Z5974,Z2113,Z2113⟩,⟨(R Z2994 u121 121),(R Z6908 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z616,Z4177,Z616,Z616⟩,⟨(R u89 Z1505 89),Z5260,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2259 48),Z6160,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3165,Z7082,Z3165,Z3165⟩⟩,⟨⟨(R Z931 u81 81),Z4733,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5508,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6410,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R Z7250 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z193,Z3661,Z7528,Z193⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R u37 Z1930 37),Z5801,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2736,Z6769,Z2736,Z2736⟩⟩,⟨⟨Z405,Z3862,Z7758,Z405⟩,⟨Z1348,Z5145,Z1348,Z1348⟩,⟨Z2154,Z6030,Z2154,Z2154⟩,⟨Z3035,Z6956,Z3035,Z3035⟩⟩,⟨⟨Z690,Z4333,Z690,Z690⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2308 13),(R Z6208 u74 74),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R Z3233 u55 55),Z7131,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z984 u81 81),Z4761,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,Z5635,Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z6534,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7277 u74 74),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3510,Z7323,(R u65 Z62 65)⟩,⟨Z1016,Z4839,Z1016,Z1016⟩,⟨Z1812,Z5697,Z1812,Z1812⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3719,(R Z7560 u118 118),(R Z295 u69 69)⟩,⟨(R u119 Z1192 119),Z5060,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2023 119),Z5857,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6816,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z541,Z3885,(R Z7818 u118 118),Z541⟩,⟨(R u32 Z1418 32),Z5186,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,(R Z6083 u118 118),Z2204,Z2204⟩,⟨Z3093,Z7008,Z3093,Z3093⟩⟩,⟨⟨(R Z773 u77 77),Z4561,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1602 96),Z5374,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6266,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7171,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z7365 u118 118),(R u65 Z130 65)⟩,⟨Z1037,Z4904,Z1037,Z1037⟩,⟨Z1845,Z5742,Z1845,Z1845⟩,⟨Z2628,(R Z6678 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z335,Z3793,(R Z7613 u118 118),Z335⟩,⟨(R u96 Z1236 96),Z5083,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z5887 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6873,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z567,Z4097,Z7852,Z567⟩,⟨(R u96 Z1456 96),Z5229,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6130,Z2236,Z2236⟩,⟨(R Z3130 u57 57),(R Z7046 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4681,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1645 96),Z5411,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z6374,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R (R Z7210 u74 74) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z181,Z3637,Z7491,Z181⟩,⟨(R Z1117 u21 21),Z4941,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1870,Z5771,Z1870,Z1870⟩,⟨Z2672,(R Z6743 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z372,Z3847,(R Z7736 u118 118),Z372⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R Z2134 u121 121),Z5992,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z2998,(R Z6916 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u13 Z628 13),Z4212,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),Z6168,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3176,(R Z7090 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z936,Z4741,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),Z6424,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,(R Z7255 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z263,Z3668,Z7533,Z263⟩,⟨(R (R Z1170 u21 21) u55 55),Z5016,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1943,Z5813,Z1943,Z1943⟩,⟨Z2748,Z6776,Z2748,Z2748⟩⟩,⟨⟨Z471,Z3866,Z7767,Z471⟩,⟨(R Z1381 u25 25),Z5150,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R Z3047 u121 121),Z6965,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4361,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1560 96),Z5309,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 (R u13 Z2313 13) 37),(R (R Z6215 u74 74) u118 118),(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨(R u119 Z3248 119),Z7138,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z989,Z4773,Z989,Z989⟩,⟨Z1760,Z5643,Z1760,Z1760⟩,⟨(R u112 Z2478 112),Z6544,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3460,(R Z7282 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3528,Z7329,(R u65 Z68 65)⟩,⟨Z1021,Z4859,Z1021,Z1021⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z6636 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z299,Z3759,Z7591,Z299⟩,⟨(R u32 Z1206 32),Z5064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5863,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6849,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z547,Z3954,(R Z7825 u118 118),Z547⟩,⟨(R u32 Z1425 32),Z5192,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z6094,Z2209,Z2209⟩,⟨Z3104,(R Z7022 u118 118),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4597,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5379,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z6274 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,(R Z7179 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3589,Z7377,Z160⟩,⟨Z1041,Z4911,Z1041,Z1041⟩,⟨Z1850,Z5746,Z1850,Z1850⟩,⟨Z2648,(R Z6686 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z345,Z3810,(R Z7618 u118 118),Z345⟩,⟨(R u96 Z1244 96),Z5093,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5954,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,Z6887,Z2985,Z2985⟩⟩,⟨⟨Z588,Z4124,Z588,Z588⟩,⟨Z1466,Z5240,Z1466,Z1466⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7051 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z920,Z4701,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5417,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6382 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R Z7218 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3644,(R Z7496 u118 118),Z185⟩,⟨(R u85 Z1122 85),Z4969,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1885 37),Z5777,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R Z6750 u74 74),Z2676,Z2676⟩⟩,⟨⟨Z378,Z3854,Z7748,Z378⟩,⟨(R Z1330 u25 25),Z5133,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2140,Z6006,Z2140,Z2140⟩,⟨Z3009,Z6926,Z3009,Z3009⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4229,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1532 32),Z5269,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),(R Z6180 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,Z7097,Z3184,Z3184⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4750,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5586,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6432 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3436,(R (R Z7260 u74 74) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3677,Z7538,(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5024,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5826,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R Z2755 u50 50),Z6796,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3871,Z7779,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1389 89),Z5159,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2170,Z6049,Z2170,Z2170⟩,⟨Z3052,Z6970,Z3052,Z3052⟩⟩,⟨⟨(R u13 Z735 13),Z4413,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1574 32),Z5353,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,(R Z6228 u74 74),Z2333,Z2333⟩,⟨Z3264,Z7144,Z3264,Z3264⟩⟩,⟨⟨Z993,Z4779,Z993,Z993⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z6560,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,(R Z7291 u74 74),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7313,(R u65 Z19 65)⟩,⟨Z1001,Z4794,Z1001,Z1001⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5686,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2501 49),Z6574,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z288,Z3701,Z7551,Z288⟩,⟨(R u119 Z1181 119),Z5040,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1984,Z5837,Z1984,Z1984⟩,⟨(R u119 Z2821 119),Z6803,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z519,Z3878,Z7785,Z519⟩,⟨(R u89 Z1400 89),Z5173,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2187 u74 74),Z6066,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3075,Z6998,Z3075,Z3075⟩⟩,⟨⟨(R u13 Z740 13),Z4489,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1579 32),Z5362,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6242,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7157,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7356,(R u65 Z117 65)⟩,⟨Z1028,Z4871,Z1028,Z1028⟩,⟨Z1824,Z5713,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6654 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3764,Z7598,Z320⟩,⟨(R u32 Z1216 32),Z5069,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z5868,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z6855,Z2866,Z2866⟩⟩,⟨⟨Z559,Z4017,(R Z7834 u118 118),Z559⟩,⟨(R u96 Z1440 96),Z5203,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z6106,Z2227,Z2227⟩,⟨Z3113,(R Z7030 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4617,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5403,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6292,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7186 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z172,Z3617,Z7385,Z172⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4921,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1860,Z5751,Z1860,Z1860⟩,⟨Z2660,Z6721,Z2660,Z2660⟩⟩,⟨⟨(R Z350 u69 69),Z3827,(R Z7625 u118 118),(R Z350 u69 69)⟩,⟨(R u89 Z1286 89),Z5105,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5964 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z6896 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z612 u74 74),Z4165,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1499 89),Z5257,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2253 48),(R Z6150 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,Z7065,Z3158,Z3158⟩⟩,⟨⟨Z927,Z4725,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5476,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6396,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7225 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z190,Z3656,Z7524,Z190⟩,⟨Z1133,Z4992,Z1133,Z1133⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5785,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨(R u49 Z2686 49),(R Z6758 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z400,Z3859,(R Z7754 u118 118),Z400⟩,⟨(R u89 Z1338 89),Z5142,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),Z6952,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z678 13),Z4277,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1547 96),Z5292,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z6198 u74 74),Z2295,Z2295⟩,⟨Z3211,Z7105,Z3211,Z3211⟩⟩,⟨⟨Z972,Z4757,Z972,Z972⟩,⟨Z1752,Z5618,Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z6444,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,(R (R Z7273 u74 74) u118 118),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7318,(R u65 Z27 65)⟩,⟨Z1012,Z4821,Z1012,Z1012⟩,⟨Z1800,Z5694,Z1800,Z1800⟩,⟨(R u113 Z2513 113),(R Z6584 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3708,Z7556,Z292⟩,⟨(R u85 Z1188 85),Z5057,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2009 119),Z5854,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2831 119),Z6811,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3882,(R Z7790 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z3086,(R Z7004 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z749,Z4512,Z749,Z749⟩,⟨(R u96 Z1599 96),Z5370,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6256,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,(R Z7165 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7361,(R u65 Z127 65)⟩,⟨Z1034,Z4896,Z1034,Z1034⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3771,Z7603,Z332⟩,⟨(R u96 Z1229 96),Z5075,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5872,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6868,Z2959,Z2959⟩⟩,⟨⟨Z563,Z4053,Z7842,Z563⟩,⟨(R u96 Z1450 96),Z5217,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z6118,Z2231,Z2231⟩,⟨Z3120,(R Z7040 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4653,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5408,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6362,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3341,(R Z7206 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z177,Z3632,(R Z7391 u118 118),Z177⟩,⟨Z1112,Z4932,Z1112,Z1112⟩,⟨Z1867,Z5762,Z1867,Z1867⟩,⟨Z2668,(R Z6731 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z356,Z3831,Z7632,Z356⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5122,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2116,Z5978,Z2116,Z2116⟩,⟨(R Z2995 u121 121),(R Z6911 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4181,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5261,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2260 48),Z6162,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3166,Z7085,Z3166,Z3166⟩⟩,⟨⟨(R Z932 u81 81),Z4734,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5511,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6414,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,(R Z7251 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3663,Z7529,Z247⟩,⟨Z1154,Z5013,Z1154,Z1154⟩,⟨(R u37 Z1931 37),Z5806,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2742,Z6770,Z2742,Z2742⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3863,(R Z7760 u118 118),(R u89 (R u65 Z446 65) 89)⟩,⟨(R Z1359 u74 74),Z5146,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨Z3044,Z6958,Z3044,Z3044⟩⟩,⟨⟨Z697,Z4349,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5304,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 (R u13 Z2310 13) 37),(R Z6210 u74 74),(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨Z3234,(R Z7132 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z985 u81 81),Z4763,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R u112 Z2475 112),Z6536,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R (R Z7278 u74 74) u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3512,Z7325,(R u65 Z64 65)⟩,⟨Z1017,Z4848,Z1017,Z1017⟩,⟨Z1814,Z5698,Z1814,Z1814⟩,⟨(R u113 Z2552 113),Z6598,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3724,Z7566,(R Z296 u69 69)⟩,⟨(R u119 Z1193 119),Z5061,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2025 u101 101),Z5859,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6839,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z542,Z3886,Z7820,Z542⟩,⟨(R u32 Z1419 32),Z5189,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R Z6084 u118 118),Z2205,Z2205⟩,⟨Z3100,Z7016,Z3100,Z3100⟩⟩,⟨⟨(R Z774 u77 77),Z4565,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1603 96),Z5375,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6268,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R Z7174 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7367,Z141⟩,⟨Z1038,Z4905,Z1038,Z1038⟩,⟨Z1846,Z5743,Z1846,Z1846⟩,⟨Z2645,(R Z6680 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z336,Z3794,Z7615,Z336⟩,⟨(R u96 Z1238 96),Z5086,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5930,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6875 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z573,Z4101,Z573,Z573⟩,⟨(R u96 Z1457 96),Z5230,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z6132,Z2237,Z2237⟩,⟨(R Z3131 u57 57),(R Z7047 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4685,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1646 96),Z5413,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6375,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7212 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z182,Z3639,Z7492,Z182⟩,⟨(R Z1119 u21 21),Z4942,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1873 37),Z5774,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2673,Z6745,Z2673,Z2673⟩⟩,⟨⟨Z374,Z3848,Z7738,Z374⟩,⟨Z1327,Z5128,Z1327,Z1327⟩,⟨(R Z2135 u121 121),Z5994,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z2999,Z6918,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z634 13),Z4217,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),(R Z6170 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3177,Z7092,Z3177,Z3177⟩⟩,⟨⟨(R Z958 u51 51),Z4744,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1712,Z5543,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6426,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,(R Z7256 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z267,Z3670,(R Z7534 u118 118),Z267⟩,⟨(R (R Z1171 u21 21) u55 55),Z5017,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1950,Z5815,Z1950,Z1950⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨Z472,Z3868,Z7768,Z472⟩,⟨(R Z1382 u25 25),Z5152,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2164,Z6040,Z2164,Z2164⟩,⟨(R Z3048 u121 121),(R Z6966 u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4385,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1561 96),Z5312,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u13 Z2314 13),(R (R Z6216 u74 74) u118 118),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u119 Z3251 119),(R Z7140 u118 118),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z990,Z4774,Z990,Z990⟩,⟨Z1761,Z5649,Z1761,Z1761⟩,⟨(R u112 Z2479 112),Z6546,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3462,(R (R Z7284 u74 74) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3531,Z7330,(R u65 Z71 65)⟩,⟨Z1023,Z4860,Z1023,Z1023⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨(R Z2574 u118 118),Z6646,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z300,Z3760,(R Z7592 u118 118),Z300⟩,⟨(R u32 Z1209 32),Z5065,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5864,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨Z548,Z3977,(R Z7826 u118 118),Z548⟩,⟨(R u32 Z1426 32),Z5196,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,Z6098,Z2212,Z2212⟩,⟨Z3105,Z7024,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4601,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5381,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z6276 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,(R Z7181 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R Z7378 u118 118),Z161⟩,⟨(R u85 Z1070 85),Z4912,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1851,Z5747,Z1851,Z1851⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6688 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3813,Z7620,Z346⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨Z2987,Z6888,Z2987,Z2987⟩⟩,⟨⟨Z590,Z4148,Z590,Z590⟩,⟨(R u13 Z1476 13),Z5242,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7052 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z921,Z4705,Z921,Z921⟩,⟨(R u96 Z1650 96),Z5448,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z6384 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R Z7220 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z186,Z3647,Z7498,Z186⟩,⟨(R u85 Z1124 85),Z4981,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5778,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2677,(R Z6751 u74 74),Z2677,Z2677⟩⟩,⟨⟨Z379,Z3855,(R Z7749 u118 118),Z379⟩,⟨(R Z1331 u25 25),Z5137,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2141,Z6008,Z2141,Z2141⟩,⟨Z3018,(R Z6927 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4233,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1533 32),Z5272,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),(R Z6182 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3206 u118 118),Z7100,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z967,Z4751,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5591,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6438,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z7262 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3680,Z7546,(R (R Z272 u2 2) u5 5)⟩,⟨(R u85 Z1175 85),Z5028,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5827,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z2756 u50 50),Z6797,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3874,Z7780,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1390 89),Z5160,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2183,Z6050,Z2183,Z2183⟩,⟨Z3054,Z6992,Z3054,Z3054⟩⟩,⟨⟨(R u13 Z736 13),Z4433,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u32 Z1575 32),Z5357,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u101 101),(R Z6230 u74 74),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7152,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z995,Z4783,Z995,Z995⟩,⟨Z1770,Z5668,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z6562,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,(R Z7292 u74 74),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7314,(R u65 Z21 65)⟩,⟨Z1005,Z4803,Z1005,Z1005⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5687,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6576,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z289,Z3703,(R Z7552 u118 118),Z289⟩,⟨(R u85 Z1185 85),Z5042,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1990 37),Z5849,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u119 Z2822 119),Z6804,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z522,Z3879,Z7786,Z522⟩,⟨(R u89 Z1401 89),Z5175,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2188 u74 74),Z6068,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3077,Z7000,Z3077,Z3077⟩⟩,⟨⟨Z741,Z4493,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5363,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6243,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7158 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R Z7357 u118 118),(R u65 Z118 65)⟩,⟨Z1029,Z4875,Z1029,Z1029⟩,⟨Z1825,Z5720,Z1825,Z1825⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6656 u118 118),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3765,Z7599,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5070,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5869,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u118 118),Z6863,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z560,Z4029,(R Z7835 u118 118),Z560⟩,⟨(R u96 Z1444 96),Z5206,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z6108,Z2228,Z2228⟩,⟨Z3114,Z7035,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4620,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1631 32),Z5404,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6349,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3335,(R Z7187 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z173,Z3618,Z7386,Z173⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4926,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1863,Z5752,Z1863,Z1863⟩,⟨Z2664,Z6722,Z2664,Z2664⟩⟩,⟨⟨(R Z352 u69 69),Z3828,(R Z7626 u118 118),(R Z352 u69 69)⟩,⟨(R u89 Z1292 89),Z5110,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5966,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2992,(R Z6903 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R Z613 u74 74),Z4169,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u85 Z1501 85),Z5258,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),(R Z6152 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,Z7066,Z3163,Z3163⟩⟩,⟨⟨Z928,Z4729,Z928,Z928⟩,⟨(R u96 Z1655 96),Z5480,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6398,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R Z7226 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z191,Z3658,Z7525,Z191⟩,⟨Z1138,Z5001,Z1138,Z1138⟩,⟨Z1924,Z5787,Z1924,Z1924⟩,⟨(R u49 (R u37 Z2687 37) 49),(R Z6763 u74 74),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩⟩,⟨⟨Z403,Z3860,Z7756,Z403⟩,⟨(R u89 Z1340 89),Z5143,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2150,Z6024,Z2150,Z2150⟩,⟨Z3031,Z6953,Z3031,Z3031⟩⟩,⟨⟨(R u13 Z679 13),Z4293,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1548 96),Z5293,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2302 13),(R Z6200 u74 74),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3223,Z7106,Z3223,Z3223⟩⟩,⟨⟨Z980,Z4758,Z980,Z980⟩,⟨Z1753,Z5624,Z1753,Z1753⟩,⟨(R u112 Z2472 112),Z6446,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,(R Z7275 u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,Z7319,(R u65 Z32 65)⟩,⟨Z1014,Z4828,Z1014,Z1014⟩,⟨Z1808,Z5695,Z1808,Z1808⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6592,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z293,Z3710,(R Z7558 u118 118),Z293⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5058,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u119 Z2020 119),Z5855,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2832 119),(R Z6813 u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3883,Z7795,(R (R Z538 u3 3) u9 9)⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨Z2202,Z6080,Z2202,Z2202⟩,⟨Z3087,Z7006,Z3087,Z3087⟩⟩,⟨⟨(R Z771 u77 77),Z4533,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1600 96),Z5371,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6258,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R Z7166 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,Z7363,(R u65 Z128 65)⟩,⟨Z1035,Z4900,Z1035,Z1035⟩,⟨Z1843,Z5738,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z6670,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3773,Z7604,Z333⟩,⟨(R u96 Z1232 96),Z5077,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z5874,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R Z6869 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z564,Z4081,(R Z7847 u118 118),Z564⟩,⟨(R u96 Z1451 96),Z5224,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z6119,Z2232,Z2232⟩,⟨Z3121,(R Z7043 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z883,Z4665,Z883,Z883⟩,⟨(R u96 Z1643 96),Z5409,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6366,Z2401,Z2401⟩,⟨Z3351,(R Z7208 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z179,Z3633,Z7396,Z179⟩,⟨Z1114,Z4939,Z1114,Z1114⟩,⟨Z1868,Z5764,Z1868,Z1868⟩,⟨Z2670,Z6734,Z2670,Z2670⟩⟩,⟨⟨Z357,Z3832,Z7734,Z357⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5124,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z5980,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2996 u121 121),(R (R Z6912 u74 74) u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u13 Z621 13),Z4197,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1520 32),Z5262,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z6164,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3167,Z7086,Z3167,Z3167⟩⟩,⟨⟨(R Z933 u81 81),Z4735,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),Z6416,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R (R Z7252 u74 74) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z261,Z3665,Z7530,Z261⟩,⟨Z1165,Z5014,Z1165,Z1165⟩,⟨(R u37 Z1932 37),Z5807,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2743,Z6772,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R Z7762 u118 118),(R u65 Z447 65)⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨Z2156,(R Z6034 u74 74),Z2156,Z2156⟩,⟨Z3045,Z6961,Z3045,Z3045⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4353,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2311 13),(R Z6212 u74 74),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R Z3235 u55 55),Z7134,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z986 u81 81),Z4767,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1758,Z5637,Z1758,Z1758⟩,⟨(R u112 Z2476 112),Z6542,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R Z7280 u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3514,Z7326,(R u65 Z65 65)⟩,⟨Z1018,Z4849,Z1018,Z1018⟩,⟨Z1815,Z5699,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6600,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3756,Z7588,(R Z297 u69 69)⟩,⟨Z1201,Z5062,Z1201,Z1201⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6841,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z545,Z3902,Z7822,Z545⟩,⟨(R u32 Z1420 32),Z5190,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2207,Z6090,Z2207,Z2207⟩,⟨Z3101,(R Z7017 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z775,Z4569,Z775,Z775⟩,⟨(R u96 Z1604 96),Z5376,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z6270,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,(R Z7175 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3577,Z7368,Z158⟩,⟨Z1039,Z4908,Z1039,Z1039⟩,⟨Z1847,Z5744,Z1847,Z1847⟩,⟨Z2646,(R Z6682 u118 118),Z2646,Z2646⟩⟩,⟨⟨Z343,Z3799,Z7616,Z343⟩,⟨(R u96 Z1241 96),Z5087,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z5934 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6877 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z579,Z4113,Z579,Z579⟩,⟨(R u96 Z1458 96),Z5236,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,Z6134,Z2238,Z2238⟩,⟨Z3141,(R (R Z7048 u74 74) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4693,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z5414,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z6378,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7213 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z183,Z3641,Z7494,Z183⟩,⟨(R Z1120 u21 21),Z4946,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u37 Z1874 37),Z5775,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2674,Z6746,Z2674,Z2674⟩⟩,⟨⟨Z375,Z3849,Z7739,Z375⟩,⟨(R Z1328 u25 25),Z5129,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2136,Z5996,Z2136,Z2136⟩,⟨Z3005,Z6922,Z3005,Z3005⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4221,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u32 Z1530 32),Z5266,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),(R Z6172 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7093,Z3181,Z3181⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4745,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1723,Z5561,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6428,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7258 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3672,Z7536,(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5018,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5816,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2750,Z6778,Z2750,Z2750⟩⟩,⟨⟨Z475,Z3869,Z7776,Z475⟩,⟨(R Z1383 u25 25),Z5156,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2167,Z6046,Z2167,Z2167⟩,⟨(R Z3049 u121 121),Z6968,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4389,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1572,Z5342,Z1572,Z1572⟩,⟨(R u37 (R u13 Z2315 13) 37),(R Z6224 u74 74),(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨(R u119 Z3254 119),Z7142,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z991,Z4775,Z991,Z991⟩,⟨Z1762,Z5652,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z6548,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3463,(R (R Z7286 u74 74) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3533,Z7331,(R Z87 u74 74)⟩,⟨Z1024,Z4861,Z1024,Z1024⟩,⟨Z1820,Z5706,Z1820,Z1820⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6648,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z308,Z3761,Z7594,Z308⟩,⟨(R u32 Z1210 32),Z5066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z5865,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2862 u55 55),(R Z6851 u118 118),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z551,Z3981,Z7830,Z551⟩,⟨(R u32 Z1430 32),Z5197,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,Z6100,Z2217,Z2217⟩,⟨Z3107,Z7026,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4605,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5389,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z6282,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R Z7182 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3614,Z7380,(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4915,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1852,Z5748,Z1852,Z1852⟩,⟨(R (R Z2650 u50 50) u51 51),Z6704,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z347 u69 69),Z3816,Z7621,(R Z347 u69 69)⟩,⟨(R u96 Z1247 96),Z5101,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z5958,Z2084,Z2084⟩,⟨Z2988,Z6891,Z2988,Z2988⟩⟩,⟨⟨Z591,Z4149,Z591,Z591⟩,⟨(R u13 Z1482 13),Z5247,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2243 48),Z6146,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),Z7054,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z922,Z4713,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5453,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6390,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,(R Z7221 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z187,Z3649,Z7499,Z187⟩,⟨(R u85 Z1126 85),Z4984,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5779,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2678,(R Z6754 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z380,Z3856,Z7751,Z380⟩,⟨Z1333,Z5138,Z1333,Z1333⟩,⟨Z2143,(R Z6010 u118 118),Z2143,Z2143⟩,⟨(R (R Z3020 u51 51) u57 57),Z6946,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4236,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5280,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),(R Z6184 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,Z7101,Z3207,Z3207⟩⟩,⟨⟨Z968,Z4752,Z968,Z968⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5597,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6440,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R Z7263 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z284,Z3686,(R Z7547 u118 118),Z284⟩,⟨(R u85 Z1177 85),Z5029,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5832,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R Z2757 u50 50),Z6799,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3875,Z7781,(R (R Z484 u2 2) u9 9)⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨(R Z2184 u74 74),Z6051,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3055,Z6994,Z3055,Z3055⟩⟩,⟨⟨(R u13 Z737 13),Z4449,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u32 Z1576 32),Z5358,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6238,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7153 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z996,Z4788,Z996,Z996⟩,⟨(R (R Z1786 u33 33) u51 51),Z5669,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6564,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,Z7307,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7315 u118 118),(R u65 Z23 65)⟩,⟨Z1010,Z4808,Z1010,Z1010⟩,⟨Z1796,Z5692,Z1796,Z1796⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3704,Z7554,Z290⟩,⟨(R u85 Z1186 85),Z5053,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1995,Z5852,Z1995,Z1995⟩,⟨(R u119 Z2823 119),Z6808,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z531,Z3880,(R Z7788 u118 118),Z531⟩,⟨(R u89 Z1402 89),Z5176,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨Z3078,Z7002,Z3078,Z3078⟩⟩,⟨⟨Z742,Z4501,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5368,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6244,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7160,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,Z7359,(R u65 Z125 65)⟩,⟨Z1030,Z4878,Z1030,Z1030⟩,⟨Z1827,Z5723,Z1827,Z1827⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6662,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3767,(R Z7600 u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5071,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5870,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z6864 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z561,Z4041,(R Z7836 u118 118),Z561⟩,⟨(R u96 Z1445 96),Z5211,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨Z3115,(R Z7037 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4629,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5405,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z6350,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R Z7202 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z174,Z3619,(R Z7389 u118 118),Z174⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨Z1865,Z5756,Z1865,Z1865⟩,⟨Z2666,(R Z6726 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z353,Z3829,Z7630,Z353⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5116,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2110,Z5968,Z2110,Z2110⟩,⟨(R Z2993 u121 121),(R Z6904 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4172,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5259,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2255 48),Z6158,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3164,Z7067,Z3164,Z3164⟩⟩,⟨⟨(R Z930 u81 81),Z4732,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5505,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6400,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R Z7248 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z192,Z3660,(R Z7526 u118 118),Z192⟩,⟨(R Z1147 u118 118),Z5002,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1925 37),Z5788,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6765,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z404,Z3861,Z7757,Z404⟩,⟨(R u89 Z1342 89),Z5144,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2153,Z6026,Z2153,Z2153⟩,⟨Z3032,(R Z6954 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u13 Z680 13),Z4317,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1549 96),Z5298,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2305 13),(R Z6206 u74 74),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R Z3232 u55 55),Z7130,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z983 u81 81),Z4760,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6448,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R Z7276 u74 74),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3508,Z7322,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1015,Z4831,Z1015,Z1015⟩,⟨Z1809,Z5696,Z1809,Z1809⟩,⟨(R u113 Z2550 113),Z6594,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3716,(R Z7559 u118 118),(R Z294 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5059,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2022 119),Z5856,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2833 119),Z6815,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z539,Z3884,Z7796,Z539⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R Z6081 u118 118),Z2203,Z2203⟩,⟨Z3092,Z7007,Z3092,Z3092⟩⟩,⟨⟨(R Z772 u77 77),Z4536,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1601 96),Z5372,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6260,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7170,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7364,(R u65 Z129 65)⟩,⟨Z1036,Z4903,Z1036,Z1036⟩,⟨Z1844,Z5741,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z6672,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3774,Z7612,Z334⟩,⟨(R u96 Z1235 96),Z5078,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨Z565,Z4093,(R Z7848 u118 118),Z565⟩,⟨(R u96 Z1452 96),Z5225,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨(R Z3126 u57 57),(R Z7044 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z905 u50 50),Z4673,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1644 96),Z5410,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z6368,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,(R Z7209 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z180,Z3635,Z7397,Z180⟩,⟨(R Z1116 u21 21),Z4940,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1869,Z5765,Z1869,Z1869⟩,⟨Z2671,Z6741,Z2671,Z2671⟩⟩,⟨⟨Z359,Z3842,Z7735,Z359⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5125,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R Z2133 u121 121),Z5990,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R Z2997 u121 121),(R Z6914 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u13 Z622 13),Z4205,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),Z6166,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3175,Z7088,Z3175,Z3175⟩⟩,⟨⟨(R Z934 u81 81),Z4740,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),Z6422,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3420,(R Z7254 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z262,Z3666,Z7532,Z262⟩,⟨(R Z1169 u21 21),Z5015,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1934 37),Z5809,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2744,(R Z6774 u118 118),Z2744,Z2744⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3865,Z7766,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨Z2159,(R Z6036 u74 74),Z2159,Z2159⟩,⟨(R Z3046 u121 121),Z6962,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4357,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2312 37),(R (R Z6214 u74 74) u118 118),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R Z3236 u55 55),Z7136,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z988 u81 81),Z4768,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1759,Z5638,Z1759,Z1759⟩,⟨(R u112 Z2477 112),Z6543,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3456,(R Z7281 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3515,(R Z7327 u118 118),(R u65 Z67 65)⟩,⟨Z1019,Z4854,Z1019,Z1019⟩,⟨Z1817,Z5700,Z1817,Z1817⟩,⟨(R u113 Z2557 113),Z6632,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3758,Z7590,(R Z298 u69 69)⟩,⟨(R u32 Z1203 32),Z5063,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5862,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6847,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z546,Z3906,(R Z7824 u118 118),Z546⟩,⟨(R u32 Z1424 32),Z5191,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z6092,Z2208,Z2208⟩,⟨Z3103,Z7021,Z3103,Z3103⟩⟩,⟨⟨Z777,Z4593,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5377,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6272,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,(R Z7178 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3579,Z7369,Z159⟩,⟨Z1040,Z4910,Z1040,Z1040⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨Z2647,(R Z6684 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z344,Z3800,Z7617,Z344⟩,⟨(R u96 Z1242 96),Z5092,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5942,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,Z6883,Z2984,Z2984⟩⟩,⟨⟨Z580,Z4121,Z580,Z580⟩,⟨Z1463,Z5237,Z1463,Z1463⟩,⟨Z2239,Z6136,Z2239,Z2239⟩,⟨Z3147,(R Z7050 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4697,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5416,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z6380,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,(R Z7217 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3642,Z7495,Z184⟩,⟨Z1121,Z4947,Z1121,Z1121⟩,⟨(R u37 Z1879 37),Z5776,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2675,(R Z6748 u74 74),Z2675,Z2675⟩⟩,⟨⟨Z377,Z3852,Z7740,Z377⟩,⟨(R Z1329 u25 25),Z5132,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2138,Z6002,Z2138,Z2138⟩,⟨Z3006,Z6923,Z3006,Z3006⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4225,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u32 Z1531 32),Z5267,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),(R Z6178 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,Z7094,Z3182,Z3182⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4746,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5583,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2457 48),(R Z6430 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z7259 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3675,Z7537,(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1173 u55 55),Z5022,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1972 u101 101),Z5823,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2754,Z6793,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3870,(R Z7777 u118 118),Z478⟩,⟨(R u89 Z1388 89),Z5158,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2168,Z6048,Z2168,Z2168⟩,⟨(R Z3051 u121 121),Z6969,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z724,Z4401,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5345,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,(R Z6226 u74 74),Z2327,Z2327⟩,⟨Z3260,Z7143,Z3260,Z3260⟩⟩,⟨⟨Z992,Z4778,Z992,Z992⟩,⟨Z1763,Z5658,Z1763,Z1763⟩,⟨(R u112 Z2481 112),(R Z6552 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,(R Z7290 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3534,Z7353,(R u65 Z115 65)⟩,⟨Z1025,Z4862,Z1025,Z1025⟩,⟨Z1821,Z5707,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6650,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3762,Z7595,Z309⟩,⟨(R u32 Z1212 32),Z5067,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z5866,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u55 55),Z6853,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z557,Z3993,Z7831,Z557⟩,⟨(R u32 Z1431 32),Z5198,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R Z6102 u74 74),Z2219,Z2219⟩,⟨Z3108,(R Z7028 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4609,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5393,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6288,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R (R Z7183 u74 74) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3615,Z7382,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4916,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1854,Z5749,Z1854,Z1854⟩,⟨(R (R Z2651 u50 50) u51 51),Z6708,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z348 u69 69),Z3823,Z7622,(R Z348 u69 69)⟩,⟨(R u89 Z1281 89),Z5103,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5960,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2989,Z6894,Z2989,Z2989⟩⟩,⟨⟨Z599,Z4153,Z599,Z599⟩,⟨(R (R Z1488 u21 21) u25 25),Z5252,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2248 48),Z6148,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7059,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z923,Z4720,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6392,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3390,(R (R Z7222 u74 74) u118 118),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z188,Z3651,Z7500,Z188⟩,⟨(R u85 Z1127 85),Z4988,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5780,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2679,(R Z6755 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z385,Z3857,Z7752,Z385⟩,⟨(R u89 Z1335 89),Z5140,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2144,(R Z6012 u118 118),Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),Z6949,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4241,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1535 32),Z5284,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),(R Z6194 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),(R Z7102 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z969,Z4754,Z969,Z969⟩,⟨Z1749,Z5603,Z1749,Z1749⟩,⟨(R u48 Z2465 48),Z6442,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3441,(R Z7264 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z285,Z3697,Z7549,Z285⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5036,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1976 u118 118),Z5834,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2759 u50 50),Z6800,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z512,Z3876,(R Z7782 u118 118),Z512⟩,⟨(R u89 Z1397 89),Z5165,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2185 u74 74),Z6062,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3056,Z6995,Z3056,Z3056⟩⟩,⟨⟨(R u13 Z738 13),Z4457,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1577 32),Z5359,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2344 u77 77),Z6240,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7155,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z997,Z4789,Z997,Z997⟩,⟨(R (R Z1787 u3 3) u33 33),Z5671,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2485 112),Z6566,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3493,Z7310,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37692 ok37692)
