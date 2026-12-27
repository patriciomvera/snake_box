import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25692 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 734172510832263184) (lf 17314136068) (lf 17314136068)) (node (lf 11745419407) (lf 8855364991469339918380) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 693636809342795798) (lf 14027448465) (lf 14027448465)) (lf 139653681889454)) (node (node (lf 113811198713999) (lf 1116982328389730334) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 1157560353292206088) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 9002893898167406329882) (lf 122609976533143) (lf 122609976533143)) (lf 68727329366109)) (node (node (lf 50029859676187) (lf 1144014371850010678) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 108860308766770) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 7748542329347709157414) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 10773132750418941878276) (lf 9372026936926361485336) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 181425459019851) (lf 738665113867026440) (lf 181425459019851) (lf 181425459019851)) (node (lf 128658162860194) (lf 8707809069770579001418) (lf 128658162860194) (lf 128658162860194)) (lf 3440973))) (node (node (node (lf 4765048839) (lf 734172511369134104) (lf 4765048839) (lf 4765048839)) (node (lf 16174686383) (lf 9371864823832450269238) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 9002758787979561713686) (lf 117661972979906) (lf 117661972979906)) (lf 68727597867061)) (node (node (lf 114908697059465) (lf 1144006675268616232) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150418326558640242840) (lf 1157516373765963798) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 1062934182642941978) (lf 5973385241) (lf 5973385241)) (lf 14093889002893308837950)) (node (node (lf 1286299) (lf 981897981551394894) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 1157560357318737988) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 909835981346619442) (lf 8523604059) (lf 8523604059)) (lf 3326245)) (node (node (lf 10846928735012546469894) (lf 8043537106642709839900) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13758980293) (lf 891787501197901832) (lf 13758980293) (lf 13758980293)) (lf 16712081577) (lf 3359067))) (node (node (node (lf 109962438246537) (lf 1116982327987077144) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363716799950966136868) (lf 9298276018015710412876) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14295916741) (lf 9002920917566147346454) (lf 14295916741) (lf 14295916741)) (lf 69827109511255)) (node (node (lf 47830836387863) (lf 927837191689322542) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 1157536165243994138) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 882795695105933348) (lf 51133398278219) (lf 51133398278219)) (lf 3195139)) (node (node (lf 86440483642843358226989070) (lf 1144031964036055126) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 47834058006599) (lf 1157560360003092588) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1108015258624950322) (lf 14966972575) (lf 14966972575)) (lf 3277107)) (node (node (lf 101716168335497) (lf 9371927859933582409756) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322848423588720590862) (lf 6125057700878335901710) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68726792233005) (lf 3441009))) (node (node (node (lf 13758603409) (lf 981891931620196380) (lf 13758603409) (lf 13758603409)) (node (lf 135802102669479) (lf 9372063014101892137072) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 7305658335394219212826) (lf 65426780905495) (lf 65426780905495)) (lf 13872528070710259286072)) (node (node (lf 10330573015638421454856) (lf 981891933230809140) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228309023) (lf 1157540563961659428) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 909818389160411174) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 5829873768000938803216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502125765) (lf 6051207670890045292552) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 9076861041537218084932) (lf 1826977) (lf 1826977)) (lf 3195205)) (node (node (lf 11879686309) (lf 8043744273325080887326) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 1098956382189010958) (lf 14966972559) (lf 14966972559)) (lf 8855504637150434525356) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 810737552788455440) (lf 2483101701) (lf 2483101701)) (node (lf 3288719401) (lf 9372026947921477763116) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 693636814174634006) (lf 16174948553) (lf 16174948553)) (lf 13577380161132188794928)) (node (node (lf 927837190414786698) (lf 878297596123529256) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 1157515273717448718) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 7748524308352129875994) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792886373586534460)) (node (node (lf 120407060603019) (lf 981894680869027912) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548473) (lf 141301337702450) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 9076743931454231822374) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058123378647646346) (lf 9002758780282980319240) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1876133) (lf 1107996567195795530) (lf 1876133) (lf 1876133)) (lf 3162451))) (node (node (node (lf 22541666230281) (lf 783715955561054232) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653521) (lf 9298140897932261146678) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369477) (lf 891795194289471510) (lf 48933972369477) (lf 48933972369477)) (lf 1675407238955171892)) (node (node (lf 7674638256168252850312) (lf 900814494413422636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1007679) (lf 1157554856673509398) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 7305658340891777351716) (lf 14564384981) (lf 14564384981)) (lf 1153061708849987774)) (node (node (lf 14832345243) (lf 1144027565989544014) (lf 14832345243) (lf 14832345243)) (node (lf 46734412161093) (lf 1062958372368515142) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 1107994367903711282) (lf 6376054815) (lf 6376054815)) (lf 3424553)) (node (node (lf 100067236438178) (lf 8043591149838238384156) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027432133) (lf 1098953084057321480) (lf 14027432133) (lf 14027432133)) (lf 136355549839528) (lf 3440993))) (node (node (node (lf 1269899) (lf 878288799225069596) (lf 1269899) (lf 1269899)) (node (lf 16443220149) (lf 9372081009808703979598) (lf 16443220149) (lf 16443220149)) (node (lf 14832804037) (lf 9076897045045469675542) (lf 14832804037) (lf 14832804037)) (lf 69826975031351)) (node (node (lf 10256777031044749778950) (lf 981891932828155950) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685058221) (lf 1157559254988521498) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 9076689887159191650340) (lf 67626341195859) (lf 67626341195859)) (lf 3293443)) (node (node (lf 86441664369572614550765582) (lf 1117012565295038554) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5839052807) (lf 135248588259446) (lf 5839052807) (lf 5839052807)) (node (lf 778321) (lf 135248118464562) (lf 778321) (lf 778321)) (lf 3424565)) (node (node (lf 11879653541) (lf 8043555122140730982430) (lf 11879653541) (lf 11879653541)) (node (lf 14027448519) (lf 7453223274187839537166) (lf 14027448519) (lf 14027448519)) (lf 1639378441399271468) (lf 3539313))) (node (node (node (lf 112160656195722) (lf 1144003926019784732) (lf 112160656195722) (lf 112160656195722)) (node (lf 135802505322647) (lf 88520216551438) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415315) (lf 9076545766473557393434) (lf 135804250415315) (lf 135804250415315)) (lf 16712130745)) (node (node (lf 10268893321) (lf 900819991971561526) (lf 10268893321) (lf 10268893321)) (node (lf 12819292335) (lf 90170759004196) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 1107976775717503014) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440913)) (node (node (lf 270367) (lf 9371864802941729341456) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 9002686722688942260232) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 7748542346939895201862) (lf 1810593) (lf 1810593)) (lf 3342661)) (node (node (lf 15906349229) (lf 9371927861033094037534) (lf 15906349229) (lf 15906349229)) (node (lf 5436465225) (lf 882783600478027790) (lf 5436465225) (lf 5436465225)) (lf 16175161551) (lf 3416479)))) (node (node (node (node (lf 1543577607) (lf 927831143100301328) (lf 1543577607) (lf 1543577607)) (node (lf 3288702993) (lf 7896026217641687826484) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 9076536757075279380502) (lf 1728595) (lf 1728595)) (lf 16175177905)) (node (node (lf 10035244966473436872712) (lf 918826693899681832) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12416639129) (lf 78073983025166) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 891797396802551834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609204256988)) (node (node (lf 119857237680266) (lf 963882483530252364) (lf 119857237680266) (lf 119857237680266)) (node (lf 1515697) (lf 17247977522) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 1107976775986495526) (lf 14832803997) (lf 14832803997)) (lf 3440927)) (node (node (lf 1026915284316102818) (lf 7526983236581629083676) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 51132458688581) (lf 891787497708077064) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443547845) (lf 1108015258893467756) (lf 16443547845) (lf 16443547845)) (lf 3342675))) (node (node (node (lf 79791760605864921497911300) (lf 918823944382414872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 9371864833728054919240) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045637) (lf 1098960780235522070) (lf 64327672045637) (lf 64327672045637)) (lf 139104664330421)) (node (node (lf 14295670941) (lf 981879287706239020) (lf 14295670941) (lf 14295670941)) (node (lf 1007643) (lf 1157515274522755098) (lf 1007643) (lf 1007643)) (node (lf 14564368585) (lf 891802890870865956) (lf 14564368585) (lf 14564368585)) (lf 1056889)) (node (node (lf 14832607389) (lf 1117009266760155220) (lf 14832607389) (lf 14832607389)) (node (lf 1459212463588810756) (lf 108859839004705) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070935) (lf 1098989367538040882) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 22542605918217) (lf 8043699236229295472668) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480325) (lf 675618012786769934) (lf 15906480325) (lf 15906480325)) (lf 1117024664285675688) (lf 3539297))) (node (node (node (lf 13624369291) (lf 810737553593761820) (lf 13624369291) (lf 13624369291)) (node (lf 34638307680295) (lf 9372026969911710318676) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 7305649328194964455450) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 118208171548823) (lf 1144009973803499566) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 141297579933722) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 9076743930354720194596) (lf 67626072629275) (lf 67626072629275)) (lf 3416479)) (node (node (lf 105014032031887) (lf 1117024659922944112) (lf 105014032031887) (lf 105014032031887)) (node (lf 113263121064130) (lf 6051171642093026263048) (lf 113263121064130) (lf 113263121064130)) (node (lf 729169) (lf 891820486546735172) (lf 729169) (lf 729169)) (lf 3375425)) (node (node (lf 12416524425) (lf 8043591150937750011934) (lf 12416524425) (lf 12416524425)) (node (lf 13893198023) (lf 747675606824828942) (lf 13893198023) (lf 13893198023)) (lf 132507057823917) (lf 3375481))) (node (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 1107989974287310998) (lf 1157515273314795528) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 909811792090644506) (lf 135804250415255) (lf 135804250415255)) (lf 9445854497302812229816)) (node (node (lf 119307280507017) (lf 954863187500105782) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 909818394999078950) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 7748515307749944885286) (lf 6241869909) (lf 6241869909)) (lf 3277079)) (node (node (lf 1319071) (lf 8043483061248158040088) (lf 1319071) (lf 1319071)) (node (lf 13490495625) (lf 693629112761401352) (lf 13490495625) (lf 13490495625)) (node (lf 2105553) (lf 909835984567877702) (lf 2105553) (lf 2105553)) (lf 3457353)) (node (node (lf 4228243495) (lf 9372026945722454507560) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 909805198242299918) (lf 7583965261) (lf 7583965261)) (lf 17114685647) (lf 3539325)))) (node (node (node (node (lf 2617368583) (lf 981891930814890000) (lf 2617368583) (lf 2617368583)) (node (lf 7583703057) (lf 9372026952319524274228) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 7305658333195195957270) (lf 185823505580115) (lf 185823505580115)) (lf 16175177937)) (node (node (lf 10035389090458612408328) (lf 981891932425502760) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 16711622837) (lf 1157554856136638478) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9002956948562189631514) (lf 8120901719) (lf 8120901719)) (lf 2089087)) (node (node (lf 1279072873855819802) (lf 1144026466477916236) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 2105521) (lf 1157540566109143108) (lf 2105521) (lf 2105521)) (node (lf 9298154428528259072156) (lf 1062957271447273522) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3178789)) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323595) (lf 1098953083654127624) (lf 130306155323595) (lf 130306155323595)) (lf 974887) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 963877532842246168) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538661834789) (lf 8855419052257054507084) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368595) (lf 9076680872263355498518) (lf 14564368595) (lf 14564368595)) (lf 1117027413064843444)) (node (node (lf 14228553880) (lf 1144008874291871788) (lf 14228553880) (lf 14228553880)) (node (lf 499757) (lf 882794047985975322) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 1107975676205875236) (lf 14564270233) (lf 14564270233)) (lf 2105593)) (node (node (lf 52228882915343) (lf 1080981569252753494) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026932878649893058) (lf 1157554860700041298) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038159) (lf 1098993765584617522) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139599) (lf 7748326143371455447054) (lf 44535523139599) (lf 44535523139599)) (lf 1941613) (lf 3342701))) (node (node (node (lf 11611119755) (lf 927831143905607708) (lf 11611119755) (lf 11611119755)) (node (lf 65424633258007) (lf 9298239996915272777818) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 9002749782979330211866) (lf 65426781003847) (lf 65426781003847)) (lf 1144050661371592886)) (node (node (lf 117658348617879) (lf 927840490224205876) (lf 117658348617879) (lf 117658348617879)) (node (lf 516143) (lf 1157532867380150308) (lf 516143) (lf 516143)) (node (lf 121510733439131) (lf 1098968477220110372) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 122606218043535) (lf 1135043456478969976) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 7453124191697502322696) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 9076707919149887209540) (lf 1827037) (lf 1827037)) (lf 3506497)) (node (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 891790796242960398) (lf 13893197967) (lf 13893197967)) (lf 130307497500845) (lf 3473785))) (node (node (node (lf 43433863667727) (lf 963859941058854942) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 909815644542287880) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1107970178647736346) (lf 135804116164807) (lf 135804116164807)) (lf 8523833435)) (node (node (lf 119309428007049) (lf 981891933365026870) (lf 119309428007049) (lf 119309428007049)) (node (lf 516153) (lf 1157560355305472038) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 8707755006783841157158) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 1351843) (lf 7896017195049270280216) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 9076491713382424199176) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9003074066341757288518) (lf 1876163) (lf 1876163)) (lf 3244363)) (node (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 9076897040647423164430) (lf 7583965201) (lf 7583965201)) (lf 139654084772046) (lf 3473791))))) (node (node (node (node (node (lf 1335435) (lf 734173610343907344) (lf 1335435) (lf 1335435)) (node (lf 12819226767) (lf 9298086849239174463532) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 8707556839604143472662) (lf 14027432137) (lf 14027432137)) (lf 1974385)) (node (node (lf 113811198828687) (lf 1134996726899245086) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 88519813840904) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 9076680874462378754074) (lf 135804653068439) (lf 135804653068439)) (lf 114852675792889672658419772)) (node (node (lf 6107144219) (lf 1144021519950659638) (lf 6107144219) (lf 6107144219)) (node (lf 1564849) (lf 111055640870945) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 9002920926362240368678) (lf 8389369885) (lf 8389369885)) (lf 3391773)) (node (node (lf 1315075283132653572) (lf 9372062965723380514840) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 120410416455883) (lf 747672308289945608) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 9076743951245441122378) (lf 1941733) (lf 1941733)) (lf 3359055))) (node (node (node (lf 1122313) (lf 734173610880778264) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 9371873831031705026614) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 9076545764274534137878) (lf 119860996235458) (lf 119860996235458)) (lf 66528305913909)) (node (node (lf 114910844559503) (lf 783720904101576748) (lf 114910844559503) (lf 114910844559503)) (node (lf 499763) (lf 141297310908438) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 1098962979661971482) (lf 8120901705) (lf 8120901705)) (lf 17114783967)) (node (node (lf 12684861595) (lf 1080977171206242382) (lf 12684861595) (lf 12684861595)) (node (lf 1663171) (lf 107762945048644) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 945864778902454322) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 100617059377319) (lf 8043555121041219354652) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629963) (lf 909801899707416584) (lf 130306960629963) (lf 130306960629963)) (lf 16174882985) (lf 3318163))) (node (node (node (lf 109962438312073) (lf 1134996726496591896) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622757) (lf 9372062994310682837068) (lf 12416622757) (lf 12416622757)) (node (lf 16443416787) (lf 9076707893861119770646) (lf 16443416787) (lf 16443416787)) (lf 69827109511223)) (node (node (lf 47832447000599) (lf 963865988708352046) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 1062934181702803482) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 7748524313849688014884) (lf 67626206978123) (lf 67626206978123)) (lf 3227907)) (node (node (lf 86441664234464075638292494) (lf 1144031966183538774) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5839069255) (lf 129753177604204) (lf 5839069255) (lf 5839069255)) (node (lf 17114587295) (lf 129750560243762) (lf 17114587295) (lf 17114587295)) (lf 3309875)) (node (node (lf 12416524455) (lf 9372026939125384740892) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 738668407570071566) (lf 114912858300615) (lf 114912858300615)) (lf 1639378441600868428) (lf 3457393))) (node (node (node (lf 13758734481) (lf 1080953531236483100) (lf 13758734481) (lf 13758734481)) (node (lf 135802102669463) (lf 9372081028500401651824) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 7453232287984164061210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872528070710125068344)) (node (node (lf 10330573028833030774806) (lf 1080962877555081268) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 1157554857613033508) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253867210) (lf 945847186716246054) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 8191210140627843104910) (lf 8043483056850111528976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512069) (lf 6124994647185017716744) (lf 13490512069) (lf 13490512069)) (node (lf 1810649) (lf 9076897070334237114436) (lf 1810649) (lf 1810649)) (lf 3227973)) (node (node (lf 15906250925) (lf 8855419026968287068190) (lf 15906250925) (lf 15906250925)) (node (lf 8191291231262545068174) (lf 1107963581577969678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368015970476) (lf 3309947)))) (node (node (node (node (lf 4630585349) (lf 819744752043212816) (lf 4630585349) (lf 4630585349)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 6125057705276382412822) (lf 14027399313) (lf 14027399313)) (lf 1657395039200477232)) (node (node (lf 927837191354318991) (lf 810740302842593320) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 747686058359308302) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 8707755000186771390490) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664527069)) (node (node (lf 86871888846986) (lf 1080973872671359048) (lf 86871888846986) (lf 86871888846986)) (node (lf 1548465) (lf 141303082745906) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 945847189400862758) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 125905692598437) (lf 6420178592157042720796) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478159274122) (lf 9076545756577952743432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443613413) (lf 1062964968968519762) (lf 16443613413) (lf 16443613413)) (lf 3227987))) (node (node (node (lf 40133852274697) (lf 810737553325326360) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 51132995625029) (lf 909809593067388950) (lf 51132995625029) (lf 51132995625029)) (lf 139104933028053)) (node (node (lf 12147990681) (lf 927836092177694764) (lf 12147990681) (lf 12147990681)) (node (lf 417819) (lf 1107967980363235350) (lf 417819) (lf 417819)) (node (lf 14564384969) (lf 7453232293481722200100) (lf 14564384969) (lf 14564384969)) (lf 2105473)) (node (node (lf 1548445) (lf 963886879429279828) (lf 1548445) (lf 1548445)) (node (lf 1459212463857270853) (lf 1157554859894734918) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 108859839004722) (lf 8523604047) (lf 8523604047)) (lf 3457321)) (node (node (lf 1384489) (lf 8043600157037493141532) (lf 1384489) (lf 1384489)) (node (lf 15906513101) (lf 1107960283312078856) (lf 15906513101) (lf 15906513101)) (lf 131956697792680) (lf 3473761))) (node (node (node (lf 1663115) (lf 756694358065217564) (lf 1663115) (lf 1663115)) (node (lf 16443154597) (lf 9150566961834990714964) (lf 16443154597) (lf 16443154597)) (node (lf 16443482325) (lf 1107967979893473302) (lf 16443482325) (lf 16443482325)) (lf 140204444672215)) (node (node (lf 10256777044238889312262) (lf 1080959579020197934) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685058205) (lf 84670582890522) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 891802894360690724) (lf 67626072694859) (lf 67626072694859)) (lf 3318163)) (node (node (lf 87421577519247) (lf 1117012567442522202) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027664488512367419398) (lf 141303753949302) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 761945) (lf 8707755023276515573828) (lf 761945) (lf 761945)) (lf 3359031)) (node (node (lf 101716168319113) (lf 8043564129339985739806) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858267791) (lf 7748371179367729233934) (lf 114912858267791) (lf 114912858267791)) (lf 132507057873069) (lf 3309941))) (node (node (node (lf 112161729937546) (lf 756694358199435294) (lf 112161729937546) (lf 112161729937546)) (node (lf 135801968320663) (lf 141303082745889) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 747682208726433818) (lf 119311441748119) (lf 119311441748119)) (lf 16712114393)) (node (node (lf 12416393367) (lf 918834390481076278) (lf 12416393367) (lf 12416393367)) (node (lf 12819292319) (lf 141298251022372) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 91267652796454) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457297)) (node (node (lf 270365) (lf 9372026932528314974224) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 9076473698983914684424) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 8707773038774536716358) (lf 1777873) (lf 1777873)) (lf 3342663)) (node (node (lf 1062952877965025444) (lf 9372026940224896368670) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965263) (lf 7453376396575170412558) (lf 7583965263) (lf 7583965263)) (lf 17114734799) (lf 3441021)))) (node (node (node (node (lf 2617319431) (lf 963859940119330832) (lf 2617319431) (lf 2617319431)) (node (lf 7583703085) (lf 9371765743541136310324) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 738672810448420886) (lf 50033618231379) (lf 50033618231379)) (lf 1974481)) (node (node (lf 10035389081661512728584) (lf 927833893154439208) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16711622839) (lf 882794047180668942) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9002920919765170602010) (lf 1777753) (lf 1777753)) (lf 1153060609204125884)) (node (node (lf 119857371897994) (lf 981896879892283468) (lf 119857371897994) (lf 119857371897994)) (node (lf 1515681) (lf 891820489163980868) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 891820483057057842) (lf 16980353229) (lf 16980353229)) (lf 3473695)) (node (node (lf 1026919682362613922) (lf 7600770212876601507868) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 59928551710789) (lf 909801896485994504) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 1108019656939978868) (lf 16443547813) (lf 16443547813)) (lf 3391829))) (node (node (node (lf 79791760605869319544422404) (lf 927831143637172248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 168228903354419) (lf 9372026963314640552008) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544308438262711230546) (lf 1107967979624480790) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1135043461982748884)) (node (node (lf 12080873624) (lf 981891932693938220) (lf 12080873624) (lf 12080873624)) (node (lf 11585104751533025017882) (lf 88521021210650) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 16711885013) (lf 909817289648783396) (lf 16711885013) (lf 16711885013)) (lf 1056881)) (node (node (lf 1302559) (lf 1135023665269669972) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 141300532723782) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070927) (lf 1107996566926999602) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 10920724719606218145828) (lf 9371864809538799108124) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906611405) (lf 7305586271203111387150) (lf 15906611405) (lf 15906611405)) (lf 1941739) (lf 3178861))) (node (node (node (lf 10537279627) (lf 819744752848519196) (lf 10537279627) (lf 10537279627)) (node (lf 34638307680279) (lf 9372081013107238862932) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106587159) (lf 7453223280784909303834) (lf 48934106587159) (lf 48934106587159)) (lf 139654621749462)) (node (node (lf 118209782161559) (lf 819754099167117364) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 747687708901818404) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 945846089889234980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251)) (node (node (lf 122606218076303) (lf 1135039058432458864) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661167575234) (lf 6124958618387998687240) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 7748542345840383574084) (lf 1056857) (lf 1056857)) (lf 3408193)) (node (node (lf 6789194545579406164104) (lf 8043600158137004769310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113813078204559) (lf 7231871352502177021966) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091597) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 900809546275553310) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107986675685179542) (lf 1157516372826439688) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631495) (lf 945840589646479386) (lf 122609976631495) (lf 122609976631495)) (lf 69827377979483)) (node (node (lf 119309428007063) (lf 963870386754863158) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325151) (lf 1157540564095877158) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 9076680881059448520742) (lf 6241869901) (lf 6241869901)) (lf 3326231)) (node (node (lf 1319069) (lf 6641539518842936737816) (lf 1319069) (lf 1319069)) (node (lf 14027399305) (lf 7231817306008113594376) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 8707809067571555745862) (lf 1712289) (lf 1712289)) (lf 3490121)) (node (node (lf 3154436111) (lf 9372080988917983051816) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 945833995261329422) (lf 5436448785) (lf 5436448785)) (lf 17114685615) (lf 3359103)))) (node (node (node (node (lf 4764852231) (lf 1116982327450206224) (lf 4764852231) (lf 4764852231)) (node (lf 11879702701) (lf 9372080995515052818484) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 7453232285785140805654) (lf 185823505596499) (lf 185823505596499)) (lf 16175177905)) (node (node (lf 9731956873) (lf 1080956280485314600) (lf 9731956873) (lf 9731956873)) (node (lf 12416524441) (lf 1157559254183215118) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 9076743924857162055706) (lf 5973401625) (lf 5973401625)) (lf 14093889002893577470014)) (node (node (lf 10478164998020239958042) (lf 1144026468625399884) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 1062957272856887364) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 1098986069003108402) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 3691323431) (lf 9150296715071022415900) (lf 3691323431) (lf 3691323431)) (node (lf 14027432139) (lf 1107960283043086344) (lf 14027432139) (lf 14027432139)) (lf 581671) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 981874339165716504) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 9298140910026889052236) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 9076689879462610255894) (lf 121510330785989) (lf 121510330785989)) (lf 1135041811574325428)) (node (node (lf 14228553884) (lf 810743601377476654) (lf 14228553884) (lf 14228553884)) (node (lf 499741) (lf 1157532866709061658) (lf 499741) (lf 499741)) (node (lf 16711884953) (lf 90168141168676) (lf 16711884953) (lf 16711884953)) (lf 2105585)) (node (node (lf 34636696838159) (lf 1080981571400237142) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026937276696404162) (lf 1157560358258262098) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587351) (lf 1108000964973576242) (lf 17114587351) (lf 17114587351)) (lf 3359023)) (node (node (lf 11342766245) (lf 8855419025868775440412) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 8707556835206096961550) (lf 43435743043599) (lf 43435743043599)) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 13758603403) (lf 954852741669879836) (lf 13758603403) (lf 13758603403)) (node (lf 65424633159703) (lf 9372026973210245202010) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 738675009471676442) (lf 47834326425623) (lf 47834326425623)) (lf 139654554370230)) (node (node (lf 117659959230615) (lf 954862087988478004) (lf 117659959230615) (lf 117659959230615)) (node (lf 516127) (lf 891802896977936420) (lf 516127) (lf 516127)) (node (lf 122610245066955) (lf 1107975676474867748) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 122608365592727) (lf 1144050655733727352) (lf 122608365592727) (lf 122608365592727)) (node (lf 44535120453641) (lf 9002650693891923230728) (lf 44535120453641) (lf 44535120453641)) (node (lf 1827033) (lf 8707809066472044118084) (lf 1827033) (lf 1827033)) (lf 3522881)) (node (node (lf 3288703013) (lf 9371864810638310735902) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 909805195020877838) (lf 14966972615) (lf 14966972615)) (lf 139104127393965) (lf 3506553))) (node (node (node (lf 9961593105864873598982) (lf 963877533244899358) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825655861) (lf 1157540562082611208) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 84670583029786) (lf 118211661586583) (lf 118211661586583)) (lf 1702429936701104218)) (node (node (lf 7969822190145161576584) (lf 1080963977066709046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466993) (lf 141298385240102) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 9002902911963730853926) (lf 8389369941) (lf 8389369941)) (lf 3473689)) (node (node (lf 1368227) (lf 7896026202248525037592) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 693629117593239560) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876131) (lf 1062958371898753094) (lf 1876131) (lf 1876131)) (lf 3293515)) (node (node (lf 11879702671) (lf 8043699245025388494892) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1098956382592204814) (lf 14027448525) (lf 14027448525)) (lf 139654084772014) (lf 3506559))))) (node (node (node (node (node (lf 1597579) (lf 756694357259911184) (lf 1597579) (lf 1597579)) (node (lf 855780697969049742) (lf 9371873825534146887724) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 9002704744784033169430) (lf 16174948557) (lf 16174948557)) (lf 1657395039200706640)) (node (node (lf 783713206245908618) (lf 1144003926154002462) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 1157507577135939598) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 882790197547794458) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658288700)) (node (node (lf 6107160603) (lf 963880282359513160) (lf 6107160603) (lf 6107160603)) (node (lf 1564833) (lf 141300800766002) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 909818392381833254) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 1315079681179164676) (lf 9372080980121890029592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 120410416439435) (lf 7231871349203642138632) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 9076897073632771997770) (lf 2007269) (lf 2007269)) (lf 3440975))) (node (node (node (lf 13745036271623) (lf 756694357796782104) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686289) (lf 9371900852629469298742) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453186) (lf 747680009703178262) (lf 119861130453186) (lf 119861130453186)) (lf 68727329169461)) (node (node (lf 11879456905) (lf 810742501865848876) (lf 11879456905) (lf 11879456905)) (node (lf 516147) (lf 882794047717539862) (lf 516147) (lf 516147)) (node (lf 5973286937) (lf 1107970178916728858) (lf 5973286937) (lf 5973286937)) (lf 17114783935)) (node (node (lf 14832345243) (lf 1117005968225271886) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 141300398506052) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 1062958370958917682) (lf 6376054863) (lf 6376054863)) (lf 3260711)) (node (node (lf 95668787273890) (lf 9297933718055750565916) (lf 95668787273890) (lf 95668787273890)) (node (lf 14832738507) (lf 945830696726446088) (lf 14832738507) (lf 14832738507)) (lf 16711753897) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 1144003925751349272) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443187381) (lf 9372081008709192351820) (lf 16443187381) (lf 16443187381)) (node (lf 14564368581) (lf 9076743922658138800150) (lf 14564368581) (lf 14564368581)) (lf 66528440148023)) (node (node (lf 47832447049751) (lf 963877534318641198) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 1062934183112704026) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 8707755005684329529380) (lf 51133398212635) (lf 51133398212635)) (lf 3252619)) (node (node (lf 86441664369572614550798358) (lf 1080983768276009050) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4899528711) (lf 141303082860652) (lf 4899528711) (lf 4899528711)) (node (lf 778333) (lf 1108019656671526962) (lf 778333) (lf 778333)) (lf 3326259)) (node (node (lf 11342766217) (lf 9372080982320913285148) (lf 11342766217) (lf 11342766217)) (node (lf 14027448523) (lf 7231862345302922264590) (lf 14027448523) (lf 14027448523)) (lf 1639378441600868396) (lf 3482023))) (node (node (node (lf 13758734493) (lf 1116982328255512604) (lf 13758734493) (lf 13758734493)) (node (lf 105015642742935) (lf 9372081032898448162936) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 7748380193164053757978) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16712130805)) (node (node (lf 84628054252200188107210760) (lf 1116991674574110772) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 1157559255659610148) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 1062940778772709414) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375377)) (node (node (lf 8191210140627843072142) (lf 8043492064049366286352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 675614714251886600) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 1098986069406154820) (lf 1810641) (lf 1810641)) (lf 3260741)) (node (node (lf 12684992677) (lf 9150566932148176764958) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 78073513263118) (lf 1712209) (lf 1712209)) (lf 9298226494919463764140) (lf 3375485)))) (node (node (node (node (lf 4630814725) (lf 900809545336029200) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 9372026949020989390894) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 738672805616582678) (lf 16174948497) (lf 16174948497)) (lf 13577380161132188794928)) (node (node (lf 927837191354310794) (lf 819747502097350696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639157) (lf 1157516373229092878) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 9002902905366661087258) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104664527037)) (node (node (lf 981871590655615114) (lf 1135017068199903304) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 141303753916466) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 1062940779712708646) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 747672313121783816) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 1108000965242306642) (lf 15906676933) (lf 15906676933)) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 819744752580083736) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158341) (lf 945838390623223830) (lf 64327135158341) (lf 64327135158341)) (lf 139104933028021)) (node (node (lf 14295474329) (lf 954857689941966892) (lf 14295474329) (lf 14295474329)) (node (lf 1007667) (lf 1157560354231730198) (lf 1007667) (lf 1007667)) (node (lf 16711885015) (lf 747687706284572708) (lf 16711885015) (lf 16711885015)) (lf 1056895)) (node (node (lf 1810589) (lf 963886881576763476) (lf 1810589) (lf 1810589)) (node (lf 11953868503918762827780) (lf 1098987168514752545) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6375989279) (lf 945866977925742642) (lf 6375989279) (lf 6375989279)) (lf 3522857)) (node (node (lf 26940786663461) (lf 9371765730346996776988) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960629957) (lf 5682272792713718054926) (lf 130306960629957) (lf 130306960629957)) (lf 136354744303784) (lf 3490145))) (node (node (node (lf 10403045515) (lf 774708756574732316) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675520925860) (lf 9298140914424935563348) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416773) (lf 738675004639838234) (lf 16443416773) (lf 16443416773)) (lf 140204444672183)) (node (node (lf 10256777044239291965446) (lf 1116988376039227438) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091061) (lf 88521021800474) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 7748542328248197529636) (lf 50033349713947) (lf 50033349713947)) (lf 3326211)) (node (node (lf 105014032031895) (lf 1135026963804553306) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393167559) (lf 5534662808028219293704) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 9002902928456405270596) (lf 761937) (lf 761937)) (lf 3359035)) (node (node (lf 11342749833) (lf 6715425577628246376478) (lf 11342749833) (lf 11342749833)) (node (lf 14027448463) (lf 9076536752677232869390) (lf 14027448463) (lf 14027448463)) (lf 139104127639757) (lf 3342709))) (node (node (node (lf 112161730035850) (lf 783715955963707422) (lf 112161730035850) (lf 112161730035850)) (node (lf 855785096552431766) (lf 1157503178686709768) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415303) (lf 882790193923768346) (lf 135804250415303) (lf 135804250415303)) (lf 16712114361)) (node (node (lf 14563877015) (lf 927841589735833654) (lf 14563877015) (lf 14563877015)) (node (lf 17114325175) (lf 141298384650278) (lf 17114325175) (lf 17114325175)) (node (lf 999919527894007962) (lf 7305793449980110340134) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490065)) (node (node (lf 270361) (lf 9372080975723843518480) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 675614719083724808) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 9002920943954426413126) (lf 2105561) (lf 2105561)) (lf 3408201)) (node (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9076689875064563744782) (lf 5436465169) (lf 5436465169)) (lf 17114734767) (lf 3473789)))) (node (node (node (node (lf 4764803079) (lf 963877532305375248) (lf 4764803079) (lf 4764803079)) (node (lf 3288670225) (lf 9371864822732938641460) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 747680004871340054) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1974449)) (node (node (lf 10035389090458612408334) (lf 963862690173468712) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622761) (lf 1157532865903755278) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 909811795312066586) (lf 5973401685) (lf 5973401685)) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 1080976071694614604) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 1157533969039278148) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 909834881834975282) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 1026919682631049378) (lf 7895918118056491204636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162629) (lf 945830694041829384) (lf 59928820162629) (lf 59928820162629)) (lf 15369543845) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 954852741401444376) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9372081006510169096264) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 82471559774230) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1135043461982748852)) (node (node (lf 14228357272) (lf 1116987276527599660) (lf 14228357272) (lf 14228357272)) (node (lf 1548349) (lf 84671052791834) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 945846087204618276) (lf 14564368537) (lf 14564368537)) (lf 2105599)) (node (node (lf 17044242358287) (lf 981902377450422358) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 1157560357721391178) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 111058862293042) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 10920724719606218145800) (lf 8043708243428550230044) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8707854109071898132676) (lf 9076473702282449567758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726091) (lf 3244397))) (node (node (node (lf 11611021451) (lf 900809546141335580) (lf 11611021451) (lf 11611021451)) (node (lf 30239992635415) (lf 9372026971011221946454) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 7748371185964799000602) (lf 52232641470535) (lf 52232641470535)) (lf 139654621749430)) (node (node (lf 118209782210711) (lf 900818892459933748) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1157516374705487908) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 9076861023945032040484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3482023)) (node (node (lf 122608365592731) (lf 1144046257687216240) (lf 122608365592731) (lf 122608365592731)) (node (lf 117661570228418) (lf 639585917232857096) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056849) (lf 8707773037675025088580) (lf 1056849) (lf 1056849)) (lf 3440961)) (node (node (lf 385069) (lf 9371765731446508404766) (lf 385069) (lf 385069)) (node (lf 14966972619) (lf 747675611656667150) (lf 14966972619) (lf 14966972619)) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 1157532865501102088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 1062934181702942746) (lf 135804653068499) (lf 135804653068499)) (lf 8523849851)) (node (node (lf 12416393353) (lf 963877534855512118) (lf 12416393353) (lf 12416393353)) (node (lf 1144019320927797406) (lf 1157554857747251238) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8389369947) (lf 882796794617561126) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 14564270217) (lf 7305604282303086018568) (lf 14564270217) (lf 14564270217)) (node (lf 9445732885817342951584) (lf 9076743949046417866822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539273)) (node (node (lf 4228243471) (lf 9150395803058917769260) (lf 4228243471) (lf 4228243471)) (node (lf 7583965257) (lf 9076861011850404134926) (lf 7583965257) (lf 7583965257)) (lf 15772278959) (lf 3383707)))) (node (node (node (node (lf 2617434119) (lf 1134996725959720976) (lf 2617434119) (lf 2617434119)) (node (lf 11879702697) (lf 9371846809433940754486) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 7748380190965030502422) (lf 120410953392339) (lf 120410953392339)) (lf 2007157)) (node (node (lf 11879456911) (lf 1116985077504344104) (lf 11879456911) (lf 11879456911)) (node (lf 16711622825) (lf 141296774627342) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 945840592331096090) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634616894)) (node (node (lf 10478164998020239958042) (lf 963883583041880142) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 1157554859760517188) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 1107993268392067122) (lf 6376087639) (lf 6376087639)) (lf 3260709)) (node (node (lf 3691372583) (lf 9297870667660967264284) (lf 3691372583) (lf 3691372583)) (node (lf 121509793849541) (lf 74774978379784) (lf 121509793849541) (lf 121509793849541)) (lf 15369576617) (lf 3424599))) (node (node (node (lf 92369178460297) (lf 981891931351760920) (lf 92369178460297) (lf 92369178460297)) (node (lf 64325255864357) (lf 9298239989218691383372) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804051) (lf 891795197779296278) (lf 14832804051) (lf 14832804051)) (lf 2023543)) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 1024061) (lf 891797397272313882) (lf 1024061) (lf 1024061)) (node (lf 9150562459341049888920) (lf 7305793448880598712356) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3162371)) (node (node (lf 52231030431767) (lf 1117010366271782998) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276964839618) (lf 141301338030162) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038111) (lf 115456908869682) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 97318121824393) (lf 9150566931048665137180) (lf 97318121824393) (lf 97318121824393)) (node (lf 52232104534031) (lf 9002704740385986658318) (lf 52232104534031) (lf 52232104534031)) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 13758734475) (lf 963859940924637212) (lf 13758734475) (lf 13758734475)) (node (lf 93696104730989123407757334) (lf 9298276025712291807322) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 747682203894595610) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393785)) (node (node (lf 117659959279767) (lf 963869287243235380) (lf 117659959279767) (lf 117659959279767)) (node (lf 1040447) (lf 1157533966891794468) (lf 1040447) (lf 1040447)) (node (lf 122610245066907) (lf 882796790993535014) (lf 122610245066907) (lf 122610245066907)) (lf 3211529)) (node (node (lf 7010483411371519295630) (lf 1144052854756982908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101460473106039095304) (lf 9076437670186895654920) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 9002956971651933814852) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 7315234853) (lf 8043708244528061857822) (lf 7315234853) (lf 7315234853)) (node (lf 122609439662223) (lf 945833992576712718) (lf 122609439662223) (lf 122609439662223)) (lf 9298240007368016167116) (lf 3539321))) (node (node (node (lf 96217938927759) (lf 981874339568369694) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 1157554855733985288) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 7305793443383040573466) (lf 135804116164759) (lf 135804116164759)) (lf 2072701)) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 141300398063666) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 9076689888258703278118) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 181424653697099) (lf 6125057697579801018376) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925315) (lf 1098987168917782598) (lf 1925315) (lf 1925315)) (lf 3342667)) (node (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1107963581846962190) (lf 14027448521) (lf 14027448521)) (lf 131957100495022) (lf 3539327))))) (node (node (node (node (node (lf 13020446858) (lf 783715955024183312) (lf 13020446858) (lf 13020446858)) (node (lf 1450033) (lf 9298140892434703007788) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 9076491721079005593622) (lf 14027432081) (lf 14027432081)) (lf 1657395039200706608)) (node (node (lf 927828394321764490) (lf 783718705078321192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 738678859104550926) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 7453376403172240179226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672121417788)) (node (node (lf 120407194837147) (lf 963880284506996808) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105535) (lf 115454224252961) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 9002956955159259398182) (lf 14832853197) (lf 14832853197)) (lf 3473693)) (node (node (lf 1315079681447600132) (lf 6198817663272125448220) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8634004080183119200394) (lf 7305658325498614562824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876165) (lf 1098989367941038154) (lf 1876165) (lf 1876165)) (lf 3457359))) (node (node (node (lf 13745036271621) (lf 774708756306296856) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686381) (lf 9371909859828724056118) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 882787994900512790) (lf 1744981) (lf 1744981)) (lf 1675405039931916340)) (node (node (lf 14026940553) (lf 819749701120606252) (lf 14026940553) (lf 14026940553)) (node (lf 516123) (lf 1157532866440626198) (lf 516123) (lf 516123)) (node (lf 8120901657) (lf 747687701452734500) (lf 8120901657) (lf 8120901657)) (lf 140204310257855)) (node (node (lf 12684861595) (lf 1135020366734786638) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 909835987185123398) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1098987168514752562) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 100066833784994) (lf 8043564128240474112028) (lf 100066833784994) (lf 100066833784994)) (node (lf 15906480331) (lf 1062924287038291976) (lf 15906480331) (lf 15906480331)) (lf 136355549839560) (lf 3408225))) (node (node (node (lf 1171595) (lf 734173611149213724) (lf 1171595) (lf 1171595)) (node (lf 12685058213) (lf 9372026966613175435342) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 9076861016248450646038) (lf 16443449557) (lf 16443449557)) (lf 8523800663)) (node (node (lf 10256632915856673923078) (lf 981880387217866798) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107741) (lf 1157554856941944858) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 9002902910864219226148) (lf 52232909905995) (lf 52232909905995)) (lf 3260675)) (node (node (lf 86441664369572614550798350) (lf 1080983770423492698) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5839118407) (lf 135248118464545) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 134148606820402) (lf 778329) (lf 778329)) (lf 3391797)) (node (node (lf 97318121808009) (lf 8043537107742221467678) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300559) (lf 7305649321597894688782) (lf 114912858300559) (lf 114912858300559)) (lf 1639371844329504812) (lf 3506545))) (node (node (node (lf 94568470151306) (lf 1134996726765027356) (lf 94568470151306) (lf 94568470151306)) (node (lf 135802505322663) (lf 141296773898254) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 9002758790178584969242) (lf 119311441748167) (lf 119311441748167)) (lf 16712130777)) (node (node (lf 10330573028833030774792) (lf 1135006073083625524) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 1157560355171254308) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867162) (lf 1098969576328544294) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408145)) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 7305586267904576503816) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 1107993268660912196) (lf 2105565) (lf 2105565)) (lf 3293509)) (node (node (lf 15906218149) (lf 9298140884738121613342) (lf 15906218149) (lf 15906218149)) (node (lf 5436465229) (lf 9076680867865308987406) (lf 5436465229) (lf 5436465229)) (lf 9298240007367613317292) (lf 3391869)))) (node (node (node (node (lf 1006706695) (lf 918823943845543952) (lf 1006706695) (lf 1006706695)) (node (lf 3288703017) (lf 9372080992216517935150) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 7453223278585886048278) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1974509)) (node (node (lf 1187857) (lf 900812295390167080) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 78068681285646) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 9076689881661633511450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104127525053)) (node (node (lf 119857371906203) (lf 1144024267454660680) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105533) (lf 8187691041) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 1098969576731738150) (lf 16980353237) (lf 16980353237)) (lf 3408159)) (node (node (lf 8412526040113757855906) (lf 7379409283991684235292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921925) (lf 882780298319118344) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676901) (lf 1099008059638710380) (lf 15906676901) (lf 15906676901)) (lf 3293523))) (node (node (node (lf 40134926082057) (lf 900809545872900120) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 9372080996614564446262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327403610181) (lf 1062931982679687190) (lf 64327403610181) (lf 64327403610181)) (lf 136905641074869)) (node (node (lf 14295670937) (lf 963864889196724268) (lf 14295670937) (lf 14295670937)) (node (lf 8254808091) (lf 141297311498262) (lf 8254808091) (lf 8254808091)) (node (lf 14564384921) (lf 882795691481907236) (lf 14564384921) (lf 14564384921)) (lf 1056893)) (node (node (lf 14832607389) (lf 981901277938794580) (lf 14832607389) (lf 14832607389)) (node (lf 1459208065542299652) (lf 1098987169387544646) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523603999) (lf 1062960569982206002) (lf 8523603999) (lf 8523603999)) (lf 3162411)) (node (node (lf 31338833174565) (lf 8043681221830785957916) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738501) (lf 6124994650483552600078) (lf 14832738501) (lf 14832738501)) (lf 136355549610152) (lf 3514795))) (node (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 9371927890719907987540) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 7231862351899992031258) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775308983)) (node (node (lf 100615985504407) (lf 1135002774548742190) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 84671053381658) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 909817292870205476) (lf 67626072694811) (lf 67626072694811)) (lf 3350935)) (node (node (lf 122606218076311) (lf 1144034163059310682) (lf 122606218076311) (lf 122606218076311)) (node (lf 963883583378350274) (lf 5682236760618164142088) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761889) (lf 9076689904751377694788) (lf 761889) (lf 761889)) (lf 3350935)) (node (node (lf 11879653513) (lf 7896017198347805163550) (lf 11879653513) (lf 11879653513)) (node (lf 122609439695047) (lf 738668412401909774) (lf 122609439695047) (lf 122609439695047)) (lf 130307900154029) (lf 3252619))) (node (node (node (lf 112161730035856) (lf 810737553727979550) (lf 112161730035856) (lf 112161730035856)) (node (lf 1107989974287311014) (lf 1157507576733286408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441649815) (lf 891797393312727066) (lf 119311441649815) (lf 119311441649815)) (lf 16711884985)) (node (node (lf 101715094462601) (lf 927848737836482614) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 1157532867514368038) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 7453367402570055188518) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 270353) (lf 5829873772398985314328) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 6125012661583527231496) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 9076707920249398837318) (lf 1777825) (lf 1777825)) (lf 3424585)) (node (node (lf 3288719375) (lf 9371765736944066543656) (lf 3288719375) (lf 3288719375)) (node (lf 5436448841) (lf 891790799732785166) (lf 5436448841) (lf 5436448841)) (lf 16174932143) (lf 3506557)))) (node (node (node (node (lf 1543626759) (lf 981874338628845584) (lf 1543626759) (lf 1543626759)) (node (lf 7583703081) (lf 9298140896832749518900) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 7231871356900223533078) (lf 185823237144659) (lf 185823237144659)) (lf 16174948529)) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 1157540562485264398) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 8707809043382299934746) (lf 5973401673) (lf 5973401673)) (lf 9445872510601273245884)) (node (node (lf 1279055281669775386) (lf 1135019267223158860) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1450145) (lf 945863684692525124) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 945863679390810162) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 1368103) (lf 8043492070646436053020) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802504260) (lf 1062924286098292744) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 974919) (lf 3539285))) (node (node (node (lf 110511187435657) (lf 963859940656201752) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 9371900864724097204300) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 8707745990788493377558) (lf 119311307530437) (lf 119311307530437)) (lf 1135043461982617780)) (node (node (lf 116560313417880) (lf 1135001675037114412) (lf 116560313417880) (lf 116560313417880)) (node (lf 499765) (lf 141297579343898) (lf 499765) (lf 499765)) (node (lf 16711885001) (lf 1062939679261081636) (lf 16711885001) (lf 16711885001)) (lf 2105597)) (node (node (lf 34636696870927) (lf 981902379597906006) (lf 34636696870927) (lf 34636696870927)) (node (lf 954875284611965122) (lf 141300801159242) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 1062964968028782642) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 10920724719606218129416) (lf 8043735265026314502172) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1695823) (lf 693632411296284686) (lf 1695823) (lf 1695823)) (lf 1925323) (lf 3309933))) (node (node (node (lf 13758505099) (lf 918823944650850332) (lf 13758505099) (lf 13758505099)) (node (lf 65424633258023) (lf 9372081014206750490710) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 8707601877799440515098) (lf 52232641470487) (lf 52232641470487)) (lf 136356019486902)) (node (node (lf 100066162573463) (lf 918833290969448500) (lf 100066162573463) (lf 100066162573463)) (node (lf 516151) (lf 141298250432548) (lf 516151) (lf 516151)) (node (lf 121510733439179) (lf 1062939680201080868) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 105014031999119) (lf 1144046259834699888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 7231763262812585050120) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9002920942854914785348) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473729)) (node (node (lf 19998818348) (lf 8043681222930297585694) (lf 19998818348) (lf 19998818348)) (node (lf 122609439694991) (lf 882783596854001678) (lf 122609439694991) (lf 122609439694991)) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 927831144039825438) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974220062870) (lf 1157533965012746248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631447) (lf 1098962979258777626) (lf 122609976631447) (lf 122609976631447)) (lf 8389615707)) (node (node (lf 14563877001) (lf 981884785264377910) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 1157559255793827878) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 7748524314949199642662) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 1319057) (lf 6715425574329711493144) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 7748326140072920563720) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 945864781586907206) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 11142112670088899641358) (lf 9371756731943835041836) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416017) (lf 1062927585573175310) (lf 5436416017) (lf 5436416017)) (lf 17114456239) (lf 3441023)))) (node (node (node (node (lf 4764917767) (lf 1144003925214478352) (lf 4764917767) (lf 4764917767)) (node (lf 11879702673) (lf 9298077847537477845046) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739748034) (lf 8707610882799672016918) (lf 981902380739748034) (lf 981902380739748034)) (lf 68727597867093)) (node (node (lf 14026940559) (lf 1134999476013858856) (lf 14026940559) (lf 14026940559)) (node (lf 16711622809) (lf 1157515274254319638) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9003074042152501477402) (lf 8120901717) (lf 8120901717)) (lf 14093889002893577273406)) (node (node (lf 1279072875734892573) (lf 981897979403911246) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1614019) (lf 1157559257807093828) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 107760327360562) (lf 6376087631) (lf 6376087631)) (lf 3309861)) (node (node (lf 3691307015) (lf 9371657643955939688476) (lf 3691307015) (lf 3691307015)) (node (lf 130305886871749) (lf 9002902895471056437256) (lf 130305886871749) (lf 130305886871749)) (lf 16712081609) (lf 3473751))) (node (node (node (lf 109961364504713) (lf 1080953530968047640) (lf 109961364504713) (lf 109961364504713)) (node (lf 64325524299813) (lf 9372026965513663807564) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319301) (lf 7748542320551616135190) (lf 134704470319301) (lf 134704470319301)) (lf 8523817079)) (node (node (lf 30238650343447) (lf 900815593925050414) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 1157533966220705818) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 9076680879959936892964) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 52231030431759) (lf 1135024764781297750) (lf 52231030431759) (lf 52231030431759)) (node (lf 1630279) (lf 1157559260491448428) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1099008059235991602) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 11879653543) (lf 9298140883638609985564) (lf 11879653543) (lf 11879653543)) (node (lf 12322848423588720623630) (lf 693632416128122894) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 62129722466349) (lf 3408241))) (node (node (node (lf 11611119761) (lf 981874339434151964) (lf 11611119761) (lf 11611119761)) (node (lf 101717107859607) (lf 9372081016405773746266) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 7231871359099246788634) (lf 65427317907527) (lf 65427317907527)) (lf 113643749955258445950812216)) (node (node (lf 1253401) (lf 981883685752750132) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 909817295487451172) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 891803990382493734) (lf 122610245001371) (lf 122610245001371)) (lf 3293449)) (node (node (lf 8191075032088930599054) (lf 1144052856904466556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 5682272789415183171592) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 945863682075279428) (lf 2105567) (lf 2105567)) (lf 3178821)) (node (node (lf 11068532865974057410596) (lf 8043735266125826129950) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13893165199) (lf 1062927584633176078) (lf 13893165199) (lf 13893165199)) (lf 9298240007368016167084) (lf 3187075))) (node (node (node (lf 113810124972175) (lf 981891931754414110) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 1157559253780561928) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 8707745992987516633114) (lf 135804653068487) (lf 135804653068487)) (lf 68727732084845)) (node (node (lf 2080612379) (lf 1135007172595253302) (lf 2080612379) (lf 2080612379)) (node (lf 1564861) (lf 108856349179937) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 891803993872318502) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 29140078370853) (lf 9371864807339775852568) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459003467) (lf 738665109035188232) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925283) (lf 1107994368172539974) (lf 1925283) (lf 1925283)) (lf 3391821)) (node (node (lf 12819226791) (lf 9371864818334892130348) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 6125012669280108625942) (lf 16174948559) (lf 16174948559)) (lf 139654084542638) (lf 734170311808974864))))))
set_option maxRecDepth 524288 in
private def p25692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c4d68285027127be48186b50d7228b435b89ef145d28964ea89030d6a1aec51586b9145a396c35b8a2f13f216f459f89ef8c4202bc50949d58d761ae42ce89ee8fab1ad435d8a2b0d7228b42ce8a1d09460fd4355828b0cc61f54369813902da1ba44d6805f12ce086404c41398d6a1aec51586b9145a167450e84a30d6e28bc3558e65027216ec4b380631441240e35a859d1206381435b86b5145e289435d8a2b0b3a287472d8901120615c42b389d51cd62882511c6bb0d7227be2c285a693ab16ec1948b1c8eff164419e459d8ae2289c01189d5064e1ad435d8a2b0b3a28841f886b7145e16ec27f890112061aac18d8319072e1dfc36887bf0c1a08644b38d9b0151275651380230ada15c41bb8e710d6a1aec51586b7145e167451085bb144e008c72d857106360c6402480471c7a2b1c0548a9913aa259c09a80751552288c1a680dc8b3b396c35a8901120615c42b38e6d0d6a1ae4516859d13de0a2472d86b7145e240448186ab0ae2159c512861f093e13ec33187d30da21e4c21a83271cd516766fe8e5b1cde2cfc2ce8e731cef1ae435b86329ceb002c1974e739cb615c42b38335076a012c738c6b51202240c0034e6f9cb61ad435c8a2d0d6e28bc48089030ae2159c30f8a251cdb0cd4735c3b514d7012c00341398d6e1ad451782c70a061aec51583f9043205bc35c8a2d0d560c6c33187d30faa1b4436987030dd21ea408e80950aae03f409c80711c7a275209ec0bd0d6e1ad451786ab0abe0c6c1838503058e155c08e82fd027a03f40b089d4944f1ad435d8a2b0d6e28bc51385bd0b7627e4510806300ca259c4d6816f0432140c1638a6b0dce1b44381811e9bfb1ad435d8a2b0d6e28bc2dd8a210b7a27e448089031bf929ae031896702de39aa513ce5b0d6a1ae451686bb14561adc51786ab14fa39b473787c10da61f545358a27144a187c24f8662944f1ad435c8a2d1cb629f4535836d0d7628ac7368e6f0f821b4c3948b2b144e129c4be803b13de166c0da4a6b85120a2c4f7803b12f9289e72d8a7d0d6a1aec5158e6d1cde1f0436987d50df229ac35c8a2d0d6e28bc35586630cc218845138a1301ca02bc4be4e6f8d6a1aec51586ab0c0d39b610b821913de00e44b34a27817a18f472d86b50ada157c1b68b2b091e11845134e6b87f2026272dc5831cb539a60b58503058e1a243f786d70e12047a733c21907f21832732c2c70a06198c34487d30fcf1fa43f34e63801a397c1994e618d721aec2d44e5f8ed21c840c34e5d8e3e1d9e3d187669cb716cc35a89011206160272cc6d90dfd395e281811e9cab374c3e94e53809a044a728c6bb0d6e16cc2ee47bb88361e36000878d0f761b1a727c6b90d6a194a726cb2b0b362bd2725c47b0d95392602680069c8f132c20c4e458d6a14fc2ba4e43844606240e949a5857a0ae44d24e2d880638b2720ce15023d387e2af86b51c3d38fe1fe80071bde0c7c1bb4e3d860e157c0b14e3b8b12064271cc587067938de024806a821304240034e118aae384421a4dd78aae375c3f987a49c6b0c942444e3383460812718c42109c9365618883011b2938be2c481929c5b0cd41bb4e298092001a710c31f07fa14cc7148e210aea0e0c258833c9c5716742c04e298a0a141c19e4e2787060f8a712c75305f938861fe8e210ae90cee18f833a9c17382c17e4e2382f205ec0e94125824a15d2710c36107c5387e1f185b70bf53876024806693071ab435889829c371b643d84e19834609b213dc2e304f5385e36987d49c2b155c38187e90f4d384e29984e89c231e9c707c7e90f251eb636b87ad0aad3346664845b19a138362ad83e284f709ec32482fd1bae382e3a887f38fea1fca377c7e10ddd06a60bd81a89c13334c2668cce9c0f05e46f24e058b0e0cea701c44d04992ba65748aeb063938060ba8de70ada0c726ffc11f04821c143eb87489bfb01740034dfb831237e6164824c9bef160c2c04df58592088c18e415d82e205726f9c70905fa1b5c3ac4df1855633aa6f7c321000d37ae0598deb01751f7e18f87de9bdb0a6c6f547338f761cca6f5c4b51bcd37a60ba84b901f5379e0ba80fa9bcb0c7c0034de3883237861bf8ddf8e621e2a6eac2c71ba9377619180068e9b1fd43a64ddb86420f441c5434f86420d3a350c6ad0a561a826eccdd10b89375e35686a09bab1abc28182fd023e1d4c6e9c7e90e053746359860b1b9f0bf43e187c50ead1f7e22084228f971fa43df478f8aae1e843fa87a486ab00141aa47838fea1e0a365c32106a918a63c786290d961f2a3d9c7df0f6536c62c48db09b9b1cbc35f87b30b9136c612581948de31eec37847379b620e02361c6c300011b3e36787368d93000436586c88ef311ec06e47318f9e1de2362c73103061b1438d47218d9e1c826e5c32307420cf26e4cdb90e5d371e3af87889b3f00046cf81869b8b1e8c3c74dc38f761e326e0c3630b4d36fe3c787a30e8536f612a8aac9b771cfc6dcc7df0e3136de35c86b7088618ca6dac7bb0e8136ce1bf8db180021de46d7c7cf0d8536b600681829b5336a4197477b8f461dea6d5c39306fd36a63bb875f8fbe1d7a6d3c6b90d6a11e43294da5808e026c0444da3830a36860008d9f8e321f7c35e4d9d8afe15f46cdc047000d36663e787309b2f11ec21247238fc21c8a6cac17b0409) (q (ReplayFast.packedGroup 6 0x15c42b3831b000e011c024804b0c6e38f44e189eb02d6140c1638a270e0a1c2436986d70f2a1fbc36d811d0eda1a2409c81810b72034c1da8a55064e113424c843514a11b6e35b86b50d76298c35c8a610c3e188452880af1431047635b86b50d76298c163850302d6159c2af82e101fe047438086db0e1a051429184e914b51d2e3fa874a8edb1ad435d831b1c7a27ac07f8ac8827f0c6418a830f060e04fc70046378d6e1ad435d8a630d7218dc530413f8d761ad44aa8957000e0c6c35b86b50d76298c35c8a610abe0c1c023816513d604fc4e18637815a18dc02d805914a204dc2f18a090c3e1d4e2e08b3e827f05a435b86b50d76298c35c8a610d56140c1638a270e061b443a9876d141204fc4f88289041e0b6c17e413f8d6a1ae435d8a61007600d4519896b042204fa3b6c6b70d6a1aec531850302d2289c38186d10eda1b9c025804700461ae453085710abe015402e896b026e0fcc04c8093042a01d44f88a4700760f8c519833f09460d7209fc6bb0d6a1adc531850307ee1aac251816b0f4e155c2948a550ea61b9c163856d062a026404a8023005604fc4c082fd1bce09fc069813895af05ac08085231c2a0472554c703144d290e145865f01ce28fe3ed8a378f5e1bf2518c5b30bbd28b60278006945716cc2fc4a27858e047a09ec6bb0d7204f2512ca1d0f49288e04d83e28dab1b543754a218f7a28763fa870c936716cc2fd4919863e163419e41818b0a0602120c0e70faa047a0c0ce77026e1aec35b86b50ada157c213844303020c842bc857d12ae257c2ee85bb16562ce458587e9090e2d0422c8942830309040c0858502751fa635c86b70d6a194c32a863508a2093c11a84171b7e08ca2c9c053007d062e35c86b5031506060c08a130272110c09b856d0abe164c2ce891909161f2c4d987e91359164e35c86b70496164c31a49198302284c12080e901ae04dc35d86b7063624642c585dd0afe36740038a15809238f248cc9191359284e35c86b5062a0c1c136826f031712143294181884e062c12081370d761ae435b8a2306ae161409d86350b5208d412581ab030216c43bf8e4c83031aec35b85e303b206024fcc0e901b526ce35d86b90d6a26ca0c5c31f031524662d8877e8483161472882408eff1aec35b86b50efe246453142418b0a1ae435b863512d209020c0c9f915ae060457e49f993f206041568aea93f30ab45924181801a060472e8330848327e412049ff8b0a1ae435b8634935b2c2c5a08315060e26b24fcc24b0b61276e5908393166918de35c86b7015a02ac31b49b392fa16ec530897f8c8a29524bec6b90d6e1ad4532864514ad25a635c86b7123718d40588632923316fc505477f8d761ad43bf47cb961a36f457c477f8b76170450447478d761ae42b8856d06ee169a0c5c44d0efd04de35a86b7148a04dc3df86bb147e062c2de85b113fd062e09b87bf0d721ad452186b7148a0c54187818b049a25f459f418b8e8e06ac0c547498b0a16a23a3c7bf026e2b8c35a891b0d72290c35b8a450e8e28dc30f8b3f0c6e1dfc5118235163a0d5c006818d065d1d1e3df813715c61ad435c8a430d6e29142138747163a00340ef82350c422cfc2c286348e8f1efc09b86b90d6a290c35b8a450e722854310844d167d1ce618a830f1c050a161b8833883bf0ccc0c6ce5d0309062e2c28e6082771aec35c81c50b5104de35a8919026e38ec09d81370d721aec0c6413b8d6a04dc48c8e2e826f05f435a86b90d6e291435d8a3f0d5604dc51883f5027627fc0c585a68277084c2de82c503be18343e58738826f05f435a86b7148a1aec51f8137004600e44b4816f04320fe404c86e70da21ce409d8a15031227fc2de82c503bd04ee35a8137007625fc01c89690d72290c35b8a450c4204ea09bc6b50d72290c35b8a45026e188430f8a15146e062405882418ae20c6c18c806f00da011c054413782fa1ae435a8a430d6e29142b8831b063204dc4b480a9008e09044d9806d0a060b1c0c48a15050a05ac6ff42418f7e1ad448c86b7148a1aec51f805f13fe16f46d88b3e826f1efc35a86b7148a1aec51f8137031227fc2de824b167d04de35d86b5147e0fe410c816f02fa1ae452186b7148a1aac50a82c1050a04ec4bf82410e8e1d2436886d30dce1d4c382809505fa04dc72b89b2826f01c435c86b70d6a0c6c09080ad1c7a18dc4ed8137159104ee35c86b51486129c14286b7148a0b0435d8a3f07f208640b7817d0d56157c18d830704821d1c36886e70dee1d4c04a80e305fa01c405e813b02ca276a4f7c4a701cd27562c486bb0d7206ec2d449ad95ea09bc12b813892fb188450a418d831a16a2481c32f1cba060a3f4c58b1ca11f5638187e90ded1efe2c18e508bcf1b543e145e38bce15dc2f145b186320c3c0f5459d8d721ad432a413d8b06169a09cc6b50d7628ac2ce8a1d07ea1ae451686b7145e16c44fc85bd0d56084c30687c30daa1eac3ab87c10da61be43df86d10e06275472d8b3f0c42284c09c897d051605b448184a30162038c09e89ac8b631ad435c8a2d0b3a396c35b8a2f06320c3c3ea8621142607ac35d86b9031a06242d849678db21cb23eac6b5027225f44ea86bb1456396c35b8a2f167e16ec51087d50d6a04e44be859d143a00ac03189668273240c35a86b9145a28944f780af015a) (ReplayFast.packedGroup 6 0x182a080c6b90d76014c2d385870d6e1ad44af8353023225742b6856708f604fc22780e9016a164c00340d38d6e1ad451a80530d7229944af811d0d760c6c2b8856d06320c5401180a912da05bc10c802b130a03ec1a985a701a2034c2c189ed145e09fc170811d0d6e1ad41fa80610b62282c15c8dd080c304041f880df0db6045c02981190d6e1ad435c8a650d760d5c4ea858906c616a40d5806115362a3454a8013001600cc370874f0ed20cbc198838d0c4610b450d8a97031211ec727877f0bc626b2030c9d50d6e1ad44af895d000e15c418c831b00c202a44b683070f4e1e4c4f643f18d6e1ad44c286b50d6e15c418c831b00c202a44b6816f0db602f435c8a65094e0a2c07186fd0f5e1f1c08e83f904320fc236dc1170d6a1adc2b8831906360184054896d02de014c19f856d0abe0c5418380fb02ca26144f6802b005228d44f986db069a29243868075150a02fc7198a2e8db71adc35a86b914ca129c1458315060e295c060852901c61bd43fa879908ca18f44be8a2f13aa09d208bc06100a61adc35a86b914ca0c6c2b683150db603ec4c284a70516045a36dc9d50db60d8c08046db827e11ec5398e4f0b322a0209fca75023229fc35b86b50ada159c53d844f085a294a08bc11d0d6a1adc2b8831906360184054896d07f2086431b406182fa1adc35a86b914ca008c08089c100c200e401b89f3130a0a2408b816d094e1bdc07340618d6a1adc4b6816f020201844e0802302fa1ae4532811d0d56182c3e187c90f8a1d7437d872d022e27cc01d8985051627ba08bc289036d040635d86b9027d01660e6804080ab081436d40538d6e1ad44ae895f00a601644f640538d6e1ad44ae895f14d61adc35a8055138a04742b883190636014c054896d07f208642b3855f07c6292408b80fd020213a452f470387421bb602580688aa31d743ba40558d6e1ad44ae895f0aa227b402a80068aa31adc35a895d12be01663d3800680ab1ad435b857106320c6c02980a912da047435d855f0096016402d83e31416178c5228a490b7e1c0a029c99f1382018435a86b700a625b40b7802300aa1ebc376809887e31aac3054055933e01844e0811d0d5622e2029c99f00461adc35a86b914ca00e401b89f3130a0a2435a86b707e2291435c8a65094e25744af800700a601544e28a0b0a02270a1f8c6b70d6a25744af8057000d018601186b70d6a1ae4532811d0aa215341fc83f112da291401c803700c601844f989851416271414489c3858609024e0c11d0d6e1ad410b821913e600e44b6499f8d6a1adc4ae895f0d761ae42d781c5000e15c418c86bb0d6a157c183804b13030f8c10285fe92d32a2435b86b50b62282c0ee8a988f2701cc1028a0e8e1b1ad435d85fe89cb1f1c17bc7af0dd9060610c83f9012904662c28db70d6e1ad44af861d05ee06043c9895d0ace157c003896900961e9c02b89c509ca27b44b6811914bd1bae2c2858085ef060402e8708822f05bc03a852d012a1b9437587f50f8a1c34383814705ee045a384c6b70d6a25744af8006823304741fc821902de1aac27b810102321c244bfc7af11731f1c305486983ba2ac23c9c11d0d6e1ad435580fd00920484003895d10d222e40b585bd0f25255e190836506711cfe35b86b512fa1cfc52b47e98fd21f5621386328fa705e400346d782da0a2c25386d701c51e4e28182c70d12046c3a9c7ef0e931ebc384473f81862ab2374c6e9138204144cf473986421602395c3211b2d1c6638c82b105562c4238bc1ed0bfd1b6636c87168e332b441568ab68dd3040c07f89e88da71b4c374470380ea2a62374c79508651b5e37e86d70fb6198a368c2c70a06077e0b5811e823b1adc35a86bb14c61ae4530811d130205b4253828b03be1ba43ea41df8d6e1ad435d8a630d7229840ef8a190c4227c44f5811d13020a2c25386ab062a0c1c05e80bf027209c431e865f0fa61b4438187190dd2270a38cc16d0a06289a374c6b50d7625544ab80070d6e1ad435d8a630d7229840ef8a190c42016402d8a090bc604dc0c0875283bf1ba435d86b9062a0c3c0ef89d50e92093237bc6fb0d7f1f14395424182da09020efc31503be1ba418789d50499077e0d582350d6a1aec4f889eb0d72298408e89810516129c0b686b714c61aac18a83070c3a092c0c0838d142a1ce40ef80bf027209c431e865f0fa61b442c289691419077e35a86b90d76298414584a702da1adc53186ab01c62a8c54f8aa70dee1bf400681df0da21b5c0c284fb0f261f6c38c84330cbe1afc208863d0e7e25fc11947398d721adc2c887390c6528560c086b50d721aec530811d13020a2c253816d12aa1adc5318957017a038c00386f700b61b44506c9c30a062aa24bfc6b50d721aec530856d0abe2ab4245897e8df31f5c37c49f18f4e1ad435d895512ae001a3eac9c30a06289c3ea80e292d71d5417e47a78636011c50a46e98d6a1aec4ab8955000e1aec35b86b506360c64183804700921e9c1028e3d141a27ac039896b00ae015409b85e30efe1ba457a47a78d6e1ad435d8a630ace157c0238049009613a454e867714b51db62c385a68dd31aec35a8319060e01c40f9820514191b6e35d86b50ae2387c2ff463782da039c04c86f90fae1ba209fc5890b4d047609f80bd0d761ad44aa86b714c6255c35c8a610d56))) (q (ReplayFast.packedGroup 6 0x299e1b1835294cb161c3ad8339095214342ba4a638b56169c14e8a61895a19c252fc00f1709296e09080b494af04840864a55847608ca529c59f0bf529463af8000949309bc14880d8948f07cc0eb4a4581d2010a521c0cb0de21b1a51cc0e9007928d600786c894671b243a18232945f1b34514c77d06f9289e0a5808484e30a3c1384a258bce0e5a50dc4070151286625d80b8942b0ebc19e4a0f872639d2506c0090305282e12781a894131f0c4fdc38108a20edc36549f3899a0d441a983b708a227c61c08ddf0f85257e4af818293df0d443c583b70e620e024f6c0110d9127ae10081a4938b0f7c1a8499f8352069c0f681ab133d270e4bf8187049e1c6c0d48d99138307b40eb49ad86ae0edc1a8499f8d8a075a4c2c23b12ff08cc6dd818692fb1d8c3d485c892db1ddc3be8db90d9e060c4b4c1d712bf06ac0f681a4917301246f247f581d202d23f0c7ad0ff51cf60fb873d0d791f6e2ca833c8faf0c840bc8e288f9f105c6e383328f97012409081108f8b0c8471447c3899a106a3dac77b07011ec609080ba8f5f18242f387a48aa312942a847ab8d62290a27bc4f715ad1e8e0b58dd48daf1ac436b411d89f2047217dc6af05f51d7614a8df48e9f0a3c70c46638d62198a330c6b10cc1046e0b5811a8d3b1ab434e469f8d5a1a7a34dc6ad0d3502460b78090812705bc049465f8d62197a341c6af0d0502660b78098812b05bc04a46078d66181a302c6b30c09039e0b680e681c305b407040e382da038a072c16d01c91a1635786848d131abc34446878d5e1a1a304c6b30c111c2e3ae870a8e2b1ebc38a46cd8e9e1b323a2c74f0e891bce3a786f28dbf1e8c36f47878f8a1e1a39ec7c50e791e763eb879c8f2b1f5c3ca476f8fae1dba3d0c7f50f411ea63e787b48dbb1f8436e45578f62155a3d2c7ab0aad1d663d485568eaf1e942ab42fd8eb20bf235ec75705f9000635e80008d9b1b3400046c18d8200023d3c31f1b35050e0b48142828b05a40a2414782d2051a0a0c1690281025e0b78096829305a40a443f58a660fd21c2c6b70709128e35b84a28f3f05e4717418182de060208bc4f7022d1e663598e668f270c7c71c477f896238b23bac2951c851d6e18f8e048eab0a546fd40a982ee02a219cc31f06710e1e191838682cb05c40b2416182e2058219bc31f066d0cf618f833c88430c94210441f864a107a1a9c32106a50d46190835088470c942114425864a10921c5c323071506960bd81a487130c8c1c446978d6e1a5a0d3c17b034d19c635c8670832305e40c8419382f2064a0c7c179031d06560bc819482bf05c40af416382e2058a354c6b50d511a5635b86948d271adc34946918d6e1a422a7c1770a9d09d618f82748ea306d417e87550e531f5c394474d85fa155c70d875a85670bf4159874d0ea11dce3a882fc8e830bf43ae875a8e671ccc3a047718296021a3b6c3df0d951d1e023809b00d51b8e02686e28e7f04ec3a3473b8fea1cea363c6c70001170e33f85c28e5b166c59947178f0e1f143cf413980a61adc09c867514511c3626883808e130edc38b46f78dee2a843e5825915d91bfe0a580dc8dfb00e404346f78f96095c12d8aa28dc7052c04646e195e6095c58446db95ea2d0412b8b0a80a719e433b80528d570e4c55d465d80ea01dc4e5460d947628e42de89fa8c1704d400b807b80f600046d786e28aa3039c1ae85510dfd178e29d84868b2703d405c454f881a08b405444a385a61a521fac3fb1c4d0fc620185070ae90e5e359860a870b18c4287869286371adc14c862d0ce10bee16386868203153c2a280c102020514142ca1d0de909d62c38284842712ac29c83fd0ae904fe2d98600823f167c2d08040823b0ca41f783968233155c5128148822f05ac15d81030235040624d80c101c503ee0b78501023d034e0b582c3023d018619284430845014e02980470e11016e35d86b906c61db2029c0530d6e1ad418d8571063201844b680a900460db402d406181a60184533811d0d5625a42dc818109ca399a069c6b70d6a25744af831b0abe0c1c0698e2902c5034e02980d306da0c6c35a86b70ae20c64054896d060e27b40398a0f040a1adc35a89ed01a6014c2b8831906360db4054896d00ea29241a68a570a521ae4532849900c20d8c18a856d020203ec06e8073141e04741fc816f023225744af86ab0ace0c3c0d1824d13e6398450d8583022e02b42278007138a109415f83851c820ed42808a44822f018435a86b702321ae45328a530c462b940bf85b11415040635b86b50d7229944c284a70516014c069836d023a15c418c831b015225b41fc821902de1aac08b80bd0202038a08bc6b50d6e15c418c831b00a6034c1b680a912da157c18a830702ca27b40398075141e29241a68a571c9e030439f8a6f145e00a413a81a313e504064bf86fc81a7034c02dc6b90d76014c2d385830d6e1ad44af83530b5e047451a83f514ca128c19f835d0ee21f1437d87730f5e1f1c3ac87db02320c6c2b6855f062a0c1c080816513da05a408b847900b629fc07d8a81130a1974073405b8d6e1ad42af8307063605944f6816900c21ae4532895d12be04743558315038a001c2d88275141628bc109827f05c2183417e877f0586291402d89c4822f1adc35a86b914ca0474355856d0abe122c31e866105f6) (q (ReplayFast.packedGroup 6 0x8642cec661072e179c3ec41398d56014c6db805513aa284c2ce85710ace04f402d83b5158e1adc2af84e30272132c39f8b3b026e1b843398a1e827301544ea8a130b3a15c42b3813d00b60ed45638e7b02720e4c4ed8aef04ae2bf2355c055027a159c2af86ab09c62ce43ea89d510d22c2c50987e90db604e2434cac7027a2ce426585670abe138c02a805b163a1adc35a856d167e113c2168a4f0cea29323eacac7027a2ce426585670abe138c02a805b163a014c35d86b90b4e0db453e800b0b5206ac35b856d15c61f5438f8185046a27fc59f844f085a29343108a4a8fab2b1c09e86b90d76014c2d3805506da016c58e84cb14fa002c1ab86b70ece367419887d5167d1aae09e805500b62c7402986bb0d72169c1b68a7d00160d5c2d481ab1b4e2d042cc8af513aa2b8c4348235030a1c7c3b38331084e014c35d86b90b4e01541b68319062a16a471183210ace157c71486aa90d30154500830f063204f46d38b410b322bd44ea81eb0d721ad44c0886913ee18fc4fa4a0180a636da434c05500a61aec35c85a706da0c6418a85a91c460c847148868930304f459f8ae304762c2a3f4c0530d721adc3f4473f827a2ce41c98b188e5b18fc52040558e7e1cb402a473f80aa2604500873f0b360ac455f498180aa065c35d86b50ae2157c18c8307130128061878319027a07ac02a819700a61aec35c85710ace0c542d485a703a60dc41da87468e7f013402986bb0d7215c42b685a90b4e0734703837680ab014c35d86b90b4e16a42b8855f00aa0f8c563856d0e7e28040238179039a38fa39fc05302f61e9c39f413b83da2a5a02ac13b060e0c6402a813b158e1ae435d80530b5228040e685710b4e15b41bb81790f4d280609e8af500a61aec35c85a706ae16a40d58319062a2b540e981dd06e239dc577413b80a61aec35c85a90d6a04ec4ea85ff03da08040d18655027a28045738a0303ba165c5954a038b2e2b72500c30f063204f40f58ac714022a2453683bb14ed280609e86bb0d6e1ad454b8a01140a280c2dd8e7495132b1c59b8add07762a2259bc009133d2c1612a823295cf04f45734771809a1dc2574c1ab0b512b4607f89be80a7014c5748ac7966e0ab458246ab89d2108a029cae9027a15c42b38e7d0aee1ad435d85f9076e17ec0f685890d562a5c5388e7f00a51aae2c485770d6a1aec2fc83b70bf607b457486ab14e226cc0eb8e790e6a39fc568877b070213343ef8b3c8d570ac42bd8579027a161c3558e29158d1aae1588ae90af615e471486aa936704f44d98b4480a7014c73d4e7f95d215ec2bc85670abe38a42744e7d8b0e0ed273dc6b7026e19d451d4e79861e0c6409e859503d6396a306c6bb0d6e183273bc393120539d633a8b449ce704f40ee8b3e9ce3133420c4e6f801a0cba736c42d066139ae6da82329cb70124090806c95cf2d040ee8ae69ca308d43d845c78f52171a434c13d14e20ac44348ac69bbb012c1d08386962b01446ee4ae98af615e45354ac183d6019a538c13d06320c541878307168a07745744a318c7a1a724d9cb3707262c92355c6ab15811c2602986bb0d6a075c38483808f7f0034199472f8372064209ec72f06ae04f2397c6bb0d6e1cbc2c685b307621772397c6bb0d721adc2b8856d0b0616a42d381ab0e5e1cfc1bb81cd0b6639442ef838d03b21efc4818ad50b362b723dfc73f162a166c577472f8f7e0e3435c86bb0b0616a44d98e5b034627542d3836d0d6e1cbc56c8a75001228c44cf472f8d721aec2c185a91cb627542d3836d03561adc3978a3183b228c2397c9b303da240c538800b03ae0cbc3af872e920700344814e678eca132c6e184189ccb371c20b4da9801a36a2730c58b0b012a5e54b837c9cb726cc35d86b506320c1c10285b307be17e272bc5b30b0138ee71d86089c9f1aec35a8319060e08141ec85f89c9b06ac0ec8dac9b3b37143b3842d0662367420a4e4382f2163c2c04e418f3213940c047b58f6a1cd271ec38309c538ee2f387f89c7306e40d24e338b6a012c1d3838693671aec35a89b29c5f16d41c34e2d826e19cc1bf4e278a0a13a270fc0831c370bbc0b14e1986ae16aa70ac2e91c170a441374a0b83da282a702c7e71c492b261c9833306fe109c5644e03849e069a700c3251c512a8e164821b06390cae19587630e620df41db8aa30d9537fe000875f166937f660b842d184137ee0e681929beb2f5c1ac8b548f1f385c33144d38f1e134a6f2ce0b0d3d3756398837e9b7f109c25f841886570cac1ab8353154711445514dbd80162a7a6ddc589039a0db42d54daf882e36761ab845106a5365e0dd81a4952f2a5c3be4b8596de0aac5c14b3587260cca599c6c3153e1cc44d64b119b6a1b1a586c1a3133d2c262f785ae95db0a4c3384ad780d62aee55d8068959312fc211427787920d9c1a8427384ee0c041394abb859e07aa55bca51066526b64d6837c9563095c5b24aad8b56169c14e8670955310f4211409d813a019a553c1c303492a8e20b878b0f121cc43af837d135a0caa550cde108352a7e528832e953b070c12f81a683f30e046ef8418837f07e40df81a4824b04340b9812493e313344f84a9b86e21d6a54ccda906f92a5e36781d6952b0d9419d4a8d85161d32542c36306a128360d88a0c94e700244f64a6f8e2a0bf23d2c7870f49) (ReplayFast.packedGroup 6 0x3fc158817102e60c3418b8b3713ce0bec34286210b7a274409e818903d52b1e01580e6865b05c435986b113c616844f240b782e21a0407f830d0ad202dc357869513cd02de340817101fe25d40bb8965004a009c36687690056275c11a82bb0562059c0b982fd0e9203ec18c80b713be0cb44dfc335164502de0b98175084e02da4dec029042a2b1c073468182e61a043fb89be8c7f18fc34e47f78ad20c3434a468182e205cc4cb82db12ea0af459e89bd0516129c0b98171056215841828b43167e1aa4374817102e6265c29786af02ee258c0b387f7137608641fc87410e9a1f7434086628fef05c40b989970a5e1abc0bb896302ce1a7c3fb87fb0ffa385c3a0866304161a044d387ad0bde0fb44da4b3f8d5e05cc0bb8963056205c40b3863d0cc21f443ee87f30e82082c10c89a7137617b434d86e8967b2cf44ba462f8c5e26da59ec2b102e605dc4b18b3d150600ac01489af0b4a268259ec17702ea2cf42d2803c967b05dc0ba803e8f3b1d643ce8462967705c40b98105020619dc4ce4b39937a03fc4f24b3781fe140c4f3497582e205cc0ba897501fe25c2595c0970daa1af2592c0bf04fa29bc0a44b2182e205cc33c867500a52c7e532818a963b0d44365835708a229724f9c36d13e52c6629884889617035429e816095fb125c292855695f7010c0544af9896a113a57bc0210d992bd61358a0495e70d4c1fe86ca95df0e241fd838a95d71df41c04ae78a861aa2572c5b707152b8e37b853307112b861b185870b552b760bd8411017a116c136848910f220dc05f88f2958305e40bb8173061a0c5c7198ac095b305dc0b883d3010d2b560d8890295a3199431a4ac78df225aa55fc2c70d092abe16c82fc95470a5414681a695130db41a84a8180360eec5174a7f808600f4255840b0315124610c83f9072d1236248855b091929f61928321064614e41f1856b090d29ee19283210956121a53bc32106460ff41f14a758516197a538c54302c929b6267841894cb12c4254835283c307840f2813694bb105c6e38330870b0b341c24a59809e0f4c1c345ff8d961c242ff4a4f87b20e1a526c2650351292e22d84169483069c174828d006528f614881a694770bcc2a18162943f0bb43544a178b2a1f6c1c48339096214cc28283fd0315284e1a886cb063b14c418e4a07899607e20e5c1cb032528060dc8a00940b08040d44a038a1a062a500c1910592064a4ffc4cb083527f62998539084927de0e281a4863b12ac18e441b8702377c20d49f585d6035429e816493b715042a1860093ab0d341f149c982ee05d40dc803c93670ccc6e38418936305dc0b880849313177c2f082cd1303144c34948698a7a057a3f4c53903151f561c9837c8f9f17e404085fa8ec3193c576475d88fa108239fc5030e5b1f9c6e986870562046a38cc7530d0d1c2629d82ed0ca21aa237bc39f1c5d1b8616885db0d291b7625584b901b51b6e09580b28d77121436546b9859a1a5235bc5790b511ad62bd85a88d57183c306867385e217e2306c60f0bf916fe283850d084516c60368069044a02a22bac563025a10f42b8c0bb016a0a5c6f3456d8b0616cc1d985678c1e17820e1c1c304c2069a019c03315450fc60198a64824b00cc092431d80660fc2109c03304250c1e0198e20831b00cc3ae418b806615d209bc0330639016e0ee8b3680a72b444f3403380660c8c02986bb0d6a16dc2fd858102f6393a02ac00d031a0cc2019c0550066016c183803315f604dc55780550b32062c5a543078ace00cc1838b2513aa29c401980530d761ae42d489d50356240c575456780a61aec35c83570b4d157e173869e862b10b43e74137817a0c5409b405b80b626ca18cc9b101fe276218ac0490e3104f64c48103139104de09b803300aa0c8435b8007027a05e453888b6861f026c01f430780b6015209bc13700aa0c8435d86b90d6a0c541838007027a05ec13686550dee229c2de88fa827b0154190813d000e05e42d841399c2e198209bc033027a2d12019cac70d5615b41c98137006615c42b3813d00aa016c1da86b70abe0c6418781eb027227f40ee8ae71b4e138c36d8ae08adb015402d82ad15f904de35c86bb00a616a418c85a700aa0db418a803303a61aac0d5805b158e04dc53a8ad9001207740c1871b12da366438441378d72015435585710ace04f402d83b5158e1adc1c981370e5a04e601980530632015456386ab072619fc09c85710ace04f402d83b5026e19cc2af830f03d618346db84e28273014c35d86b90b4e0d5c2d481ab15ca39cc48140338d56275409c80330ada16fc33f859915ed16fe2b88567027a015402d83b5158e0e4c09b86b90d6e1cb22b6c05500b6166457740338272275435585710ace04f402a805b076a014c35d86b90b4e0db42d48ac70d6e15b42af803316422c7c6d3867f09c6113c58c84cb1476296452e8a4d0b7e188c5038775142d00ce563805500b6014c35d86b90b4e16a40d583570ae2159c09e83b50d56275409c86b70abe0e4c36e803315f22bdc6d3867f09c61b6c57946dd8ae2159c09e805500b60ed402986bb0d72169c1b68ac70d6e157c5408a7f1b4e19fc2718a7b0db7132c51d40338726002c50780130ec21d8c36e8731006600c471686bb0d721adc51e86db1481167614584a70b391b6e14584a707f2)))) (q (q (ReplayFast.packedGroup 6 0x59c59289ab0be62b3414586bd05fa1b5438a80970292008c01580c1135e26e41a6877e863705cc045805301f605c42a282bd0d5e034c4cb82db02ea25c40bb896302ce01d459289ab0be62b341458b3e83130ac408740fb82e6022c02982bd0d5e034c0b8899705b605d44b8817712c6043c0b380fb0cea1ba40c489b500ea14b459289bd135617cc566418982e205cc0878053011619d4374885f10c201142f88df681f705cc04582bd0d5e034c0b8899705b605d44b8810f008a16e42b7831302ce1a1c3f287ef0fe21fcc3a0827d05160a0c4d58acd135217cc374852f0d3a1eb431e84a10c5e19c2069c173011605c44cb82db02ea25c40bb8963021e01142dc81670aaa15341f983f907da0c644dd89b50bae174c02989a501a61a1c3f88741050e0a2c4d085a11599034e087817102e619d42f586e88117043c04580fb054e034a07dc17702e2043c07f804502e61acc35789bb13ce174c2ea806e811705dc0b8810f01fe25941058219139626ec2f6817702e2043c07f8965043226ec0228173042204f42eb89d90baa2cdc02982bb0b72022c17d87ef0e9203ea069c171021e03fc15d897502ce05cc186856901a6151c2a5849b0942129c25289e113be2b344eb82f9065a1ba43a08189164218ac34940d382e2043c07f8975008a16e40b980d304fa0a2c14189d3159a27442f986e90cba014c59b8b2105f61fbc39f852713c2193c534831b13751cfe0bb8171021e03fc4b281670f5a0fe453489ba8cbb0c342b4862d0d25034e0bb8171021e03fc4b282bb008a16e40b381730d7a1d0471285e70fe2374c39f8b4101a61d3459b85010632174c54189ba81a7043c07f817102ee259415d80450b72151430489bb01a6014c343808b0bd617b432e89dc81a705c408780ff008a05cc2ea80d302792d060b382bb1c4a1cfc35e86d502ee05c408780ff012a259239fc17702e2043c07f8965057601142dc817307e60fe418c89bb0ba61cfc0294b3f8d7a1b5404a4b3d808a043c0b881730206041442388491671278e0b9804510c2217c59c49bb82e205cc4dd80ff13c52ce62d98e60959b2b340874053821e05c40b9805296570b7434e4acd82e205cc59c4629847618a420b4ac780960e22559c5830c1e169a546c47908492a0e10c83f91b9e271a534c60f008928961ec8ae493d316cc6fb49e587b20e2a4e3c2190c111ebe10c83f90f5d26f62538a8c931b16d402583a70711262e0bc8db08ff315cc2b48323063e0ed2022c045021f05c40b9810f159a0ab455947f78f421c023cbc4f50cee135235cc1cd03211a06385811a8c63161433285a68aa7161433285a887ef07cc54b408b8cee19d44f4404582ee05c40b982b1011604140818961008a266410c83f907ee18c437482dd0aa518c61fb8173011604140bb817102062584022899907f21acc0b3830d0ad2157c24887c70f5a13d434a899c8abf05cc0b8817512de126c253899505f2266a1fbc1730116040c08281710ad20fdc15e82b7133a1ae44c643f781160414081817102e61484374851f132617dc4c582d902ea25bc28e899505f2266c145817712c201144cc83f90432059c6e840458116040c082817102e60114290851f0dd217ac4c9404581160414081855f07ee05c40b987f7133a13d4357817712c205d44b782b102ce155c72c8631131e00ac340899b0b420114541468182e205d40b9896f0516039a318c55f02e205cc0bb896102ea25bc2cf85a31336261c145802901cd157e0b8817502e625bc25284a7131e167c4cd43f782e2022c082810302e61fdc4ce82bd0d5e05dc4b0817512de0ac40b3854907da0fdc4c9898f0bd617bc2cf86e91316266c16e820b051637922a9c69f144a1fe205bc52f0abd022e158817702e2059c0b989750d0203fc15d89650116151c2a9854b0942126c25284a713be27844eb89e5016e0be43748189065a1d0410a8219138e168c4f1432d82e20a1c2d289c6831315bc18981710ffa1fc434e863d0ce21874315818885f31584182864b0d5102de0b8817305ae0b744e985f30dd1022e0b8868101fe05dc4b282bb12ea05cc05b89c70052085414382f90dd2022c4f183f90c6d022e0bb817112ca059c2f585ed13ba022c4e583ed0cba0b645348b2a85f325d4143817702e203fc4b282bb02ce1ab416e89bc816f05c434080ff02ee25944ba82b102ce05cc1868569065a02dc17c827d05160a0c4e989e513a216844f183f90be61ba418d863d0c9e2784293869d0ff61eb459b862d0d2d0c6e0b880ff02ee259415d856f06362bb459b89e70c3a1a143cb87ec8be71584182864d0d5102de34080ff02e225d40b980b705b20b744e586e90bda278c2f9863113ae05c443e887f1c5518c60bb817112ca18c437d87978bce1242318c17702e22b1c4b240b78d0203fc196817702e22594158816702e60c342b480b7041608644e589e30b4617bc2f689d713ba1ba41fb852b0d2a1a7c59b87e0816f1a0407f832d02ee05c44b282bb12ea059c4b586f9158e275c05b85a513c9062634289e6816f1a0407f8171016e27444ba817712ca059c19682bb12d61be417e8ac713ae168c4f187490e821e5c3f8830d0ad2062434b861d0c62277c27e8b3c816f059c34080ff065a0aec4b586f912ea02dc0734b3d81ce03ec21a8025004e2a7a0c4c6810576) (q (ReplayFast.packedGroup 6 0x155a4eec4cd0e6d27661a586cd0ed5275e22d89f08b8f171c3b149d3843e04da4e8c2011b49273e72a8026939b0bbc0b049cb87160e1c25f838d1365271e1ec8e32937f15642b18488937b0ecc0c5499d933a02d24d6c5331c4d1fb63b3877b135a39ba18cca89038a06940d383190fd926ee3b38dc5137336bc19849b788f60d4a4dac7670ef62b224d7c393166526ae2b2850d0b6126a60338a1b00d9269e16481ea934b09344d1c2cb016926860ee8d9e933b0a5c2578de6933705cc0bb806692f30b2c164897906160b2c16480a900cd26661568bf2932f007c3644995899a378a4c9c12d016926460ee871b830e17243d4871a931f166c5e3498783fe06a24bfc2f10ca925e6036840700cd17ce1cd85f284e306a413881a492ef07140d3497583b225fa1b5c36b06a51fa61c58aef0fd107060e081a692e70bbc300497194222734060897692df14dc0af496392c6273c05f897892cb18442fc4963818a030c4b9496180d20b3c035486185de0592424c12d01751fc610f80a88fdb0d34584446788ce0da41a947e783ba397c59a471d830a39ac38e47dd8db21f723f2c1e903c604da3e1c7210e8a1d823d7c12d089d1eae11d87618ec206123ccc53b09111dfe11d800d082e18a43c48db90ebe061c2e087be8ec306ac701823286871e443b4841706860cc23a7c36908de0d4a3a6c44f096a02ca3a5c5050a1a0e223a0c6cd0f221f0a39fc0f500851ba61e483db0842141458f46e780960f14370c39b070d1af62cc8bcc8d570db41a94683899a36ca32ec01d0d99193e00e8b110c7f08ec582462f89962cd41c9860d9baa1d8a304c6670ca517ce1d2818a8be3139c01245db9bce37a4257834e8bab185410245d18d9a1e44536455f897e157a2e5c3d1070e163e509838a8abf0e341c445578f1a10622aac33f15b915460b68b2484f71ab413d4125809204922a6c16d0aa1152e1f48afc8a93285c1c3454782da1eaa2a2c39f15c5009e25380268a43140c55f45098b22113419d44ff80062b0227dc4a714e913b62d9860c89d716cc35542fb8a060bea251c2e90e9d022e2c7808a89430bac58543f3809e2b62196c2f315cd0c6e1798a70863312b43b042f98a261b8215cc5950671097628b84a284230b4428786948313183c2d4416786060c44136413d89da1564275410f84d606a207dc5090d25034e10d82048117079c0c84053841a0e5a022c0e504ba1d2c37a402785161982012c17102e601142dc810f004a040c082808b0dd2034c01385450a92147c4c98053133a0af434387ed0bce05cc0bb817112c217ac4e3899880a705c40b9810f004a04140818045108e2124186856900a5034e0b88173020604144238849061a15a459d805396721a4a013c10f054e05c40b9810f004e00940818175020a25bc253817712c21ac402285b901a61f2407d813d05720844029854d09ea13cc4ce89910ba618244cc40538fe216e40b8816702e6155c3438053133903ee0b9817702e225840b380fb0aae0fcc1fc89910bae266207dc17102e60622069c027021e0094081817102ea05cc082896f051605dc4b086b1008a059c07d813d01a6062627a84f3133a176c4c840d3821e05cc0b88025020a059c01386b1020605dc4b0817512de0a2c07d813d094e01142dc80d3133a17543d7899881f70ae4108874081a7009c0878025020605c40ba8173020a25bc14584a702ee258435880450b72059c15e86870e821fbc10c82110f5a266409e83f30bae2642045c027021e0094081817102ea05cc082896f0516129c0bb89610d6201142dc81670cf2148416e808b133a13d415e86870fde1fc43d6874107e60fe410889911332175c09e408b85ba00942908679004e043c081817102ea05cc082896f051605dc4b086b1008a059c04584f31322174c2ed8999027a086415c8de48117011408780250206041402982dd0a4219e4013817102ea05cc4b784a70d62059c3ab87f30c7d014e0b9817702e225841f983f91322174c4cc4027804a043c0818025021e022c0138052813312141a94053804a014c31e810f008a05c40b9810501a6261c04c860f133102660b8817502e6043c012810512de05dc4b08029008a16e43cc87bd0f8e1fcc04c855f0dd219e45954099946e0a1c0734027821e009404580270b4a009408780450b7205dc0b8817302ea04144b0896f1332263c10c83f90f3200ac3e382f70131034e012810f02e205cc290851d0dd20be44ca408b82e205cc082899a80a700942b78313167a19c2013c025021e05c40b981050b42266a012c04501160094087817302ee258c10c89bb0422268c2e885cb10be21842c04025804a022c186856913c61a4a012c0d302e6022c0878171132e0b6c0bb896300a603ec2a284ff09f60c644db818906361ba41968025012e1b9425087f3146100960ba817312e205dc4b1802b004e00944d78a9f137d12860c481730116014c15e86af02e2265c16d817512e201142dc856f0626059c37382f70fce0bf4341828b0c3a19c4566432d811605cc0b8899702ee258c03a89b500e6269c087831b0dd2062406980450b7217bc05b8e3b13750c6e0b981710116265c0bb8963063626d419680730bee269a196c08b02e60c6c4da805301f613ec4db8171021e13fc18c8545057a1abc069899705b605d44b8817712c6) (ReplayFast.packedGroup 6 0x388a4d4c2eb04dd19ee265867a92eb000c52b431d867a0c7421148cb8af60a5414c85ac8f430cec19c84a91405193e2bd8aac8b971a8c32a455f821614dc08844d587420ce222bc8cb114616f4467445382f6001a063ce75018d10661918a6a882f0ab45bd40c78b36031c0068e7307a3012c1aac32307a2172c27f800681bf10b42af40c78b3616dc12a82ab003a0de41aa80df085a1b343638ab70f221da437882ad071a106420b8331018e12fc279845708a60fbc1c484d500a21e8455e875681bf0d5406f817d162205e41918580831f07cc12f81a103b206ac0c74355803a0d541e880df02fa05e4155801d0646193c0288ae70b011efe0ec825e8eff0f644e54355885a1e341aa4765824226a22a6c255003a15323a3c285028d037e0cb859b01bd1546170855084f7149c13d458f8b1e2cf23a2c6af1cd11c8e2c28ad08de7161472746e782f63802029c3eb00a506262c181888a8b16d42a246298b6e1b9a06fc0df002218a439185b706460aac3a2800300a21b344dc842d0de51d161e8864f87160e1c25f838d0c9d1c8e3148e728de71bac62c464f8f762a7c2288357069d18a606f81b104aa00444f6871f0e4e28340ea81a08a9b1b046d8872303e606840bf825e866704840854283852e093206fc04b0506037c6e38ca881bf0a0c06f8e7285070ccc191800705062d1406f8323000e15fc545801716861eea06fcb45003a1eec25f80250b95032e06580df04650a0e38d857f05560074327828308a2117436687bf084e02f42a68e511b61153664686f3191d0a0e12a801d0506109c12a801d1b62037c52143338646001c2bf80bd07a618a4228845d0a9a33245278333084e10b43798cc686670e3419987651b862b922a6c57f07a6153438dc2ad19fd15362bf845d07a615ec2a646f38af637122a6c64f04aa00741558db10d9a08d43df84270a9a0ab45008d7e8a9b32345cf809b02421ec4033823512e90a0e3df8a5d14221bcc3a283ef019608cc141854c8c530c8c003857f07a618a4654801d0f7612fc51246298646001c2bf83d30af60aac20889e518c22e1c73c809b0e3633ec216877f0c5228443a38cf90cfa0e3408f85dc8e37026c1e986650e8e109c5008e4f046a19f4090806900ce0e341d381d90e3633e23a3c7bf14ba28443908357071a16b4726874693cb00744f287ba89bf137c1c54e79817a12341398cfd04b223ca73bc3211b352d2e1ab8b4a93af0eec4eb49e5897e279206fc23501be02e20ddc58903752a2e54585ca9b4336845064e7582f216246dec3231b7939ce1568cca9ce316242c18cd6967b09dc59e455f8f221da42af4e6b8a72196a3dfc7910ed21efa572c3d9083212fc572479f839a1e7a1aac3d10832105c25f845106aa2b92732c13510fd28b60bd8323145937163328a010cae194c1468dc487a7013c1e94bb380322eca52ec00d14b90a860e882a09cc31b244b44e5f8952195a0fec26703fa06a2063c16902da031a72cc5971a9139560ac80869c9f19943194e3f8b3234a271dc1cd011538e62678d709c5f08a40544e2d80262d52715c60f0b553886147826e86d711bc1b54d9d801a10b46ce89b89b6300746d849ed801627b20fcc42d03f12c7614d8de683f307e458e4e07899627ee36687bb0efa27ea701c01d0f7517c62b485f09bef133468241f989960edc0fc4de5844a269a6f0c1b116f536de12c8db69bb7095412c8d089bab08d46d14dcf88962802066c017026a03343634a75846a29d22ffc3df13d617fc2d183509b8f2b4c2e540cd8de203326ddc6650ca9272622e87ba837327240dc47fd82921b6636c87fc954704a42d84a018cca18e2108c665032a18e410886348e5f00744d741b9940238e40dc872f034e064c10d82e9154604da2f4ca890bd236ea6cbc3df151129061568c6a8377365c0dd8193148206426e2c2ed04d917fe1ef82010bfe28122e5c5b70b9536f62db85809b6f301c12a8c68962316245884a71890a1db212fc01914e1070612f81c09b6700643664db184aa28ca6d7c1f30c1526f61d589bc9b571fb44b44da783e6367e0ee81d69b3b1c843a287aa96572cac5f047ed87261fb25a5c38d1cdd2d1622883d10d950f2e1ee83cb03152d0e25f8dda9683005c3644b3f83da17f2306c60d066527060ec89c0941313343c8877d14112cf60c58b3b88fe2cde1ed86ca9657162c5ef4a718d9229c2592c01d156d171e2e3833286570e4c1954b21813601a23a9c6850ea61b4218cc3190d552c7e17482048abf157c19943d387e60f4a4dcc7910ed226e23dfc7bf0abf157c20c4b118b0a331a3f0c7e1016d296600b86cc8b1f0da4236835287a729641e9858e961713346d54b098b0634ba582c22d0456010257ec39315b92bae1dd8a1715d50c5622d83148e770eec30541f78e7607da573c5890b0a3162571ce17004d2b762668de1085a39c256cc1c513d52b362c185851a7d2b062a081608693160c2c28c9e868b0d241a28a5c957f07b44fb4a8381be031a53ac67d0e3525a60ee871f0e6a25a46d64a718e6a291a536cc850556347a534c01b0d9128de22d801f0f7528c604d803c9437026c0334a1780361b32509c1c513c1284673287be93e300541ac8dbc8eff10b43bf49e7807e00f41ab81ab1205278e22d87ba93c309ac0d349df803e116c3a04557899a))) (q (q (ReplayFast.packedGroup 6 0x132c651468b83ba327a21ac513023a145c3fc41818076388a08ec181023a144c28b868b11dd060612081791bf20a5c4c9411d8482047425f89ed0ac615640bc818109fe269a0c0c435030215ec08e861d044a088c36986d10b551b4e290881c8da304740c084350436088c0b5861d0da6148636887490fde19dc29046d3848212fc211861d0ac61564277893312a61acc1fc86d3127e1b541a68553090d1b562bf85fc886b158c2ac84ff0a2a060443188670d5e090442d81790af618cc14c80b5023a12fc211861d0ac61564277817b0006269c03183a50606086c1118801109e212c0b783f90da621742a9826f0916214c0688199021a1d520c0c179044e175c4d3411d8302047428a850710bd0476120857b0c661874277857f025a23bc42d88570b7217742cf811d10a90606120857b0c661874277857f022a06044a689330a0e245c47785b90bba167c486811d893a0ca408e84350f2a1e020c0c1150ab2000c0bc87450da216e438389a70daa23bc18182250436089c2838817118e25140c0807100e604440b1887c8da7147420984950da61d623aac5bf02f62b42120c755089609023aac5110a1a16e4477424182f202bc2828aa90a22143c286857f00061d2c2bd89030bca37e43aa830104f20a6414687eb12d6090441d8821108525ae4a4895910431b443a487ef0cee0bea120c4ef094e208444f894d02f6000c0bc811115ca2b4415d81b1048120862ac80030da21c143a486f90fde038c17d80bd0222058433b88f7017e21f23f5c4ef10be219c410886510a619dc4b587eb057a1a1a4b5c4a70ac6156470b86f901c602f4061885d091618f433049038a221434477c00302f201a46f2806c8ff3000c036420d841a2aba04bc219012d009622080248cb3052c06c41a784d6121436583530352069c2d285f70cb11fa607480d886df0fec1b783388fcb14e419c83fb0be51f4e21089ad08491e8621f80248eb732741568c728e0723b447780068ddb0eec4ff4025804a108218ec72b08f60c12012c02506391ba601289d28be700943d045cf804a370a2c7c02519f115be0128a6a8ac300943f44555804a2b9a2a4c0250b1d13fe01289bc837700940dd43cb804a0f2a20ec0250be50fde01287e483c300940f043f3804a29fa1f8c0250a9100ce0128032870700941f84213804a084a183c025060d0c9e0128e44831b00940c6418b804a062a09bc025026d0c4e216860c861b10b46f14305804a1ba436542858d5a0b8c4b5417787760df20bac4cb06fd05ce4058199100d00960bb8173050a00920b8c60f0bbd01763058a0b0199009602e804b07ee1c0c012405d87ee05dc0b9802500ba387418640258b9e009458b86ed157210741934025864e00940b881730646012c1c181751526043455c813510fa001a0bac323004a15bc2b0831302e20c140ba83f3162615546cd438387ee0e0c27f83231c521d6a3dac32513d10fde1fb83268eb72ae4376c2b11645037e36680de8ad30edc39b406f83b201ba1fbc17702e61bb2012c569004a05dc0b983f7050a2a9202ac1ab06ae015220ec17102e61072381c05d13351076270805102190a16381832682830a140a04185801a06121fbc17702e6266c02e8068804b0fdc012817102e605d405a841d01b117c600481b11b4517661b1875a87ef17640b8817307ee014408545d98ac217c22b4c5610ad2323401245cf897e0092193c327061915ce2d98e4287ef15842b484e300490c9e024817102e6042a18bc7b503ad0c362b0856909d2009209dc0131b41017609d805d03ce1fe43e9413b80ba04ec1c6830d062e07ac1d385d90bae240a09dc32703b20e342b085730ad20de41da81e70b9e17642eb805d02760fdc4d88adb13ce2a1c1f183bb167e2a5a4f3c17702e229e24d8c3f702ee05c44f389b114f3080404249b18ae60c9c2b7837706f215841f185fd0b56003458643f782f637ba09dc5690ae60c9c1bc83b50bae17642e781e703b20e34182813b01a617f41db89b115a60fdc54349b186260c5c53c81d3001a0df43bb875f1c320cba09dc05d02ee05c4043838d00ba07641db813b13612b566e48a4694f307644f3490383b22b7c4f38adf15aa05ec6f78a79064e15bc2b98377164e0d6448181ab0b55279e0bb817513cd2b5653c8adf06260c5c0e98af11c322b52076c0ed088e02d26e1c4450892062a576c4b715d935a6259842099ff12bc25a842099f70ac41568c4c8d73162435c4cf98952143c0c54c8d8092012c2744c8785d6036c0af4c65859a1a4a631c0db02c1315e32b86a898a7314c6438e391ad1314e5cf8d7709a232225cfc4cd099632421aec34106b92e1e1a083c0968b087401e4b4382f609b259ec82703aa20a24e9c2e913a521d64398875000d2c460bf8ae492e30bac71041ff83fe29322f4c3210b1205e42f4858092c7258c4b84ae78a0a14d40c54ae595ca316c62a84cb18a52b9670484d1099e3332568cad11a1631942688d0095a32b4426784cb18c52b466fb8c6a8fd31d2c3f44ac198ae19fc62c4abd852e035a556c48d091612ac1a84a8b810a2b040444a6b85d2088409b4a4f8b06183c521c5e10bba0b4428786928fd312a43f4431d863a0cea512c4050b4d28662bd83fd14230ffc2d34a03943218e24f6c12d0a3103ce07880f313cb16b44e5c5a70456) (ReplayFast.packedGroup 6 0x34a22dec59b1ae916ee29e85310006044c2dd85bf055632922ddc53d0a62000c08982ad0b7d143e0bd80030afe166c28785310a7a14ec2dd85f904422c7c08985bd0b820ac46478481180d17066bf8481189516f600181130b7a16fe6a482b118f116f612a88f712020aac33c8ca48b77143c29d85598afe1802287c59b0afe1b2c5f681f30a1e180429a8d7f084a231c2658d748a1f166c3658bed1a5205ec001850f04e630ec12a85590a6e21c409a8333191d156621288f71aea132c6bf450f82f615fc287854302b614862ea85f88a330da40c5451188721082287c17b0afe036424580dd0c020a44176826e89df23cc1a088e8899312c42558420893f0f240c5448b82f6036470a80dc85f705ec61182fb086b166c61d43a582f6166c611436d884214c421142fb85f603fc1b68c45073a0d9c0c5439d88e61b2c299842486db05ec611839d00260db45b5439d85f603fc1b1836d06ce30e45b5818b00160f6c36686cb141214f42988975180d0bee0bd8c230b360da461d42cf805600a446a85a511150b161fd806a85871004034424192b224cc31188e6847b15ec2018a24841b15ec25c829b139506b61118e22825b321c0b140ff80060834288850501fe0444082c17919f605e465d82ab18b503fe07f857b02f6000c2bf8105025a06b410685050a1a14443a588df11ae044415582ad192a31ac1c98c85067210ec1b18660835b03fc120820d058604142dc81ad025a08e411d84ef0a0a14441628393047a245c3a98856858b112c00185110a0a0444096823b089235941588c80858704b411d80030afe083428285110e96044422582ab1925083607f8848825b03fc106812d0a1e145c05d420d858604142dc81ad01fe235c08285b902f2239c2dd85c111c6083445242c381fe090628a82c2841b089c0f582cf041a141405d420d90a2239c00188df0222040c33b8c7a835b000c0bc851700da01a416881ac825b03fc424820d025908f61c989170cee244a106c5050a2214342bf80030e9604142b285590896173c21e820d0cfe245c4a6823d1a5a133c0888c70847b0e4c2658d16841b346c6988d390726132c489412d825a112c6a3412d847e08f409641af801a2cd2096c1050a2214342bf80030e96109c2b2855909de173c21e8d3d025a34d20d6c22503d504b668f81dd001a0e4c57e8b350b8e215c3b186b302d6046c6cc8749041a075a082c12d01fe02cc08280ff0176143408ec29b000601b40348223006a388a08bc57b0b4d041607f81050a1e02ea082c2c50a0a041407f80030222045c445889f1096225c081867718f608ec08e4117835e06b428280ff09de09044738851058e0bec1528116848306b40d780030a0a044427782b7022e08ec15582ad0896328a08bc0030222090408b86af05f6217c33b8687161e381217dc6af02d61cb4712411790ce25340b58103022e2ad46f942a987ce0dec1df4241854e0aa463d411d913e1d14425410581fe041405d85050afe000c3a5811d02f6112c21e8d071a06133442f87451299047607f811d017605ec07f84ef000615fc3a5850519c210f467184cd10be253446f82bf03be0ac438c410584820412162c0ff01750b0e28680ba848303fc0bd8003023a31743d885050221047607f84ef0476239c42882c703be1d243f782ad05f5041607f817b000602ec22585050222319a07fc003025a04142838111073a16fc21a82410af603fc31985630ab213bc08e886712662534161810302361d6c16287010992104c33c8a1d127e2574325848b0d520cb405e82d5028a220a08ec11d000604b4082850702220e742df85630ab205e442f8677058a13fc1d28ae5055607746a142c5800604b4082850702220e742b1855909fe1e5208ec2c5025a0414283839d086a09042bd80ff0c660a6430e811d04921d142de80030cee19d44a2894f00ce08b409b82f103aa231a162c39d058a03fc30e84ef0ea50e760828507025a03fc30e8435023a22dc458852110990416096849e81ff04b4120857b142a0e740b5810502f2090405a8297049a0ad417f8435023a158c2ac84ef0006127c2df8507129a0444458892f0d5e13fc03381df0e16146443e80ff0eb61e54560868b085a19fc63f45198aca158c2ac84ef02c2058c03f80e901a21b2c48f893506ee152c484449f823a1fe21cec105023a000c42f850700d90416082857f086a04742bd8170820b000c0bc8241016a0a5c12684bf022210d428c830b05fe04742ac849f020a0e744568933020619dc3ca439d8ac60a5c3388435097e0904211811d073a22dc081875b0f2a104c33c893f0c9625721cec241097e108c0bd81030eaa19dc3ad8c6b085a32142ec839d0cc3166c6294105800612fc0888423016a05ec0bc884d10ce216c33b8795020a211c0b080e901a2074c42e884b0826342c66981b11749127e0018179048202d414b824d097e044421a86d3093e2194433861f10b5127e1208435097e108c17f811d0ab2040c08b87051c2e1e0445b89591266127c3ca867912ba1aa431e875b082624fc38488ff04fe19823cac1791942077462d478182f219dc6508c5b03ba22b430f88b48da7090425f84350a3204742b18559083a1b4a3aac1030e0f328c1568c768da7000c25f8111084605e457286d102062134433867703ba363a368cc931932)) (q (ReplayFast.packedGroup 6 0x1d244b381b702fe229c03185bf11d60afc28081de836b00b4015866d02f605e414e829905260a7c13c821511a623b422c80430b3e23ec10b83eb036a1ca43e08396842b05cc36980ff0cde062c334802d0cda15fc14e829905260a7c188821500860dc42cf84c301fe062c2bf85f9059f14d4212844f01710ade06b853d01b508560bd80a917061d545b1815901ad05ce36980ff0cde062c334802d005619b40bd800302f20a7414c8293053e00f40b98b8308b2234c3ac87551b2a39545b14173853e0a7401e86d301fe19bc0c58669005a000c2bf829302e6021c160853d02b2054c29b859f0d960e2c2128745036623b447488f30e1623da0d9c17b0eaa096c5cd417380560a4c6ca8173052600ac6ca81b3053e0a74061803d005a19b40bc829904f20fb436a859f042a234c45e807716b62d4411d8b54842b08540cc88bf094a18da0d9c8ed03322302061c5c7105900b6369802b01fe0a7c337818b0366030c3ff802d105e167c15b82c1800615fc04385430bf10ade2bf872c81871b4c07f866f031606cc167802b0cda15fc149829f0e9619a42cf84c30052202c0bd800302f21b2c06d881301861fac324881f0a6a150c21280870baa36540cc86f884f711fc36541b386221b4c01180a9059e00ac14e8293053e09e40d9827b105a20cc1f58829104605a410b82d7056e374213dc3110da6008c05481b30c06211c0158217059e19b407f817b000615fc0bc829d052609e4184816d050a150c0a9853700fa0e2c2128693056e0b04172893504f6253a172cad103622b92160c901117a23fc34382e50f450a1630188470056085c359851b00e2000c2bf829d052609e42fc85350716109408982b7050a23b4479887111ee1a1c1f5849b09ed0a160b686b30aa221dc1f582d71ba106ce28d83110da6008c0548071059e00ac33680ff02f20a74149829f04f20c243ca882d106620fc41088450d5a0b8c414882302d2183c34b81eb1086209c160817f041e0a143b987290fe628740d986a104b60522414c17b000615fc29e81530a6e01f41c584251076171c56847958cd20c44369802301520b3c015866d053a0a4c14f816d005e1e542cf87051052030c05f89050a7a21ca414c821121e0b8c35683510a3605ec0018829011a22fc29e81590a6e066448284250ba920a603880ff000605e413c8309062201f430788750d2e07ac0a4890d11522874160820f0ee5208600185430bda02323cac17b02f223ec42386cb01b624e406187eb0c92255429a84250baa06c412b8c0c859f008c369802b01fe0a64149829f062220ac167802f1012235405484b703161e542cf88e28f2b146c46c882b11a615fc301821707d6211c46e80c30bfa01c403e886f072e0b8451081488eb3202446c817b000622ec044819900ee2d4a389c57b0c2616aa37cc8290052201a369c55d060219a43548094898b15fc30985fc88b32e0c5c4823b16f902562bf86130bf100ae336829d0cd21e544108095053a208444986690cda1e54015829f104a05b414c888b0526223407f80030afe05e413c83110316146c22c859f11361acc1f5884701b62254369849b0fd6039432486f50df2228450e87590a6a150c1c5889710d61c4c26282e10289211e2bf84c38a7617e222cc51b104a2234021888f08b2129429d853d01ce228443584c30dea0b8c05f8afb143a01c40a448218f2a0a6414e888b0cda15ec149829f0f0e20823cac02b05320a74445866d05260a7c25684b7008611623c3c3fd0eaf0ffc2d547139882303c11d8c2a8987201401e8893104a223400180d710d6021c05f807516991166412817901b61b4c17bcb6116ca08ec5b4402b8cd200aa10cc57f0bf100ae14e829f104a00ac3ca866f0cda02561f2857f0c2617f444d864f1b2a102c0388805043212443e382f7012900ae3378299053a222c14f88250526223433680ff02f605e40c588210cd200ac36580db112a1b4c3f58649114214d421285d504ae0efe6148459185900ae337866d053a0a7c14982991116208407f818b0a362094446857f0a7a14ec298886b1142225c05f82e10056223c2cf85f880571ab44358893004605b42bd8357094a00ac1f485ab100a153c03881490e26287438a87870eae1fec05b84c3077d208607f818b064e39ac412888d01fe05e40c583270a8214e445080d70d3a22543fcc6490fd730cc608823b18911e5620083fd100a1e06015888e8eab096412a8b8a8ea700b4417474b805200bc406474596da0ac45af472d9b2a17f238cc39d03151c2e1a08c528e0b223401788e88e0314f424346d3911a030c44a469d8d3a23cc05f88788d3b030406188708d1702046ca468782f222342df8b1111ed188e29c853b0c01175660c8c2308b230722e3c825033220a22dfc8a700be214a287c2a50a5e143a2ddc17b1c41143e15582ad028a1b6434e43a5874a14cc2a085bf0006044c15582ad19490e960bd850f0b761b2c2ea83a50a6e05640a9842504e6171c12a88f311ee188c64784cd1ae9188e22d82ab1935171e28783a502b216ec3658434874b16ec365850f0006023424583a502f616ec001850f011a122c13985d500e2146c12a887105b60aac15681470e2a1fec34e89010a6a171a2eac5bb0d9617022e2c1dd0b8916fe00181130b7d171e0898ca4874b0e9461d45c18b36) (ReplayFast.packedGroup 6 0x5ec61181f31769222e001808508020232441c57b0afe0fec1ff85dc843f087c1024875897615ec07b88628bab175443a8cfd08b6342243ac45d08c233da1dfc25704b60efa17dc2fb188521be62282571859219e014886582f219ae259866b0c9d1ff63fe869d1045218e10685ac90bf15ec2d684090d6921765ff8257180d216e05580ad0c75190632086451201215e4ad864911f913560bc8cb90af6003426a8d1c90ab0e9462144fd89fa13e442b46b1879a062a293c6b30d62254205bc69f016e149c43c47fd8266114434e80c510591a6e29787fd0d35181e29783ee8bcf179c30346f98a0e14c40c54027804e129c071ca3f01c51bde23c834e8c5f13740c544d989b210f420f42678d9a1dac3be86f9068509861338261026d15164ce8420873f16341cf86f70a8a18ba426c64d143d1f9e0b983528c5f0cf419c83fd0b9d173660a82ad18490d161c9830c80ab15e418f8c1700aa0d14005800d16c637ec60543458646306c3f38c1f063e305c1928c1d0642306431785cd068a37fa317c32118320c7c60b87e7183e165c6118323183601541928c1d0af22804213862f18491f9e4268c21063e305c1928c1d0fce01541908c190646306c2bc8597184619945008ab3084e0d5c6128e670661213618f8c17064a30743f3832118321e66216884c80ab0c9460e831f182e0c8460c80550b9a1e6460f87e7109b0d1436683428fcf002c006884d16c51e661928c1d00aa308418f8c170646306c1c9830d0996309202ac0550496302a02ac235063e305c1908c190646306c2bc800d0b2e308c3328055084e18cc33e8c150f32307c1c989908f330c94190818903561c7412786570caa1fc43cc40558cca08d418f8c170fce307c559805503111f9e18f8c17001a08d419187e71835214612580ba909b38ec605484b808e026c5454849844e154a423c1211c39210e074803e9067021c4e6808890570c9472b47a18b221e82414c55b0ac638f2413cc6d055a3212346c5270d192086190832300fe0f8a40fc0050abd202629986008ff3003439d468d8d5a375a316c2cd0c590fc6346813687df0fbc27c83f08b9b37f460e45138a26173434a462d853218b412647f1895612b455947cf8aba15ac24441a581521a1c11481a48f93161c01247c7824202ca3d1c425084610ee239843b03151e761c98da906fd1e561fe840b010d1e1e332865708e2120c0c5468b8b0e1a2a3b9c591087e0cea1a5c359001600541a5838108a212fc1988427083d1d6607480d6836f13740db402d809600b224fc3db093d1d5e28a818a8ea703fc1a98af30dba062a343c4010d0d1d362c286650c62195420682f3031604dc1248dce819305b40b4801f08b61b0437780c88aeb15d40cc474b8376002c0068b7f055a2e023a4c53109d11d16175810a8e5b0bbc085409d808e0272394c56b1c19015e0e280568e1714dc37d84e7027a013c0418507070d1bee29b8e1a8df30d2c2098380860b11e418246f18a660fec0c546d38b0e0dbe3558a9b12ae2a24254850d0a720dbc0c540cb8de236d406546bf8966397a02bc31f06e209d4020805708a51a5e17f830b04091a2e5338a8506c61f92234c4230842135c234818a8d0f02043f84681843a074c18082048ce30a3413782ff049919be01482630cad0996526826505de035a336c71f0309193e4d280b88c6f17f42a585f88ac30c2c188824c89c313842b084248b8f13645544577871a396a2b0c57709c201442b04305860a10922dfc4250ac31584211428585e60a122a8c0cf02c900de01b8de883bf0fa40ef414985c214b40a4454b85e21aa2280c59b18d513de2c38dc115c20a745308a6689cb12ac0c544c3864a0c7c3a680ba894b0c9419184918a6a138a04bc49109ca025a24ec5410a72036222cc44308410fc624e83291c210fae333818a872f1a042a542f785b6051a172c47b083d039605f827d01c90b3e209851d0f390afe14f84bb1bcd0a162a1816084f3143410bc4030315085625d829f0ce1077e2928b86812f0fe404b40c1818203920dbc475084906d63078a2a833309dc233871881cf15dc531402d8b6e0e841f8402b8b0638aa014c29d05320a4c14f866d005600b4073855d0ab614cc2a0853f0a720adc21281b5005220b4382859f036d00a632d80290d3a208c0628836805305e40cc81df005220ac42287f9106d077e0bc881f10261fe44044199804603fc0bc83110d1602a41e581df0362066460888d10c92230a0efc17b02f217546058c15184208ec46e41b7804615fc188882d0052202c3e780a8836b039c3368293005a14fc29c865b053e0adc2a0857f053a0a640da803d00861a2c52941b582f605e40da81b308b2258c5b141b582f220b4469869d05ed05ce25b83fd031504563ab818a81cf00b407f857b053a19bc3c3818a80a71d2c3a987fe805b00b4369802b01fe0a7414c8293053e09e43378669031605cc15b81b500a6167c02181b3105a234c47484a50166039c08a86fb0b7e1afc0bf820f036d014e0da829f05261b4c07f866f03160adc334802d0cda0a640ef8053036706cc5588b6a80a70c443698173053e0a4c14c866d005600b4337866903be02a407f818b04f220b446988ed11f6014c03e828483bf193c07f818b0afe0dc42fc853b059d014e46988fb117a085c02987c70f92))))) (q (q (q (ReplayFast.packedGroup 6 0x26c401803e8e7703fc001818b013e2092390c3611a6a0f4c1cf8d1f18f605ec67580ff17ca07cc3908c351b5e04d439d8d2b073a2ccc4ca84e906f621f2390c3611a6a0f4c390839d08ee34ac21283bb097e1cda390c36101fe13a4212872b08fa3964695436186d6350c63d817b19d6000c719898d074e0edc26d89c717ca36bc61a836119fe11ac367c12d01b10dae1cf8d1f06d634f40bc8cbb03ba05ec67586cf1a6a1c8412f8be48e4305ec675817919761c842648cff061e282a390c0ff000615fc1e383870716136c20e46cf82f232ec0ee817b19d6221c39086cf0cba36b45068a47186a06ac5ce8be501d228c21e9c17b19d603fc2bf8019004200745f28d2b186a0e7439583d309d10dae0bc8cbb03ba0e7c68f8c7b02f633ac2bf841104be04ec5f28b9d01362464010801d1a5630d41e9836b1a6a133c09e8393122524660bd8ceb02f232ec0ee825f17ca000c36486cd0e6a1df40eb8b0b03da34d41ec8088873f31ec0bd8ceb02f232ec2bd839f1a86077409d8b9d0aaf0dbc501439f8af6009469e817b19d6000c1d8839f123234d4213859b0aae34ac00989571739282e09d8b9c9407166c69543cb9a6a133c1bf436b81fe0dac1e58216940305ec59c49d993b20ab41558ca093b3350c1588c748fef0eec4ec47a389960d8c19c85d90f2f0e34213837f1bbe391a317ca67150a178622883b713fd176e0a7818a88d3121406e43d788d2136c21143c7878e0f5a1b2c5e10bba0b4407d434d888218bc19b836508ce1104239847b066e0d7c1a687a30316142c2ed462f8882108220fc40d01110d862db838707120f141d143358f0a100c19a83610c5e107a1d4c3a90882141c2998e308f0b141c286841e8edf1dbc3c244f588fe0aac1588d2a88ff31bc1568c908753110420f42c780fe00fa081c2c709ea040c3cb87f702350ae61d482b888db11fc236477386c61dca4f7c46f0315221e3be888693db0c6c418451995e614641a9413b801204ea4f3c5991871176e05d85db0169135e35482050c010e8e26d84d687330e8c1cc818a93cb29b44eac2b1055a31b22edc2970bb506160d88184842f0d443658481042d274e1b189c4939f1d8c53a86f28b930e4c2e449cd895a169a4e5c9cf023525f626689ef082922260d7839312f9099e133832906850d262bd85791c520d241558acc8e631b0c3668731110f1da456441618a7a03440b046f9895e1be2003c889110e001a4dec29b006a379a296c3211c69051e29681469363013404641a3851e068a4d6c4ab09112676181899c8acf16cc2c18566866701241994491865a042c089850b092126a61ab83b7069d0f5e1eb818a934b276c0af499d84522a2a4c8c991130700744c1499193222ebc0098b4c9323006400b8990933712bc187499590d2057c2a086ca93270a6c51e44cf899e34f42688d2c899f13342678d349323003c5b14983802e00445a9495f92be367a4b9c5991a39096612a825892d70e344ca45458a8a02ea26bc4d70315259e2a0812c92c714e44ea41a3843a068c0e948ad84d60372167c495059d011613e80448fc3111c50146ad8d5a1f8242ec8ad10b91a6e173869a92bb16cc52748ad817a36da453c427114d201e45688068183126c060482990521bc2410c541104115461758550908b16146e747a9801a0cc23b1c58514011bc628386f084f312c413c46858cca161431982cd14010ace1118aba8073102c01c8e2e830f00340ee871f0e6a36b40c381d70502082411d823f05b20aca306c00d072607743068b3509821d8c3b48d990f521c840eb85c91b5a061c16c8209057a1a141408e0484b3096467948318cb619544df87cf0a7a20be256818a8fc305a429787e090470bbc17480d68c0f05b4411882f106a260c422860710610a2e13e828b11f923961ac809682db05a40b68822914f229c120861f11c925560148a6091a712a425780b4914f189412044f3914e05fc46940a1814213ca1d5c3ab00d5254e255840b0315253625684af0caa035c556493390e223b403c88bc922f15ec0d680290b4d1ac604383e10d6111b6236818a80ef01dc43b881100e62302481c1070169087e0bd821e90670fcc14a80b8904b0f34419448f8c96123a3cdc57b11962792278c82509e2227228ec3fb0bf913c625380e28553129c28f82a888c715fc142897302c110ce4a4893109e224f428e84130865038e14580e309f510ce23184331c1e1e6a474c57b1395239e25d857b10c5083607b820c82df05bc0b687fe91c712cc05a48b584aa22920eac8cd03aa22d2167c4f1059d215e2bd80db0dba12ec079480582f626a23c0c63d0976215c320405380a620143c0882491bf15ec2d648d78af605ec2bf85fb0bf20f3417783fd040a08742d5485782f60bac70546418c82215c49e46418c82250432188f291ab0bac2dd40278516009a461c57b0b5522fe0bd8179045200d40e9435d892e0d7245dc00300d522de14d885e8f4b10343d248b18f06077a456c6130af616a42d3821d07fa1312454c21d0bf91e962bf840109e601f42fe44f382f615fc200821f0bf90aa615484f30f49028e1e6800303f6028c04448a59a52116c69d48078c2615ec0bd81790b52169c1b981d2900702b403440c5917a03144364077900e21b403b8802900f01e403a8806913f2234062886a9137) (q (ReplayFast.packedGroup 6 0x1aa2096c57f02f212dc2d18375095617e40d18c5680fb03fc2bd807d0052217c2d6818b06d208c203ec2f900ca080c0fd80ff000604dc096807d08c60e240c58713080625821c4c2f900ca080c2bd817b071216b42568667097609bc6314389896e1b7425586b5100a17b4329412d85f2019410180ff0af605ec001808706de062c096826f04da11c433380d9097216b21b7c40b0e2504b617c842b033e0dbc25686670976122c096436f85f203fc2bd86b50b5a17b41b489530992105427a435595120db217cc57f05f20dbc2fe42f988560dbc17c86cb06d90be6001806506de0e24288808d01fe0be41aa818b0afe11c4196860086df0dbc03243c387be0db21c4c06506aa0e241b7c36f07be13d21c4c0bd00ca000c231808c86df166c215435580ca000c19d808d07ba08c219dc57f13b50be600183ff083d08c61b6842a83e714941a081df0e2e11920dac17b149209ca0afc17b04e60a141758653005209b2032c065033e000c15584c10b3606d208dc28f0b5103463338656812b1a743fe883680cb0254032811b07fa100401f80d102f205ec340805302be05ec5c2415f812a046c1e4836c8237034404a85ef01fe15ec08d82130a7227340c5411b885602540688065033e046c2a080d908ee04b61f38510823710ac04a80d10bee01940cf80ff02f60f8c08d812d06a6122c139817307ce190417d40d180ca025407f80d106de057c4b380d882bf14e44f783e2823703fc1f1846d0fce194a068c09500ca067c07f855d0ad6034408d8683093e057c4268511091e0f9c215415f9432025208dc09507fe15fc2fd40d1812a0ffc2bf8a3b0bf5019604a857f00ca150451d8e1b01a21204081c3ff0bf503460328a3b012a15040af80d10aa2196c3a986e101fe15ec001857f078a11bc0c58389096a12e43c080f1071a0cec6478c8313e22de2032c0650236025407f857b078a17bc1ea818b097212ec2d3406582361b8404a819f01fe13040f9886d00ca33fc4fe818b07860db2032c10506f2000c2bf823108de0e241aa88c71146148c17c8065119e040c42741f3855a07cc5df411b8dc202541ed811a8983067c0bd8a4087b70f6c1e4848181fe062c1f184af09720d4a237c5330e4108c607f80030afe15742738aee812b1b8404a811b89ea067c0bd82ad0a01025604a86cb09020dba04ac19f0556067c26d842b012a0ab41b78bbf192a0eec27a86bb0b32329204ac0ff09b613a438c819f02f605e448f86e1012a10ac572875b054a0a8c156836f15962efc64a8acf017a07cc26384c11182386c43b81450e1e1c546e987fb02361a7c42c892901560bc446c8205046e081c17e409581fe136c27486e1123e1c640cf817b0846109467f818b04622efc63581f31182025438c80ff09b613a423784250e12152c2ab847d0a2108c600186790cee24a44938709070a1c0c11888d88dc30aac0cf44db8afe000c1c583870e321b8437c87210d96136c29a853709ea15bc20ac19f02f6196c06e8511082a067c22d82ab0eb51b862bf80030dc11cae29a86008e4303fc2738cff031511be23780d108491c662bf836f0d06148629086008d5b03fc29b84e88a4305ec2bf88230a411a0e51d85f381b21c2406b456f8c0205ec2bf86971b2a15bc2fc4557897e109421184a9033e03fc0bd82ab055a32545df8c6b04aa23b4438837b077601d447584f51016101c38c447782f611da288c19f0556067c27fc2ad181113be07f874888ef059c58f446f92de21a4212436f8856067c2bd82ab055a04146048bbf0a9a003400489e516f60dbc1b6442b833e05ec1558a40882b23cc155885c87cf1a7412a87fd12f50f4e0298b4c879713bc47643ab8a22062a1b5c12b11a50d9e2cd8d1286c335a40c5435583ba26344ec419f833e000c1b581b586aa13d20cfc1b506ce0dac1e5819f0fa60d841cfc2b118dd0d8621184a901fe127a0cfc36706d613d41e481b5073e0e741b383cb01fe0f9c109890906d613d41e983ab06c215ec0bd85f308da062c4ea84a908de00344978273065223dc2cc819f1a761a0c63c43e786d613d41e980ff0a310f4e1b3836b07b613d21e5c0ff1c250d9e1cf83ab0b3603fc1d584f506a21b2c2558367031611b42cc83a4875706d40bd82b118b90dae0da817b05620daa1cfc1b5056231c21cec4cb09a231ca1b6c59b09e90dae2cd8c5c86c306d40bc82b1189906d60bc8cbb036a00340048d1f173a05ec675857b0aad06d61b58d4306c206d47198533131906d61b08c7b036a0e7c68f813d06da05ec675859b166e34aa1b6cd35099e34f422885390a7614f41ce891f129e21f4214842b0d5a0f9c1e587770ebe0fa4197436186c231ec0da8d3d06d6350c1cf8d1f02f633ac07f800309fe139c0c5898d1a6a133c489836d08a20e74194890912a610241d58817128a076412f8e40873b05ec67584150f121e443af8af7066234ac1ab897c86c306d469e836b1a860e7c68f8c7b01fe156c273898d1a6a133c1b0836d82f633ac07f859b0a3234aa1b0c451095612a4484892f06522a820dac0ff06c206d42ad84e9084612a421241b586c205ec67580ff06da06d4274872b140506d61b6836106d6350c23b84250fa614d40da436d8e420f4c1cf8d1f02f633ac0018c350d9a1da439d836d073a109c6958b2506620d641c68357173a) (ReplayFast.packedGroup 6 0x3fc2bd814100c900e607f83fd020203fc1098007017a00c424984b909621b7432c80d9029a031414785bb007218f432985eb01c7149c0b7803102f202d432781070c3a046c0718837107e20ec41a81050ffd046e293893d126225444a4881b020b0fe416740c5800e00c407f8213097203640a686dd0962124c05e857b02f605e4062828d04de18f432985eb134604dc1268207016a187448d810709e209742dc84330512197c07187d90bce20fa062c4b1097202e2061c8a704821884498402f9a8a0ab46c9400781fe001c0bd8273005e084c0a081730ca60bb45a1857b0bd6046a003c0ff005e084c003865b0cae14fc0b94007805e03fc109857b000e06ac061812d096e19042f585a8818700bc07f8115000e030c07f802f04260314096855b099204741ba8104825b03fc01783fd0201031601783fd01fe03140808375005d031600388fd018600bc1fe80ff042600c407e80c5105a05040c584b1099223c408287fd065a240408c88f71052041c27e88530576272a08cc67908263632082c17b02f2308c60881b116d5031601783fd01fe0412003c02f07fa03fc08080ff005e084c003888d0b4a04b432080c5018623f42ad84b9023220b43fe816500fe020c40588bd0416168c47d83f90b3904b61fe80ff0a7e0c9c08c86a8800f030c01783fd01fe084c0038541065a062c09680c5099203fc08ec519007705ec45a85d4800f030c07f802f0426047400385f7025a031404a803b113d031607f802f042605ec61182fb086a03fc1e78518800f00c407e8003000e031443685a50a520b840a288cd0e22126413f8645027104760a0811c825b190432485a511410476061802f07fa03fc1098173031612e43fe811d0c821914354811911390476017889b07b20bea08cc17b02f20c04181811c818700bc1fe80ff042605ec0bc80c3128214fc193817318ae17ac18083030232225408ec37503a504662bd8ae8818703fc01782130d32030c3208115828205ca061c0ff005e084c06180d0820b12e4080c141031500ee25c803b1639034649a86990cb623cc0bd86791a92344412a8c4a818703fc01782130d320ff429981730316190425c84b1016a1a6432d8031020e025443c850f186500be01880ff020a0fec017818b0de2030a017c02f02020342082c02f01a200c4090811c820312ec10640d191be00bc060803101fe0afc0208401025a062a061c54112e9030625d88de811f0a445a1408182f62154611402f82f6030c017817901a208a40e984010102023c07f8141031604043048273020a03040a0822902f605941028114820b0bfc07f80d1080205040c580c3011e041425e8447006205e412687c6820b03fc06884010282062c0618864820303fc06884010282062c06181790af617ac33585a681a3030c017803f035a211c01840c3805e0a543e380308183050401880ff00060b1c06040818af60204508808f13fa03fc1d54081805e023c001802902ce0fec200803f035a01aa017c081005e0344047857b018616b4014816716860ba444540c3805e05ec06880310af6030a040c02f02f60344018857b0102394c061c15104da00a42d6408181a2050407f80808183044c040c3d909c500be04780d1029201fc04a816d01021004038804306a600c407e857b02f605e42d6815f018204140b3802f0baa030c43783bf04fa126c5558c3b1866304422a82510362223c435835b02020462017c895106e00bc482416781fe27f41b040c1812a05ec5b38b630182030a0afc0ff0cb6199c19340c182f62d8c01880fd016e2dac44688bd11e621c422f828703e21d1c060414981a215ec00185ad0b5605242f7808482930ffc014803101fe05e40a9815e81a3010c0688053011e0d4c2bd817b11860ffc0a485ad02ce02545b3859b16c5059e01480ff02f215040afc66b0315052646183ff02f6023c07f82730282062c2f5860881a3023c07f817b0afe100434380a90a9e0c0c0b38141031617ec06886a8828300c4096c0030a661504089408f81fe15ec29c808f0a7203fc09684af031600c409083fb023904b629c80ff025a062c1ff83fb080200fc48b88ba825b00c42548a5a822b00c4001810b05ea0392082c705105902de0bd81b3016e2e0a072c127026d02de0bd81b30eaa2d8a047c8df095a045203ec2e1017e050407240659422062a018c42b00ca0f0c2158389020a10ac01881b1025a2a24118403180fa0be4032800302f202dc01884a30346056437e4031816e0be410e814900fa04140f6842b033e0adc288801d04aa068441687251b6a18fc0af802911fa129c01885990a8d00c6215819f016e0be410e814900fa0adc288825503da00740d087270dbe0d5c08280650012168c018808f0581057e05b82f9043a10ac1aa8e2282930a6c0c040b780fa10ac0328071033e224c0af886b05b602dc127825504ae0524288871501ba1fec29d86a1114102de03e80b70ab610ac07f888d06f6144410b836c86f710ac0bd80bd04e62cec1b6415f885601940cf81590a7a14440af8255111902de44880030afe0e1c449807d0a360194038819f054a0aac1568c9506f6225c27786ad0a6a21ac45082f70db202da096c19f0556105a03ec42b01fe01f40c5827706d901f603e82f900ca080c096842b07130d441b643698af615fc2fc85a70cce))) (q (ReplayFast.packedGroup 6 0x1c01880030afe042c03b80950a6a18042fc822101c9025607f8027005221940c540778062001c08a830301fe009c08b80d9000e15fc070853505da0bc40c58095096e17f42d08afb008601dc1e940e1860603fc013811701b2001c2bf80e305d203842fc41178a6220ba070c0270b42196c04a859f15f6010c02980e081c7001c2ac40d581c6001c13d80d50061038e0db803081ab053c0aa8153168627b2068c8dd0c4200ba013c0310242009a063c53109c903060bd82730062000c089853d0c820522013c0ff004e062c03ec0310006157a013c0b5016605ec0bc855b11a62994258844708721114013867110ae232c0bc817b0ce200c407f8003049a0bfc0888c5709c619040af811b000e05ec03e8d1d1a9e09641e5407d8006001c2bf8387071a01f469d8d451a52135418a407d800e095406383cb1ae9009e0bc803102f6000c31e86530d7e0bb4146810b04da09346fc80bd02961a5c59e802703a900e601880ff000600e4060807d01a2062c35480d50216038c05983850169038e0bd84af0cae0a44067826c81ab03fc03e80d1031600e42bd82d30d26035425a80ab0c71035601c80ff00fa03440c5825d01aa00e407f80c100fa03440c586a905a61a4c12e84930af618e43f8863d000e00c40bd857f0cae0a341368137017a196406c86110bfa087c07140d589622aca068c543027d01f601c8007006203fc2bf807d01aa0474068853d031612bc08b814b0a41045e003853d0caa00c455689030845034601c80d50caa19040a4814101aa00e4320811d0842001c365865500fa00c407f857b000615fc0c58117097a059c31c816d020e0e2c17d80d100762404478811911ed0346068894082db03fc4d18695000e00c4001857f0222138c1c385d31455059e07f8c650171050606a807d006203fc0a788570315047606a803900fa047432083850caa03fc0a4818b028212d434982d301650526032815f074a051e69982ad1b11050607f857b0fc2062a082c17b187633f412a8d2881ab01f40608039006203fc0bd80d5051e041408e865304e6053c0c584b111bd047629e858e81ab05ec1378b4301aa194a082c0ff0af60c2414686390d2501f60608039006203fc2bd817b0006042c1698693020a062c0a0858f0c7201f4146826f08e22d0a03ec57b01fe000c018810b05a61a4c31c8141095e12ac249861d04ba001c0a48167028e01f44928643125101f6003817b0afe01f40388079023a259410241479102190c442407d85ae00c407e81470fba00c407e816d108201f4011879a82db09fc331416781fe000c018810b05a61a4c30e800701fa23b441688fd120221c4295828b02ce0bdc3c7871082cf21c400388ed00e201d4499821f1015052606b865501fe000c018810b05a61a4c003861d02be0524476882d11fa240427d82dd0fa21fcc350415f82f633a41568d108293001c1a885c1028b095421a41418ca606d406e8641022e025408dcc4b055a30ca08bc4b910e9041607f80030062042c1698693020a00e42bd8531023602ac0568638820b25d401840c1807200c407f80030182041408b818b027e04b408dc17b01b2194c139811a827f00c400181398a6a044a096c5310225047646888cd0c8622f208dc5cb056e019404a86410101045e08b80ff05fe111c34941178182296c0184115840626c2082c0ff05fe1a5400382f305de04fa060c0ff060200e4018810502aa062c25c80f711d20302082c039020a00c400180ad0215041607f82ff0d2600c42bd80030c7202ac08541018062053c0bd800304de044c29880dc81e709a409b4065800e00c4001857f09bd00e601c862b02f218b403240e1800e0d4405b83cb16cd03160038031000602c60a9808680ff13ac09b4039800e00c407f80030afe1a4c34882ff05a6042c0888537031612dc25684b30842138c1c385d306d1001e03f80e101e600e4014800701fe02c403f80c48163062c25680d901b6199c402407f807203fc0828539095a062c1e480ff020a14e401c84ad031615ec08087e5000e0454058807f04ba045c4aa847d089d045e2218723090d0456018810101e603fc0828539007212b40c58401007e0ffc01480070af605ec0bc864f0b5618c471184870606108c137810701ad041607980390052001c01880ff000615fc06c80db029e041c402810515de0faa082c0390052040407980070062036406d88050c9a053c32c835307c60ffc46b4101807203fc08a40f3807212ec07f817901e6019431680ab01c2062c1fd888311dd0386003803100060382079c0390976001c01880ff000602b4062818b01c3053c299810c818b000c1fd82c280ff0fec1ff80390af615fc441862b148501963d88030807303cc01c807f00860744032800700fe00e402180c5020208b401880e1029a052c2f58137024e041446980da8187229c06188da820b27d432988d481c3001c01c807f008601940118493017a00c400180d901ae12a4238846b0e1216ec16a8113105202e401880fd02f605e4338861d0c0e038436b86f512b6220450e852f028901fe08080c50072001c2a7807f01ae237c14788e88203019401c8101095e12a401f810511d2232c05c41058072237a080c0c50072001c2bd80f301b2036c2f5865311aa16b2079c0650072001c2bd80f2818b00e408b40658072) (q (ReplayFast.packedGroup 6 0x1a14289408193f211443ac808106ae0dcc52e8787084e1bcc28b87f4810327e429e847101d218c4522803f045607443a6407f861237aa03ec75d04d6109432d85351c4d01de1ac87a880cb142c274405398e20ab464a403b801206c412a871c8073000c54489f7063217d42c287388063109c25f82e4805f090c0e5402999f6316a013c0030831001e05281bd0079000e2bf8007004e0f942ae856b005e00a40118039080610142038351007600c403880030bf22acc2478065012e18144068811102622c43de40318052009c01c8403080e010420280070afe22a401380390062014c0148403080e00fc020829b000e01fa018c0530052009c01c8403080e01040188179108e088c0f5403b8052009c01c8403080e0104202803b01fe16e400180530d2a01dc10e822308ad01de07f85b90006014c34a8029004e00e42018407007e010414d84050076001c2bf8179026e07ac339845680a700e40bd869700a5000e01480270072100c203803f005e15ac020829b000e0d4420280230aba00c407e80ff000615fc0388089010e087417781370bf208f415a81230a96123c33280650d221acc04b880d1022207440088130a0605ac1cb403980ee001c01c857f0bfa17e417880290142009a03bc007007200a40138373081d0196014802706e6008c1f280071216248c49c81df0ede0d72029c007004e101436a4029804e184c013855d07ca001c018857b02f6000c2bf81790bfa17e42a5863d00ca1a0410e805300e2388c014823d0b4e102c3ca816f1c6e01a415981070b7201dc03e86051c821f043ff8ae3103501f6293802707ca001c41f892312a20aa44a24077922a39044074065804e0dbc0bd80070afe17e42fe82f100ca034c01380311186100c71b4065804e230c20180270146001c2bf85fd0bf20bc42bd80030b5200a44b08136807707b401d4053805e009c2b58de7057e22da017c0270c2600bc013855d000e00c40bd857f0bf217f42a582f100a6052c102821d00ca036c325885e80cb009c2ae884d10bd014e2f9802f805e00e63098026805f00e401780270aba001c01880ff000615fc2fc85fd05e21aa423e80530ee2101c1c384e30225014e003857f0bf217f417880270aba1aa43258d95100d00e601780dd0072001c01380030c2e1034043817b163e00ee0138007098900e601780dd0522009c003855d0afe17e44268806805f009c018814b029a00bc30b8027000e00c40bd857f0f4a17f40698846805f001c018814d0296009c0bd82050989009e01880ff004e014c01780770072037407885da807300bc01d8027000e03fc0bd857f01ea03dc0c580810d2e00e42a182ef0bf2088409b403981fe00bc01380f70316019403b8053007215ec09f865b00fa02ac056863b042a1904061815f074a3612040c0ff005e009c07b818b000e00c4001857f0102023c395810c811f03fc017802701ee0cec0c5408d84ae0954621408181fe00bc01380f7031603d401c857b015602b431d80810a86035429b821501810206003857f027e180203bc03b000e15fc2b78027052200bc01880ff02f6000c176826d01e2033c09c818a805f014c013802f00ee0afc329865705da023a03bc02f000e014c01d803101fe000c2bf866f00ee062c06a80dd022614d42b74077804e15ec25d84b910c500be01380ff005e12d40c580ad00f900be0138077005e379c6f488e6805f15ec01c802700ee0afc319817b04e6014c18082970102030c320802e80ef014c2108027000e00c407f80030afe01dc25c818b00ca053c24584910c0101de01380ff0af601dc18183110202062c25d886280ef014c01d80070afe01dc24580dd0c020bb40da4077800e00c40bd857f029e053426b4053804e00c407f800300a500ee013803101fe000c01d8053895e062c29e812c8077009c01880ff007612e40c58153066600c201dc027007200c407f857b000600ec01484bb0316146c03e8153018a044c45f853500a6216c10a4053800e00c44d8805f00e205ec31e865b05d21ba413682b5059602f403b86af016e02540298873121e19d434d403b804e001c018817b000600ec32b865305220bb4136814b0dc61dc408581270dd100ee00380310006034401d8151011900ee06882e905e200ea068c027010200ec1488805036900ee320803a810300c4001832d02721aa201dc03900621bfc06c80270af600ec49e8081015e18cc495861f005d020649e857b0c6a034201dc0310dfe001c365802701fe000c0bc88750316019403e8153018a020402f80ab022626f426e889f007613cc66840d9800e1b2c493893f121a23fc4ac83410c8a041204ac007006203f4494887711b2224c04a88aa816f00c407e8879128223744578895012b05a40a182e70502083c5374077800e249c486893f00a7125c0f94027804e00c407f800300ee044c02980950316150c05b80430b3e036205bc02700ee014c04a80290062000c08980ff0316055408881cf01c9025601880030226001c2bf84b70086199c2d0832d0bf1014e013802900a61684711821d000e1b52029c031000601dc0898007004e00a407f80950316053c0aa81530a8614f406a8b430d9603642cf854f00a602dc48088f7079619e45d040d9800e086204ac867004d01de0188077020e009c07f853711c6062a03bc0270052) (ReplayFast.packedGroup 6 0x6c665c8b9b1a8207740d886c51b4d090633f85c8842f085c27b403b97c62fe45ae803b179908f62cc806e84330ac40144179823a00a2018c47b06a6392c1ab83b7006101be03781bb02f1061e3be876906fa26a4197417982f208643458cdc82f301bc2f48179063a061a0bcc06f047a0c740bc8c1e847b01bc2f48983135e08641208ce4843301bc0dd806f047a08642f4868b14be2f4a10cc243047a1b343be821884a7180c2e1421984a626dc725821906c60edc62f870d19e9094e3458c16847b01bc11e85e91322086412982ad17a9094e0078b8484a30e4c54c424384861a2c1568cf4848701bc2f48983047b09044d7823c848301bc0bcc58902f108f61568d0c80fb077403e4239843a267211bc0490ec908c621b843a80b7164402d422d87fa258a114c4011041087e2ad894c84231624108421786c6184c5338473070508562b486f6834b11ec19a834c82df0ab45e7406f80de0de40cc812f855600a2073c0e70c6d01be10b847b00de329c2338a6706a61b2c6578357076e2a641c98cb702de127a037c21706f2087c014821508f62bcc72586ab034a2a7423d8467076e06fc0ff849f026e1e1421e812f05ca12fc1c0806f12d9087e10b82199c9611ec23384d9093d085e1bc81990052085401c8574842b0ac4675401180222d5400b8b648023003c0088bb08333171c0cc42138b3230ca107c599188d08360e8873e809b01340908b20840f188c29641f3864a05220f8cd9903bf13b44e0856683ab073c42441cb8b3638fa0e1c13f0051066e0cd8da2836f04b401441b58f6236fc3e541b38f621f1c1d88af8835f0fec1f141a78ad22a220c3c9910e61040613a8101153506062668aea8203109c4b540e587a2330a06ac01916a102b61e88bc681130e846ee8ac70b0e0c1c19c405b887e2a52014c0ad0202039402d802901aa0ab402b84ff16f60024539871f0e8602243d58ca281ab0354029802900b604040c08411180231ec637839d003e116c4f189ff00120edc1dd8b7113a22eda0c0c0ad0f9231ca03ec71f0e6a257a02dc0e5015a0404029826b021e01f40f681870052069c27a805b00ae105a02dc009002a0ab402d86c919421cd40c081d6834f00a463981a700ae2dc20d3c26b00b631d463d84cb030e31bc08781ed15ea2edc1dd8181062d061e087826b0d7611a42a08e1e81cb039406a859708fd06060ec83b10acd035634580ad93ca00a400680ad01aa061c08081a7001a2bd4100818113ee007c0d941a7834e06bc0c0c1c3037e06041308987026d069e4f0810f153a07fc10e81c5026e060400a801b169d06063668343084e10b434287068197006c060c4cb0e6d02b627a8053015a040406a8187019600a2056c10101aa061c01484f500a6003420881a7018236740568c050da227ec00b815f17790306190800d18f6300426589fb002e0302065c00d034e06dc0c085ff036a005c3668b3313f61b2436389b907260e3c1c884c70e3e1d0c213842908262b1456187ad0ec2032c11c8237049e094c17e81db133d06f61d9819e836f36ac60141b59b562eea06ac75b01aa209a0d9c01516bd03560c3810100a601f401481b3001a0c9406a801f0e62050c4ec40d5801a0c9406a81af0e62050c60140d580e203520d9c30508fd06be00f801b175906b630983e280fb11f403e41a1936a25a20c3c187034203920d1ca9d03fe0fdc2b341a18b2e13d20cfc49f042d061e4f28101005205ac0298dab13b106066d58c7482f70e342b340318f5200c41c04179864205520b7c1bf0b66183c2c18a9d03fe11ec09b87850d1e177208ac3251401040605080c480cb11043ef875d0842151423a806481a3004c2f840a1814204042cd8053022a161c18f80d1173e32440aa8c8b03ba04ec5ba816d95361e5c13a40d1814204042cd8053022a0c7c2c386d30f462dec0aa80d1027504562c3805318b61e8c62841018142161c18f859b0f92315464486d306c62ddc4e281b100122ee40aa8c9703ba2b540c140d183ba3282050c16f00a602846278c8502020c840a18c7f03ba04ec5b98a890bc21aaa050c16f01a200a4029817b030e05b400680a10996060408a817913b1061e0b5836c8303003435d8099076e0d5c53883810eee1df43af8e6d1b662ef2050c00d18f6328c11d8db1181212143558de1014105ee014817b00a6041c4ec417b815a0db20bcc393062505ce3c68e4682df1d6c068830502db166c23f416b8642050a001c003105505a60018dbc8213000c084416780062c520afc0031ced05560018e568293000c6cd4143800627a20a0c0031c0104fe00188b88273000c724412d80061f12091c0030dd504760018e288237000c3d341198006160208ac00d193e1cbc602410783ba041a086c393030e1d9c3bd81af1cde1f541bf842f08620fa428f84d2820f0e4c00689cf084e2224731867d046a1c8a082c1dd027504062cd8c7c81ff006c3fb40fd869a0c7c23d83a91c9503de0018b3881a30344072cca501c70ab463c40e180562d2c2b340d9872605da060c003018103560018d9b175903462cc80c598d60ab462e40c380061ed2060cd9b176d02de001831f0b0e395a056c0030b160c8472b40a38c1e154a050c42d001a08ec4dd866c812b00ac5768188811f055c042403b847600ea044c003063e113437587930de6)))) (q (q (ReplayFast.packedGroup 6 0x440138d771742003c00486cd0f2228d43a1871f055606c63b08029046a06d20bcc1eb134e01fa0b5c3110ac237aa008c031042605ac5f28bdd07a200e45ed8b550012381c008862f0e9e2a745eb8dab03f22f7c5f08b2b036105ae10983d102f200c434582891a5a36ac0b58d3682f30f440bc80e38642038a0bcc21307a21a2c0df800f007201bc3668d35064205e20dfc21307a21a2c144803900de2e745c98dab172e160c70381f900222e643a78a9d036306fc0ff85b303610a2601c806f0062347c5c78d17001e381c68a421387a2084a04ac1c5012a25da143c6e7005108ee28683b483b7076c0068d4d1a9629543998d9e83b7065c1438d4b1af22ca4216823b130a1f0c38e81db0f9a1d441448626850f07744e1823504761ec45978b2d1a9a109c306427f8f6212d43e3427d80a20c8c229426b802230c406f8c268493092436d400781d20704003426187a200e2001cb090005096e0a5810a847307cc00f41e383b2078c0f48261133d080600681dd12d2267c4cb826b187d07f6364807c83571d041a389dc828f015c5c8401f8bfe051c27a8a2d028e00a4158827d04b600345168147005227ac0d58a0504022a9c13f81fd15ea011c4258239003e09840958dd51bd509fe1558e58836f06dc665425b945a051c0148cfb04b509f60a3811b13c909ee22d8c0c836f0ab465841a9836e32d20a3cad903520474090832315ea051c3e541a9840206a413bc14b066509c605d85050985051e40f84e30ac614140a38a5a84cb054c271425d8a0e01a20d4c1a904e20bac199425b855632ea12cc5971b05007e00a801f16d9094e15582b11a91035606a800f00262f020dbc1b71999090e28584e2847b03c42388658821f11f4087823d0df622b211ec47d084908c622085871b9508661d1843907ad085e2da804f078e0e641c3421580920ebc5514179941205e2109c321041f0aac0bc41b187e206c20e3c4e30a16042a0cfc19f0acd06de0968379025d069e25f8110807300e42f481b680730aac0c386d30071069602385070a162c8201ccd970bd200c40d282ab099e00e44f98031196a338c5ee800d0032069a0decddb10de30720d8c3f7037a17920d2c9f30062357c1578d16800f099400381368063057c018419d838e06420cdc9810bbd06660ee8b96830b28ec0ae82eb0cb5051e4c98de680630f440c28031060a16640a34185830a06ec018818f9a0a0ab46704185833200c41e8818500520f440c3c2b11a6906160a083d1025d04361af82b881fb30e40068c1081cf2f0c0068bd680630c14018406f80de00340058b7e80df32bc0048b8e807700ec5a8800d16ad00ee004800b178900c601d85e90d1601bc07380310b3234740058b9a80df039c345803101fa1d2c03740fd9706002c66e40e7807617a407e8031055a1a2c086800b01cd04362cc8baa81fb1a2c01d80fd0bd200c408681bb19e90436005874b171903f601d85e900760abc07e810d02822dca086c0310e9605045b740fd8062002c0a081bb18bd03360a0812e807700ec3b98216807700ec0668973055a039e2cc8d66819b00ec0188379064200340668cbb01c7047410c40cd801a066a01dc0310076033466e8caf001200e45c740cd801a002c653803916fd00ee01d805a81430ab46b3406f8282279202dc321023a279201dc031001a00ec01c874a80770ab46564031860a01bc0188599021900c618280a100de00c418e8212806302840378321006203dc3b9831d00b6279a018c06f01420334037801900620de42cc80e31c960edc01d87371ace13443eb8c8281c7166410b8c38819b03342d980e30b320ab462540cd80321b343be86c90f6e1664066839306fa2a7c0c383b706ae11cc23d8c4b1892094c07340a1860a03f4018806f01420614037803101fa02843b98972830b166410b8d1c8143006436487270b1236c411a8255014103f60c2806f00321b343b48479151a108425f842701f9061603781850b323524158814118f10616037801900620c842b98731019b16641568d90814300640c7405b80321cc41074031860a0334018823d17c500c6066806f014201bc01880cd064203dc2cc8d410362369c02d87350fda3472066c18500de16640664185830a01bc0cdc59900f506160378599063a0ab42a68c4a81fb0cc41ab82148063030c01840e39c961d3c23d85830c1e127c3c2856712ba177416880fb05c901ee1568cda807726dc0d280fc80630c14018803b00f601ba050c599197101ee109847b136e392c5338357076e16646a082511a3900c6182803b00de00c412b807b01c62f3203dc06f0062095c01d80a100de00c412781851c961de41db81330032067403d418580de0064018825700761fac0cd4031807600c403786bd00de1664071cbb517f22fd423d89b704761aac533835716ba2f9c5078e5d030900c6037803b00621664050cc1119aa11ec4db8e4b14ce0d5c1db8251197d00c6037859900de006401d803108f61fac51940318032299c51986cd0fd608ec3be87690062358a01dc30500de00ec12a825b1a920ac409680e2807700ec037823d014204365f180cd855a2ff2050c6ab08a2065c1bc80cd025a028201dc27700de104401d836314ce2a1411883b7066e0e3432e8a288077166401d81b1055a364c6c88b4719b6359c5a482ab0219) (q (ReplayFast.packedGroup 6 0x176000859b195a0ab46534057814a211a028c56d0e9e067a00dc05101bd005629b8164800f14dc2714001800200540038cbb05621b9c6264007800e000400a8bc3196a006c657802719660eec65d85971972015c3a589ff142609ea02bc015000232d40138cb3003632bc003805d1785006e0008015063e32ec08e8cfa802b00040b7802700fa000400a8001004e015c00d874b000e04bc03d8a13002e0eec1568c1308b6012409081a7083501ee2cb807a8037015c00080070036005402e80168037001c0008057002a16dc191801b024601fc02880df055a336203fc79918b20abc66c40578002015c1568cc080af0c7c044820e802f0ab46674015855a334a000c01700fe000400a805701cd01fe00a800d002e01fc04a86e718da0ac468f4095802a003400b807f1a2e0054006801700fe000400380271a2a0eec2cb8d1d1426309c22d89ff1a3d005e01380cd004e00041558029023a04844fb87cb0666207c27188610a0a1fd200ac017064a005403f809517ae009c5ed81a102862f7a04ac0c9002f005400080070196005c5ee8be504fa2f6c2658597146e02545f140178196005c00a8001000e266413e80e101f60ab43cc8bfb0146041c5fb40fb855a2fc2070c2ad0b2e2ff2065c0150002001c0a38bdd176e009c5ed859717c6277c04aca131761005e00a807f17ae0ab45f44015802a0c9404a40158002005400b8007003601fc06580e11a2d032e0008017002a001c00d807f0196038400d86cd0efa34541dd83810996347a070c6cd0ed207144bb89f703120384174829307ed032e1918142812b050c00a4017802a030c00b801500fe00040038095003629a436687350ed207144fb89c101c101761dd805c812b29a438f87430f56032c2cb80a101460eec00d8095145e076c01440cb94d21c7c3a187ab1aae165c6ac80a3838a028a02ec01b0d9a099c5404017802a001c2dc8a690e3e1d0c3d5834902d100560658015000e006c0008027002e34bc1dd8737097e1b9c014842508a2165c02e8d41021e30ba065c0150193009c03ec2ab050d005600a807f0002001c013807d1a2e34dc69681dd077625b43ea407d804e01f400d86cd0efa39840648d2e80fb346400bc1dd14d21cd455f81d6802b001c03f8001004e005400b801b14d21b343be817700fa0e4c1568d8a80fb01f46ad40179aa636041008258802b006c53486cd002a0d0c213801681930eec1338176802f1c7c3a18761046a1ec409740158036165c53487430e3e1eac366877d0f221edc39a80c9077605dc39b84c700fa00546b08017038a278461b40c99aaa2afc6cf407f80ae000600081410002009c0d840778776032a032c60f0b66159c2ef898913020b4c03f401788b6032452583ef01fd005635986af0b8a2c6a000c147000200240f18b70800708642df4001828e00040148b7103022edc003801b0d9a1da40148c77000631b400b807718e6109c2cb862907ae31e2001c089005100060a381a30002051c0038065002a285c3be87a1000603ec08a81ee81f70ac468f81071a6901960038147030e00560c080008007165c1294001828e001c07d800317b62d5400a81ab17ba065c3668769000237d45eb8a0f01862f7a000c6c31b3200046dc8be1151e2a440fc80b717bd000e07d8147000e019400181c080230eec1ac82508007285c3b5877d0ed207d400183bb00220d2c68f400383ea29a439a871f142e1ee43b4801b160634c468a89f100ee060c0018d2e83eb285c3be8b9300222e72032c1c101f6001c2cb806483df34bc0088d4280cb019412941c181f6051c0038187899e2bac0c340fb828e03ec0d1c2b117c903ee07d8147000e068c0f781e3142e1da40fa85b50b0626341d381c083eb346403b86290b2e109c1eb8d4083df07f400341e385622e720d1c23101f7051c003808901f62d545f08bdd1bea2f5c00a81e281f7051c04480070346345c5ca83591a722c1c00d8a1714d22a7c3b487b90e3e1cd41c680770b6e060c69b804b131a18a42d8812b0c1e160c07d85dc830707744d08d9f072a060c140823f0c4a07bc0fa8dd88347285c3b481ff03fa16dc104804b131a0e9c25f8a37034609aa104cd19002e34fa0fec01b03f907fe5cc8799171d07e60ee89a103ae060c140823f054e082439e41e394a239b20e0c60f06c9060619185b70245051e013812e812b355c0c08d5c802f10b403b401187761c32003c007036e0c8408e8213000e33ec65d4007800e0c9408e8011012a0e7c695400f94b60a0c3d840078022025469180271a4213d4003800d027e344a003c095002234ac5ec800f1722132c0a38d130242005c61480e90382001c3fa87c70492109c6fc85771365005e00b8a59139239843be8d291a4a0dfc0edc1e30aed051e5ec8147001f132c57f8b010012003c51a86cd0e6e1eec3f187910efa0ee41de8e4706fe109c24a84f9071a1eb43f787931a2610b41c981f9057a1a22044c5b7011102560088095055a2fba0dfc4890cad025601380cd012906c608e804902421f2c40f84e30aca141c2d84095855a06fc0088095001a015c6a84095837e00440138d771ae22cc401180570362005c61e80e912ee27dc5098007049e07b415282a309ea092404a81da83631b24366871f0e860aac3c881b0837f0ab40df41f98cf60b74323868c837f) (ReplayFast.packedGroup 6 0x172c32b83730b1d006604d804702961dc405686b1079a069409240138b2e33a2004c5990036006401883d1005a00e469d8d331a920024009807f027607746a04039803600b4004801300320f44003803901a21b3411a8791009e34d415881b50051013e00c801b005a00e4004801313f604ec26581d903ba350c2b68548807300c4190813b03ba050c69b402d80320f4401c801b173a00c45ca80df099616645cd8007005a02845aa862f00de01fc0cc825e805b00c41e88039172a001c3b689d314e211440378e0316c900762278a5a80370064003815f002d006606a859b009e0034695801d0646016c2db81231a4e10b40168bd90032174400d8c6e80b700742cd8d2300b6138427a401d8b36013c06a80071a4203040e580e31a5619940838d250312003403f8013003a2e44074808103a2073c12480f281c734ac2658d27061a0d141c68d250ace25740f482b1001e31ba060c59b1a42013c06a8d23064a03040e580f7020e3492060c59b1a460c94690804f1a5603540068d27028634940ee8241136a1eda027c0070b3632c2016c42d009e00b2025c84b1b4a01343d883cd0475000e025800280ff030436686c900fd038604b894680ff0edc3be873500fe077a066c13d034a02b427140038b6e000a058c2e912fd02b6024809b07c202c2050c0191c5902660238a1a80ff0e340ba4065826e07840ce40518b361664028405b8b6e016a030c3330f8e04cc54140038c52000a02dc325023101461568d7e807700ec030845901c214c42858e7509d1001e028800700620db2028c141000d00ee192806102120382010c2f50226042c3538242803b008400e8c28800f39d4003402d8b6e1dfa003c03b0b32262c0f3824b042200b46a482b1000e31e2016c98b03ce092c108879f0b3616640ec802d055a2eac6bf800b02be097c5fe402d8b3200b405040078f621f2c199844b000d00ee2c4803b00ca01fc2cd8d23025a0ac4639403b80ca038c02d803b00a202b404c40c98d26177a04cc2ad1a7e0e4c0ba85990b361ddc3be8d451a4e1d7c2f4815f17322f840058a0f14b20d5c04c8c3080a3132c06481e70b36014472d838d061901460f382ad019a00e402840cd98de05ec56e40c9885a0ab426583450b3634942f48b970026002c0b9403b80ca00ec1568d308077166c032805b085a01fc69085e902be037c01d8bdb00161744066805280ff0ab4032c05b00ca01fc69e40ad83ce159c30785b3033501fe2cd8d770bd2057c5d28bf300160aac0668c9c80cb016c072807f03ce166c06480ad00ca35f2064c1e700ca34aa056c1e7055602b409080491cb60e340d3830c815b079c0328c9080ff016c07281970b3602b46a38d8f1afa17a40af8ba917f6004c0058dff04be0aac21381d9194601fc0c840ad815a350c1a28afd097e1f2c63d40ad8b360aac06481d901ce32846bd85e902be02b2073c345097e1f2c1a2842d0656314a064c59b01ce35ec2f4815f174e03245fb40e7868a12fc3e5859b18a617a40af8b7b01922efa072cd871a6a10b42cd8d710bd2057c5d18bf10076002c12f8ab7055607641c68e5b00a5019635c805180a20192071c24703ca065202dc0e3055a00b42cd805b1a25038e2cd802d1aa200b43eb89e48077006401d803917d50386221885081bf00e45c940d5805a0d9a066c7bf0159032e0f08190811f080c04740c98016097a012c595004900b63e4802c816f008400e8bb2807700640098b58805b02dc01d817d005900ee013868b007603342cd80cb1af635ac0648d728197032c69182ad1aed032e1b8850901950336345803b0b36033469282ad1af503360828b91055a2e82065c275071a0c7c0a481dd01962fac6b88d6d1b4e19fc6e640cb8202070a01dc11b002d00b6016868b063e00ec2cd8149055a2f6203fc121015a1dd405d403b8d160c7c01d81390b3632441558d2a8077166c5f7402d80e2005c01d868b00fe0ab42cd802d1a4101fe2cd803b0d1600b46b8403b8b3600ec345807f055a166c01d868b1c7d01fe2cc8d7e8077166c03f803b0d160ab4691403b80fe166c6bb83630bb21114224810d007501fe2cd80cb0c5e03241568b9100fe13d2065c31f0d1634ac155811d192102b60c881c9046d01fe1bc8071004601fc2b282148147011c59040958472000200fc01f000101ee283805d89ce059c271403b893e11b41a74017802e00045e0803b179600c44c7403b8002005c5e0898f002e0cfc03d801700ba2f3c0008bc106f2132c01c803b01aa27ea03dc0ad1791017600b8bcf07a218bc5e4401780f6005c04a8ccd00ba039204ac01700f6017466183790351005e00b800100ba32a404a83d11955025600b8001195a0de402e80e3195101f62c6807c802f01740db83d1002e038c667401787a2028c09680290072005c04a40a387a2006403d812d15ca27ea00bc01706c6142204ac2ab00dd005e02e8017012a331c66584cb014632f4216830d1c8e281c1c683930f160edc0f88cc48193132c0b640a380ba0254665805d056204fc6284095802e1a2c04a83790072028c156806e8147132c00c89fa812b005c3458cd9198210b4190809519ae39c40aa409586563302044c869030901fe3e58007066501f61d684490679005e02e801719620f446594017804e005a03dc03100ba32c40a082ab18a1))) (q (q (ReplayFast.packedGroup 6 0xbc4052820480370064192805b008e0034190857d064618042fc8221163e081417783330eb200a402a848d0baa04d443d400d8096006c00680e900a1003600d804b001a0064192805b000a15f40228071013602140ab80ab0bf602840b084a11462168432a40ab864600a4192831f064217ac09e8ad11032251c4f282ab09ea39044728ce10f3a329a050c09b0afa17ec08f8652808b006c025800d0afa011404089db0fd1020607486ce808b0c841918483045a0f8c200884280370114191804b0052003400c832500b60c842be80550102037c0238729026a0224103801a8113022419283210afa0c8c13682ed0bf60ffc1f1853301232b4443f401b864a0c8c32d813d15a21a9400d40818646012c014800d00320c9402d83210046123413985d5118a0204038809b00c1020619083250baa123402a857d008e04d44d2887a808b0c8c0258029001a0064192805b0602011442583250646008609e832506460082022c04b001a0064192805b0646008c05e80ef00a218f41318669027a2b444a588c911f220f425382d90089014624e805114fa1b3a025c00d009608a40264061864a0c8424685d5102a23d4105809105be07dc372404b801a0014050808502a2211c02583f701ea02043e3404b8142211c090800d000a02140a88a27063e0c8c0258061134d02860068321000a15f41918121009a01a44ed81ae8107010414d803e809b04841908323016614cc02680a714450136190800500d202141fa400d864a016c041800d07c20284026807b0165028600c832300520c9402d809d856237c2006c32500b6020c1db800d040a0294050400d80320c9402d8047002e07b418f832106460ba43ac833300aa00a4305809d001a33bc4eb8cec8143005c192805b0032001410280d3043a211c033803d01560282041c321000a0c8c17782290106150406982c507c502ce0028a5681430c94191813d15a20282010cad10037011c02a815d1cc9006600480b300360084191812f047a0062059c01b01320082046c3250642001404380dd0a72121a028c09b064a016c518830f00a229ec06d808d00de09ba028c00502b2014204cc09b064a016c190800501d228c4187804f09561c042438051893a021a00dc01b0642072c00d832100a10236077828f01b5013e4fc89710fd1006e010804f05fe0c04134801b049a1d641798dba80370084027826905fe023433287230ec6211400d86570b96163c30c8694811b013c0108269064a0c7c07480b901661afc3d7404f8042013c046804f004202dc09b82c9013102de0278021000a098c0778669005a0a5406d85cb0d6e058c1f9860f0252269c056c06d0a0e0442007c08d013204dc1318669005a091410685cb02c6003c13c8e5a813303a418f8579000a15f41918309049204ac166864f00ce01b4053850d02e20ed2046c0e90db604dc13186690541013e04c81d5014a013c0e7808d00810266052830b009e0c7c2bc80050afa0c8c04c8223045601ac03385151302177c28e83b48133029451c8020811b0c7c0028323045e01ac03384090a2a186c1da404f863e15e4002857d0646013c18580a504360874110804100d6019c28a84030aa603241da404f864a016c10240218b360084027808d05220a3c021837500ee0234148828f007a029c021828d0cd2005c0568653007a029c19283210646164c3e380b30aaa0262056c321002e0c9419189bf018e1f1c059809998a6017c050408d8cd20c9419086570b9626fc24484af095220ca03bc325064201dc04c86570b9612244d6899a80ef0a7414f8a30809f16641908435064a016c1398321091a0084191859b1a52332412a82ab11ea00a402781d101ea28c2010c32500b60c84010827300ee166404685bd064a0c84191859b1a5235fc6b782550996033447c407781820c94010805b04e60c84246801700ee23d405b80ad01aa118422e8d2281ab0c8406a40b78b32013e19080b7064a02342de831f0642116c6a78bed001a2d0436087430dde013a046c321086901de1928321064601dc0718257011a09540de8c3b176a1bb462540e38642072a06ac597185101de192831f06420c8c1df80ad011a09540de8c3b176a312c07e807681830c94010805b04e60c842468323027a030447c8937077e0514056c32506422294619402181aa02b40028021013602140a8809b064a016c13680e30f95008606a80ad064a016c002857d06460084136874505da0bac09481131012138a010c0d5064a0c8400289ed0042039409b80a50226038e00280e302520972071c3250646038a072c005024e042a071c4e3094a14c432d4021864a0c844f680d5015a0014191802081bf0c9419080050136212c042806f050a20c206ac32106d90346068805681830c9419083230cc102b619180c1015a015e192805b01aa0814069805681ab0c94190800505d21a9417780b10cb6044c2568b1881830304068c325000a0c8c0fd8203019a04dc093811081830c8c056c02901470aac00440a191c222640bf88b2813b33c467b87f91a010266148828f1461020614b8295146101fe165809880df001417482eb01090186188831f000a0c8c08880a3013a141c1fd83f70769016e2bc81b9003d013e12a8233046a0182023cbd5055a2f4201cc225144d00b61468abc803719943b187230c62) (ReplayFast.packedGroup 6 0x862b28141004100b6199814f000a050400e801f002a034c09080490f621f1c13f89ab01d6062c09b811d0036089c2be851c8043138c3e54015809200541648021029600b409b8033007100861998141003a007c00780150eea0b240af812102a600f42b18565006a008400d85cf026e0ddc08e8299006d01062eb85ae807b054c017c14100ba1f2a00ac00f003a04843d8827f002a112c13b8deb06220c240f58333007a054c10b4015805e052c00a402f801e00740a08121005e010401a81b2808304fc024812100d2027c3e3800f057e1ec46f6827f02be0ddc01b811c803b1f2c00e803f8a6e0cca00ec03f001e04840208e5b03ca010c2b185050f621f6c00e85708087059c0a084e28083059c0a0850709c500fe0a08121009200fc03487cb0082141c2ae839b09c501060248121007e01a470e87cb0a0e079c09f8027076900fe0b3803f0f96141c203813f076a022c0028e2e807f050400d87cb000a02a42b2855d00b900f60a087cb0666141413240378af216b201ac5630a1a15c200ec01b000a050409080490666096c0a685b1026e15942b580eb048a0072017c16b02f1008e42384071cb500860b2800f0ae1006e090804900d2089472d401182561fd44bc80ba8017002c00840199a1e0ab467340158292048413880b2800b001408e400f800a0522006c111002a042a002c579001a00bc190857d0646003c00c8023000a0c6c177803f0a82006a002c00d000e0c9402d8023008e0c8400780210baa123400c85cd063e15e4002887b026a00f448e807900ea231440a82e911ea02fc41c8037006a241c0c98191015e017c031892d021624441948c5e807b00340118321064600f41f18a77014e016201ec32106460c940078021091a016c00680070baa0014299803d126d008e00c82030136006403780710642003c192805b001a001c01085d5091a008c03088c48043006400780050042026c020808502a2037a020c02104060062010c019064a016c0068007001e173419080050646011c01082f105de02c417480570cb61f3c4df84ad022e14b401e853910fe248427a81350776014a010c0190d4a0034003832500b6011c00785cd0afa0c8419186010bf60ffc1f1862313b6196c0268089026a031200dc10307c500662bc801b0019003e2bc800d0036003c00c8021029a056c17782f3010215f453e86008043003c1928321008a0104010875905fe15f437486008083003c00c8a7d0fd100860068007064a016c0078019008e0c84002857d0646008406e82e905da00fc2fd83ff07c614cc01e88c910fe01cc40c403f8afa1802010c00f004203c4255803e804329f40068007064a016c0238321000a0c8c2438531004200f60898ad08043248443f80751031006604d815700de037404684af01ad003e002800f0136023c006857903c2019403f8194801f00342bc800f0032006e0e680ca80330c842be832304d21a9432d86010bf6188c0d6400f801a0c9402d85790d2e019417782690eb10036192805b0afa00340278071001e18042fc8221040a2c7c1778759001a003c00d832500b6013c038857d0c0217e41108b1f0cb60814177821f00320c84191805500ae2c6401481350121003e027807100360064192805b0d4a1a8c01e80a5001e010409b802101d2003a010c31b01ca0082020c325064203bc07c8669052206fa007c01b0d461a94027807100320c9402d8005064601040078263063600840e3811280430c9419180210051003e00d8041061219a40078043007a02942be800d009617f4351804f00e20c9419080050cae26b44a980d70c1e28ec0f58129015901060078043007a029400d86a30d4a001409b824902561b6c05a8df904f201b2007c03d014a029c2be800d009617f400d86a5063e0c8c30781d1026e003c2b183b5000a04ac36d818d00d9003e00d86a5007a02940e886a3009e01c4192805b008209b4328800f0d9d010600d86a5007a0294351857d001a012c2fe85a1009e01c432b852d01ae28ec007c00f031a1f1a01ec57d001a012c2fe804100a200f2020c57d001a012c2fe801b0d4a0c7c0028323160a020c020813712c2184c30783b502621434033818d017501462be800d009617f400d86a3000a12e4307861515ae10240c5800504f2145403381eb059202ea025c01b0d461a940278071064a016c0028205043a086c02580a50082019c03584b908061d5a027c00d00320c9402d80050afa0c8c011804701363694043804f0ee201dc028870b15a2206203bc04f001a001404d80870afa17e403b80cf007901de2be800d0bf2026c00d811f0ca9014619183250afa17b43858ad101c1013e0068da50406001404d808700360c9402d832100ee09b441880d10509006e0068019064a016c1908023003601c404d8da5009e123413985d5123a23d440a83ed01261b943f9878300a2250c2f680971275014629582e30d42165c1e0404f8132006a022c2ed008a037407885e2808b0bcc17680d68037011400d800d0afa03a402585fd0c2a013c17982ed0eb1013e074832500b60c84027804306ea178c06d87e904de0a343e38a3a809f0c9402d832103a2013c09b836b0bc500f601f85a30079012e192805b05e208140528b44808b006c00c832500b6011c0068321091a175418d891d10f601e403a88c5102a)) (q (ReplayFast.packedGroup 4 0x140108002800b0f44001859b000a13d2001c01d000a02740124001800600040044003800e003c001817d000a027401440038006003c008800505620052003c00f03e6005c003800b00220ab4011400b800e002c000800c8017003c00380c300160004672400b8002001c007803b003207cc02380c30062337466f8003031e036400587770f661ae40ec801a801b003c009800c804b002462e4023804a329a000c0230376008c19281490001008e0138021004600c438d4021800e028c01040238b360072010c0050051007615680108017337c5c1800b19c90036018800c80370904008401598d2165c1e88c60802333ac00282ab18d5003e0dd8094801b002466f4005801a00140118e5b0f96141c01f818a801b05040028e5b0ab601ec3e540058f9600fc0068121009200bc2b185650a0a141c396800f000a048402485710dc616c2007c0490242007400682ff060607ac017807d0aca158c0b383010282007c008815f001e0ddc0e9802a802315942d8826107c500360908049002a003400a8141024201240028333029e006c00887cb1356017200dc005003a00540a0801f02420124016877500360c440758299048a07ac52d813f1356113c2b584b1008216c200dc01d005a0ccc090824d026e03b400d814f083a00840c585070f95) (ReplayFast.packedGroup 0 0x2000c0dd801e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25692 : (runProg 6 (evenMask 217) (s25692,get4 s25692 0) p25692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h121 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25692 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3978,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u119 Z1193 119),Z5484,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),(R Z7296 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z336,Z4242,Z336,Z336⟩,⟨(R u32 Z1424 32),Z6024,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,Z7450,Z2233,Z2233⟩,Z3175⟩,⟨⟨Z622,Z4510,Z622,Z622⟩,⟨(R u96 Z1644 96),(R Z6499 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z7605,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3451⟩,⟨⟨(R Z904 u17 17),Z5053,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6805 u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z7798,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1236 96),Z5679,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7329,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z2959⟩,⟨⟨Z386,Z4310,Z386,Z386⟩,⟨Z1463,Z6244,Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R Z7482 u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4632,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6564,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z7697 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3496⟩,⟨⟨(R Z957 u17 17),Z5083,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u70 Z1957 70),(R Z6855 u125 125),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u116 Z2672 116),Z3733⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4110,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z5814,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2171 74),Z7374,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3005⟩,⟨⟨Z519,Z4390,Z519,Z519⟩,⟨(R u32 Z1532 32),Z6320,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,(R Z7530 u125 125),Z2300,Z2300⟩,Z3319⟩,⟨⟨Z745,Z4690,Z745,Z745⟩,⟨Z1770,Z6684,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z7725 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3559⟩,⟨⟨Z1023,Z5186,Z1023,Z1023⟩,⟨(R Z2002 u55 55),Z7082,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2754,Z3828⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4172,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1395,Z5870,Z1395,Z1395⟩,⟨Z2209,Z7414,Z2209,Z2209⟩,(R Z3077 u52 52)⟩,⟨⟨(R Z587 u10 10),Z4452,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1578 32),Z6376,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z7580 u89 89),Z2339,Z2339⟩,Z3359⟩,⟨⟨Z773,Z4751,Z773,Z773⟩,⟨Z1846,Z6765,Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z7761,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3633⟩,⟨⟨(R u70 Z1133 70),Z5298,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u119 Z2023 119),(R Z7125 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2783,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1206 32),Z5505,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),(R Z7306 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2864 u55 55)⟩,⟨⟨(R Z349 u67 67),Z4260,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z6116,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z7454,Z2237,Z2237⟩,Z3184⟩,⟨⟨Z653,Z4570,Z653,Z653⟩,⟨(R u96 Z1648 96),(R Z6508 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z7616,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3456⟩,⟨⟨Z920,Z5058,Z920,Z920⟩,⟨Z1922,Z6815,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7817 u125 125),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z158,Z4066,Z158,Z158⟩,⟨(R u96 Z1244 96),Z5700,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2138,(R Z7344 u89 89),Z2138,Z2138⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z404,Z4330,Z404,Z404⟩,⟨(R u29 (R u21 Z1481 21) 29),Z6276,(R u29 (R u21 Z1481 21) 29),(R u29 (R u21 Z1481 21) 29)⟩,⟨(R u112 Z2269 112),Z7492,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u70 Z706 70),Z4646,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1723,Z6583,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R Z7703 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5122,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u70 Z1963 70),(R Z6882 u125 125),(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u116 (R Z2676 u115 115) 116),Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4124,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u74 Z1352 74),Z5837,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2180 74),Z7395,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3018⟩,⟨⟨(R Z534 u9 9),Z4404,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1556 96),Z6340,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,Z7537,Z2307,Z2307⟩,Z3325⟩,⟨⟨Z749,Z4698,Z749,Z749⟩,⟨(R u51 Z1785 51),(R Z6711 u125 125),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2458 48),(R (R Z7732 u89 89) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3566⟩,⟨⟨(R u116 Z1028 116),Z5217,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u119 Z2009 119),Z7087,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R Z2759 u50 50) u53 53),Z3832⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4186,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1405,Z5883,Z1405,Z1405⟩,⟨Z2218,Z7421,Z2218,Z2218⟩,(R u116 Z3087 116)⟩,⟨⟨(R u74 Z593 74),Z4474,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1603 96),(R Z6398 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u125 125),(R Z7586 u89 89),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4875,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1852 116),Z6776,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2480 112),Z7769,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3641⟩,⟨⟨(R u70 Z1141 70),Z5306,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2035 48),(R Z7136 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z2816 119),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1215 32),Z5592,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z7318,Z2083,Z2083⟩,(R u119 Z2870 119)⟩,⟨⟨(R Z374 u6 6),Z4278,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1445 96),(R Z6127 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R Z7460 u125 125),Z2241,Z2241⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R Z669 u73 73) u93 93),Z4600,(R (R Z669 u73 73) u93 93),(R (R Z669 u73 73) u93 93)⟩,⟨(R u96 Z1652 96),(R (R Z6532 u89 89) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),(R Z7632 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3463⟩,⟨⟨(R Z932 u66 66),Z5064,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1929,(R Z6830 u89 89),Z1929,Z1929⟩,⟨(R u113 Z2556 113),(R Z7848 u125 125),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3706⟩⟩,⟨⟨⟨Z164,Z4086,Z164,Z164⟩,⟨(R u29 Z1255 29),Z5760,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2153,(R Z7350 u89 89),Z2153,Z2153⟩,Z2991⟩,⟨⟨(R u74 Z504 74),Z4350,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u29 (R u21 Z1486 21) 29),Z6296,(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u112 Z2279 112),(R Z7513 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u70 Z717 70),Z4662,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6597 u125 125),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7709 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨Z992,Z5160,Z992,Z992⟩,⟨(R u70 Z1969 70),(R Z7057 u89 89),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u116 Z2680 116),Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,Z5849,Z1371,Z1371⟩,⟨Z2189,Z7402,Z2189,Z2189⟩,Z3044⟩,⟨⟨Z545,Z4418,Z545,Z545⟩,⟨(R u96 Z1560 96),(R Z6348 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z7550,Z2315,Z2315⟩,Z3331⟩,⟨⟨Z764,Z4710,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u115 115),Z6734,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R Z7740 u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3614⟩,⟨⟨(R u116 Z1035 116),Z5242,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u119 Z2015 119),(R Z7096 u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2773,Z3858⟩⟩,⟨⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R Z1409 u89 89),Z5976,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2225,(R Z7436 u89 89),Z2225,Z2225⟩,Z3101⟩,⟨⟨Z600,Z4486,Z600,Z600⟩,⟨(R u96 Z1607 96),Z6418,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z7590,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4916,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1860 116),(R Z6782 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2484 112),(R Z7775 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3656⟩,⟨⟨(R u21 Z1159 21),Z5414,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2044 48),(R Z7151 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u119 Z2827 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1221 32),Z5649,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7323,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u116 Z2878 116)⟩,⟨⟨(R Z379 u6 6),Z4296,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1452 96),Z6152,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z7471,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3211⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4618,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u96 Z1656 96),Z6544,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2399,(R Z7692 u89 89),Z2399,Z2399⟩,Z3488⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨Z1953,(R Z6836 u89 89),Z1953,Z1953⟩,(R u51 (R u49 Z2590 49) 51),Z3716⟩⟩,⟨⟨⟨Z186,Z4100,Z186,Z186⟩,⟨Z1312,Z5807,Z1312,Z1312⟩,⟨(R u74 Z2166 74),Z7360,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z2996 u121 121)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4366,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 (R u29 Z1521 29) 32),Z6310,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u112 Z2286 112),(R Z7520 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z739,Z4678,Z739,Z739⟩,⟨(R Z1761 u66 66),Z6636,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2432 112),(R Z7715 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1981,Z7075,Z1981,Z1981⟩,Z2734,Z3817⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4158,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1376,Z5864,Z1376,Z1376⟩,⟨Z2203,Z7408,Z2203,Z2203⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4438,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 (R u29 Z1574 29) 32),Z6364,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨Z2328,(R Z7565 u125 125),Z2328,Z2328⟩,Z3339⟩,⟨⟨Z768,Z4722,Z768,Z768⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u112 Z2472 112),Z7746,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3618⟩,⟨⟨Z1095,Z5280,Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R Z7119 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2779,Z3862⟩⟩,⟨⟨⟨Z320,Z4230,Z320,Z320⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨Z2229,(R Z7442 u89 89),Z2229,Z2229⟩,(R u29 Z3121 29)⟩,⟨⟨Z611,Z4496,Z611,Z611⟩,⟨(R u32 Z1628 32),Z6444,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z7600,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z7788,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3665⟩,⟨⟨(R u119 Z1181 119),Z5453,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),Z7170,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u119 (R Z2834 u115 115) 119),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 Z1194 119),Z5486,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2067 112),Z7302,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2840⟩,⟨⟨Z346,Z4246,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z6026 u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z7451,Z2234,Z2234⟩,Z3180⟩,⟨⟨(R u29 Z628 29),Z4512,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨(R u96 Z1645 96),(R Z6501 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z7609,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3452⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5055,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1899,(R Z6807 u89 89),Z1899,Z1899⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7801,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7330,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z2962⟩,⟨⟨Z389,Z4314,Z389,Z389⟩,⟨(R u29 (R u21 Z1471 21) 29),(R Z6252 u89 89),(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨(R u48 Z2259 48),(R Z7487 u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u74 Z703 74),Z4634,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6566 u125 125),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R Z7698 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨Z967,Z5097,Z967,Z967⟩,⟨Z1958,(R Z6862 u125 125),Z1958,Z1958⟩,(R u116 Z2673 116),Z3756⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4114,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5815,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2172 74),Z7375,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3006⟩,⟨⟨Z522,Z4398,Z522,Z522⟩,⟨(R u32 Z1533 32),Z6329,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,Z7532,Z2303,Z2303⟩,Z3321⟩,⟨⟨Z746,Z4692,Z746,Z746⟩,⟨(R u51 Z1773 51),(R Z6686 u125 125),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2437 112),(R (R Z7726 u89 89) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3560⟩,⟨⟨(R u116 Z1024 116),Z5189,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2004,(R Z7084 u89 89),Z2004,Z2004⟩,(R (R Z2755 u50 50) u53 53),Z3829⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4174,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1396,Z5871,Z1396,Z1396⟩,⟨Z2212,Z7415,Z2212,Z2212⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z588 u10 10),Z4454,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1579 32),Z6384,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2342 u125 125),(R Z7581 u89 89),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨Z774,Z4763,Z774,Z774⟩,⟨(R u116 Z1847 116),Z6766,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2477 112),Z7766,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3635⟩,⟨⟨(R u70 Z1137 70),Z5303,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,(R Z7126 u89 89),Z2025,Z2025⟩,Z2784,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1209 32),Z5508,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z7307,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨(R Z351 u67 67),Z4262,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z6118,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z7456,Z2238,Z2238⟩,Z3201⟩,⟨⟨(R (R Z665 u73 73) u93 93),Z4574,(R (R Z665 u73 73) u93 93),(R (R Z665 u73 73) u93 93)⟩,⟨(R u96 Z1649 96),(R Z6516 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z7617 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3458⟩,⟨⟨Z922,Z5059,Z922,Z922⟩,⟨Z1923,Z6816,Z1923,Z1923⟩,⟨(R u113 Z2553 113),(R Z7826 u125 125),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3701⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2141,(R Z7345 u89 89),Z2141,Z2141⟩,Z2984⟩,⟨⟨(R u74 Z497 74),Z4338,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u29 (R u21 Z1483 21) 29),Z6287,(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R u112 Z2273 112),Z7493,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3264⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4650,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6584,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z7704 u89 89) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩,⟨⟨Z989,Z5133,Z989,Z989⟩,⟨(R u70 Z1966 70),(R Z6883 u125 125),(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u116 (R Z2677 u115 115) 116),Z3761⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4126,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u74 Z1353 74),Z5844,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2181 74),(R Z7397 u125 125),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3031⟩,⟨⟨(R Z536 u9 9),Z4406,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1557 96),(R Z6345 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R Z7538 u125 125),Z2312,Z2312⟩,Z3326⟩,⟨⟨Z761,Z4700,Z761,Z761⟩,⟨(R Z1787 u33 33),(R Z6712 u125 125),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2461 48),Z7736,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3572⟩,⟨⟨Z1029,Z5230,Z1029,Z1029⟩,⟨Z2010,Z7088,Z2010,Z2010⟩,Z2764,Z3848⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4190,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1406,Z5934,Z1406,Z1406⟩,⟨Z2219,(R Z7422 u125 125),Z2219,Z2219⟩,(R u116 Z3092 116)⟩,⟨⟨(R u74 Z594 74),Z4478,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1604 96),(R Z6400 u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u125 125),(R (R Z7587 u89 89) u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4900,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,Z6777,Z1853,Z1853⟩,⟨(R u112 Z2481 112),Z7771,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3651⟩,⟨⟨(R Z1143 u85 85),Z5309,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2038 48),Z7137,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u119 Z2821 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1216 32),Z5597,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R Z7319 u125 125),Z2084,Z2084⟩,(R u119 (R u116 Z2872 116) 119)⟩,⟨⟨(R Z375 u6 6),Z4282,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u96 Z1446 96),Z6130,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z7465,Z2242,Z2242⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z670 u73 73) u93 93),Z4602,(R (R Z670 u73 73) u93 93),(R (R Z670 u73 73) u93 93)⟩,⟨(R u96 Z1653 96),Z6534,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R Z7688 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3464⟩,⟨⟨(R Z933 u66 66),Z5065,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1930,(R Z6831 u89 89),Z1930,Z1930⟩,⟨(R u113 Z2557 113),(R Z7852 u125 125),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩⟩,⟨⟨⟨Z165,Z4090,Z165,Z165⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5785,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u10 10),(R Z7351 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z2993 u121 121)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4352,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u29 Z1489 29),(R Z6306 u89 89),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u112 Z2280 112),(R Z7514 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z724,Z4666,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6600 u125 125),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7710 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨(R Z1011 u52 52),Z5164,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u70 Z1970 70),Z7059,(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u119 (R u113 Z2708 113) 119),Z3810⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4142,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1372,Z5852,Z1372,Z1372⟩,⟨Z2193,Z7403,Z2193,Z2193⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨(R u96 Z1561 96),Z6350,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,(R Z7551 u125 125),Z2318,Z2318⟩,Z3333⟩,⟨⟨Z765,Z4714,Z765,Z765⟩,⟨(R (R Z1815 u67 67) u115 115),Z6735,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z7741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3615⟩,⟨⟨Z1036,Z5253,Z1036,Z1036⟩,⟨Z2016,Z7097,Z2016,Z2016⟩,Z2774,Z3859⟩⟩,⟨⟨⟨Z308,Z4214,Z308,Z308⟩,⟨(R Z1410 u89 89),Z5980,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2226,(R Z7437 u89 89),Z2226,Z2226⟩,Z3108⟩,⟨⟨Z601,Z4490,Z601,Z601⟩,⟨(R u96 Z1608 96),Z6424,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z7595,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3430⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4924,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1863 116),Z6783,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2485 112),Z7777,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3658⟩,⟨⟨(R u21 Z1160 21),Z5417,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),(R Z7157 u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u119 Z2828 119),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1229 96),Z5652,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7324,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u116 Z2879 116)⟩,⟨⟨(R u70 Z380 70),Z4298,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1456 96),Z6160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z7472,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3233 u55 55)⟩,⟨⟨(R Z694 u10 10),Z4620,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1657 96),Z6551,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R Z7694 u89 89),Z2401,Z2401⟩,Z3491⟩,⟨⟨(R u51 Z945 51),Z5070,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u70 Z1954 70),(R Z6837 u89 89),(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u51 (R u49 Z2591 49) 51),Z3718⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,⟨Z1316,Z5809,Z1316,Z1316⟩,⟨Z2167,Z7368,Z2167,Z2167⟩,(R Z2997 u121 121)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4370,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 (R u29 Z1522 29) 32),Z6312,(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨(R u112 Z2287 112),(R (R Z7521 u89 89) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z741,Z4680,Z741,Z741⟩,⟨(R Z1762 u66 66),Z6648,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2433 112),(R Z7716 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3536⟩,⟨⟨(R u116 Z1019 116),Z5183,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1990,Z7077,Z1990,Z1990⟩,Z2748,Z3823⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4162,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1380,Z5865,Z1380,Z1380⟩,⟨Z2204,(R Z7410 u125 125),Z2204,Z2204⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4442,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z6366,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨Z2332,(R Z7566 u125 125),Z2332,Z2332⟩,Z3341⟩,⟨⟨Z769,Z4726,Z769,Z769⟩,⟨Z1825,Z6745,Z1825,Z1825⟩,⟨(R u112 Z2473 112),Z7749,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3619⟩,⟨⟨(R u21 Z1096 21),Z5284,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u119 Z2020 119),(R Z7120 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2780,Z3863⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4232,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1414 32),Z6004,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R (R Z7443 u89 89) u125 125),Z2230,Z2230⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z616,Z4498,Z616,Z616⟩,⟨(R u32 Z1636 32),(R Z6448 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z7602,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4996,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,(R Z6792 u125 125),Z1873,Z1873⟩,⟨(R u113 Z2510 113),(R Z7790 u125 125),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3668⟩,⟨⟨(R u119 Z1184 119),Z5476,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R Z7171 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u119 (R Z2835 u115 115) 119),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3986,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z5487,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z7304,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2861 u52 52) u55 55)⟩,⟨⟨(R Z347 u67 67),Z4250,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z6108,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R Z7452 u125 125),Z2235,Z2235⟩,Z3181⟩,⟨⟨(R u29 Z634 29),Z4566,(R u29 Z634 29),(R u29 Z634 29)⟩,⟨(R u96 Z1646 96),(R Z6504 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),(R Z7611 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3454⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5056,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1912,Z6808,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7815,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3683⟩⟩,⟨⟨⟨Z146,Z4058,Z146,Z146⟩,⟨(R u96 Z1241 96),Z5692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7331 u125 125),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z2965⟩,⟨⟨(R u70 Z391 70),Z4318,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u29 (R u21 Z1477 21) 29),Z6254,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨(R u48 Z2260 48),(R Z7488 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u74 Z704 74),Z4638,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6568 u125 125),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R Z7700 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3503⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5100,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u70 Z1959 70),(R Z6868 u125 125),(R u70 Z1959 70),(R u70 Z1959 70)⟩,(R u116 Z2674 116),Z3758⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4118,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1349 74),Z5816,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2177 74),Z7381,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3009⟩,⟨⟨Z531,Z4400,Z531,Z531⟩,⟨(R u32 Z1534 32),Z6331,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,Z7534,Z2304,Z2304⟩,Z3322⟩,⟨⟨Z747,Z4694,Z747,Z747⟩,⟨(R u51 Z1775 51),(R Z6688 u125 125),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2456 48),(R Z7730 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3561⟩,⟨⟨(R u116 Z1025 116),Z5192,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u119 Z2006 119),Z7085,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2756 u50 50) u53 53),Z3830⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4178,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1403,Z5872,Z1403,Z1403⟩,⟨Z2214,Z7416,Z2214,Z2214⟩,(R u116 Z3080 116)⟩,⟨⟨Z590,Z4458,Z590,Z590⟩,⟨(R u32 Z1581 32),Z6392,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,(R Z7583 u89 89),Z2343,Z2343⟩,Z3392⟩,⟨⟨Z775,Z4779,Z775,Z775⟩,⟨Z1848,(R Z6768 u89 89),Z1848,Z1848⟩,⟨(R u112 Z2478 112),(R Z7767 u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3637⟩,⟨⟨(R u70 Z1138 70),Z5304,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2030,(R (R Z7127 u89 89) u125 125),Z2030,Z2030⟩,Z2785,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1210 32),Z5583,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R Z7309 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2866 u52 52)⟩,⟨⟨(R Z352 u67 67),Z4266,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z6120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z7458,Z2239,Z2239⟩,Z3202⟩,⟨⟨(R Z666 u73 73),Z4582,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),(R Z6528 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z7626 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨Z927,Z5060,Z927,Z927⟩,⟨Z1924,(R Z6817 u125 125),Z1924,Z1924⟩,⟨(R u113 Z2554 113),(R Z7832 u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3703⟩⟩,⟨⟨⟨Z160,Z4074,Z160,Z160⟩,⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2144,(R Z7346 u89 89),Z2144,Z2144⟩,Z2985⟩,⟨⟨(R u74 Z498 74),Z4342,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u29 (R u21 Z1484 21) 29),Z6288,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u112 Z2274 112),(R Z7500 u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4652,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R Z1734 u33 33),Z6589,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2410 48),(R Z7705 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3515⟩,⟨⟨Z990,Z5137,Z990,Z990⟩,⟨Z1967,Z7053,Z1967,Z1967⟩,(R u116 (R Z2678 u115 115) 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1355 u89 89),Z5845,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2182 74),(R Z7400 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3032⟩,⟨⟨(R Z538 u9 9),Z4410,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1558 96),(R Z6346 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z7539,Z2313,Z2313⟩,Z3327⟩,⟨⟨Z762,Z4702,Z762,Z762⟩,⟨Z1796,Z6732,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z7738,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3589⟩,⟨⟨(R u116 Z1031 116),Z5235,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u119 Z2013 119),Z7093,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2768,Z3849⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4198,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R Z1407 u89 89),Z5960,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2223,(R Z7434 u89 89),Z2223,Z2223⟩,(R u116 Z3093 116)⟩,⟨⟨(R u74 Z595 74),Z4482,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1605 96),(R Z6408 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u125 125),Z7588,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4903,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1854 116),(R Z6778 u125 125),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),Z7773,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3653⟩,⟨⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z7143,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u119 Z2822 119),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1218 32),Z5624,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7321 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u119 (R u116 Z2873 116) 119)⟩,⟨⟨(R Z377 u6 6),Z4290,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1450 96),Z6132,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z7467 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3208 u125 125)⟩,⟨⟨Z671,Z4606,Z671,Z671⟩,⟨(R u96 Z1654 96),Z6536,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R Z7689 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨(R Z934 u66 66),Z5067,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1936,(R Z6832 u89 89),Z1936,Z1936⟩,(R u113 Z2558 113),Z3710⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,⟨Z1307,Z5788,Z1307,Z1307⟩,⟨(R Z2162 u10 10),(R (R Z7352 u89 89) u125 125),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z2994 u121 121)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4358,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1519,(R Z6307 u89 89),Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z7515 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z735,Z4674,Z735,Z735⟩,⟨Z1749,Z6624,Z1749,Z1749⟩,⟨(R u112 Z2430 112),(R (R Z7711 u89 89) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨(R Z1014 u52 52),Z5167,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1971,Z7066,Z1971,Z1971⟩,(R u113 Z2713 113),Z3813⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4150,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1374,Z5859,Z1374,Z1374⟩,⟨Z2200,Z7404,Z2200,Z2200⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨Z1572,Z6352,Z1572,Z1572⟩,⟨Z2319,Z7559,Z2319,Z2319⟩,Z3335⟩,⟨⟨Z766,Z4718,Z766,Z766⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6737 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),Z7743,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3616⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),Z5257,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨(R u119 Z2017 119),(R Z7106 u125 125),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2775,Z3860⟩⟩,⟨⟨⟨Z309,Z4216,Z309,Z309⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨Z2227,(R Z7439 u89 89),Z2227,Z2227⟩,(R u29 Z3109 29)⟩,⟨⟨(R u74 Z605 74),Z4492,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1624 u93 93),Z6432,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u48 Z2351 48),(R Z7596 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1864 116),Z6784,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2487 112),Z7780,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3660⟩,⟨⟨(R u21 Z1162 21),Z5440,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2047 48),Z7165,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u119 Z2829 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1232 96),Z5671,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7325,Z2110,Z2110⟩,Z2946⟩,⟨⟨(R u70 Z382 70),Z4302,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1457 96),(R Z6168 u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R Z7473 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3234⟩,⟨⟨(R Z695 u6 6),Z4628,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1658 96),Z6552,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z7695 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3493⟩,⟨⟨(R u51 Z954 51),Z5071,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1955,(R (R Z6838 u89 89) u125 125),Z1955,Z1955⟩,(R u116 Z2670 116),Z3719⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4104,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1322,Z5812,Z1322,Z1322⟩,⟨(R u74 Z2169 74),(R Z7369 u125 125),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z2999⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨(R u32 (R u29 Z1523 29) 32),Z6315,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2292,Z7522,Z2292,Z2292⟩,Z3317⟩,⟨⟨Z743,Z4682,Z743,Z743⟩,⟨(R Z1763 u66 66),(R Z6652 u125 125),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2434 112),(R (R Z7717 u89 89) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨Z1021,Z5184,Z1021,Z1021⟩,⟨Z1992,Z7079,Z1992,Z1992⟩,Z2749,Z3826⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4166,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1385,Z5866,Z1385,Z1385⟩,⟨Z2205,(R Z7412 u89 89),Z2205,Z2205⟩,Z3056⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4446,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 (R u29 Z1576 29) 32),Z6368,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨Z2334,(R Z7578 u89 89),Z2334,Z2334⟩,Z3352⟩,⟨⟨Z771,Z4730,Z771,Z771⟩,⟨(R Z1843 u52 52),Z6746,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),Z7751,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3620⟩,⟨⟨(R u21 Z1102 21),Z5287,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2021,(R Z7121 u89 89),Z2021,Z2021⟩,Z2781,Z3864⟩⟩,⟨⟨⟨Z334,Z4234,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6012,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z7444,Z2231,Z2231⟩,Z3158⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨(R u32 Z1642 32),(R Z6496 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z7603,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨Z883,Z5001,Z883,Z883⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6793,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z7795 u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3670⟩,⟨⟨Z1191,Z5479,Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z7172 u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u119 (R Z2836 u115 115) 119),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3994,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1201,Z5501,Z1201,Z1201⟩,⟨(R u112 Z2071 112),Z7305,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2862 u52 52) u55 55)⟩,⟨⟨(R Z348 u67 67),Z4258,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z6114,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z7453,Z2236,Z2236⟩,Z3182⟩,⟨⟨Z648,Z4568,Z648,Z648⟩,⟨(R u96 Z1647 96),(R Z6505 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z7615,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3455⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5057,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1920,Z6809,Z1920,Z1920⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7816 u125 125),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3684⟩⟩,⟨⟨⟨Z152,Z4062,Z152,Z152⟩,⟨(R u96 Z1242 96),Z5697,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z7343 u89 89),Z2136,Z2136⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R u70 Z392 70),Z4322,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u29 (R u21 Z1480 21) 29),Z6256,(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R u48 Z2261 48),(R Z7490 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3256⟩,⟨⟨(R u70 Z705 70),Z4642,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1712,Z6570,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z7702 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3505⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5110,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u70 Z1960 70),(R Z6877 u125 125),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u116 (R Z2675 u115 115) 116),Z3759⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4122,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u74 Z1350 74),Z5834,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2178 74),Z7390,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u51 Z3016 51)⟩,⟨⟨(R Z533 u9 9),Z4402,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1535 32),Z6332,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z7536,Z2306,Z2306⟩,Z3323⟩,⟨⟨Z748,Z4696,Z748,Z748⟩,⟨(R u51 Z1782 51),(R Z6709 u125 125),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2457 48),(R (R Z7731 u89 89) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3564⟩,⟨⟨Z1027,Z5203,Z1027,Z1027⟩,⟨Z2007,Z7086,Z2007,Z2007⟩,(R (R Z2757 u50 50) u53 53),Z3831⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4182,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1404,Z5882,Z1404,Z1404⟩,⟨Z2217,Z7420,Z2217,Z2217⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z591 u10 10),Z4462,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1582 32),Z6396,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u125 125),(R Z7585 u89 89),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3393⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R u116 Z1850 116),Z6770,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2479 112),(R Z7768 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3639⟩,⟨⟨(R u70 Z1140 70),Z5305,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2032 48),Z7135,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2786,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1212 32),Z5586,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2079,Z7312,Z2079,Z2079⟩,(R u119 (R u116 Z2867 116) 119)⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R u96 Z1444 96),(R Z6125 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z7459,Z2240,Z2240⟩,Z3204⟩,⟨⟨(R (R Z667 u73 73) u93 93),Z4586,(R (R Z667 u73 73) u93 93),(R (R Z667 u73 73) u93 93)⟩,⟨(R u96 Z1651 96),(R (R Z6529 u89 89) u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R Z7631 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3462⟩,⟨⟨Z931,Z5063,Z931,Z931⟩,⟨Z1925,(R Z6829 u89 89),Z1925,Z1925⟩,⟨(R u113 Z2555 113),(R Z7847 u125 125),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3704⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨Z1250,Z5707,Z1250,Z1250⟩,⟨Z2150,(R Z7348 u89 89),Z2150,Z2150⟩,Z2988⟩,⟨⟨(R u74 Z501 74),Z4346,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u29 Z1485 29),(R Z6292 u125 125),(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u112 Z2275 112),(R Z7512 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z716 74),Z4654,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6591,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7707 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3517⟩,⟨⟨Z991,Z5152,Z991,Z991⟩,⟨(R u70 Z1968 70),Z7055,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u116 (R Z2679 u115 115) 116),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨Z2183,Z7401,Z2183,Z2183⟩,Z3035⟩,⟨⟨Z544,Z4414,Z544,Z544⟩,⟨(R u96 Z1559 96),(R Z6347 u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R Z7545 u125 125),Z2314,Z2314⟩,Z3328⟩,⟨⟨Z763,Z4706,Z763,Z763⟩,⟨(R Z1812 u115 115),Z6733,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2464 48),Z7739,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3613⟩,⟨⟨(R u116 Z1034 116),Z5241,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2014,(R Z7094 u125 125),Z2014,Z2014⟩,Z2770,Z3854⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4202,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1408 u89 89),Z5968,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2224,(R Z7435 u89 89),Z2224,Z2224⟩,(R u116 Z3098 116)⟩,⟨⟨Z599,Z4484,Z599,Z599⟩,⟨(R u96 Z1606 96),Z6412,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z7589,Z2348,Z2348⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4904,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1856 116),Z6780,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),Z7774,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3654⟩,⟨⟨(R u21 Z1151 21),Z5362,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2041 48),(R Z7144 u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u119 Z2823 119),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1219 32),Z5645,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7322,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u119 Z2876 119)⟩,⟨⟨Z378,Z4294,Z378,Z378⟩,⟨(R u96 Z1451 96),Z6144,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z7469,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3210⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4614,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1655 96),Z6542,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),(R Z7690 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3467⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨(R Z1950 u6 6),(R Z6834 u89 89),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R u51 (R u49 Z2589 49) 51),Z3715⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,⟨Z1309,Z5801,Z1309,Z1309⟩,⟨Z2164,Z7357,Z2164,Z2164⟩,(R Z2995 u121 121)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4362,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 (R u29 Z1520 29) 32),(R Z6308 u89 89),(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨(R u112 Z2285 112),(R Z7517 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z738,Z4676,Z738,Z738⟩,⟨(R Z1760 u66 66),(R Z6628 u125 125),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2431 112),(R Z7713 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3525⟩,⟨⟨(R Z1015 u52 52),Z5173,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1977,(R Z7071 u89 89),Z1977,Z1977⟩,(R u119 (R u113 Z2719 113) 119),Z3816⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4154,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨Z2202,Z7406,Z2202,Z2202⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4434,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 (R u29 Z1573 29) 32),(R Z6360 u89 89),(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨Z2326,(R Z7560 u125 125),Z2326,Z2326⟩,Z3337⟩,⟨⟨Z767,Z4720,Z767,Z767⟩,⟨Z1818,Z6738,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z7745,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3617⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5272,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,(R Z7118 u89 89),Z2018,Z2018⟩,Z2776,Z3861⟩⟩,⟨⟨⟨Z310,Z4222,Z310,Z310⟩,⟨(R Z1412 u89 89),Z5996,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2228,(R Z7441 u89 89),Z2228,Z2228⟩,(R u29 Z3115 29)⟩,⟨⟨(R u74 Z606 74),Z4494,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z6440,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z7598,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4979,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,Z6786,Z1866,Z1866⟩,⟨(R u113 Z2507 113),(R Z7781 u125 125),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3661⟩,⟨⟨(R Z1173 u55 55),Z5442,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2048 48),(R Z7166 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u119 Z2833 119),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1235 96),Z5678,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u121 121),Z7327,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z2958⟩,⟨⟨(R u70 Z383 70),Z4306,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1458 96),Z6240,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7480,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4630,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6560,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z7696 u89 89) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3495⟩,⟨⟨(R u51 Z956 51),Z5072,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1956,Z6853,Z1956,Z1956⟩,(R u116 Z2671 116),Z3721⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4106,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1325,Z5813,Z1325,Z1325⟩,⟨Z2170,Z7370,Z2170,Z2170⟩,(R u51 Z3004 51)⟩,⟨⟨Z518,Z4382,Z518,Z518⟩,⟨(R u32 Z1531 32),Z6316,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z7529,Z2295,Z2295⟩,Z3318⟩,⟨⟨Z744,Z4686,Z744,Z744⟩,⟨Z1765,Z6680,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z7724 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨(R u116 Z1022 116),Z5185,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2001 u55 55),(R Z7081 u125 125),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2750,Z3827⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4170,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1394,Z5868,Z1394,Z1394⟩,⟨Z2206,Z7413,Z2206,Z2206⟩,Z3075⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨(R u32 Z1577 32),Z6370,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,(R Z7579 u89 89),Z2336,Z2336⟩,Z3357⟩,⟨⟨Z772,Z4732,Z772,Z772⟩,⟨Z1845,Z6764,Z1845,Z1845⟩,⟨(R u112 Z2475 112),(R Z7753 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3632⟩,⟨⟨(R Z1121 u6 6),Z5293,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u119 Z2022 119),(R Z7123 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z2782,Z3866⟩⟩,⟨⟨⟨Z335,Z4236,Z335,Z335⟩,⟨(R u32 Z1420 32),Z6020,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z7448,Z2232,Z2232⟩,Z3163⟩,⟨⟨(R u29 Z621 29),Z4506,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R u96 Z1643 96),(R Z6497 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R Z7604 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨Z894,Z5028,Z894,Z894⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6795 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2517 113),(R Z7796 u125 125),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩,⟨⟨(R u119 Z1192 119),Z5480,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),Z7294,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u119 (R Z2838 u115 115) 119),Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25692 ok25692)
